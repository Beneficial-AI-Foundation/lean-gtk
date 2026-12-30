import LeanGtk.Backend.Authentication.Compositor
import LeanGtk.Backend.Authentication.Desk
import Tests.Kit.Suite

/-! # The adapter for polkit against a mock (Plan.md §4.11 C-1, C-5, review/PLAN.md §5, row 5c)

**The bus and the service here are mocks**: functions of this file that read the bytes of the adapter and
answer with bytes. Only `recorded` comes from a real polkit. Every fault
stands beside the same session without it, which succeeds. `scripts/test-authentication.sh` does the main cases with a
real message bus and a real window protocol, and `scripts/test-auth.sh` with polkit 126, whose answers the mock imitates. -/

namespace Tests.Backend.Authentication
open LeanGtk LeanGtk.Authentication LeanGtk.DBus LeanGtk.DBus.Wire

private abbrev lim : Limits := {Limits.default with displayReply := 4096}
-- Keep large Nat literals in module initializers, including after constant folding.
@[noinline] private def epoch : Nat := 71000000000
@[noinline] private def second : Nat := 1000000000

private def me := ":1.42"
private def polkit := ":1.7"
private def pay : Purpose := ⟨"org.example.pay"⟩

/-! ## The mock -/

/-- One thing that the mock does after a question. -/
private inductive Shot where
  /-- A reply with these two booleans and these keys in the details. -/
  | say (authorized challenge : Bool) (details : List String := []) (sender : String := polkit)
      (shift : UInt32 := 0) (to_ : String := me)
  /-- A reply of another form. -/
  | form (signature : String) (body : List Wire.Value)
  | error (sender : String := polkit)
  /-- polkit has this address now. Empty: it has gone. The sender is the bus, if nobody lies. -/
  | owner (new : String) (sender : String := Client.bus)
  | hangup

private structure Mock where
  desk : Desk lim := .initial
  time : Nat := epoch
  /-- What follows each question, the first one first. -/
  plan : List (List Shot)
  /-- Who has the name of polkit when the program starts. -/
  start : Option String := some polkit
  /-- Every `CheckAuthorization`: the address, the purpose, the subject, the flags and the cancellation id. -/
  questions : List (String × String × String × UInt32 × String) := []
  /-- The ids of `CancelCheckAuthorization`. -/
  cancelled : List String := []
  told : List (EffectId × Outcome) := []
  /-- What the host learns about each outcome. -/
  whys : List (Option Reason) := []
  faults : List String := []
  /-- What the adapter has not read yet. -/
  inbox : List (Pump.Input (Array Pump.Command)) := []

private def cfg : Config := {patience := 60*second,purposes := [pay]}

private def str (k : UInt8) (s : String) := Message.field k "s" (.atom (.string s))

private def message (kind : UInt8) (sender to_ signature : String) (fields body : List Wire.Value) : ByteArray :=
  (Message.encode lim ⟨.little,kind,1,9,
    Export.withSignature signature (fields ++ [str 7 sender,str 6 to_]),body⟩).toOption.getD .empty

private def reply (serial : UInt32) (signature : String) (body : List Wire.Value) (sender := Client.bus)
    (to_ := me) : ByteArray :=
  message 2 sender to_ signature [Message.field 5 "u" (.atom (.uint32 serial))] body

private def failure (serial : UInt32) (sender := Client.bus) : ByteArray :=
  message 3 sender me "s" [str 4 "org.example.Failed",Message.field 5 "u" (.atom (.uint32 serial))]
    [.atom (.string "a text that nobody may see")]

private def Mock.tell (m : Mock) (i : Link.Input) : Mock := {m with desk := m.desk.step cfg (.step m.time i)}
private def Mock.hear (m : Mock) (b : ByteArray) : Mock := {m with inbox := m.inbox ++ [.read b]}

private def Mock.fire (m : Mock) (serial : UInt32) : Shot → Mock
  | .say a c details sender shift to_ => m.hear (reply (serial+shift) "(bba{ss})"
      [.record [.atom (.boolean a),.atom (.boolean c),
        .dict (details.map fun k => (.string k,.atom (.string "true")))]] sender to_)
  | .form signature body => m.hear (reply serial signature body polkit)
  | .error sender => m.hear (failure serial sender)
  | .owner new sender => m.hear (message 4 sender me "sss"
      [Message.field 1 "o" (.atom (.objectPath "/org/freedesktop/DBus")),str 2 Client.bus,str 3 "NameOwnerChanged"]
      [.atom (.string Polkit.service),.atom (.string polkit),.atom (.string new)])
  | .hangup => {m with inbox := m.inbox ++ [.eof]}

/-- Read one message of the adapter and answer it. -/
private def Mock.answer (m : Mock) (b : ByteArray) : Mock :=
  match Message.decode lim b with
  | .error e => {m with faults := m.faults ++ [e.toMessage]}
  | .ok q => match Export.text q 3,q.body with
    | some "Hello",_ => m.hear (reply q.serial "s" [.atom (.string me)])
    | some "AddMatch",_ => m.hear (reply q.serial "" [])
    | some "GetNameOwner",_ => m.hear (match m.start with
      | some owner => reply q.serial "s" [.atom (.string owner)]
      | none => failure q.serial)
    | some "CheckAuthorization",[.record [.atom (.string "system-bus-name"),
          .dict [(.string "name",.variant "s" (.atom (.string subject)))]],
        .atom (.string purpose),.dict [],.atom (.uint32 flags),.atom (.string id)] =>
      let shots := (m.plan[m.questions.length]?).getD []
      let m := {m with questions := m.questions ++ [((Export.text q 6).getD "",purpose,subject,flags,id)]}
      shots.foldl (·.fire q.serial ·) m
    | some "CancelCheckAuthorization",[.atom (.string id)] => {m with cancelled := m.cancelled ++ [id]}
    | member,_ => {m with faults := m.faults ++ [s!"{member}"]}

private def word (b : ByteArray) (i : Nat) : Nat :=
  (List.range 4).foldr (fun k n => n*256 + (b[i+k]?.getD 0).toNat) 0

/-- Take what the adapter writes, and let it work until it has nothing to do. -/
private def Mock.run (m : Mock) : Mock := Id.run do
  let mut m := m
  for _ in [:400] do
    let some w := m.desk.link.wire | break
    if let some (b,i) := w.write? then
      m := m.tell (.bytes (.written (b.size-i)))
      let mut b := b.extract i b.size
      if b[0]? == some 0 then
        m := m.hear "OK 0123456789abcdef0123456789abcdef\r\n".toUTF8
        continue
      if b.extract 0 7 == "BEGIN\r\n".toUTF8 then b := b.extract 7 b.size
      for _ in [:20] do
        if b.size < 16 then break
        let n := 16 + (word b 12 + 7) / 8 * 8 + word b 4
        m := m.answer (b.extract 0 n)
        b := b.extract n b.size
    else if w.more then m := m.tell (.bytes .pump)
    else match m.inbox with
      | i :: inbox => m := {m with inbox}.tell (.bytes i)
      | [] => break
  for _ in [:20] do
    let some (t,desk) := m.desk.next | break
    m := {m with desk,told := m.told ++ [(t.effect,t.outcome)],whys := m.whys ++ [m.desk.why]}
  return m

private def key : Event := ⟨.key {physical := 22,logical := .character 'a',down := true},false⟩

private structure Presses where
  ledger : Activation.State
  tokens : List UserActivation

private def presses : Presses :=
  let (ledger,one) := Activation.State.initial.observe key
  let (ledger,two) := ledger.observe key
  ⟨ledger,[one,two].reduceOption⟩

/-- Connect to the mock, with the answer about the compositor. -/
private def Mock.begin (m : Mock) (seat : Option Bool := some true) : Mock := Id.run do
  let mut m := {m with desk := m.desk.step cfg (.presses epoch presses.ledger)}
  if let some ok := seat then m := m.tell (.adapter (.seat ok))
  return (m.tell (.opened ⟨.path "/mock".toUTF8,none⟩ 1000)).run

/-- Ask with this press, as the effect 70 + `i`. -/
private def Mock.ask (m : Mock) (i : Nat := 0) (purpose := pay) (token : Option UserActivation := presses.tokens[i]?) :
    Mock :=
  match token with
  | none => {m with faults := ["no press"]}
  | some t => (m.tell (.adapter (.effect window (70+i) (.ask ⟨purpose,t⟩)))).run

private def Mock.wait (m : Mock) (ns : Nat) : Mock := ({m with time := m.time+ns}.tell (.adapter .poll)).run
private def Mock.shut (m : Mock) : Mock := ({m with desk := m.desk.step cfg .shut}.tell (.adapter .poll)).run

/-! ## Sessions -/

private def yes : List (List Shot) := [[.say false true],[.say true false]]

private def go (plan : List (List Shot)) : Mock := ({plan : Mock}.begin).ask

private def Mock.text (m : Mock) : String :=
  s!"{repr (m.told.map (·.2))}, flags {m.questions.map (·.2.2.2.1)}, cancelled {m.cancelled}, faults {m.faults}"

/-- The outcomes of the effects 70, 71, …, the flags of the questions, and the prompts that were taken away. -/
private def Mock.gave (m : Mock) (told : List Outcome) (flags : List UInt32) (cancelled : List String := []) : Bool :=
  m.told == told.zipIdx.map (fun (o,i) => (70+i,o)) && m.questions.map (·.2.2.2.1) == flags &&
    m.cancelled == cancelled && m.faults.isEmpty

private def sessions : List (String × Mock × (Mock → Bool)) :=
  let details := Wire.Value.dict []
  let bit := fun b => Wire.Value.atom (.boolean b)
  [ -- The control of everything below. Both questions are exact.
    ("success",go yes,fun m => m.gave [.success] [0,1] &&
      m.questions.map (fun q => (q.1,q.2.1,q.2.2.1,q.2.2.2.2)) ==
        [(polkit,pay.name,me,""),(polkit,pay.name,me,"0")]),
    -- Fails if an answer to the first question counts as an approval.
    ("already authorized: nobody was asked",go [[.say true false],[.say true false]],(·.gave [.unavailable] [0])),
    ("refused without a prompt",go [[.say false false]],(·.gave [.refused] [0])),
    ("refused in the prompt",go [[.say false true],[.say false false]],(·.gave [.refused] [0,1])),
    -- As polkit 126 does it. Nothing promises that it does not say "challenge" as well.
    ("dismissed",go [[.say false true],[.say false false ["polkit.dismissed"]]],(·.gave [.cancelled] [0,1])),
    ("dismissed, and still possible",go [[.say false true],[.say false true ["polkit.dismissed"]]],(·.gave [.cancelled] [0,1])),
    ("no agent",go [[.say false true],[.say false true]],(·.gave [.unavailable] [0,1])),
    ("other details do not matter",go [[.say false true ["a"]],[.say true false ["polkit.retains_authorization_after_challenge"]]],
      (·.gave [.success] [0,1])),
    -- Fails if the sender is not compared with the owner of the name.
    ("wrong sender",(go [[.say false true],[.say true false [] ":1.66"]]).wait (61*second),fun m =>
      !m.told.any (·.2 == .success) && m.told.length == 1),
    ("wrong sender of the first answer",(go [[.say false true [] ":1.66"],[.say true false]]).wait (61*second),fun m =>
      !m.told.any (·.2 == .success) && m.questions.map (·.2.2.2.1) == [0]),
    ("wrong serial",(go [[.say false true],[.say true false [] polkit 5]]).wait (61*second),fun m =>
      !m.told.any (·.2 == .success) && m.told.length == 1),
    ("addressed to another program",(go [[.say false true],[.say true false [] polkit 0 ":1.43"]]).wait (61*second),fun m =>
      !m.told.any (·.2 == .success) && m.told.length == 1),
    ("malformed: no details",go [[.say false true],[.form "(bb)" [.record [bit true,bit false]]]],
      (·.gave [.unavailable] [0,1] ["0"])),
    ("malformed: not a record",go [[.say false true],[.form "bba{ss}" [bit true,bit false,details]]],
      (·.gave [.unavailable] [0,1] ["0"])),
    -- Fails if only the values are looked at and not their types: an empty map fits both.
    ("malformed: details of another type",go [[.say false true],[.form "(bba{sv})" [.record [bit true,bit false,details]]]],
      (·.gave [.unavailable] [0,1] ["0"])),
    ("malformed: empty",go [[.say false true],[.form "" []]],(·.gave [.unavailable] [0,1] ["0"])),
    ("malformed: authorized and dismissed",go [[.say false true],[.say true false ["polkit.dismissed"]]],
      (·.gave [.unavailable] [0,1] ["0"])),
    ("malformed: authorized and still to ask",go [[.say false true],[.say true true]],
      (·.gave [.unavailable] [0,1] ["0"])),
    ("error reply",go [[.say false true],[.error]],(·.gave [.unavailable] [0,1])),
    ("error reply to the first question, as for an action that is not installed",go [[.error]],
      (·.gave [.unavailable] [0])),
    ("polkit ends while the prompt is open",go [[.say false true],[.owner "",.say true false]],fun m =>
      m.told == [(70,.unavailable)]),
    -- The real one: it gives up its name, and then the bus answers for it.
    ("polkit ends, and the bus says that no answer will come",
      go [[.say false true],[.owner "",.error Client.bus]],fun m => m.told == [(70,.unavailable)] && m.cancelled == ["0"]),
    -- polkit answers a question that was cancelled. The second session must not take that for its own answer.
    ("an answer to the withdrawn question",((List.range 6).foldl (fun m k => (m.fire (k+1).toUInt32 (.say false false)).run)
        ((go [[.say false true],[],[.say false true],[.say true false]]).tell
          (.adapter (.effect window 71 .withdraw))).run).ask 1,
      (·.gave [.cancelled,.success] [0,1,0,1] ["0"])),
    ("another process takes the name",go [[.say false true],[.owner ":1.66",.say true false [] ":1.66"]],fun m =>
      m.told == [(70,.unavailable)]),
    -- The control: the same signal from a stranger is not from the bus.
    ("a stranger says that polkit has ended",go [[.say false true],[.owner "" ":1.66",.say true false]],
      (·.gave [.success] [0,1])),
    ("the next request goes to the new owner",(go [[.say false true],[.owner ":1.8"],[.say false true [] ":1.8"],
        [.say true false [] ":1.8"]]).ask 1,fun m =>
      m.told == [(70,.unavailable),(71,.success)] && m.questions.map (·.1) == [polkit,polkit,":1.8",":1.8"]),
    ("the connection ends",go [[.say false true],[.hangup]],(·.gave [.unavailable] [0,1])),
    ("after that nothing is asked",(go [[.say false true],[.hangup]]).ask 1,
      (·.gave [.unavailable,.unavailable] [0,1])),
    ("polkit is not there",({plan := yes,start := none : Mock}.begin).ask,(·.gave [.unavailable] [])),
    ("time-out",(go [[.say false true],[]]).wait (61*second),(·.gave [.expired] [0,1] ["0"])),
    ("no time-out before its time",(go [[.say false true],[]]).wait (59*second),(·.gave [] [0,1])),
    ("the window closes",(go [[.say false true],[]]).shut,(·.gave [.cancelled] [0,1] ["0"])),
    ("the window closes during the first question",(go [[]]).shut,(·.gave [.cancelled] [0])),
    ("the compositor was not checked",({plan := yes : Mock}.begin none).ask,(·.gave [.unavailable] [])),
    ("the compositor is another one",({plan := yes : Mock}.begin (some false)).ask,(·.gave [.unavailable] [])),
    ("a purpose that the host did not list",({plan := yes : Mock}.begin).ask 0 ⟨"org.example.other"⟩,
      (·.gave [.unavailable] [])),
    ("one press, one prompt",((go yes).tell (.adapter (.effect window 71 (.ask ⟨pay,presses.tokens[0]?.getD
        (presses.tokens.head (by decide))⟩)))).run,(·.gave [.success,.unavailable] [0,1])),
    ("a second press while the prompt is open",(go [[.say false true],[]]).ask 1,fun m =>
      m.told == [(71,.unavailable)] && m.questions.length == 2 && m.cancelled.isEmpty),
    ("withdrawn by the program",((go [[.say false true],[]]).tell (.adapter (.effect window 71 .withdraw))).run,
      (·.gave [.cancelled] [0,1] ["0"]))]

/-- A reply that comes after its request ended. The serial is that of the second question. -/
private def after (late : Mock → Mock) : Mock :=
  let m := late (go [[.say false true],[]])
  match m.desk.link.adapter.job with
  | some _ => {m with faults := ["the question is still open"]}
  | none =>
    -- Not serial 0: no message has it, so it would end the connection and nothing after it would be read.
    let m := (List.range 12).foldl (fun m k => (m.fire (k+1).toUInt32 (.say true false)).run) m
    if m.desk.link.wire.isNone then {m with faults := ["the connection has ended"]} else m

/-- The adapter alone. The D-Bus client below it drops these messages already, so no session above can show
that the adapter looks at the sender itself. The answer: is it still at the first question, and does it still know polkit? -/
private def alone (sender : String) : Option (Bool × Bool) := do
  let m := go [[]]
  let s := m.desk.link.adapter
  let serial ← s.job.bind (·.serial)
  let read := fun b => (Message.decode lim b).toOption
  let answer ← read (reply serial "(bba{ss})" [.record [.atom (.boolean false),.atom (.boolean true),.dict []]] sender)
  let left ← read (message 4 sender me "sss"
    [Message.field 1 "o" (.atom (.objectPath "/org/freedesktop/DBus")),str 2 Client.bus,str 3 "NameOwnerChanged"]
    [.atom (.string Polkit.service),.atom (.string polkit),.atom (.string "")])
  let place := m.desk.place m.time
  return ((s.step cfg place (.event (.returned serial answer))).1.job.any (·.stage = .first),
    (s.step cfg place (.event (.signal sender left))).1.channel.isSome)

/-- Four answers of polkit 126 (Debian 126-2, little endian), as `scripts/test-auth.sh --trace` saw them on the bus. -/
private def recorded : List (String × Polkit.Verdict) := [
  ("6c02010110000000630000003600000006017300040000003a312e33000000000801670009286262617b73737d290000050175001c000000" ++
    "07017300050000003a312e313000000000000000010000000000000000000000",⟨false,true,false⟩),
  ("6c02010110000000210000003600000006017300040000003a312e33000000000801670009286262617b73737d2900000501750017000000" ++
    "07017300050000003a312e313000000001000000000000000000000000000000",⟨true,false,false⟩),
  ("6c02010110000000730000003600000006017300040000003a312e33000000000801670009286262617b73737d290000050175001d000000" ++
    "07017300050000003a312e313000000000000000000000000000000000000000",⟨false,false,false⟩),
  ("6c02010131000000530000003600000006017300040000003a312e33000000000801670009286262617b73737d290000050175001b000000" ++
    "07017300050000003a312e31300000000000000000000000210000000000000010000000706f6c6b69742e6469736d697373656400000000" ++
    "040000007472756500",⟨false,false,true⟩)]

private def unhex (s : String) : ByteArray :=
  let digit := fun (c : Char) => if c.isDigit then c.toNat - 48 else c.toNat - 87
  let (bytes,_) := s.foldl (fun (out,high) c => match high with
    | none => (out,some (digit c))
    | some h => (out.push (16*h + digit c).toUInt8,none)) (ByteArray.empty,(none : Option Nat))
  bytes

/-- What the adapter reads in it: who sent it, to whom, and the verdict. -/
private def remember (hex : String) : Option (String × String × Polkit.Verdict) := do
  let m ← (Message.decode lim (unhex hex)).toOption
  return (← Export.text m 7,← Export.text m 6,← Polkit.read m)

/-! ## The reasons for the host -/

private def named (s : String) : Option ErrorName := ErrorName.of? s

/-- Each reason beside a request that has none. The program gets `unavailable` in all of them. -/
private def reasons : List (String × Mock × List (Option Reason)) :=
  let first := presses.tokens.head (by decide)
  let gone := fun (m : Mock) => (m.tell .broken).run
  [ ("success",go yes,[none]),
    ("refused",go [[.say false false]],[none]),
    ("dismissed",go [[.say false true],[.say false false ["polkit.dismissed"]]],[none]),
    ("time-out",(go [[.say false true],[]]).wait (61*second),[none]),
    ("the compositor is not known yet",({plan := yes : Mock}.begin none).ask,[some (.service .starting)]),
    ("another compositor",({plan := yes : Mock}.begin (some false)).ask,[some (.service .compositor)]),
    -- The driver gives up after a no. That does not hide the no.
    ("another compositor, later",(gone ({plan := yes : Mock}.begin (some false))).ask,[some (.service .compositor)]),
    ("no session bus",(gone {plan := yes}).ask,[some (.service .session)]),
    ("no system bus",(gone (({plan := yes : Mock}).tell (.adapter (.seat true)))).ask,[some (.service .bus)]),
    ("no polkit",({plan := yes,start := none : Mock}.begin).ask,[some (.service .noPolkit)]),
    ("the bus ends, and then another request",(go [[.say false true],[.hangup]]).ask 1,
      [some .disconnected,some (.service .lost)]),
    ("the same, and the driver gives up",(gone (go [[.say false true],[.hangup]])).ask 1,
      [some .disconnected,some (.service .lost)]),
    ("polkit ends, and then another request",(go [[.say false true],[.owner ""]]).ask 1,
      [some .interrupted,some (.service .noPolkit)]),
    ("polkit is replaced, and then another request",
      (go [[.say false true],[.owner ":1.8"],[.say false true [] ":1.8"],[.say true false [] ":1.8"]]).ask 1,
      [some .interrupted,none]),
    ("already authorized",go [[.say true false]],[some .alreadyAuthorized]),
    ("no agent",go [[.say false true],[.say false true]],[some .noAgent]),
    ("error",go [[.error]],[some (.error (named "org.example.Failed"))]),
    ("error of the bus",go [[.error Client.bus]],[some (.undelivered (named "org.example.Failed"))]),
    ("malformed",go [[.say false true],[.form "" []]],[some .malformed]),
    ("contradiction",go [[.say false true],[.say true true]],[some .malformed]),
    ("another purpose",({plan := yes : Mock}.begin).ask 0 ⟨"org.example.other"⟩,[some (.request .purpose)]),
    ("one press twice",((go yes).tell (.adapter (.effect window 71 (.ask ⟨pay,first⟩)))).run,
      [none,some (.request .pressSpent)]),
    ("two at once",(go [[.say false true],[]]).ask 1,[some (.request .busy)]),
    ("an old press",(({plan := yes : Mock}.begin).wait (61*second)).ask,[some (.request .noPress)]),
    ("the window is closed",(({plan := yes : Mock}.begin).shut).ask,[some (.request .ownerGone)])]

/-- The adapter alone, with a limit of 100 bytes for the four texts, and a purpose that brings them to this sum. -/
private def sized (sum : Nat) : Option (List (Option Reason)) := do
  let press ← presses.tokens[0]?
  let bytes := sum - Polkit.service.utf8ByteSize - polkit.utf8ByteSize - me.utf8ByteSize
  let purpose : Purpose := ⟨"".pushn 'p' bytes⟩
  let place := (go [[]]).desk.place epoch
  let ready : List Polkit.Input := [.seat true,.event (.registered me),.event (.owner 0 Polkit.service polkit)]
  let s : Polkit.State {Limits.default with commandBytes := 100} :=
    ready.foldl (fun s i => (s.step cfg place i).1) .initial
  let input := Polkit.Input.effect window 70 (.ask ⟨purpose,press⟩)
  let output := (s.step {cfg with purposes := [purpose]} place input).2
  return (Polkit.Moment.reports ⟨s,place,input,output⟩).map (·.why)

/-- What may stand in a log. The control is the first one. -/
private def names : List (String × Bool) := [
  ("org.freedesktop.PolicyKit1.Error.Failed",true),("org.example." ++ "".pushn 'a' 243,true),
  ("org.example." ++ "".pushn 'a' 244,false),("",false),("Failed",false),("org.example.A line\nand another",false),
  ("org.example.\u001b[31m",false),("org.example.é",false)]

/-! ## The check of the compositor -/

private def facts : Compositor.Facts := ⟨300,1000,400,1000⟩

/-- The mock of the session bus. `numbers` gives the process of each address. -/
private def compositor (f : Compositor.Facts) (shell : Option String) (numbers : String → Option UInt32) : Option Bool :=
  Id.run do
    let .ok s := Pump.start lim (Compositor.service ⟨.path "/mock".toUTF8,none⟩ f) 1000 | return none
    let mut s := s
    let mut inbox : List (Pump.Input Unit) := []
    for _ in [:100] do
      let mut input : Pump.Input Unit := .pump
      if let some (b,i) := s.write? then
        input := .written (b.size-i)
        let mut b := b
        if b[0]? == some 0 then inbox := inbox ++ [.read "OK 0123456789abcdef0123456789abcdef\r\n".toUTF8]
        else
          if b.extract 0 7 == "BEGIN\r\n".toUTF8 then b := b.extract 7 b.size
          for _ in [:20] do
            if b.size < 16 then break
            let n := 16 + (word b 12 + 7) / 8 * 8 + word b 4
            let .ok q := Message.decode lim (b.extract 0 n) | return none
            b := b.extract n b.size
            let answer := match Export.text q 3,q.body with
              | some "Hello",_ => reply q.serial "s" [.atom (.string me)]
              | some "GetNameOwner",[.atom (.string "org.gnome.Shell")] => match shell with
                | some a => reply q.serial "s" [.atom (.string a)]
                | none => failure q.serial
              | some "GetConnectionUnixProcessID",[.atom (.string a)] => match numbers a with
                | some n => reply q.serial "u" [.atom (.uint32 n)]
                | none => failure q.serial
              | _,_ => .empty
            inbox := inbox ++ [.read answer]
      else if !s.more then
        let i :: rest := inbox | return none
        input := i
        inbox := rest
      let .ok out := Pump.step s input | return none
      if let some answer := out.messages[0]? then return some answer
      s := out.state
    return none

private def book (shell own : UInt32) (a : String) : Option UInt32 :=
  if a == ":1.3" then some shell else if a == me then some own else none

private def compositors : List (String × Option Bool × Option Bool) := [
  ("GNOME Shell",compositor facts (some ":1.3") (book 300 400),some true),
  ("another compositor beside a shell",compositor facts (some ":1.3") (book 301 400),some false),
  ("no shell",compositor facts none (book 300 400),some false),
  ("the kernel cannot name the process",compositor {facts with peer := 0} (some ":1.3") (book 0 400),some false),
  ("a compositor of another user",compositor {facts with peerUser := 0} (some ":1.3") (book 300 400),some false),
  -- Fails if the numbers of the bus are taken without the check of our own.
  ("the bus counts processes in another way",compositor facts (some ":1.3") (book 300 7),some false),
  ("the program is its own compositor",compositor {facts with peer := 400} (some ":1.3") (book 400 400),some false),
  ("no number for the shell",compositor facts (some ":1.4") (book 300 400),some false)]

/-- The adapter and the check of the compositor, each fault with its control. -/
def suite : Suite where
  name := "backend.authentication"
  run := do
    let mut bad := 0
    for (what,m,ok) in sessions do
      bad := bad + (← expect s!"mock of polkit: {what} ({m.text})" (ok m))
    for (what,late,told) in [("time-out",fun (m : Mock) => m.wait (61*second),[Outcome.expired]),
        ("closing",Mock.shut,[.cancelled])] do
      let m := after late
      bad := bad + (← expect s!"mock of polkit: an answer after the {what} brings nothing ({m.text})"
        (m.told.map (·.2) == told && m.faults.isEmpty))
    for (what,m,wanted) in reasons do
      let outcomes := m.told.map (·.2)
      bad := bad + (← expect s!"reason for the host: {what} ({m.text}, {repr m.whys})" (m.whys == wanted &&
        m.whys.map (·.isSome) == outcomes.map (· == .unavailable) &&
        -- The message of the peer beside the name of its error.
        !m.whys.any fun why => why.any fun why => (why.word.splitOn "nobody may see").length != 1))
    bad := bad + (← expect s!"reason for the host: too large ({repr (sized 100)}, {repr (sized 101)})"
      (sized 100 == some [] && sized 101 == some [some (.request .tooLarge)]))
    for (name,wanted) in names do
      bad := bad + (← expect s!"the name of an error: {repr name}" ((named name).isSome == wanted))
    for (hex,wanted) in recorded do
      bad := bad + (← expect s!"polkit 126, recorded: {repr wanted} ({repr (remember hex)})"
        (remember hex == some (":1.10",":1.3",wanted)))
    -- polkit moves the question on, the bus says that polkit has ended, and a stranger does neither.
    for (sender,wanted) in [(polkit,(false,true)),(Client.bus,(true,false)),(":1.66",(true,true))] do
      bad := bad + (← expect s!"mock of polkit: the adapter compares the sender {sender} ({alone sender})"
        (alone sender == some wanted))
    for (what,answer,wanted) in compositors do
      bad := bad + (← expect s!"mock of the session bus: {what} ({answer})" (answer == wanted))
    return bad

end Tests.Backend.Authentication
