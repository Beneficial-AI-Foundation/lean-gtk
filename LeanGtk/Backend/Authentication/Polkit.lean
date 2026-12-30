import LeanGtk.Backend.Authentication.Reason
import LeanGtk.Backend.DBus.Pump

/-! # polkit behind the protocol of trusted authentication (Plan.md §4.10 B-3, §4.11 C-1, C-5; docs/authentication.md)

[`CheckAuthorization`](https://github.com/polkit-org/polkit/blob/main/data/org.freedesktop.PolicyKit1.Authority.xml)
answers two booleans and a map of texts. This file turns requests of `Authentication` into calls and their
answers into `Authentication.Reply`. It is pure: `Link` connects it to the bytes of the bus, and
`Driver.Authentication` to a socket.

**Two questions.** Authorized does not mean authenticated: a rule can say yes without a prompt, and user 0 is
always authorized. So the first question forbids a prompt. Only if the answer is "a challenge is possible" does the
second one allow it. An approval is an answer to the second question.

**Whose answer.** The reply of polkit names neither the action nor the request. It belongs to a call only
through the serial and through the address of the sender, which the bus writes. `Job` keeps what the open call was
for. Its question goes to the address that owned `org.freedesktop.PolicyKit1`, not to the name.

**What gets out.** `State.step` gives the host outcomes of `Authentication.step` and nothing else. The texts of
details and errors are read here and dropped here. For the host `Moment.reports` adds a `Reason`, whose only text is the
checked name of an error. -/

namespace LeanGtk.Authentication.Polkit
open DBus DBus.Wire
open WindowRoster (Owner)

variable {lim : Limits}

/-- The well-known name of the service. -/
def service : String := "org.freedesktop.PolicyKit1"

private def path : String := "/org/freedesktop/PolicyKit1/Authority"
private def interface : String := "org.freedesktop.PolicyKit1.Authority"

/-! ## Messages -/

/-- What the reply to `CheckAuthorization` says. -/
structure Verdict where
  authorized : Bool
  /-- The user could be asked. -/
  challenge : Bool
  /-- The user closed the prompt. -/
  dismissed : Bool
  deriving DecidableEq, Repr

private def dismissal (details : List (Atom × Wire.Value)) : Bool :=
  details.any fun entry => entry.1 == .string "polkit.dismissed"

/-- Read a reply. Its form must be exact, and an approval must not contradict itself. -/
def read (m : Message) : Option Verdict :=
  if m.kind = 2 ∧ Export.text m 8 = some "(bba{ss})" then
    match m.body with
    | [.record [.atom (.boolean authorized),.atom (.boolean challenge),.dict details]] =>
      let dismissed := dismissal details
      if authorized && (challenge || dismissed) then none else some ⟨authorized,challenge,dismissed⟩
    | _ => none
  else none

/-- Which of the two questions. -/
inductive Stage where
  /-- Without a prompt. -/
  | first
  /-- With one. -/
  | second
  deriving DecidableEq, Repr

/-- The mark of a question in the queue. Other commands have 0. -/
def Stage.tag : Stage → UInt32
  | .first => 1
  | .second => 2

/-- What an answer means. `none`: ask the second question. -/
def judge : Stage → Option Verdict → Option Answer
  | _,none => some .malformed
  | .first,some v =>
    -- Nobody was asked, so an approval is worth nothing here.
    if v.authorized then some .unavailable else if v.challenge then none else some .refused
  | .second,some v =>
    if v.authorized then some .approved else if v.dismissed then some .dismissed
    -- Still possible: there was no agent to ask.
    else if v.challenge then some .unavailable else some .refused

/-- The question about this application. The details are empty, because polkit refuses them from an ordinary
program. The number of the request is the name under which the prompt can be taken away. -/
def question (stage : Stage) (owner application : String) (purpose : Purpose) (number : Nat) : Client.Call := {
  destination := owner,path,interface := some interface,member := "CheckAuthorization"
  signature := "(sa{sv})sa{ss}us"
  body := [
    .record [.atom (.string "system-bus-name"),
      .dict [(.string "name",.variant "s" (.atom (.string application)))]],
    .atom (.string purpose.name),.dict [],.atom (.uint32 (if stage = .second then 1 else 0)),
    .atom (.string (if stage = .second then toString number else ""))]}

/-- Take the prompt away. -/
def cancellation (owner : String) (number : Nat) : Client.Call := {
  destination := owner,path,interface := some interface,member := "CancelCheckAuthorization"
  signature := "s",body := [.atom (.string (toString number))],noReply := true}

/-- The bus says with it that a name has a new owner. -/
def watch : Session.Rule :=
  ⟨Client.bus,Client.bus,"NameOwnerChanged",some "/org/freedesktop/DBus","sss"⟩

/-- The new owner of polkit's name, empty if there is none. -/
def successor (m : Message) : Option String :=
  match m.body with
  | [.atom (.string name),.atom (.string _),.atom (.string new)] => if name = service then some new else none
  | _ => none

/-! ## State -/

/-- The open question. -/
structure Job where
  number : Nat
  purpose : Purpose
  /-- The address that was asked. -/
  owner : String
  stage : Stage
  /-- `none` while the question waits to be written. -/
  serial : Option UInt32
  deriving DecidableEq, Repr

/-- The connection to the system bus. -/
inductive Bus where
  | down
  /-- Our address. Nobody is known to own the service. -/
  | joined (me : String)
  | ready (me owner : String)
  deriving DecidableEq, Repr

/-- The memory of the adapter: the protocol, the connection, what waits to be written, and one question. -/
structure State (lim : Limits) where
  private mk ::
  auth : Authentication.State lim
  /-- The compositor of this window was found to be GNOME Shell (`Compositor`). -/
  seated : Bool
  bus : Bus
  queue : List Pump.Command
  job : Option Job
  /-- Why there is no service, if there is none. It decides nothing. -/
  trouble : Trouble

/-- Nothing is known and nothing was asked. -/
def State.initial : State lim := ⟨.initial,false,.down,[],none,.starting⟩

/-- The service that may be asked. There is none before the session was checked. -/
def State.channel (s : State lim) : Option Channel :=
  if s.seated then
    match s.bus with
    | .ready me owner => some ⟨service,owner,me⟩
    | _ => none
  else none

/-- What the host reads of its windows at a step. The channel is not its business. -/
structure Place where
  roster : WindowRoster.State
  ledger : Owner → Option Activation.State
  now : Instant

/-- The command is a question, not one of the others. -/
def asks : Pump.Command → Bool
  | .send tag _ => tag != 0
  | _ => false

/-- Forget the question with this number, and take its prompt away if there may be one. -/
def State.stop (s : State lim) (number : Nat) : State lim :=
  match s.job with
  | some j =>
    if j.number = number then
      {s with
        job := none
        queue := s.queue.filter (!asks ·) ++ match j.serial with
          | none => []
          | some k => .cancel k :: if j.stage = .second then [.send 0 (.call (cancellation j.owner number))] else []}
    else s
  | none => s

/-- The first question about a request that the protocol has permitted. -/
def State.begin (s : State lim) (r : Request lim) : State lim :=
  {s with
    job := some ⟨r.number,r.purpose,r.channel.origin,.first,none⟩
    queue := s.queue.filter (!asks ·) ++ [.send Stage.first.tag
      (.call (question .first r.channel.origin r.channel.application r.purpose r.number))]}

/-- The only way to the protocol, and the only one by which the application learns something. -/
def State.protocol (cfg : Config) (p : Place) (s : State lim) (input : Authentication.Input) :
    State lim × Turn lim :=
  let env : Reading := ⟨p.roster,p.ledger,p.now,s.channel⟩
  let out := Authentication.step cfg env s.auth input
  let next := {s with auth := out.1}
  let next := match out.2.abort with
    | some n => next.stop n
    | none => next
  let next := match out.2.send with
    | some r => next.begin r
    | none => next
  (next,⟨s.auth,env,input,out.2⟩)

/-- What can happen to the adapter. -/
inductive Input where
  /-- Time passed or a window closed. -/
  | poll
  /-- An application effect of this window, with the number of the effect. -/
  | effect (owner : Owner) (id : EffectId) (request : Effect)
  /-- The result of `Compositor`. -/
  | seat (ok : Bool)
  | event (e : Session.Event)
  /-- A command of the queue was given this serial. -/
  | issued (tag serial : UInt32)
  /-- The connection has ended. -/
  | lost

/-- The steps of the protocol in one step of the adapter, the oldest first. -/
structure Output (lim : Limits) where
  turns : List (Turn lim) := []

/-- What the application is told. -/
def Output.told (o : Output lim) : List Notice := o.turns.flatMap (·.output.told)

/-- Another compositor is the first cause, whatever the system bus says. -/
def State.blame (s : State lim) (why : Trouble) : Trouble := if s.trouble = .compositor then .compositor else why

/-- What a message changes in the knowledge of the service. -/
def State.hear (s : State lim) : Session.Event → State lim
  | .registered me =>
    {s with bus := .joined me,trouble := s.blame .starting,queue := s.queue ++ [.send 0 (.subscribe watch)]}
  | .changed _ rule true =>
    if rule = watch then {s with queue := s.queue ++ [.send 0 (.resolve service)]} else s
  | .owner _ name owner =>
    if name = service then
      match s.bus with
      | .joined me | .ready me _ => {s with bus := .ready me owner}
      | .down => s
    else s
  | .signal sender m =>
    if sender = Client.bus then
      match successor m,s.bus with
      | some new,.joined me | some new,.ready me _ =>
        {s with bus := if validUniqueName new then .ready me new else .joined me,trouble := s.blame .noPolkit}
      | _,_ => s
    else s
  | .failed serial m =>
    match s.job,s.bus with
    | some j,.ready me _ =>
      -- The bus could not deliver the question.
      if j.serial = some serial ∧ Export.text m 7 ≠ some j.owner then
        {s with bus := .joined me,trouble := s.blame .noPolkit} else s
    -- The bus knows no owner of the name.
    | _,.joined _ => {s with trouble := s.blame .noPolkit}
    | _,_ => s
  | _ => s

/-- The answer in a message to our question. -/
def heard (j : Job) : Session.Event → Option (Message × Option Answer)
  | .returned serial m => if j.serial = some serial then some (m,judge j.stage (read m)) else none
  | .failed serial m => if j.serial = some serial then some (m,some .unavailable) else none
  | _ => none

/-- Give an answer to the protocol, with the addresses that the bus wrote, or ask the second question. -/
def State.take (cfg : Config) (p : Place) (s : State lim) (e : Session.Event) : State lim × List (Turn lim) :=
  match s.job with
  | none => (s,[])
  | some j => match heard j e with
    | none => (s,[])
    | some (m,none) =>
      if Export.text m 7 = some j.owner then
        match s.channel with
        | some c => ({s with
            job := some {j with stage := .second,serial := none}
            queue := s.queue.filter (!asks ·) ++ [.send Stage.second.tag
              (.call (question .second j.owner c.application j.purpose j.number))]},[])
        | none => (s,[])
      else (s,[])
    | some (m,some a) =>
      match Export.text m 7,Export.text m 6 with
      | some origin,some application =>
        let (s,turn) := s.protocol cfg p (.reply ⟨⟨service,origin,application⟩,j.purpose,j.number,a⟩)
        ({s with job := if s.auth.phase.busy then s.job else none},[turn])
      | _,_ => (s,[])

/-- What the end of the connection means. Only the first end counts. -/
def State.fallen (s : State lim) : Trouble :=
  match s.trouble with
  | .starting | .noPolkit => if !s.seated then .session else if s.bus = .down then .bus else .lost
  | first => first

/-- What an input changes before the protocol sees it. -/
def State.learn (s : State lim) : Input → State lim
  | .seat ok =>
    let trouble := if !ok then .compositor else if s.trouble = .compositor then .starting else s.trouble
    {s with seated := ok,trouble}
  | .lost => {s with bus := .down,trouble := s.fallen}
  | .event e => s.hear e
  | _ => s

/-- One step. What has ended by itself is settled before a message is looked at. -/
def State.step (cfg : Config) (p : Place) (s : State lim) : Input → State lim × Output lim
  | .poll =>
    let (s,turn) := s.protocol cfg p .poll
    (s,⟨[turn]⟩)
  | .effect owner id e =>
    let (s,turn) := s.protocol cfg p (.effect owner id e)
    (s,⟨[turn]⟩)
  | .seat ok =>
    let (s,turn) := (s.learn (.seat ok)).protocol cfg p .poll
    (s,⟨[turn]⟩)
  | .lost =>
    let (s,turn) := (s.learn .lost).protocol cfg p .poll
    ({s with queue := [],job := none},⟨[turn]⟩)
  | .issued tag serial =>
    ({s with
      queue := if tag = 0 then s.queue else s.queue.filter (!asks ·)
      job := s.job.map fun j =>
        if j.serial = none ∧ tag = j.stage.tag then {j with serial := some serial} else j},{})
  | .event e =>
    let (s,turn) := (s.hear e).protocol cfg p .poll
    let (s,more) := s.take cfg p e
    (s,⟨turn :: more⟩)

/-- The host has written everything that waited. -/
def State.flushed (s : State lim) : State lim := {s with queue := []}

/-- When the open request ends by itself: the first moment after its deadline. -/
def State.wakeAt (s : State lim) : Option Instant :=
  match s.auth.phase with
  | .outstanding r => some (r.deadline+1)
  | _ => none

/-! ## For the host -/

private def errorName (m : Message) : Option ErrorName := (Export.text m 4).bind ErrorName.of?

/-- Why a turn of the protocol told this. `s` is the state after `learn`, `job` the question that was open. -/
def explain (s : State lim) (job : Option Job) (input : Input) (t : Turn lim) (n : Notice) : Option Reason :=
  -- The request was open, and its service went away.
  let gone := match input with
    | .event (.failed k m) => if job.any (·.serial = some k) then .undelivered (errorName m) else .interrupted
    | _ => if s.bus = .down then .disconnected else .interrupted
  if n.outcome = .unavailable then some (match t.input,t.output.decision with
    | .effect ..,.refused why =>
      if n.number ≠ t.before.next then gone else if why = .noService then .service s.trouble else .request why
    | .reply _,_ => match input with
      | .event (.failed _ m) => .error (errorName m)
      | .event (.returned _ m) => match read m with
        | some v => if v.authorized then .alreadyAuthorized else .noAgent
        | none => .malformed
      | _ => .malformed
    | _,_ => gone)
  else none

/-! ## Histories -/

/-- One step as it happened. -/
structure Moment (lim : Limits) where
  before : State lim
  place : Place
  input : Input
  output : Output lim

/-- What the application is told in a step, and for the host why. -/
def Moment.reports (x : Moment lim) : List Report :=
  x.output.turns.flatMap fun t => t.output.told.map fun n =>
    ⟨n,explain (x.before.learn x.input) x.before.job x.input t n⟩

/-- The reasons change nothing in what the application is told. -/
theorem Moment.reports_told (x : Moment lim) : x.reports.map (·.notice) = x.output.told := by
  simp [Moment.reports,Output.told,List.map_flatMap,Function.comp_def]

/-- Exactly the outcome `unavailable` has a reason. -/
theorem Moment.reports_why {x : Moment lim} {r : Report} (mem : r ∈ x.reports) :
    r.why.isSome = true ↔ r.notice.outcome = .unavailable := by
  simp only [Moment.reports,List.mem_flatMap,List.mem_map] at mem
  obtain ⟨t,_,n,_,rfl⟩ := mem
  simp only [explain]
  split <;> simp_all

/-- A session of the adapter from its start, with any inputs. Messages may come from anywhere and say anything. -/
inductive Run (cfg : Config) : List (Moment lim) → State lim → Prop where
  | start : Run cfg [] .initial
  | turn {log s} (before : Run cfg log s) (p : Place) (input : Input) :
      Run cfg (log ++ [⟨s,p,input,(s.step cfg p input).2⟩]) (s.step cfg p input).1
  /-- Writing the queue changes nothing else. -/
  | flush {log s} (before : Run cfg log s) : Run cfg log s.flushed

/-- The steps of the protocol in a session, the oldest first. -/
def turns (log : List (Moment lim)) : List (Turn lim) := log.flatMap (·.output.turns)

@[simp] private theorem stop_auth (s : State lim) (n : Nat) : (s.stop n).auth = s.auth := by
  unfold State.stop; repeat' split
  all_goals rfl

private theorem stop_job {s : State lim} {n : Nat} {j : Job} (eq : (s.stop n).job = some j) :
    s.job = some j := by
  unfold State.stop at eq; repeat' split at eq
  all_goals first | cases eq; done | exact eq

@[simp] private theorem hear_auth (s : State lim) (e : Session.Event) : (s.hear e).auth = s.auth := by
  unfold State.hear; repeat' split
  all_goals rfl

@[simp] private theorem hear_job (s : State lim) (e : Session.Event) : (s.hear e).job = s.job := by
  unfold State.hear; repeat' split
  all_goals rfl

@[simp] private theorem hear_seated (s : State lim) (e : Session.Event) : (s.hear e).seated = s.seated := by
  unfold State.hear; repeat' split
  all_goals rfl

/-- The adapter keeps the state that the protocol returned, and reports the step as it was. -/
theorem protocol_auth (cfg : Config) (p : Place) (s : State lim) (input : Authentication.Input) :
    let env : Reading := ⟨p.roster,p.ledger,p.now,s.channel⟩
    let out := Authentication.step cfg env s.auth input
    (s.protocol cfg p input).1.auth = out.1 ∧ (s.protocol cfg p input).2 = ⟨s.auth,env,input,out.2⟩ := by
  refine ⟨?_,rfl⟩
  unfold State.protocol
  dsimp only
  repeat' split
  all_goals simp [State.begin]

/-- Every session of the adapter is a session of the protocol, with the same outcomes. So all that is proved
about `Authentication.Run` holds for what a driver tells an application. -/
theorem Run.protocol {cfg : Config} {log : List (Moment lim)} {s : State lim} (run : Run cfg log s) :
    Authentication.Run cfg (turns log) s.auth := by
  have one : ∀ {l : List (Turn lim)} {u : State lim} (p : Place) (i : Authentication.Input),
      Authentication.Run cfg l u.auth →
      Authentication.Run cfg (l ++ [(u.protocol cfg p i).2]) (u.protocol cfg p i).1.auth := by
    intro l u p i h
    obtain ⟨a,b⟩ := protocol_auth cfg p u i
    rw [a,b]
    exact .turn h _ _
  induction run with
  | start => exact .start
  | flush _ ih => exact ih
  | @turn log s _ p input ih =>
    simp only [turns,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil]
    change Authentication.Run cfg (turns log ++ _) _
    cases input with
    | poll => exact one p _ ih
    | effect o i e => exact one p _ ih
    | seat ok => exact one (u := s.learn (.seat ok)) p _ ih
    | lost => exact one (u := s.learn .lost) p _ ih
    | issued => simpa [State.step] using ih
    | event e =>
      have h := one (u := s.hear e) p .poll (by simpa using ih)
      simp only [State.step]
      generalize (s.hear e).protocol cfg p .poll = r at h
      obtain ⟨u,t⟩ := r
      simp only at h ⊢
      unfold State.take
      split
      · exact h
      split
      · exact h
      · repeat' split
        all_goals exact h
      · rename_i j _ _ m a _
        split
        · rename_i origin application _ _
          have := one p (.reply ⟨⟨service,origin,application⟩,j.purpose,j.number,a⟩) h
          simp only [List.append_assoc,List.cons_append,List.nil_append] at this
          exact this
        · exact h

/-! ## What an open question goes back to -/

/-- The first question of this request was answered by the service: no, but the user can be asked. -/
def Challenged (log : List (Moment lim)) (j : Job) : Prop :=
  ∃ x ∈ log, ∃ k m v, x.before.job = some {j with stage := .first,serial := some k} ∧
    x.input = .event (.returned k m) ∧ Export.text m 7 = some j.owner ∧ read m = some v ∧
    v.authorized = false ∧ v.challenge = true

/-- The serial was given to this very question. -/
def Issued (log : List (Moment lim)) (j : Job) : Prop :=
  ∀ k, j.serial = some k →
    ∃ x ∈ log, x.before.job = some {j with serial := none} ∧ x.input = .issued j.stage.tag k

private theorem Challenged.later {log : List (Moment lim)} {j : Job} (h : Challenged log j)
    (more : List (Moment lim)) : Challenged (log ++ more) j :=
  let ⟨x,mem,rest⟩ := h; ⟨x,List.mem_append_left _ mem,rest⟩

private theorem Issued.later {log : List (Moment lim)} {j : Job} (h : Issued log j)
    (more : List (Moment lim)) : Issued (log ++ more) j := fun k eq =>
  let ⟨x,mem,rest⟩ := h k eq; ⟨x,List.mem_append_left _ mem,rest⟩

/-- A step of the protocol keeps the question, drops it, or begins with the first one. -/
private theorem protocol_job (cfg : Config) (p : Place) (s : State lim) (input : Authentication.Input)
    {j : Job} (eq : (s.protocol cfg p input).1.job = some j) :
    s.job = some j ∨ (∃ o i e, input = .effect o i e) ∧ j.stage = .first ∧ j.serial = none := by
  unfold State.protocol at eq
  dsimp only at eq
  split at eq
  · rename_i r sent
    obtain ⟨a,is,_⟩ := step_sent _ _ _ _ _ sent
    cases eq
    exact .inr ⟨⟨_,_,_,is⟩,rfl,rfl⟩
  · split at eq
    · have old := stop_job eq
      exact .inl old
    · exact .inl eq

private theorem poll_job {cfg : Config} {p : Place} {s : State lim} {j : Job}
    (eq : (s.protocol cfg p .poll).1.job = some j) : s.job = some j := by
  rcases protocol_job cfg p s .poll eq with h | ⟨⟨_,_,_,h⟩,_⟩
  · exact h
  · cases h

private theorem judge_first {v : Option Verdict} (h : judge .first v = none) :
    ∃ w, v = some w ∧ w.authorized = false ∧ w.challenge = true := by
  cases v with
  | none => cases h
  | some w => cases w; simp only [judge] at h; grind

private theorem judge_second (v : Option Verdict) : judge .second v ≠ none := by
  cases v <;> simp only [judge] <;> grind

private theorem judge_approved {t : Stage} {v : Option Verdict} (h : judge t v = some .approved) :
    t = .second ∧ ∃ w, v = some w ∧ w.authorized = true := by
  cases v with
  | none => cases t <;> cases h
  | some w => cases t <;> cases w <;> simp only [judge] at h <;> grind

private theorem heard_ask {j : Job} {e : Session.Event} {m : Message} (h : heard j e = some (m,none)) :
    ∃ k, j.serial = some k ∧ e = .returned k m ∧ judge j.stage (read m) = none := by
  unfold heard at h
  split at h <;> try contradiction
  all_goals split at h <;> try contradiction
  · simp only [Option.some.injEq,Prod.mk.injEq] at h
    obtain ⟨rfl,h⟩ := h
    exact ⟨_,‹_›,rfl,h⟩
  · simp at h

private theorem heard_approved {j : Job} {e : Session.Event} {m : Message}
    (h : heard j e = some (m,some .approved)) :
    ∃ k, j.serial = some k ∧ e = .returned k m ∧ judge j.stage (read m) = some .approved := by
  unfold heard at h
  split at h <;> try contradiction
  all_goals split at h <;> try contradiction
  · simp only [Option.some.injEq,Prod.mk.injEq] at h
    obtain ⟨rfl,h⟩ := h
    exact ⟨_,‹_›,rfl,h⟩
  · simp at h

/-- In every session the open question has its history. -/
theorem Run.traced {cfg : Config} {log : List (Moment lim)} {s : State lim} (run : Run cfg log s) :
    ∀ j, s.job = some j → (j.stage = .second → Challenged log j) ∧ Issued log j := by
  induction run with
  | start => intro j eq; cases eq
  | flush _ ih => exact ih
  | @turn log s _ p input ih =>
    have keep : ∀ {j}, s.job = some j → ∀ more, (j.stage = .second → Challenged (log ++ more) j) ∧
        Issued (log ++ more) j := fun eq more =>
      ⟨fun h => ((ih _ eq).1 h).later more,(ih _ eq).2.later more⟩
    intro j eq
    cases input with
    | poll => exact keep (poll_job eq) _
    | seat ok => exact keep (poll_job (s := s.learn (.seat ok)) eq) _
    | effect o i e =>
      rcases protocol_job cfg p s _ eq with h | ⟨_,h,n⟩
      · exact keep h _
      · exact ⟨fun k => (by rw [h] at k; cases k),fun k h => by rw [n] at h; cases h⟩
    | lost => cases eq
    | issued tag serial =>
      simp only [State.step,Option.map_eq_some_iff] at eq
      obtain ⟨q,had,eq⟩ := eq
      split at eq
      · rename_i fits
        obtain ⟨free,rfl⟩ := fits
        subst eq
        refine ⟨fun h => (keep had _).1 h,fun k h => ?_⟩
        cases h
        refine ⟨_,List.mem_append_right _ (List.mem_singleton_self _),?_,rfl⟩
        rw [had]; cases q; simp only at free; subst free; rfl
      · subst eq; exact keep had _
    | event e =>
      simp only [State.step] at eq ⊢
      generalize made : (s.hear e).protocol cfg p .poll = r at eq
      obtain ⟨u,t⟩ := r
      have old : ∀ {j}, u.job = some j → s.job = some j := fun {j} h => by
        have := poll_job (cfg := cfg) (p := p) (s := s.hear e) (j := j) (by rw [made]; exact h)
        simpa using this
      simp only at eq
      unfold State.take at eq
      split at eq
      · exact keep (old eq) _
      rename_i q has
      split at eq
      · exact keep (old eq) _
      · rename_i m asks
        obtain ⟨k,serial,is,judged⟩ := heard_ask asks
        split at eq
        · rename_i sender
          split at eq
          · cases eq
            refine ⟨fun _ => ?_,fun k h => by cases h⟩
            have stage : q.stage = .first := by
              cases h : q.stage with
              | first => rfl
              | second => rw [h] at judged; exact absurd judged (judge_second _)
            rw [stage] at judged
            obtain ⟨v,reads,no,can⟩ := judge_first judged
            refine ⟨_,List.mem_append_right _ (List.mem_singleton_self _),k,m,v,?_,by rw [is],sender,reads,no,can⟩
            show s.job = _
            rw [old has]; cases q; simp only at stage serial; subst stage; subst serial; rfl
          · exact keep (old eq) _
        · exact keep (old eq) _
      · split at eq
        · dsimp only at eq
          split at eq
          · rcases protocol_job cfg p u _ eq with h | ⟨⟨_,_,_,h⟩,_⟩
            · exact keep (old h) _
            · cases h
          · cases eq
        · exact keep (old eq) _

/-- The open question went to the service of the open request. -/
def State.Linked (s : State lim) : Prop :=
  ∀ j r, s.job = some j → s.auth.phase = .outstanding r → j.owner = r.channel.origin

private theorem protocol_linked (cfg : Config) (p : Place) {s : State lim} (h : s.Linked)
    (input : Authentication.Input) : (s.protocol cfg p input).1.Linked := by
  intro j r job phase
  rw [(protocol_auth cfg p s input).1] at phase
  unfold State.protocol at job
  dsimp only at job
  split at job
  · rename_i q sent
    have := (step_opens _ _ _ _ _ sent).symm.trans phase
    cases this
    cases job
    rfl
  · rename_i sent
    have old := (step_unsent _ _ _ _ sent).2 r phase
    split at job
    · have before := stop_job job
      exact h j r before old
    · exact h j r job old

/-- In every session. -/
theorem Run.linked {cfg : Config} {log : List (Moment lim)} {s : State lim} (run : Run cfg log s) :
    s.Linked := by
  induction run with
  | start => intro j r eq; cases eq
  | flush _ ih => exact ih
  | @turn log s _ p input ih =>
    cases input with
    | poll => exact protocol_linked cfg p ih .poll
    | effect => exact protocol_linked cfg p ih _
    | seat ok => exact protocol_linked cfg p (s := s.learn (.seat ok)) ih .poll
    | lost => intro j r eq; cases eq
    | issued tag serial =>
      intro j r eq phase
      simp only [State.step,Option.map_eq_some_iff] at eq
      obtain ⟨q,had,eq⟩ := eq
      have := ih q r had phase
      split at eq <;> subst eq <;> exact this
    | event e =>
      have first := protocol_linked cfg p (s := s.hear e) (by simpa [State.Linked] using ih) .poll
      simp only [State.step]
      generalize (s.hear e).protocol cfg p .poll = q at first
      obtain ⟨u,t⟩ := q
      simp only at first ⊢
      unfold State.take
      split
      · exact first
      rename_i q has
      split
      · exact first
      · repeat' split
        all_goals first | exact first | (intro j r eq phase; cases eq; exact first q r has phase)
      · split
        · intro j r eq phase
          dsimp only at eq phase
          split at eq
          · exact protocol_linked cfg p first _ j r eq phase
          · cases eq
        · exact first

private theorem protocol_channel (cfg : Config) (p : Place) (s : State lim) (input : Authentication.Input)
    (quiet : (s.protocol cfg p input).2.output.send = none) :
    (s.protocol cfg p input).1.channel = s.channel := by
  have stop : ∀ (u : State lim) n, (u.stop n).channel = u.channel := by
    intro u n; unfold State.stop; repeat' split
    all_goals rfl
  rw [(protocol_auth cfg p s input).2] at quiet
  unfold State.protocol
  dsimp only at quiet ⊢
  rw [quiet]
  dsimp only
  split
  · rw [stop]; rfl
  · rfl

/-! ## What waits to be written -/

/-- Every question that waits is that of the open job, and it has no serial yet. -/
def State.Asking (s : State lim) : Prop :=
  ∀ c ∈ s.queue, asks c = true → ∃ j me, s.job = some j ∧ j.serial = none ∧
    c = .send j.stage.tag (.call (question j.stage j.owner me j.purpose j.number))

private theorem Asking.none {q : List Pump.Command} {c : Pump.Command} (h : c ∈ q.filter (!asks ·)) :
    asks c = false := by simpa using (List.mem_filter.mp h).2

private theorem stop_asking {s : State lim} (h : s.Asking) (n : Nat) : (s.stop n).Asking := by
  intro c mem ask
  unfold State.stop at mem ⊢
  split at mem
  · rename_i j has
    split at mem
    · exfalso
      rcases List.mem_append.mp mem with mem | mem
      · rw [Asking.none mem] at ask; cases ask
      · repeat' split at mem
        all_goals simp at mem
        all_goals grind [asks]
    · rename_i other; simpa [has,other] using h c mem ask
  · rename_i none; simpa [none] using h c mem ask

private theorem begin_asking (s : State lim) (r : Request lim) : (s.begin r).Asking := by
  intro c mem ask
  rcases List.mem_append.mp mem with mem | mem
  · rw [Asking.none mem] at ask; cases ask
  · exact ⟨_,r.channel.application,rfl,rfl,List.mem_singleton.mp mem⟩

private theorem protocol_asking (cfg : Config) (p : Place) {s : State lim} (h : s.Asking)
    (input : Authentication.Input) : (s.protocol cfg p input).1.Asking := by
  unfold State.protocol
  dsimp only
  split
  · exact begin_asking _ _
  · split
    · apply stop_asking; exact h
    · exact h

private theorem hear_asking {s : State lim} (h : s.Asking) (e : Session.Event) : (s.hear e).Asking := by
  have more : ∀ (bus : Bus) (trouble : Trouble) r,
      State.Asking {s with bus,trouble,queue := s.queue ++ [.send 0 r]} := by
    intro bus trouble r c mem ask
    rcases List.mem_append.mp mem with mem | mem
    · exact h c mem ask
    · rw [List.mem_singleton.mp mem] at ask; simp [asks] at ask
  unfold State.hear
  repeat' split
  all_goals first | exact h | exact more _ _ _ | exact more s.bus s.trouble _

/-- In every session. -/
theorem Run.asking {cfg : Config} {log : List (Moment lim)} {s : State lim} (run : Run cfg log s) :
    s.Asking := by
  induction run with
  | start => intro c mem; cases mem
  | flush => intro c mem; cases mem
  | @turn log s _ p input ih =>
    cases input with
    | poll => exact protocol_asking cfg p ih .poll
    | effect => exact protocol_asking cfg p ih _
    | seat ok => exact protocol_asking cfg p (s := s.learn (.seat ok)) ih .poll
    | lost => intro c mem; cases mem
    | issued tag serial =>
      intro c mem ask
      simp only [State.step] at mem ⊢
      split at mem
      · rename_i zero
        obtain ⟨j,me,had,free,eq⟩ := ih c mem ask
        refine ⟨j,me,?_,free,eq⟩
        rw [had]
        cases stage : j.stage <;> simp [stage,Stage.tag,zero]
      · rw [Asking.none mem] at ask; cases ask
    | event e =>
      have first := protocol_asking cfg p (hear_asking ih e) .poll
      simp only [State.step]
      generalize (s.hear e).protocol cfg p .poll = q at first
      obtain ⟨u,t⟩ := q
      simp only at first ⊢
      unfold State.take
      split
      · exact first
      rename_i q has
      split
      · exact first
      · split
        · split
          · rename_i ch _
            intro c mem ask
            rcases List.mem_append.mp mem with mem | mem
            · rw [Asking.none mem] at ask; cases ask
            · exact ⟨_,ch.application,rfl,rfl,List.mem_singleton.mp mem⟩
          · exact first
        · exact first
      · rename_i m a hears
        split
        · rename_i origin application _ _
          have next := protocol_asking cfg p first (.reply ⟨⟨service,origin,application⟩,q.purpose,q.number,a⟩)
          dsimp only
          split
          · exact next
          · intro c mem ask
            obtain ⟨j,_,had,free,_⟩ := next c mem ask
            rcases protocol_job cfg p u _ had with h | ⟨⟨_,_,_,h⟩,_⟩
            · -- The question that was answered has a serial.
              rw [has] at h; cases h
              unfold heard at hears
              split at hears
              · split at hears
                · rename_i eq; rw [free] at eq; cases eq
                · cases hears
              · split at hears
                · rename_i eq; rw [free] at eq; cases eq
                · cases hears
              · cases hears
            · cases h
        · exact first

/-! ## A session that was not checked -/

/-- Before the session was checked nothing was asked. -/
theorem Run.unseated {cfg : Config} {log : List (Moment lim)} {s : State lim} (run : Run cfg log s)
    (never : ∀ x ∈ log, x.input ≠ .seat true) : s.seated = false ∧ s.job = none ∧ ∀ c ∈ s.queue, asks c = false := by
  have asked := run.asking
  suffices s.seated = false ∧ s.job = none by
    refine ⟨this.1,this.2,fun c mem => ?_⟩
    cases ask : asks c with
    | false => rfl
    | true => obtain ⟨j,_,had,_⟩ := asked c mem ask; rw [this.2] at had; cases had
  clear asked
  induction run with
  | start => exact ⟨rfl,rfl⟩
  | flush _ ih => exact ih never
  | @turn log s _ p input ih =>
    obtain ⟨seat,job⟩ := ih fun x mem => never x (List.mem_append_left _ mem)
    have here := never _ (List.mem_append_right _ (List.mem_singleton_self _))
    have quiet : ∀ {u : State lim}, u.seated = false → u.job = none → ∀ i,
        (u.protocol cfg p i).1.seated = false ∧ (u.protocol cfg p i).1.job = none := by
      intro u seat job i
      have none : u.channel = none := by simp [State.channel,seat]
      unfold State.protocol
      dsimp only
      split
      · rename_i r sent
        obtain ⟨_,_,permitted,_⟩ := step_sent _ _ _ _ _ sent
        exact absurd (none.symm.trans permitted.connected) (by simp)
      · split
        · unfold State.stop; simp [job,seat]
        · exact ⟨seat,job⟩
    cases input with
    | poll => exact quiet seat job .poll
    | effect o i e => exact quiet seat job _
    | seat ok => cases ok with
      | false => exact quiet (u := s.learn (.seat false)) rfl job .poll
      | true => exact absurd rfl here
    | lost => exact ⟨(quiet (u := s.learn .lost) seat job .poll).1,rfl⟩
    | issued => exact ⟨seat,by simp [State.step,job]⟩
    | event e =>
      have := quiet (u := s.hear e) (by simpa using seat) (by simpa using job) .poll
      simp only [State.step,State.take,this.2]
      exact ⟨this.1,trivial⟩

/-- What stands behind an outcome of success in one step of the adapter. -/
structure Evidence (cfg : Config) (log : List (Moment lim)) (x : Moment lim) (n : Notice) : Prop where
  /-- The message is a well-formed yes, on the serial of the second question of the open request, from the
  address that was asked and still owns the service, to us. -/
  shown : ∃ (j : Job) (k : UInt32) (m : Message) (v : Verdict) (me : String) (r : Request lim),
    x.before.job = some j ∧ j.stage = .second ∧ j.serial = some k ∧ x.input = .event (.returned k m) ∧
    read m = some v ∧ v.authorized = true ∧
    Export.text m 7 = some j.owner ∧ Export.text m 6 = some me ∧
    x.before.channel = some ⟨service,j.owner,me⟩ ∧
    x.before.auth.phase = .outstanding r ∧ r.number = j.number ∧ r.purpose = j.purpose ∧
    x.place.roster.live r.owner = true ∧ x.place.now ≤ r.deadline ∧
    n = ⟨r.number,r.owner,r.effect,.success⟩ ∧ Challenged log j ∧ Issued log j

private theorem protocol_success {cfg : Config} {p : Place} {s : State lim} {input : Authentication.Input}
    {n : Notice} (mem : n ∈ (s.protocol cfg p input).2.output.told) (good : n.outcome = .success) :
    ∃ r x, input = .reply x ∧ s.auth.phase = .outstanding r ∧ x.channel = r.channel ∧
      s.channel = some r.channel ∧ x.number = r.number ∧ x.purpose = r.purpose ∧
      p.roster.live r.owner = true ∧ p.now ≤ r.deadline ∧ x.answer = .approved ∧
      n = ⟨r.number,r.owner,r.effect,.success⟩ := by
  rw [(protocol_auth cfg p s input).2] at mem
  have accepted := step_success _ _ _ _ _ mem good
  obtain ⟨r,x,o,waits,is,fits,means,told⟩ := step_accepted _ _ _ _ accepted
  rw [told] at mem
  simp only [List.mem_singleton] at mem
  subst mem
  change o = .success at good
  subst good
  refine ⟨r,x,is,waits,fits.channel,fits.connected,fits.number,fits.purpose,fits.live,
    Nat.le_trans (Nat.le_max_right ..) fits.time,?_,rfl⟩
  cases h : x.answer <;> rw [h] at means <;> simp [Answer.outcome?] at means

private theorem hear_channel {s : State lim} {k : UInt32} {m : Message} :
    (s.hear (.returned k m)) = s := rfl

/-- Success has its evidence, in every step of every session. -/
theorem Run.evidence {cfg : Config} {log : List (Moment lim)} {s : State lim} (run : Run cfg log s)
    (p : Place) (input : Input) {n : Notice} (mem : n ∈ (s.step cfg p input).2.told)
    (good : n.outcome = .success) : Evidence cfg log ⟨s,p,input,(s.step cfg p input).2⟩ n := by
  have silent : ∀ {u : State lim} {i : Authentication.Input}, (∀ x, i ≠ .reply x) →
      n ∉ (u.protocol cfg p i).2.output.told := by
    intro u i other mem
    obtain ⟨_,x,is,_⟩ := protocol_success mem good
    exact other x is
  cases input with
  | poll => simp only [State.step,Output.told,List.flatMap_cons,List.flatMap_nil,List.append_nil] at mem
            exact absurd mem (silent nofun)
  | effect o i e =>
    simp only [State.step,Output.told,List.flatMap_cons,List.flatMap_nil,List.append_nil] at mem
    exact absurd mem (silent nofun)
  | seat ok => simp only [State.step,Output.told,List.flatMap_cons,List.flatMap_nil,List.append_nil] at mem
               exact absurd mem (silent nofun)
  | lost => simp only [State.step,Output.told,List.flatMap_cons,List.flatMap_nil,List.append_nil] at mem
            exact absurd mem (silent nofun)
  | issued => simp [State.step,Output.told] at mem
  | event e =>
    simp only [State.step,Output.told,List.flatMap_cons,List.mem_append] at mem
    rcases mem with mem | mem
    · exact absurd mem (silent nofun)
    generalize made : (s.hear e).protocol cfg p .poll = q at mem
    obtain ⟨u,t⟩ := q
    simp only at mem
    unfold State.take at mem
    split at mem
    · simp at mem
    rename_i j has
    split at mem
    · simp at mem
    · repeat' split at mem
      all_goals simp at mem
    rename_i m a hears
    split at mem
    case h_2 => simp at mem
    rename_i origin application sender target
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil] at mem
    obtain ⟨r,x,is,waits,chan,here,num,purp,live,time,yes,eq⟩ := protocol_success mem good
    cases is
    simp only at chan num purp yes
    subst yes
    obtain ⟨k,serial,rfl,judged⟩ := heard_approved hears
    obtain ⟨stage,v,reads,auth⟩ := judge_approved judged
    rw [hear_channel] at made
    have job : s.job = some j := poll_job (cfg := cfg) (p := p) (by rw [made]; exact has)
    have quiet : (s.protocol cfg p .poll).2.output.send = none := by
      cases h : (s.protocol cfg p .poll).2.output.send with
      | none => rfl
      | some q =>
        rw [(protocol_auth cfg p s .poll).2] at h
        obtain ⟨_,no,_⟩ := step_sent cfg ⟨p.roster,p.ledger,p.now,s.channel⟩ s.auth .poll q h
        cases no
    have same := protocol_channel cfg p s .poll quiet
    rw [made] at same
    have phase : s.auth.phase = .outstanding r := by
      have a := (protocol_auth cfg p s .poll).1
      rw [(protocol_auth cfg p s .poll).2] at quiet
      rw [made] at a
      exact (step_unsent _ _ _ _ quiet).2 r (a ▸ waits)
    have owner := run.linked j r job phase
    have traced := run.traced j job
    have origin' : origin = j.owner := by rw [owner,← chan]
    subst origin'
    exact ⟨j,k,m,v,application,r,job,stage,serial,rfl,reads,auth,sender,target,
      by rw [chan]; exact same.symm.trans here,phase,num.symm,purp.symm,live,time,eq,traced.1 stage,traced.2⟩

/-- Each moment of a session followed the ones before it. -/
theorem Run.prior {cfg : Config} {log : List (Moment lim)} {s : State lim} (run : Run cfg log s) :
    ∀ {pre x post}, log = pre ++ x :: post →
      Run cfg pre x.before ∧ x.output = (x.before.step cfg x.place x.input).2 := by
  induction run with
  | start => intro pre x post eq; simp at eq
  | flush _ ih => exact ih
  | @turn log s before p input ih =>
    intro pre x post eq
    rcases List.eq_nil_or_concat post with rfl | ⟨rest,last,rfl⟩
    · have := List.append_inj' eq rfl
      obtain ⟨rfl,same⟩ := this
      cases same
      exact ⟨before,rfl⟩
    · rw [List.concat_eq_append,← List.cons_append,← List.append_assoc] at eq
      exact ih (List.append_inj' eq rfl).1

/-- What was told in the steps of the protocol is what the adapter told. -/
theorem told_turns (log : List (Moment lim)) :
    Authentication.told (turns log) = log.flatMap (·.output.told) := by
  simp only [Authentication.told,turns,List.flatMap_assoc]; rfl

/-- A session without a service answers every request at once. -/
theorem effect_unseated (cfg : Config) (p : Place) (s : State lim) (seat : s.seated = false) (owner : Owner)
    (id : EffectId) (a : Ask) : ∃ n ∈ (s.step cfg p (.effect owner id (.ask a))).2.told,
      n.owner = owner ∧ n.effect = id ∧ n.outcome = .unavailable := by
  have none : s.channel = none := by simp [State.channel,seat]
  have no : ∀ (t : Authentication.State lim), ∃ why,
      permit cfg ⟨p.roster,p.ledger,p.now,s.channel⟩ t owner id a = .error why := by
    intro t
    unfold permit
    rw [none]
    repeat' split
    all_goals first | exact ⟨_,rfl⟩ | contradiction
  obtain ⟨why,eq⟩ := no (settle ⟨p.roster,p.ledger,p.now,s.channel⟩ s.auth).1
  refine ⟨⟨(settle ⟨p.roster,p.ledger,p.now,s.channel⟩ s.auth).1.next,owner,id,.unavailable⟩,?_,rfl,rfl,rfl⟩
  · simp only [State.step,Output.told,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      (protocol_auth cfg p s _).2,Authentication.step,act,ask,eq]
    exact List.mem_append_right _ (List.mem_singleton_self _)

end LeanGtk.Authentication.Polkit
