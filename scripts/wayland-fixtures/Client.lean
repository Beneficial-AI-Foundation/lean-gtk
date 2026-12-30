import LeanGtk.Driver.Wayland
import LeanGtk.Driver.Assets
import LeanGtk.View.Modifiers
import LeanGtk.View.Primitives

/-! # Private Wayland driver ABI and cleanup fixture (Plan.md §3.4, §4.10 B-9) -/
open LeanGtk

private inductive Msg where
  | activate
  | confirmed (controls : WindowControls)

private def app : Program Unit Msg Nat Unit where
  init := ((),[])
  update msg _ := match msg with
    | .activate => ((),[.app 7])
    | .confirmed w => ((),if w.maximized then [.app 8] else [])
  scene _ := Window "Fixture" ((Text "A").pointer .pointer)
  subscriptions _ := [.activated fun _ _ => .activate]

/-! ## Copy and paste -/

/-- A transfer may take this long here, so that the test need not wait for long. -/
private def brief : Limits := {Limits.default with activationWindow := 2000000000}

private inductive Press where
  | key (code : UInt32) (token : UserActivation)
  | heard (text : String)

/-- The peer knows this text too: 3 MiB in lines of 16 bytes. -/
private def long : String := String.join (List.replicate 196608 "0123456789abcd\u00e9")

/-- V pastes, B copies the long text. The effect prints what the program heard. -/
private def clips : Program Unit Press String Unit where
  init := ((),[])
  update msg _ := ((),match msg with
    | .key 47 _ => [.clipboardRead .heard]
    | .key 48 token => [.clipboardWrite token long]
    | .key .. => []
    | .heard text => [.app (if text == long then "long" else if text.utf8ByteSize < 100 then text else "wrong")])
  scene _ := Window "Clipboard" (Text "A")
  subscriptions _ := [.activated fun e token => match e.raw with
    | .key k => .key k.physical token
    | _ => .key 0 token]

/-- The peer is the compositor and the other programs. The last line is what the driver counted. -/
private def clipboard (path : String) : IO Unit := do
  let face ← Driver.checked (Face.parse brief Driver.FontAsset.interRegular.bytes)
  let print := fun (line : String) => do
    IO.println line
    (← IO.getStdout).flush
  let cfg : Wayland.Loop.Config Press brief := {
    backend := {fonts := .single face,width := 32,height := 32,controlMotion := false}
    path,poolBudget := 8192}
  let stats ← Driver.Wayland.run clips cfg fun text => do
    print s!"heard {text}"
    return none
  print s!"refused {stats.refused}, code {stats.code}, disconnected {stats.disconnected}"

/-! ## Held keys -/

/-- Says every key event. -/
private def keys : Program Unit KeyEvent String Unit where
  init := ((),[])
  update k _ := ((),[.app s!"{if !k.down then "up" else if k.repeat then "again" else "down"} {k.physical}"])
  scene _ := Window "Keys" (Text "A")
  subscriptions _ := [.rawKeys id]

private def held (path : String) : IO Unit := do
  let face ← Driver.checked (Face.parse .default Driver.FontAsset.interRegular.bytes)
  let cfg : Wayland.Loop.Config KeyEvent .default := {
    backend := {fonts := .single face,width := 32,height := 32,controlMotion := false}
    path,poolBudget := 8192}
  discard <| Driver.Wayland.run keys cfg fun line => do
    IO.println line
    (← IO.getStdout).flush
    return none

/-! ## Late answers -/

private inductive Ask where
  | question
  | flood
  | say (line : String)

private inductive Heard where
  | key (code : UInt32)
  | got (n : Nat)

/-- V asks a question that a thread answers. The second B floods the queue, every other one is only said. -/
private def asks : Program Nat Heard Ask Nat where
  init := (0,[])
  update msg n := match msg with
    | .key 47 => (n,[.app .question])
    | .key _ => (n+1,[.app (if n == 1 then .flood else .say "key")])
    | .got r => (n,[.app (.say s!"got {r}")])
  onEffect _ r := some (.got r)
  scene _ := Window "Late" (Text "A")
  subscriptions _ := [.activated fun e _ => match e.raw with
    | .key k => .key k.physical
    | _ => .key 0]

/-- How often this thread has waited for something. -/
private def pauses (thread : System.FilePath) : IO Nat := do
  for line in (← IO.FS.readFile (thread / "status")).splitOn "\n" do
    if let some n := line.dropPrefix? "voluntary_ctxt_switches:" then
      return n.trimAscii.toString.toNat!
  throw (.userError "no count of context switches")

/-- The first three questions are answered after 300 ms, the first one twice and beside a stranger. The fourth one
waits when the window closes, and is answered after that. -/
private def answers (path : String) : IO Unit := do
  let face ← Driver.checked (Face.parse .default Driver.FontAsset.interRegular.bytes)
  let print := fun (line : String) => do
    IO.println line
    (← IO.getStdout).flush
  let cfg : Wayland.Loop.Config Heard .default := {
    backend := {fonts := .single face,width := 32,height := 32,controlMotion := false}
    path,poolBudget := 8192}
  let late : Driver.Late Nat ← Driver.Late.new
  let asked ← IO.mkRef (#[] : Array EffectId)
  let threads ← IO.mkRef (#[] : Array (_root_.Task (Except IO.Error Unit)))
  let effects : Driver.LateEffects Ask Nat := ⟨late,fun id e => do
    match e with
    | .say line => print line; return .now none
    | .flood =>
      -- The loop is here, so it takes none of them.
      let mut taken := 0
      let mut full := 0
      for k in [:5000] do
        match ← late.answer (1000000+k) (some k) with
        | .ok _ => taken := taken+1
        | .error (.limitExceeded .eventQueue ..) => full := full+1
        | .error e => throw (.userError e.toMessage)
      print s!"taken {taken}, full {full}"
      return .now none
    | .question =>
      let n := (← asked.get).size
      asked.modify (·.push id)
      let loop ← IO.FS.realPath "/proc/thread-self"
      if n < 3 then
        let thread ← IO.asTask (prio := .dedicated) do
          IO.sleep 100
          let before ← pauses loop
          IO.sleep 200
          let count := (← pauses loop) - before
          if n == 0 then print s!"pauses {count}"
          -- After the flood the queue may still be full.
          let mut answered := false
          for _ in [:500] do
            answered := (← late.answer id (some (42+n))).isOk
            if answered then break
            IO.sleep 10
          unless answered do throw (.userError "answer refused")
          if n == 0 then
            discard (late.answer id (some 7))
            discard (late.answer 1000000 (some 8))
        threads.modify (·.push thread)
      print "asked"
      return .later⟩
  let stats ← Driver.Wayland.run asks cfg (late := some effects)
  for t in ← threads.get do IO.ofExcept (← IO.wait t)
  let some last := (← asked.get)[3]? | throw (.userError "no fourth question")
  let dropped := (← late.answer last (some 9)) matches .error (.notFound _)
  let again ← try discard (Driver.Wayland.run asks cfg (late := some effects)); pure false
    catch _ => pure true
  print s!"refused {stats.refused}, code {stats.code}, dropped {dropped}, one run {again}"

/-- Fail after an upload with a queued descriptor, then run a second session
in the same process and require one activation followed by a confirmed maximize.
The compositor of the second session offers shapes for the pointer and checks the requests.
The third session copies and pastes. In the fourth one keys are held.
In the fifth one threads answer effects. -/
def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (.userError "expected private socket path")
  let face ← Driver.checked (Face.parse .default Driver.FontAsset.interRegular.bytes)
  let cfg : Wayland.Loop.Config Msg .default := {
    backend := {
      fonts := .single face,width := 32,height := 32,controlMotion := false
      controls := some {
        action := fun msg => match msg with
          | .activate => some .maximize
          | .confirmed _ => none
        confirmed := .confirmed }}
    path,poolBudget := 8192}
  let calls ← IO.mkRef #[]
  let run := Driver.Wayland.run app cfg fun n => do
    calls.modify (·.push n)
    return none
  try
    discard run
    throw (.userError "corrupt event accepted")
  catch e =>
    unless e.toString.contains "null sender" do throw e
  let stats ← run
  unless stats == {frames := 1} && (← calls.get) == #[7,8] do
    throw (.userError s!"unexpected client result {repr stats}")
  clipboard path
  held path
  answers path
  return 0
