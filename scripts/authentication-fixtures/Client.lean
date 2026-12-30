import LeanGtk.Driver.Wayland
import LeanGtk.Driver.Assets
import LeanGtk.View.Primitives

/-! # A program that asks for authentication (Plan.md §4.11 C-1, C-5, review/PLAN.md §5, row 5c)

`peer.py` is its compositor, its two buses and a **mock** of polkit. In the container of `scripts/test-auth.sh`,
`real.py` is its compositor and the real polkit answers. With `gnome.py` the compositor is GNOME Shell. -/
open LeanGtk

private inductive Request where
  | auth (e : Authentication.Effect)
  | say (line : String)

private inductive Msg where
  | key (code : UInt32) (token : UserActivation)
  | got (o : Authentication.Outcome)
  | later (withdraw : Bool)
  | heard (event : String)

/-- What the keys ask for: V, N and M. Only `real.py` uses the last two. -/
private def purposes : List (UInt32 × Authentication.Purpose) :=
  [(47,⟨"org.example.app.pay"⟩),(49,⟨"org.example.app.free"⟩),(50,⟨"org.example.app.missing"⟩)]

private def keyLine (k : KeyEvent) : String := s!"key {k.physical} {if k.down then "down" else "up"}"

private def windowLine : WindowEvent → String
  | .focus on => s!"focus {on}"
  | .closeRequested => "close requested"
  | _ => "window"

/-- V, N and M ask. Any other key and a press of the pointer take the request back. After a request the driver gives the
program no keys, so then only the pointer does. Every outcome is printed through an ordinary effect.
With `loud`, for GNOME Shell, every key and window event is printed too. There the prompt has the keyboard, so X and C ask, and three
seconds later the program takes the request back or ends by itself. -/
private def app (loud : Bool) : Program Unit Msg Request Authentication.Outcome where
  init := ((),[])
  update msg _ := ((),match msg with
    | .key code token => match purposes.lookup code with
      | some purpose => [.app (.auth (.ask ⟨purpose,token⟩))]
      | none =>
        if !loud then [.app (.auth .withdraw),.app (.say "key")]
        else if code == 45 || code == 46 then
          [.app (.auth (.ask ⟨⟨"org.example.app.pay"⟩,token⟩)),.after 3000000000 (.later (code == 45))]
        else []
    | .later withdraw => if withdraw then [.app (.auth .withdraw)] else [.quit]
    | .heard event => [.app (.say ("event " ++ event))]
    | .got o => [.app (.say (match o with
      | .success => "success" | .refused => "refused" | .cancelled => "cancelled"
      | .unavailable => "unavailable" | .expired => "expired"))])
  onEffect _ o := some (.got o)
  scene _ := Window "Pay" (Text "A")
  subscriptions _ := [.activated fun e token => match e.raw with
    | .key k => .key k.physical token
    | _ => .key 0 token] ++ if loud then [.rawKeys (.heard ∘ keyLine),.windowEvents (.heard ∘ windowLine)] else []

/-- Every run has a window of its own. The arguments are the socket of the compositor and, for each run, its two
buses and how: `plain`, `late` with a late handler of the program beside it, `beside` where it goes on in
another thread and the next run starts after its first line, `failing` where the run has to end by an error, or `none` without the service. `real`
is for the container, and `shell` the same with GNOME Shell and `loud`. `open` is `shell` with a quiet time of one
nanosecond (`Limits.promptQuiet`), so that keys come back at once: the control for the time after a prompt.
These three have the fixed addresses of the system, and a minute of patience, or two seconds if the first address is
`short`. The bytes of the standard input stay in memory until the end. `real.py` has to find them there. -/
def main (args : List String) : IO UInt32 := do
  let path :: runs := args | throw (.userError "expected a private socket path")
  let print := fun (line : String) => do
    IO.println line
    (← IO.getStdout).flush
  let mut left := runs
  let kept ← IO.mkRef ByteArray.empty
  let mut others : List (_root_.Task (Except IO.Error Unit)) := []
  let live := runs.any ["real","shell","open"].contains
  if live then kept.set (← (← IO.getStdin).readBinToEnd)
  for _ in [:100] do
    let systemBus :: sessionBus :: kind :: rest := left | break
    left := rest
    let loud := kind == "shell" || kind == "open"
    let real := loud || kind == "real"
    let door : Authentication.Door Request Authentication.Outcome := {
      -- Two seconds, so that the test need not wait for long.
      config := {patience := if real && systemBus != "short" then 60000000000 else 2000000000
                 purposes := purposes.map (·.2)}
      effect := fun | .auth e => some e | .say _ => none
      outcome := id}
    let said ← IO.mkRef false
    let say : Request → IO (Option Authentication.Outcome)
      | .say line => do print line; said.set true; return none
      | .auth _ => throw (.userError "a request reached the handler of the program")
    let buses ← if real then pure Driver.Authentication.Buses.system else
      pure <| Driver.Authentication.Buses.explicit (← Driver.checked (DBus.Address.parse .default systemBus))
        (← Driver.checked (DBus.Address.parse .default sessionBus))
    let reasons ← IO.mkRef (#[] : Array String)
    let grant : Driver.Authentication.Grant Request Authentication.Outcome := {door with
      buses,report := fun _ why => reasons.modify (·.push why.word)}
    let late ← if kind == "late" then
      pure (some (⟨← Driver.Late.new,fun _ e => return .now (← say e)⟩ :
        Driver.LateEffects Request Authentication.Outcome)) else pure none
    let lim : Limits := if kind == "open" then {Limits.default with promptQuiet := 1} else .default
    let face ← Driver.checked (Face.parse lim Driver.FontAsset.interRegular.bytes)
    let run := Driver.Wayland.run (lim := lim) (app loud) {
        backend := {fonts := .single face,width := if loud then 800 else 32,height := if loud then 560 else 32,controlMotion := false}
        path,poolBudget := if loud then 33554432 else 8192} (if kind == "none" then door.elsewhere say else say) (late := late)
      (authentication := if kind == "none" then none else some grant)
    if kind == "failing" then
      print (← try discard run; pure "no error" catch _ => pure "failed")
      continue
    let whole : IO Unit := do
      let stats ← run
      -- For the host alone. The program above cannot print it.
      print s!"end, refused {stats.refused}, code {stats.code}; {"; ".intercalate (← reasons.get).toList}"
    if kind == "beside" then
      others := (← IO.asTask whole .dedicated) :: others
      for _ in [:2000] do
        if ← said.get then break
        IO.sleep 5
    else whole
  for t in others do IO.ofExcept (← IO.wait t)
  if live then print s!"kept {(← kept.get).size}"
  return 0
