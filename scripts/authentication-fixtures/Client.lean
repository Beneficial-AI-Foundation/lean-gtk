import LeanGtk.Driver.Wayland
import LeanGtk.Driver.Assets
import LeanGtk.View.Primitives

/-! # A program that asks for authentication (Plan.md §4.11 C-1, C-5, review/PLAN.md §5, row 5c)

`peer.py` is its compositor, its two buses and a **mock** of polkit. In the container of `scripts/test-auth.sh`,
`real.py` is its compositor and the real polkit answers. -/
open LeanGtk

private inductive Request where
  | auth (e : Authentication.Effect)
  | say (line : String)

private inductive Msg where
  | key (code : UInt32) (token : UserActivation)
  | got (o : Authentication.Outcome)

/-- What the keys ask for: V, N and M. Only `real.py` uses the last two. -/
private def purposes : List (UInt32 × Authentication.Purpose) :=
  [(47,⟨"org.example.app.pay"⟩),(49,⟨"org.example.app.free"⟩),(50,⟨"org.example.app.missing"⟩)]

/-- V, N and M ask, and B takes the request back. Every outcome is printed through an ordinary effect. -/
private def app : Program Unit Msg Request Authentication.Outcome where
  init := ((),[])
  update msg _ := ((),match msg with
    | .key code token => match purposes.lookup code with
      | some purpose => [.app (.auth (.ask ⟨purpose,token⟩))]
      | none => [.app (.auth .withdraw),.app (.say "key")]
    | .got o => [.app (.say (match o with
      | .success => "success" | .refused => "refused" | .cancelled => "cancelled"
      | .unavailable => "unavailable" | .expired => "expired"))])
  onEffect _ o := some (.got o)
  scene _ := Window "Pay" (Text "A")
  subscriptions _ := [.activated fun e token => match e.raw with
    | .key k => .key k.physical token
    | _ => .key 0 token]

/-- Every run has a window of its own. The arguments are the socket of the compositor and, for each run, its two
buses and how: `plain`, `late` with a late handler of the program beside it, or `none` without the service. `real`
is for the container: the fixed addresses of the system, a minute of patience, or two seconds if the first address is `short`,
and the bytes of the standard input stay in memory until the end. `real.py` has to find them there. -/
def main (args : List String) : IO UInt32 := do
  let path :: runs := args | throw (.userError "expected a private socket path")
  let face ← Driver.checked (Face.parse .default Driver.FontAsset.interRegular.bytes)
  let print := fun (line : String) => do
    IO.println line
    (← IO.getStdout).flush
  let mut left := runs
  let kept ← IO.mkRef ByteArray.empty
  if runs.contains "real" then kept.set (← (← IO.getStdin).readBinToEnd)
  for _ in [:100] do
    let systemBus :: sessionBus :: kind :: rest := left | break
    left := rest
    let door : Authentication.Door Request Authentication.Outcome := {
      -- Two seconds, so that the test need not wait for long.
      config := {patience := if kind == "real" && systemBus != "short" then 60000000000 else 2000000000
                 purposes := purposes.map (·.2)}
      effect := fun | .auth e => some e | .say _ => none
      outcome := id}
    let say : Request → IO (Option Authentication.Outcome)
      | .say line => do print line; return none
      | .auth _ => throw (.userError "a request reached the handler of the program")
    let buses ← if kind == "real" then pure Driver.Authentication.Buses.system else
      pure <| Driver.Authentication.Buses.explicit (← Driver.checked (DBus.Address.parse .default systemBus))
        (← Driver.checked (DBus.Address.parse .default sessionBus))
    let reasons ← IO.mkRef (#[] : Array String)
    let grant : Driver.Authentication.Grant Request Authentication.Outcome := {door with
      buses,report := fun _ why => reasons.modify (·.push why.word)}
    let late ← if kind == "late" then
      pure (some (⟨← Driver.Late.new,fun _ e => return .now (← say e)⟩ :
        Driver.LateEffects Request Authentication.Outcome)) else pure none
    let stats ← Driver.Wayland.run (lim := .default) app {
        backend := {fonts := .single face,width := 32,height := 32,controlMotion := false}
        path,poolBudget := 8192} (if kind == "none" then door.elsewhere say else say) (late := late)
      (authentication := if kind == "none" then none else some grant)
    -- For the host alone. The program above cannot print it.
    print s!"end, refused {stats.refused}, code {stats.code}; {"; ".intercalate (← reasons.get).toList}"
  if runs.contains "real" then print s!"kept {(← kept.get).size}"
  return 0
