import LeanGtk.Driver.Wayland
import LeanGtk.Driver.Assets
import LeanGtk.View.Primitives

/-! # A program that asks for authentication (Plan.md §4.11 C-1, C-5, review/PLAN.md §5, row 5c)

`peer.py` is its compositor, its two buses and a **mock** of polkit. The real polkit is not asked. -/
open LeanGtk

private inductive Request where
  | auth (e : Authentication.Effect)
  | say (line : String)

private inductive Msg where
  | key (code : UInt32) (token : UserActivation)
  | got (o : Authentication.Outcome)

/-- V asks, and B takes the request back. Every outcome is printed through an ordinary effect. -/
private def app : Program Unit Msg Request Authentication.Outcome where
  init := ((),[])
  update msg _ := ((),match msg with
    | .key 47 token => [.app (.auth (.ask ⟨⟨"org.example.app.pay"⟩,token⟩))]
    | .key .. => [.app (.auth .withdraw),.app (.say "key")]
    | .got o => [.app (.say (match o with
      | .success => "success" | .refused => "refused" | .cancelled => "cancelled"
      | .unavailable => "unavailable" | .expired => "expired"))])
  onEffect _ o := some (.got o)
  scene _ := Window "Pay" (Text "A")
  subscriptions _ := [.activated fun e token => match e.raw with
    | .key k => .key k.physical token
    | _ => .key 0 token]

/-- Every run has a window of its own. The arguments are the socket of the compositor and, for each run, its two
buses and how: `plain`, `late` with a late handler of the program beside it, or `none` without the service. -/
def main (args : List String) : IO UInt32 := do
  let path :: runs := args | throw (.userError "expected a private socket path")
  let face ← Driver.checked (Face.parse .default Driver.FontAsset.interRegular.bytes)
  let print := fun (line : String) => do
    IO.println line
    (← IO.getStdout).flush
  let mut left := runs
  for _ in [:100] do
    let systemBus :: sessionBus :: kind :: rest := left | break
    left := rest
    let door : Authentication.Door Request Authentication.Outcome := {
      -- Two seconds, so that the test need not wait for long.
      config := {patience := 2000000000,purposes := [⟨"org.example.app.pay"⟩]}
      effect := fun | .auth e => some e | .say _ => none
      outcome := id}
    let say : Request → IO (Option Authentication.Outcome)
      | .say line => do print line; return none
      | .auth _ => throw (.userError "a request reached the handler of the program")
    let grant : Driver.Authentication.Grant Request Authentication.Outcome := {door with
      buses := .explicit (← Driver.checked (DBus.Address.parse .default systemBus))
        (← Driver.checked (DBus.Address.parse .default sessionBus))}
    let late ← if kind == "late" then
      pure (some (⟨← Driver.Late.new,fun _ e => return .now (← say e)⟩ :
        Driver.LateEffects Request Authentication.Outcome)) else pure none
    let stats ← Driver.Wayland.run (lim := .default) app {
        backend := {fonts := .single face,width := 32,height := 32,controlMotion := false}
        path,poolBudget := 8192} (if kind == "none" then door.elsewhere say else say) (late := late)
      (authentication := if kind == "none" then none else some grant)
    print s!"end, refused {stats.refused}, code {stats.code}"
  return 0
