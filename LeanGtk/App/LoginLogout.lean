import LeanGtk.App.LoginRun

/-! # The sign-in program can always declare its windows after a logout (Plan.md §4.9 X-6, §4.11 C-5, review/PLAN.md §4c)

A declaration that is refused leaves the old one, with everything that it holds. For the sign-in program this can happen after a
sign-in, whose texts are longer. It cannot happen after a logout, in any run (`logout_declared`): `Program.windows` accepts what the
model is then (`signOut_forgets`). So the old view stays only if the new one cannot be drawn, and then it is withdrawn
(`Runtime.State.outlived`).

No running code uses this module. -/

namespace LeanGtk.Login
open Windows WindowRoster Windows.History

variable {lim : Limits} {account : String} {check : String → Outcome} {profile : Option Restricted.Profile}

-- A view without its keys and handlers. The check of a declaration does not look at them.
private def stripped (n : Node Msg) : Node Msg :=
  {n with key := none,handlers := {},children := n.children.attach.map fun c => stripped c.val}
termination_by sizeOf n
decreasing_by
  have h := Array.sizeOf_lt_of_mem c.property
  cases n
  simp at h ⊢
  omega

private theorem stripped_eq (n : Node Msg) :
    stripped n = {n with key := none,handlers := {},children := n.children.map stripped} := by
  rw [stripped]; simp

private theorem stripped_validate (n : Node Msg) : (stripped n).validate lim = n.validate lim :=
  Node.validate_map stripped (fun n => by rw [stripped_eq]; exact ⟨rfl,rfl⟩) lim n

/-- **After a logout the program can declare its windows**, whatever the number of the field and the scale are: its first
declaration was accepted, and this one has the same texts. So only a refused sign-in, with its longer texts, can leave the old
declaration, and a logout never does. -/
theorem signedOut_declared {scale : Scale} {ws : WindowSet Msg}
    (first : (program account check).windows {} lim scale = .ok ws) (field : Nat) (now : Scale) :
    ∃ next, (program account check).windows {shown := {field}} lim now = .ok next := by
  have same : ∀ n : Nat, stripped (main account {shown := {field := n}}).one = stripped (main account {}).one := by
    intro n
    have shape (k : Nat) : (main account {shown := {field := k}}).one =
        {kind := .padding, props := {padding := .uniform 16}, children := #[
        {kind := .vstack, props := {spacing := 10, alignment := {horizontal := .center}}, children := #[
          (Text s!"Account: {account}").one,(Secret.empty.field "Password" (Msg.typed k)).one.keyed k,
          (Text "Enter your password.").one,
          (HStack (spacing := 8) do
            Button "Sign in" Msg.submit
            Button "Cancel" (Msg.act .cancel)).one]}]} := rfl
    have field (k : Nat) : stripped ((Secret.empty.field "Password" (Msg.typed k)).one.keyed k) =
        stripped (Secret.empty.field "Password" (Msg.typed 0)).one := by
      rw [stripped_eq,stripped_eq]; rfl
    rw [shape,show main account {} = main account {shown := {field := 0}} from rfl,shape]
    rw [stripped_eq,stripped_eq]
    simp only [List.map_toArray,List.map_cons,List.map_nil]
    rw [stripped_eq,stripped_eq
      {kind := .vstack,props := _,children := #[_,(Secret.empty.field "Password" (Msg.typed 0)).one.keyed 0,_,_]}]
    simp only [List.map_toArray,List.map_cons,List.map_nil,field]
  have views (n : Nat) : (main account {shown := {field := n}}).one.validate lim = (main account {}).one.validate lim := by
    rw [← stripped_validate,same,stripped_validate]
  have moved : ((program account check).scene {}).checked lim now = .ok ws := by
    -- The options of both windows ask for nothing, so the scale does not matter.
    exact first
  rcases Scene.checked_alike (s := (program account check).scene {})
    (t := (program account check).scene {shown := {field}}) lim now rfl
    (by
      change [_,_] = [_,_]
      exact congrArg (· :: [(status {}).one.validate lim]) (views field).symm) with ⟨e,no,_⟩ | ⟨_,b,_,ok,_⟩
  · rw [moved] at no; cases no
  · exact ⟨b,ok⟩

/-- **So it is in every run**, plain or restricted, after every logout and at every scale. -/
theorem logout_declared {cfg : Runtime.Config Msg lim} {mode : Runtime.Mode Msg} {serialize : Bool} {m : Machine lim}
    {entries : List (Entry Model Msg Empty Unit lim)}
    (run : History.Run profile (program account check) cfg mode serialize m entries) (old : Model) (scale : Scale) :
    ∃ next, (program account check).windows (step check (.act .signOut) old) lim scale = .ok next := by
  rw [signOut_forgets]
  induction run with
  | start ok =>
    rw [launch_seed] at ok
    cases seeded : seed (program account check) cfg serialize with
    | error => rw [seeded] at ok; cases ok
    | ok first => exact signedOut_declared (seed_declared seeded) _ _
  | step _ _ ih | resume _ _ ih | host _ _ ih | rejected _ _ ih => exact ih

end LeanGtk.Login
