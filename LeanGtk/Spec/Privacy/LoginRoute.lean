import LeanGtk.App.LoginRoute

/-! # What the router does in two runs of the sign-in program (Plan.md §4.9 X-6, §4.11 C-5, review/PLAN.md §4b.route)

Two routes are alike if they differ in the characters of a password alone. These statements take one function of the
router each. From alike routes and inputs that may take each other's place, it makes alike routes, the same errors and
the same requests for the clipboard, and it sends equally many messages, which differ in the characters alone.

Both routes keep only views of the sign-in program (`Login.Held`), and the texts of their editors have no line end.
`login_origin` says that this is so in every run with quiet settings.

**Not said.** Keys, the pointer, the clock, a new view and the end of a window: these functions of the router are open.
That the runtime above the router keeps the relation is open too.
-/

namespace LeanGtk.Spec

open Route

/-- PRIMARY SPEC
X-6, C-5. **A paste.** Two answers of the clipboard come for the same request. If the password field takes them, they give
equal shapes and both or neither are above the limit of the clipboard, and otherwise they are equal (`Route.PasteAlike`).
Then nobody can tell the two routes apart after it, nor what the router has sent. -/
def login_route_paste : Prop :=
  ∀ {lim : Limits} {α : Type} (cfg : Config Login.Msg lim α) (s t : State Login.Msg lim α) (k : Nat)
    (o : WindowRoster.Owner) (ticket : Nat) (x y : String), cfg.Blind → s.Alike t →
    s.Every (Login.Held k o) → t.Every (Login.Held k o) → PasteAlike s t ticket x y →
      (pasted cfg s ticket x).Alike (Login.Msg.Alike lim) (pasted cfg t ticket y)

/-- PRIMARY SPEC
X-6, C-5. **A text event**, from the keyboard or an input method. If the password field has the keyboard, the two texts may
take each other's place there (`Route.TextAlike`), and otherwise they are equal. Then nobody can tell the two routes apart
after it, nor what the router has sent.

One condition is **not proved for all runs yet**: the first route has an editor of one line only while a view has the
keyboard (`State.Seated`). Without it an editor could stay behind that no view shows, and the same text could be too long for one
of the two. -/
def login_route_text : Prop :=
  ∀ {lim : Limits} {α : Type} (cfg : Config Login.Msg lim α) (s t : State Login.Msg lim α) (k : Nat)
    (o : WindowRoster.Owner) (now : Instant) (x y : TextEvent), cfg.Blind → s.Alike t →
    s.Every (Login.Held k o) → t.Every (Login.Held k o) → s.Seated → TextsAlike s t x y →
      (native cfg s now (.text x)).Alike (Login.Msg.Alike lim) (native cfg t now (.text y))

/-- SECONDARY SPEC
X-6. Quiet settings of the host are blind for the router, whatever the program listens to. So the two statements above
apply to them. -/
def login_route_settings : Prop :=
  ∀ {lim : Limits} (cfg : Host.Config Login.Msg lim), Login.Quiet lim cfg →
    ∀ subs : List (Sub Login.Msg), (Host.routing cfg subs).Blind

end LeanGtk.Spec
