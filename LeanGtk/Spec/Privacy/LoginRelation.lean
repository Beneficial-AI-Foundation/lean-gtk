import LeanGtk.App.LoginRelation

/-! # Two runs of the sign-in program with different passwords (Plan.md §4.9 X-6, §4.11 C-5, review/PLAN.md §4b)

`App/LoginRelation.lean` defines when two machines differ in the characters of the password alone
(`Login.Related`) and which inputs may differ (`Login.Input.Related`). These statements say that the two
definitions fit their purpose.

**Not said.** That a turn of the runtime keeps the relation (4b.step, 4c). That related machines show the same is in
`Spec/Privacy/LoginFrame.lean`.
-/

namespace LeanGtk.Spec

open Windows

/-- PRIMARY SPEC
X-6, C-5. Every pair of runs starts related. Start the sign-in program twice, for one account, with the same
settings and with any two checks. Both starts give the same result: the same error, or the same machine and
the same output, and this machine is related to itself.

**Not covered:** the default launch of a restricted application on X11, with a grant for each transfer
(`Windows.Restricted.Scoped.Trail`). -/
def login_relation_start : Prop :=
  ∀ (lim : Limits) (account : String) (c d : String → Login.Outcome) (profile : Option Restricted.Profile)
    (cfg : Runtime.Config Login.Msg lim) (mode : Runtime.Mode Login.Msg) (serialize : Bool),
    History.launch profile (Login.program account c) cfg mode serialize =
      History.launch profile (Login.program account d) cfg mode serialize ∧
    ∀ m out, History.launch profile (Login.program account c) cfg mode serialize = .ok (m,out) →
      ∃ n, History.launch profile (Login.program account d) cfg mode serialize = .ok (n,out) ∧ Login.Related m n

/-- PRIMARY SPEC
X-6. The keyboard focus decides which inputs may differ, and it is read from the machine. Related machines agree
for every window on whether the password field has the keyboard, and then the owners of the field and the
outlines of the two editors are equal. If the field does not have the keyboard, two related events of this
window are the same event, but for one case: the releases of two keys that type a character and that no view waits
for. The key was pressed while the field had the keyboard, and the focus has moved since. -/
def login_relation_focus : Prop :=
  ∀ (lim : Limits) (m n : Login.Machine lim) (o : WindowRoster.Owner), Login.Related m n →
    (match Login.typing m o,Login.typing n o with
      | some a,some b => a.owner = b.owner ∧ a.input.outline = b.input.outline
      | none,none => True
      | _,_ => False) ∧
    ∀ e f, Login.Input.Related m n (.native o e) (.native o f) → Login.typing m o = none →
      e = f ∨ ∃ k l, e = .key k ∧ f = .key l ∧ k.down = false ∧ l.down = false ∧
        Route.types k = true ∧ Route.types l = true ∧
        ∀ w, m.state.windows[o]? = some w → w.host.route.free k

/-- PRIMARY SPEC
X-6. The relations allow every single run: each machine, each input and each action of the host is related to
itself. -/
def login_relation_reflexive : Prop :=
  ∀ (lim : Limits) (m : Login.Machine lim), Login.Related m m ∧ (∀ i, Login.Input.Related m m i i) ∧
    ∀ c, Login.Change.Related m m c c

/-- PRIMARY SPEC
X-6. For passwords of plain characters the length decides everything. A plain character joins no neighbour and
ends no line (`PlainChar`). Take two editors of plain text with the same number of characters and the same
selection, and two plain texts of the same length. Then all that the relation assumes about the reference editor holds:
typing or pasting the two texts gives equal shapes or is refused in both, and so do the two deletions. The text
is plain again after every edit, so this goes on. The limits have to leave room for every character, and the
default limits do. The 95 printable ASCII characters are plain. -/
def login_relation_plain : Prop :=
  (∀ (lim : Limits) (a b : TextInput lim) (s t : String),
    lim.secretLength * lim.secretCharacterBytes ≤ lim.paragraphBytes → 4 ≤ lim.secretCharacterBytes →
    Plain a.buffer.text → Plain b.buffer.text → Shape.of a.buffer = Shape.of b.buffer →
    Plain s → Plain t → s.toList.length = t.toList.length →
      Route.TextAlike a b (Route.lined (.commit s)) (Route.lined (.commit t)) ∧
      Shape.delete a.buffer .deleteBackward = Shape.delete b.buffer .deleteBackward ∧
      Shape.delete a.buffer .deleteForward = Shape.delete b.buffer .deleteForward ∧
      ∀ e next, e = .insert (Field.singleLine s) ∨ e = .deleteBackward ∨ e = .deleteForward →
        a.buffer.apply e = .ok next → Plain next.text) ∧
  Limits.default.secretLength * Limits.default.secretCharacterBytes ≤ Limits.default.paragraphBytes ∧
  4 ≤ Limits.default.secretCharacterBytes ∧
  ∀ c : Char, 32 ≤ c.toNat → c.toNat < 127 → PlainChar c

/-- PRIMARY SPEC
C-5, X-6. The password decides what the program shows only through the answers of the check. Run the program on two
lists of messages that differ in the characters of the password alone, with two checks that need not be the same
function. If the checks give the same answers, one for each attempt, the public parts of the two models are equal at
the end. The condition is about the attempts of these runs. It does not ask for checks that agree on all texts, and
not for equal passwords. -/
def login_answers : Prop :=
  ∀ (lim : Limits) (c d : String → Login.Outcome) (a b : Login.Model) (xs ys : List Login.Msg),
    Pairs (Login.Msg.Alike lim) xs ys → a.shown = b.shown →
    Login.answers c a xs = Login.answers d b ys →
      (xs.foldl (fun m msg => Login.step c msg m) a).shown = (ys.foldl (fun m msg => Login.step d msg m) b).shown

end LeanGtk.Spec
