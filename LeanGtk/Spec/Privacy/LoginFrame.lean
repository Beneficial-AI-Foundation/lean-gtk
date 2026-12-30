import LeanGtk.App.LoginFrame

/-! # Two runs with different passwords show the same (Plan.md §4.9 X-6, §4.11 C-5, review/PLAN.md §4b.frame)

`Login.Related` is in `App/LoginRelation.lean`, and docs/login-observer.md has it in words. The statements here are
about one moment and about one publication. That a whole step keeps two machines related is another statement. -/

namespace LeanGtk.Spec

open Windows

/-- PRIMARY SPEC
X-6, C-5. **Two related machines show the same now.** For each open window: the title, the
picture with all that is kept for the next one, the focus, the accessibility tree with the policy that the host
has configured and with every other policy that does not look at a private text, and the shape of the pointer.
The list of all accessibility trees that the observer gets is the same too, and the declared options are equal.
The host's functions for the focus and the pointer must not look at a private text (`Login.Discreet`). -/
def login_frame_now : Prop :=
  ∀ {lim : Limits} (m n : Login.Machine lim), Login.Related m n →
    (∀ (o : WindowRoster.Owner) v, m.state.windows[o]? = some v → Login.Discreet lim v.cfg.host) →
    (∀ (o : WindowRoster.Owner) v w, m.state.windows[o]? = some v → n.state.windows[o]? = some w →
      Login.SameLook v w) ∧
    (∀ call out, (LoginObserver.look call out m).trees = (LoginObserver.look call out n).trees) ∧
    m.state.declared.windows.map (fun w => (w.key,w.title,w.options)) =
      n.state.declared.windows.map fun w => (w.key,w.title,w.options)

/-- PRIMARY SPEC
X-6, C-5. **Two related windows show the same next.** Give each of them its view of two
declarations that differ in private texts alone. Then the same rectangles change, with the same pixels, or no picture
is made in both. The title and everything that is kept for the picture after it are equal, such as animations and
layers. This holds for a part of the window and for the whole of it, in the ordinary place and in full screen, and
if the view cannot be drawn. Nothing is assumed about the host. -/
def login_frame_next : Prop :=
  ∀ {lim : Limits} (v w : WindowState Login.Msg lim), Login.WindowAlike v w →
    ∀ a b : WindowSpec Login.Msg, Login.DeclaredAlike lim a b → ∀ subs subs' : List (Sub Login.Msg),
      (Runtime.publishWindow .ordinary v a subs).Alike (veiled lim) (Runtime.publishWindow .ordinary w b subs')

/-- PRIMARY SPEC
X-6, C-5. **All views of the program.** Take two models that show the same and whose secrets look
the same in the password field. Then the program declares the same windows with the same titles and options, and
their views differ in the private text of the field alone. So the texts and buttons beside the field do not
depend on the password. The check may be another one. -/
def login_frame_views : Prop :=
  ∀ (lim : Limits) (account : String) (c d : String → Login.Outcome) (a b : Login.Model), a.shown = b.shown →
    a.secret.Alike lim b.secret →
    Pairs (Login.DeclaredAlike lim) ((Login.program account c).scene a).windows
      ((Login.program account d).scene b).windows

/-- SECONDARY SPEC
X-6. The ordinary configuration of the host meets what `login_frame_now` asks for. -/
def login_frame_settings : Prop := ∀ lim : Limits, Login.Discreet lim {}

end LeanGtk.Spec
