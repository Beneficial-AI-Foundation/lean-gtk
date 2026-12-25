import LeanGtk.Backend.Win.Loop

/-! # The user's settings on Windows (Plan.md §4.9 X-7, §4.10 B-9; docs/windows.md)

What Windows and the shim say about the settings is trusted. The statements are about what the
program is told.
-/

namespace LeanGtk.Spec
open Win.Loop

/-- PRIMARY SPEC
X-7, B-9. A program on Windows is told what the shim reports about the user's settings, and nothing
else can be in such a report. Motion is reduced exactly if the user turned animations off. Contrast
is high exactly under a contrast theme; the program is then dark exactly if that theme's windows are
darker than their text, and otherwise exactly if the user chose dark programs. The text size is the
user's number of percent if Windows offers it, and it is never below 100 or above 225 percent. -/
def win_appearance_exact : Prop :=
  ∀ (b : ByteArray) (a : Appearance), Win.Appearance.notice? b = .ok (some a) →
    b.size = 128 ∧ ∃ r rest, Win.Event.parse b = .ok (r, rest) ∧ r.code ≤ 15 ∧
      r = { tag := 18, code := r.code, lines := r.lines } ∧
      a.reduceMotion = r.code.toNat.testBit 2 ∧ a.highContrast = r.code.toNat.testBit 1 ∧
      a.dark = r.code.toNat.testBit (if a.highContrast then 3 else 0) ∧
      1 ≤ a.textScale ∧ a.textScale ≤ 9 / 4 ∧
      (100 ≤ r.lines.toNat → r.lines.toNat ≤ 225 → a.textScale = (r.lines.toNat : Rat) / 100)

/-- SECONDARY SPEC
B-9. A program that follows the user's settings gets them before anything of its window: until they
are there, the Win32 loop does not wait for a record, and so not for the first one, which starts the
program. The answer must be a report that `win_appearance_exact` describes. -/
def win_appearance_first : Prop :=
  ∀ (σ μ ε ρ τ : Type) (lim : Limits) (s : State σ μ ε ρ τ lim) (t : Instant),
    s.backend? = none → s.follows = true → s.look = none →
    (∀ ns resume, s.plan t ≠ .ok (.poll ns resume)) ∧
    ∀ resume, s.plan t = .ok (.follow resume) → ∀ bytes n, resume bytes = .ok n →
      ∃ a, Win.Appearance.notice? bytes = .ok (some a) ∧ n.look = some a

end LeanGtk.Spec
