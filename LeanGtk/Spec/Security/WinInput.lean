import LeanGtk.Backend.Win.Loop

/-! # Text of input methods on Windows (Plan.md §4.6 H-10; docs/windows.md)

The statements end at the shim. That it turns the input method off for the number 0, and sends a text
with the number that it was given last, is trusted.
-/

namespace LeanGtk.Spec
open Win.Ime

/-- PRIMARY SPEC
H-10. The Win32 loop turns an input method on only while the focus is in an editor whose content is
not secret, and only for the editor that the present number was given to. Neither that view nor one
around it is a secure field, marked as secure by the program, hidden or disabled. The window learns
of a new focus only when the program has handled the click or key that moved it; a key pressed in
between still goes the old way, and `win_input_same_editor` says what becomes of its text. -/
def win_input_public : Prop :=
  ∀ (σ μ ε ρ τ : Type) (lim : Limits) (s : Win.Loop.State σ μ ε ρ τ lim) t ask next,
    s.plan t = .ok (.ime ask next) → ask ≠ {} →
      ∃ b target owner, s.backend? = some b ∧ s.ime.editor = some owner ∧
        Route.focused b.runtime.host.route = some target ∧
        Lifecycle.owner? b.runtime.host.route.session target.id = some owner ∧
        (∀ n ∈ target.path,
          closed (Host.routing b.runtime.cfg.host b.runtime.subscriptions) n = false) ∧
        ∀ ed, b.runtime.host.route.editor = some ed → ed.owner = owner ∧ ed.input.secret = false

/-- PRIMARY SPEC
H-10. A text of an input method never reaches another editor than the one it was typed for. A record
with another number than the present one changes nothing. A complete text is kept together with the
editor that the number stands for, and it is written only while exactly this editor has the focus. -/
def win_input_same_editor : Prop :=
  (∀ (lim : Limits) (s n : State) (p : Piece) refused, s.take lim p = .ok (n, refused) →
    (p.serial ≠ s.number → n = s ∧ refused = none) ∧
    ∀ owner text, n.typed = some (owner, text) →
      s.typed = some (owner, text) ∨ s.editor = some owner ∧ p.serial = s.number) ∧
  ∀ (σ μ ε ρ : Type) (lim : Limits) (b : Win.Backend.State σ μ ε ρ lim) owner text,
    (deliver b owner text).isSome ↔ ∃ target, focused b.runtime = some (target, owner)

/-- Give all pieces in order. The answer is the one of the last piece. -/
def takeAll (lim : Limits) (s : Pieces) : List Piece →
    Result (Pieces × Option (Result (Option TextEvent)))
  | [] => .ok (s, none)
  | [p] => s.take lim p
  | p :: ps => do takeAll lim (← s.take lim p).1 ps

/-- The records of one text: each starts where the one before ended, and all but the last announce
another one. -/
def Follow (kind : Kind) (cursor : Nat) : Nat → List Piece → Prop
  | _, [] => False
  | at', [p] => p.start = at' ∧ p.more = false ∧ p.kind = kind ∧ p.cursor = cursor
  | at', p :: ps => p.start = at' ∧ p.more = true ∧ Follow kind cursor (at' + p.units.length) ps

/-- SECONDARY SPEC
H-10. A text that comes in several records is put together again without a loss, however it was cut,
if it is within the limit for a paragraph. A longer one is refused as a whole. -/
def win_input_whole : Prop :=
  ∀ (lim : Limits) (kind : Kind) (cursor : Nat) (ps : List Piece), Follow kind cursor 0 ps →
    ∃ s answer, takeAll lim {} ps = .ok (s, some answer) ∧ s.count = 0 ∧ s.bytes = some .empty ∧
      if 2 * (ps.flatMap (·.units)).length ≤ lim.paragraphBytes then
        answer = .ok (event kind cursor ((ps.flatMap (·.units)).foldl Win.Clipboard.push .empty))
      else answer = .error (.limitExceeded .paragraphBytes (lim.paragraphBytes + 1) lim.paragraphBytes)

end LeanGtk.Spec
