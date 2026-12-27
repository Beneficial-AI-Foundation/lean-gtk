import LeanGtk.Backend.Win.Loop

/-! # The mouse pointer on Windows (Plan.md §4.6 H-1, §4.10 B-9; docs/requests-plan.md §5.4)

Which shape the runtime reports is stated in `Spec/Correctness/PointerShape.lean`. Here is what the
Win32 loop asks the host for. That the driver answers false for an error of the shim, and what the shim
and Windows do with a number, is read and tested, not proved.
-/

namespace LeanGtk.Spec
open Win.Loop

namespace WinCursor

/-- A run of the loop so far, and the shapes that it asked the host for, the newest first. The host may
answer every action in every way. -/
inductive Run {σ μ ε ρ τ : Type} {lim : Limits} (p : Program σ μ ε ρ) (cfg : Config μ lim)
    (mode : Runtime.Mode μ) : State σ μ ε ρ τ lim → List PointerShape → Prop where
  /-- Nothing was asked for yet. -/
  | start {s : State σ μ ε ρ τ lim} (h : Win.Loop.start p cfg mode = .ok s) : Run p cfg mode s []
  /-- One more turn. -/
  | turn {s n : State σ μ ε ρ τ lim} {asked : List PointerShape}
      {act : Action μ ε ρ τ (Result (State σ μ ε ρ τ lim))} (h : Run p cfg mode s asked)
      (t : Turn s n act) : Run p cfg mode n (act.shape?.toList ++ asked)

end WinCursor
open WinCursor

/-- PRIMARY SPEC
H-1, B-9. In every run of the Win32 loop, whenever it waits for input or comes to its end, the shape that
it asked the host for last is the one that the runtime reported last. If it asked for none, that is the
arrow, which a new window has. Only a window that the runtime has closed is excepted: it reports
nothing more. At any other time the loop still knows the reported shape as `wish` and hands it over
before it waits. That the runtime reports the shape of the view on the screen is `pointer_shape_once`. -/
def win_cursor_followed : Prop :=
  ∀ (σ μ ε ρ τ : Type) (lim : Limits) (p : Program σ μ ε ρ) (cfg : Config μ lim) (mode : Runtime.Mode μ)
    (s : State σ μ ε ρ τ lim) (asked : List PointerShape), Run p cfg mode s asked →
    asked.headD .arrow = s.pointer.told ∧
    ∀ b, s.backend? = some b →
      (b.runtime.closed = true ∨ s.pointer.wish = b.runtime.pointed) ∧
      ∀ t, (∃ ns resume, s.plan t = .ok (.poll ns resume)) ∨ (∃ stats, s.plan t = .ok (.done stats)) →
        b.runtime.closed = true ∨ asked.headD .arrow = b.runtime.pointed

/-- PRIMARY SPEC
V-10, B-9. The host is asked once for each change. In every run of the Win32 loop no shape is asked for
twice in a row, also not after the host refused it, and the first one is not the arrow. -/
def win_cursor_once : Prop :=
  ∀ (σ μ ε ρ τ : Type) (lim : Limits) (p : Program σ μ ε ρ) (cfg : Config μ lim) (mode : Runtime.Mode μ)
    (s : State σ μ ε ρ τ lim) (asked : List PointerShape), Run p cfg mode s asked →
    ∀ before a b after, asked ++ [PointerShape.arrow] = before ++ a :: b :: after → a ≠ b

/-- PRIMARY SPEC
B-9. What the driver runs are the turns of `win_cursor_followed` and `win_cursor_once`. A turn for the
pointer reads the clock and calls the host once with the shape of its action. On a host without the
call it does nothing. The state of the host is arbitrary, and every call may fail. -/
def win_cursor_driven : Prop :=
  ∀ (σ μ ε ρ τ ω : Type) (lim : Limits) (ops : Ops (EStateM Error ω) μ ε ρ τ)
    (s : State σ μ ε ρ τ lim) (w : ω),
    (∀ n v, (perform ops s).run w = .ok (.ok (.inr n)) v → ∃ act, Turn s n act) ∧
    ∀ t u shape resume, ops.now.run w = .ok t u → s.plan t = .ok (.pointer shape resume) →
      (∀ ask, ops.pointer = some ask → (perform ops s).run w =
        (do let done ← ask shape; return Sum.inr <$> resume done : EStateM Error ω _).run u) ∧
      (ops.pointer = none → (perform ops s).run w = .ok (Sum.inr <$> resume true) u)

/-- PRIMARY SPEC
B-9. A host without the call, or one that refuses, does not disturb the run. The turn for the pointer
always goes on. A refusal adds one to the count of refusals, with its reason if it is the first, and
changes nothing else in the state; without the call the statistics stay as they are. No other turn uses
the call. -/
def win_cursor_harmless : Prop :=
  (∀ (σ μ ε ρ τ : Type) (lim : Limits) (s : State σ μ ε ρ τ lim) (t : Instant) (shape : PointerShape)
    (resume : Bool → Result (State σ μ ε ρ τ lim)), s.plan t = .ok (.pointer shape resume) →
    ∃ n, resume true = .ok n ∧ n.stats = s.stats ∧
      resume false = .ok (n.refuse (.unsupported "Win32 mouse pointer"))) ∧
  ∀ (m : Type → Type) [Monad m] (σ μ ε ρ τ : Type) (lim : Limits) (ops : Ops m μ ε ρ τ)
    (call : Option (PointerShape → m Bool)) (s : State σ μ ε ρ τ lim),
    (∀ t shape resume, s.plan t ≠ .ok (.pointer shape resume)) →
    perform { ops with pointer := call } s = perform ops s

/-- SECONDARY SPEC
B-9. Every shape has a cursor among those of the shim, and two shapes share one only if they are opposite
corners, for which Windows has a single arrow with two heads. -/
def win_cursor_numbers : Prop :=
  (∀ s, (Win.Pointer.number s).toNat < Win.Pointer.count) ∧
  ∀ a b, Win.Pointer.number a = Win.Pointer.number b → a = b ∨
    (a, b) ∈ [(.northWest, .southEast), (.southEast, .northWest), (.northEast, .southWest),
      (.southWest, .northEast)]

end LeanGtk.Spec
