import LeanGtk.Backend.Mac.Loop

/-! # The mouse pointer on macOS (Plan.md §4.6 H-1, §4.10 B-9; docs/requests-plan.md §5.4)

Which shape the runtime reports is stated in `Spec/Correctness/PointerShape.lean`. Here is what the AppKit loop
asks the host for. That the driver answers false for an error of the shim, that the shim shows the shape only
over the content, and what AppKit does with a cursor, is read and tested, not proved.
-/

namespace LeanGtk.Spec
open Mac Mac.Loop

namespace MacCursor

/-- A run of the loop so far through states with the property `ok`, and the shapes that it asked the host for,
the newest first. The host may answer every action in every way. -/
inductive Run {σ μ ε ρ τ : Type} {lim : Limits} (p : Program σ μ ε ρ) (cfg : Config μ lim)
    (mode : Runtime.Mode μ) (services : Service.Config σ μ) (ok : State σ μ ε ρ τ lim → Prop) :
    State σ μ ε ρ τ lim → List PointerShape → Prop where
  /-- Nothing was asked for yet. -/
  | start {s : State σ μ ε ρ τ lim} (h : Mac.Loop.start p cfg mode services = .ok s) (good : ok s) :
    Run p cfg mode services ok s []
  /-- One more turn. -/
  | turn {s n : State σ μ ε ρ τ lim} {asked : List PointerShape}
      {act : Action μ ε ρ τ (Result (State σ μ ε ρ τ lim))} (h : Run p cfg mode services ok s asked)
      (t : OneTurn s n act) (good : ok n) : Run p cfg mode services ok n (act.shape?.toList ++ asked)

end MacCursor
open MacCursor

/-- PRIMARY SPEC
H-1, B-9. In every run of the AppKit loop, whenever an open window waits for input, the shape that the loop asked
the host for last is the one that the runtime reported last. If it asked for none, that is the arrow, which
a new window has. Two windows are excepted: one that is minimized, which gets the shape before the first wait
after it is shown again, and one that ends. At any other time the loop still knows the reported shape as
`wish`, unless the runtime has closed the window. That the runtime reports the shape of the view on the screen
is `pointer_shape_once`. -/
def mac_cursor_followed : Prop :=
  ∀ (σ μ ε ρ τ : Type) (lim : Limits) (p : Program σ μ ε ρ) (cfg : Config μ lim) (mode : Runtime.Mode μ)
    (services : Service.Config σ μ) (s : State σ μ ε ρ τ lim) (asked : List PointerShape),
    Run p cfg mode services (fun _ => True) s asked →
    asked.headD .arrow = s.pointer.told ∧
    ∀ b, s.program = some b →
      (b.runtime.closed = true ∨ s.pointer.wish = b.runtime.pointed) ∧
      ∀ t ms resume, s.plan t = .ok (.poll ms resume) →
        s.pointer.away = true ∨ s.ending = true ∨ b.runtime.closed = true ∨
          asked.headD .arrow = b.runtime.pointed

/-- PRIMARY SPEC
V-10, B-9. The host is asked once for each change. In every run of the AppKit loop no shape is asked for twice
in a row, also not after the host refused it, and the first one is not the arrow. -/
def mac_cursor_once : Prop :=
  ∀ (σ μ ε ρ τ : Type) (lim : Limits) (p : Program σ μ ε ρ) (cfg : Config μ lim) (mode : Runtime.Mode μ)
    (services : Service.Config σ μ) (s : State σ μ ε ρ τ lim) (asked : List PointerShape),
    Run p cfg mode services (fun _ => True) s asked →
    ∀ before a b after, asked ++ [PointerShape.arrow] = before ++ a :: b :: after → a ≠ b

/-- PRIMARY SPEC
V-10, B-9. A program that names no shape never causes a call. If no view that the runtime presents during a run
says anything about the pointer, the loop asks the host for nothing. -/
def mac_cursor_unnamed : Prop :=
  ∀ (σ μ ε ρ τ : Type) (lim : Limits) (p : Program σ μ ε ρ) (cfg : Config μ lim) (mode : Runtime.Mode μ)
    (services : Service.Config σ μ) (s : State σ μ ε ρ τ lim) (asked : List PointerShape),
    Run p cfg mode services State.Plain s asked → asked = []

/-- PRIMARY SPEC
B-9. A shape is asked for only for an open window that is neither minimized nor ending, and after the frame,
the title and the bounds of its view. During a wait of an open window, a record of tag 6 says that it is
minimized and one of tag 5 that it is shown again; every other record, and none, leaves this as it was. -/
def mac_cursor_shown : Prop :=
  ∀ (σ μ ε ρ τ : Type) (lim : Limits) (s : State σ μ ε ρ τ lim) (t : Instant),
    (∀ shape resume, s.plan t = .ok (.pointer shape resume) →
      s.program.isSome ∧ s.pointer.away = false ∧ s.ending = false ∧ s.owed = none ∧ s.unset = none) ∧
    ∀ ms resume, s.plan t = .ok (.poll ms resume) → s.program.isSome →
      ∀ record sample n, resume record sample = .ok n →
        n.pointer.away = Mac.Pointer.awayAfter s.pointer.away record

/-- PRIMARY SPEC
B-9. What the driver runs are the turns of `mac_cursor_followed`, `mac_cursor_once` and `mac_cursor_unnamed`. A turn
for the pointer reads the clock and calls the host once with the shape of its action. On a host without the call
it does nothing. The state of the host is arbitrary, it may have any of the optional calls, and every call
may fail. -/
def mac_cursor_driven : Prop :=
  ∀ (σ μ ε ρ τ ω : Type) (lim : Limits) (ops : Ops (EStateM Error ω) μ ε ρ τ)
    (service : Option (Service.Request → EStateM Error ω ByteArray))
    (transfer : Option (Service.TransferCall → UInt32 → EStateM Error ω ByteArray))
    (accessibility : Option (UInt64 → Ax.Rows → EStateM Error ω Unit))
    (surfaces : Option (Surfaces.Ops (EStateM Error ω))) (s : State σ μ ε ρ τ lim) (w : ω),
    (∀ n v, (perform ops s service transfer accessibility surfaces).run w = .ok (.ok (.inr n)) v →
      ∃ act, OneTurn s n act) ∧
    ∀ t u shape resume, ops.now.run w = .ok t u → s.plan t = .ok (.pointer shape resume) →
      (∀ ask, ops.pointer = some ask → (perform ops s service transfer accessibility surfaces).run w =
        (do let done ← ask shape; return Sum.inr <$> resume done : EStateM Error ω _).run u) ∧
      (ops.pointer = none →
        (perform ops s service transfer accessibility surfaces).run w = .ok (Sum.inr <$> resume true) u)

/-- PRIMARY SPEC
B-9. A host without the call, or one that refuses, does not disturb the run. The turn for the pointer always
goes on. A refusal adds one to the count of refusals, with its reason if it is the first, and changes
nothing else in the state; without the call the statistics stay as they are. No other turn uses the call. -/
def mac_cursor_harmless : Prop :=
  (∀ (σ μ ε ρ τ : Type) (lim : Limits) (s : State σ μ ε ρ τ lim) (t : Instant) (shape : PointerShape)
    (resume : Bool → Result (State σ μ ε ρ τ lim)), s.plan t = .ok (.pointer shape resume) →
    ∃ n, resume true = .ok n ∧ n.stats = s.stats ∧
      resume false = .ok (n.counted (.unsupported "AppKit mouse pointer"))) ∧
  ∀ (m : Type → Type) [Monad m] (σ μ ε ρ τ : Type) (lim : Limits) (ops : Ops m μ ε ρ τ)
    (call : Option (PointerShape → m Bool)) (service : Option (Service.Request → m ByteArray))
    (transfer : Option (Service.TransferCall → UInt32 → m ByteArray))
    (accessibility : Option (UInt64 → Ax.Rows → m Unit)) (surfaces : Option (Surfaces.Ops m))
    (s : State σ μ ε ρ τ lim), (∀ t shape resume, s.plan t ≠ .ok (.pointer shape resume)) →
    perform {ops with pointer := call} s service transfer accessibility surfaces =
      perform ops s service transfer accessibility surfaces

/-- SECONDARY SPEC
B-9. Every shape has a number that the shim knows, and no two shapes have the same. -/
def mac_cursor_numbers : Prop :=
  (∀ s, (Mac.Pointer.number s).toNat < Mac.Pointer.count) ∧
  ∀ a b, Mac.Pointer.number a = Mac.Pointer.number b → a = b

end LeanGtk.Spec
