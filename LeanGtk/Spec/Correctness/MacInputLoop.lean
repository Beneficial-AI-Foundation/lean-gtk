import LeanGtk.Backend.Mac.Loop

/-! # Input methods in the AppKit loop (Plan.md §3.4, §4.6 H-10, §4.10 B-9; docs/requests-plan.md §5.11)

The statements are about `State.plan` and `perform`, the functions that the driver runs. `Security/MacInput`
says what the queue `Ime.State` does with one record and one text. That the shim sends a text with the number
that it had when AppKit gave it the text, and that it uses no input method for the number 0, is trusted.
-/

namespace LeanGtk.Spec
open Mac Mac.Loop

/-- PRIMARY SPEC
H-10, B-9. The loop tells the shim an editor and the place of its caret only if the shim does not know them
yet. The frame, the title and the bounds of the view are handed over then. A number other than 0 is only told
while the focus of the shown program is in the editor of that number, and an input method may write there.

The host is called once. Afterwards the shim counts as told, whatever the host can do, so nothing is told
twice. An open window does not wait for input before the shim was told. -/
def mac_input_told : Prop :=
  ∀ (σ μ ε ρ τ : Type) (lim : Limits) (s : State σ μ ε ρ τ lim) (t : Instant),
    (∀ ask resume, s.plan t = .ok (.ime ask resume) →
      s.ime.wish ≠ s.ime.told ∧ s.owed = none ∧ s.unset = none ∧
      (ask ≠ {} → ask = s.ime.wish ∧ ∃ b x, s.program = some b ∧ Win.Ime.focused b.runtime = some x ∧
        s.ime.editor = some x.2) ∧
      (∀ answer, ∃ n, resume answer = .ok n ∧ n.ime = {s.ime with wish := ask,told := ask} ∧
        n.stats = s.stats) ∧
      ∀ (m : Type → Type) [Monad m] [LawfulMonad m] (ops : Ops m μ ε ρ τ) tell,
        ops.now = pure t → ops.ime = some tell →
        perform ops s = do tell ask; return Sum.inr <$> resume true) ∧
    ∀ ms resume, s.plan t = .ok (.poll ms resume) → s.program.isSome → s.ime.wish = s.ime.told

/-- PRIMARY SPEC
H-10, B-6, B-9. A bad text does not end the run. When a record of composed text is read during a wait,
`Ime.State.take` decides about it. If it refuses the record, the count of refusals grows by one more than
otherwise. Whether the loop goes on, and with which program, does not depend on the record at all: `rest` is
the same for every record. It has the program, whether a view was published, and the count without the record.

The exception is a window that closes at this moment because the time of `Config.stopAfter` is over. -/
def mac_input_taken : Prop :=
  ∀ (σ μ ε ρ τ : Type) (lim : Limits) (s : State σ μ ε ρ τ lim) (t sample : Instant) (ms : UInt32)
    (resume : Option ByteArray → Instant → Result (State σ μ ε ρ τ lim)),
    s.plan t = .ok (.poll ms resume) → s.program.isSome → s.expired (max (s.time t) sample) = false →
    ∃ rest : Result (Backend.State σ μ ε ρ lim × Bool × Nat), ∀ record, Ime.isText record = true →
      (resume (some record) sample).map (fun n => (n.program,n.ime,n.stats.refused)) =
      rest.map fun r => (some r.1,(s.ime.take lim record).1.follow r.1.runtime r.2.1,
        r.2.2 + if (s.ime.take lim record).2.isSome then 1 else 0)

/-- PRIMARY SPEC
H-10, B-9. A composed text reaches a program only through the queue, and once. Whatever the host answers,
`State.Types` lists all that one turn does to what the loop knows about input methods. Besides following the
focus, it takes a record that was read in a wait, tells the shim an editor, or takes the first text off the
queue. In that same turn `Backend.State.write` gives this text to the program, and the loop goes on with the
result. The other case is that no editor has the focus any more to which the text belongs.

The loop reads no other input while a text waits, so texts and keys keep their order. And a key that the shim
got while it had a number is given to the program as this key and as nothing else, so it brings no text. -/
def mac_input_given : Prop :=
  (∀ (σ μ ε ρ τ : Type) (lim : Limits) (s : State σ μ ε ρ τ lim) (t : Instant)
    (act : Action μ ε ρ τ (Result (State σ μ ε ρ τ lim))), s.plan t = .ok act →
    (act.Every fun r => ∀ n, r = .ok n → s.Types act n) ∧
    ∀ ms resume, act = .poll ms resume → s.program.isSome → s.ime.waiting = []) ∧
  ∀ (σ μ ε ρ : Type) (lim : Limits) (b : Backend.State σ μ ε ρ lim) (record : ByteArray) (e : Mac.Event)
    (key : KeyEvent), b.drained = true → 1 ≤ lim.eventQueue →
    Service.decode lim record = .ok (.event e) → Service.isAction record = false →
    e.raw = .key key → e.editor ≠ 0 → Backend.step b (.display record) = b.give (.key key)

end LeanGtk.Spec
