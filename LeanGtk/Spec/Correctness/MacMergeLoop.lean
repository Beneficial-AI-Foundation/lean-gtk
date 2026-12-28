import LeanGtk.Backend.Mac.Loop

/-! # The AppKit loop reads the input that waits (Plan.md §4.1 S-7, §4.6 H-3, H-9; docs/macos-frames-plan.md §5.4)

What two records become is said in `Spec/Correctness/MacMerge.lean`. Here is what the loop does with a queue of
records. The host is a state machine that may do anything in its other calls. That the shim hands out its queue
as `Feeds` says, and keeps an error until the next call, is read and tested, not proved.
-/

namespace LeanGtk.Spec
open Backend Mac Mac.Loop

namespace MacMergeLoop
variable {σ μ ε ρ τ ω : Type} {lim : Limits}

/-- A host in which these records wait. `next` hands out the first one, however long it may wait, and says that
there is none when none waits. Reading the clock takes no record. -/
structure Feeds (ops : Ops (EStateM Error ω) μ ε ρ τ) (waiting : ω → List ByteArray) : Prop where
  /-- The first record is handed out and taken off. -/
  some : ∀ ms w b rest, waiting w = b :: rest → ∃ v, ops.next ms w = .ok (some b) v ∧ waiting v = rest
  /-- Nothing waits. -/
  none : ∀ ms w, waiting w = [] → ∃ v, ops.next ms w = .ok none v ∧ waiting v = []
  /-- The clock takes nothing. -/
  now : ∀ w t v, ops.now w = .ok t v → waiting v = waiting w

/-- The records that the program was not given yet: the one that was read ahead, then those of the host. -/
def inbox (waiting : ω → List ByteArray) (s : State σ μ ε ρ τ lim) (w : ω) : List ByteArray :=
  s.ahead.toList ++ waiting w

/-- `out` is what the records `group` become, taken one after the other as `Merge.Held.add?` allows. A group is
never empty, and a group of one record is that record. -/
def Merged (lim : Limits) (out : ByteArray) (group : List ByteArray) : Prop :=
  ∃ first rest held, group = first :: rest ∧
    rest.foldlM (Merge.Held.add? lim) (Merge.Held.start first) = some held ∧ held.record = out

/-- Any number of turns of the loop, from one state of the loop and the host to another. `handed` are the records
with which its waits went on, in order. `came` are the records that joined the queue of the host meanwhile, which
is in turns that are no wait. -/
inductive Turns (ops : Ops (EStateM Error ω) μ ε ρ τ)
    (service : Option (Service.Request → EStateM Error ω ByteArray))
    (transfer : Option (Service.TransferCall → UInt32 → EStateM Error ω ByteArray))
    (accessibility : Option (UInt64 → Ax.Rows → EStateM Error ω Unit))
    (surfaces : Option (Surfaces.Ops (EStateM Error ω))) (waiting : ω → List ByteArray) :
    State σ μ ε ρ τ lim → ω → (handed came : List ByteArray) → State σ μ ε ρ τ lim → ω → Prop where
  /-- No turn. -/
  | none (s : State σ μ ε ρ τ lim) (w : ω) : Turns ops service transfer accessibility surfaces waiting s w [] [] s w
  /-- A wait first. It reads `got` and goes on with `got.record`. -/
  | read {s n l : State σ μ ε ρ τ lim} {w u x v z : ω} {t : Instant} {ms : UInt32}
      {resume : Option ByteArray → Instant → Result (State σ μ ε ρ τ lim)} {got : Reading}
      {handed came : List ByteArray}
      (clock : ops.now w = .ok t u) (planned : s.plan t = .ok (.poll ms resume)) (did : s.read ops ms u = .ok got x)
      (turn : (perform ops s service transfer accessibility surfaces).run w = .ok (.ok (.inr n)) v)
      (rest : Turns ops service transfer accessibility surfaces waiting n v handed came l z) :
      Turns ops service transfer accessibility surfaces waiting s w (got.record.toList ++ handed) came l z
  /-- Any other turn first. -/
  | other {s n l : State σ μ ε ρ τ lim} {w u v z : ω} {t : Instant}
      {act : Action μ ε ρ τ (Result (State σ μ ε ρ τ lim))} {handed more came : List ByteArray}
      (clock : ops.now w = .ok t u) (planned : s.plan t = .ok act) (no : ∀ ms resume, act ≠ .poll ms resume)
      (turn : (perform ops s service transfer accessibility surfaces).run w = .ok (.ok (.inr n)) v)
      (joined : waiting v = waiting w ++ more)
      (rest : Turns ops service transfer accessibility surfaces waiting n v handed came l z) :
      Turns ops service transfer accessibility surfaces waiting s w handed (more ++ came) l z

end MacMergeLoop
open MacMergeLoop

/-- PRIMARY SPEC
H-9, H-3, S-7. A wait of the loop goes on with the record that `State.read` gives it and keeps the one that was
read ahead. Over any number of turns no record is lost, none is given twice, and the order stays: the records
that waited and those that came are, in order, the groups for which the given ones stand, then what still
waits. `Stats.merged` grows by the records that were not given on their own. If nothing came meanwhile and
merging is on, the given records are the first ones of `Merge.run` of what waited, and the rest of it is
`Merge.run` of what still waits. If merging is off, the given records are those that waited and came, one by
one. -/
def mac_loop_merges : Prop :=
  ∀ (σ μ ε ρ τ ω : Type) (lim : Limits) (ops : Ops (EStateM Error ω) μ ε ρ τ)
    (service : Option (Service.Request → EStateM Error ω ByteArray))
    (transfer : Option (Service.TransferCall → UInt32 → EStateM Error ω ByteArray))
    (accessibility : Option (UInt64 → Ax.Rows → EStateM Error ω Unit))
    (surfaces : Option (Surfaces.Ops (EStateM Error ω))) (s n : State σ μ ε ρ τ lim) (w v : ω),
    (∀ t u ms resume, ops.now w = .ok t u → s.plan t = .ok (.poll ms resume) →
      (perform ops s service transfer accessibility surfaces).run w = .ok (.ok (.inr n)) v →
      ∃ got x sample next, s.read ops ms u = .ok got x ∧ ops.now x = .ok sample v ∧
        resume got.record sample = .ok next ∧ n.ahead = got.ahead) ∧
    ∀ (waiting : ω → List ByteArray) (handed came : List ByteArray), Feeds ops waiting →
      Turns ops service transfer accessibility surfaces waiting s w handed came n v →
      (∃ groups : List (ByteArray × List ByteArray), groups.map (·.1) = handed ∧
        (∀ g ∈ groups, Merged lim g.1 g.2) ∧
        inbox waiting s w ++ came = groups.flatMap (·.2) ++ inbox waiting n v ∧
        n.stats.merged + handed.length = s.stats.merged + (groups.flatMap (·.2)).length) ∧
      (s.mergeInput = true → came = [] →
        Merge.run lim (inbox waiting s w) = handed ++ Merge.run lim (inbox waiting n v)) ∧
      (s.mergeInput = false → inbox waiting s w ++ came = handed ++ inbox waiting n v)

/-- PRIMARY SPEC
H-9. A record that was read ahead is the next one that a wait delivers. On every host such a wait does the same
whatever time it was given, because the host is asked with 0 ms only. For a record that never merges, and with
merging off, the host is not asked at all. If the record is a move, a scroll or a pinch, what is delivered is
that record with those behind it that merge into it. Until that wait every turn keeps the record, whatever the
host does. -/
def mac_loop_ahead : Prop :=
  (∀ (σ μ ε ρ τ : Type) (lim : Limits) (m : Type → Type) [Monad m] [LawfulMonad m] (ops : Ops m μ ε ρ τ)
    (s : State σ μ ε ρ τ lim) (b : ByteArray), s.ahead = some b →
    (∀ ms, s.read ops ms = s.read ops 0) ∧
    (s.mergeInput = false ∨ Merge.kind lim b = .other → ∀ ms, s.read ops ms = pure {record := some b})) ∧
  ∀ (σ μ ε ρ τ ω : Type) (lim : Limits) (ops : Ops (EStateM Error ω) μ ε ρ τ) (s : State σ μ ε ρ τ lim)
    (b : ByteArray), s.ahead = some b →
    (∀ ms u got v, s.read ops ms u = .ok got v →
      ∃ (rest : List ByteArray) (held : Merge.Held), rest.foldlM (Merge.Held.add? lim) (Merge.Held.start b) = some held ∧
        got.record = some held.record ∧ got.count = 1 + rest.length) ∧
    ∀ (service : Option (Service.Request → EStateM Error ω ByteArray))
      (transfer : Option (Service.TransferCall → UInt32 → EStateM Error ω ByteArray))
      (accessibility : Option (UInt64 → Ax.Rows → EStateM Error ω Unit))
      (surfaces : Option (Surfaces.Ops (EStateM Error ω))) (n : State σ μ ε ρ τ lim) (w u v : ω) (t : Instant) act,
      ops.now w = .ok t u → s.plan t = .ok act → (∀ ms resume, act ≠ .poll ms resume) →
      (perform ops s service transfer accessibility surfaces).run w = .ok (.ok (.inr n)) v → n.ahead = some b

/-- PRIMARY SPEC
H-9. With `Config.mergeInput := false` the loop is the one without merging. It starts with nothing read ahead, no
turn changes that, whatever the host does, and no record is counted as merged. In such a state a turn makes the
same calls of the host in the same order as one whose wait is `State.waitOne`: one call of `next`, then one
sample of the clock. -/
def mac_loop_unmerged : Prop :=
  (∀ (σ μ ε ρ τ : Type) (lim : Limits) (p : Program σ μ ε ρ) (cfg : Config μ lim) (mode : Runtime.Mode μ)
    (services : Service.Config σ μ) (s : State σ μ ε ρ τ lim), start p cfg mode services = .ok s →
    s.mergeInput = cfg.mergeInput ∧ s.ahead = none ∧ s.stats.merged = 0) ∧
  (∀ (σ μ ε ρ τ : Type) (lim : Limits) (m : Type → Type) [Monad m] [LawfulMonad m] (ops : Ops m μ ε ρ τ)
    (service : Option (Service.Request → m ByteArray))
    (transfer : Option (Service.TransferCall → UInt32 → m ByteArray))
    (accessibility : Option (UInt64 → Ax.Rows → m Unit)) (surfaces : Option (Surfaces.Ops m))
    (s : State σ μ ε ρ τ lim), s.mergeInput = false → s.ahead = none →
    perform ops s service transfer accessibility surfaces =
      performWith (State.waitOne ops) ops s service transfer accessibility surfaces) ∧
  ∀ (σ μ ε ρ τ ω : Type) (lim : Limits) (ops : Ops (EStateM Error ω) μ ε ρ τ)
    (service : Option (Service.Request → EStateM Error ω ByteArray))
    (transfer : Option (Service.TransferCall → UInt32 → EStateM Error ω ByteArray))
    (accessibility : Option (UInt64 → Ax.Rows → EStateM Error ω Unit))
    (surfaces : Option (Surfaces.Ops (EStateM Error ω))) (s n : State σ μ ε ρ τ lim) (w v : ω),
    s.mergeInput = false → s.ahead = none →
    (perform ops s service transfer accessibility surfaces).run w = .ok (.ok (.inr n)) v →
    n.mergeInput = false ∧ n.ahead = none ∧ n.stats.merged = s.stats.merged

end LeanGtk.Spec
