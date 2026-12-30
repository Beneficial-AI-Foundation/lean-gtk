import LeanGtk.App.LoginHost.Update
import LeanGtk.App.HistoryIssue

/-! # The first half of a turn of a set of windows (Plan.md §4.9 X-6, §4.11 C-5, review/PLAN.md §4b.turn)

`Windows.History.staged` gives the oldest waiting input to its window and one portion of messages to the program. Here it is
said with `Runtime.update`, the function of one window, for a program without commands (`staged_turn`). So what is known of one
window is known of a turn.

`Windows` runs the program in a form that keeps its commands for later. If the program has none, that form does the same.

No running code uses this module. -/

namespace LeanGtk.Windows.History
open WindowRoster

variable {σ μ ε ρ : Type} {lim : Limits}

/-- What the host of one window makes of an input, by the profile: a restricted one may forbid a cut. -/
def received (profile : Option Restricted.Profile) (p : Program σ μ ε ρ) (s : Runtime.State σ μ lim) (i : HostInput μ ρ) :
    Host.Output μ lim :=
  match profile with
  | none => Runtime.receiveInput p s i
  | some cfg => Restricted.cutInput cfg p s i

/-- The input and one portion of messages in one window of a machine. -/
def worked (profile : Option Restricted.Profile) (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim) (w : WindowState μ lim)
    (i : HostInput μ ρ) : Runtime.Work σ μ ε lim :=
  Runtime.update .ordinary p (m.single w) {received profile p (m.single w) i with clips := []} [] i m.drive

/-- What is left of this input: messages without a place, or a full queue. -/
def left (o : Owner) (incoming : Host.Output μ lim) (next : Host.State μ lim) : List (Owner × HostInput μ ρ) :=
  if !incoming.retry.isEmpty then [(o,.retry incoming.retry)] else if !next.queue.items.isEmpty then [(o,.pump)] else []

-- A copy of the private `capture` of `App/Windows.lean`, equal to it by definition.
private def captured (p : Program σ μ ε ρ) : Program (σ × List (Cmd μ ε)) μ ε ρ where
  init := ((p.init.1,[]),[])
  update msg acc :=
    let (model,cmds) := p.update msg acc.1
    ((model,cmds.reverseAux acc.2),[])
  scene m := p.scene m.1
  onEffect := p.onEffect

private theorem calm_fold {p : Program σ μ ε ρ} (calm : ∀ msg m, (p.update msg m).2 = []) (m : σ) (xs : List μ) :
    (Snapshot.fold p m xs).commands = [] := by
  rw [Snapshot.fold_eq]
  have (b : Snapshot.Batch σ μ ε) (none : b.commands = []) : (xs.foldl (Snapshot.update p) b).commands = [] := by
    induction xs generalizing b with
    | nil => exact none
    | cons x xs ih => exact ih _ (by simp [Snapshot.update,none,calm])
  exact this _ rfl

private theorem captured_fold {p : Program σ μ ε ρ} (calm : ∀ msg m, (p.update msg m).2 = []) (m : σ) (old : List (Cmd μ ε))
    (xs : List μ) : (Snapshot.fold (captured p) (m,old) xs).model = ((Snapshot.fold p m xs).model,old) := by
  rw [Snapshot.fold_eq,Snapshot.fold_eq]
  have (b : Snapshot.Batch σ μ ε) (c : Snapshot.Batch (σ × List (Cmd μ ε)) μ ε) (same : c.model = (b.model,old)) :
      (xs.foldl (Snapshot.update (captured p)) c).model = ((xs.foldl (Snapshot.update p) b).model,old) := by
    induction xs generalizing b c with
    | nil => exact same
    | cons x xs ih => exact ih _ _ (by simp [Snapshot.update,captured,same,calm])
  exact this _ _ rfl

-- The same for a program that keeps its commands, as `Windows` calls it.
private def keeping (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim) (w : WindowState μ lim) (i : HostInput μ ρ)
    (incoming : Host.Output μ lim) : Runtime.Work (σ × List (Cmd μ ε)) μ ε lim :=
  Runtime.update .ordinary (captured p) {m.single w with model := (m.state.model,incoming.writes.reverse)}
    {incoming with clips := []} [] i m.drive

/-- **The first half of a turn is what one window does**, and the parts of the machine around it: the window is stored again
and gives the model back, what is left of the input goes to the front of the queue, and what the keys of a text field want from
the clipboard waits. -/
structure ServedInput (o : Owner) (tail : List (Owner × HostInput μ ρ)) (incoming : Host.Output μ lim) (work : Runtime.Work σ μ ε lim)
    (m : Machine σ μ ε ρ lim) (part : Machine σ μ ε ρ lim × Output μ ε) : Prop where
  state : part.1.state = {m.state with
    model := work.state.model, windows := m.state.windows.insert o {work.state with model := ()}
    serial := work.state.host.route.activation.issued}
  todo : part.1.todo = left o incoming work.state.host ++ tail
  staged : part.1.staged = incoming.writes.reverse.map (o,·) ++ m.staged
  pastes : part.1.pastes = queuePaste o incoming.reads m.pastes
  changed : part.1.changed = (m.changed || !work.processed.isEmpty)
  pending : part.1.pending = m.pending
  clipboard : part.1.clipboard = m.clipboard
  reopen : part.1.reopen = m.reopen
  added : part.1.added = m.added
  pointed : part.1.pointed = m.pointed
  serialize : part.1.serializeClipboard = m.serializeClipboard
  drive : part.1.drive = m.drive
  scope : part.1.scope = m.scope
  output : part.2 = {
    processed := work.processed.map (o,·), events := incoming.events.map (o,·)
    errors := (incoming.errors ++ work.errors).toArray, refused := (incoming.refused ++ work.refused).toArray}

private theorem tagged (o : Owner) (cs : List (Cmd μ ε)) (acc : List (Owner × Cmd μ ε)) :
    cs.foldr (fun c acc => (o,c) :: acc) acc = cs.map (o,·) ++ acc := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [ih]

/-- **The window with the oldest input is served.** -/
theorem staged_turn (profile : Option Restricted.Profile) {p : Program σ μ ε ρ} (calm : ∀ msg m, (p.update msg m).2 = [])
    {m : Machine σ μ ε ρ lim} {o : Owner} {i : HostInput μ ρ} {tail : List (Owner × HostInput μ ρ)} {w : WindowState μ lim}
    (first : m.todo = (o,i) :: tail) (there : m.state.windows[o]? = some w) :
    ServedInput o tail (received profile p (m.single w) i) (worked profile p m w i) m (staged profile .ordinary p m) := by
  -- The result for the program that keeps its commands.
  have same (incoming : Host.Output μ lim) :
      keeping p m w i incoming =
      (let a := Runtime.update .ordinary p (m.single w) {incoming with clips := []} [] i m.drive
       ⟨{a.state with model := (a.state.model,incoming.writes.reverse)},a.processed,a.issued,a.errors,a.refused,a.added⟩) := by
    unfold keeping
    rw [Runtime.update_other (p := p) (q := captured p) (calm_fold calm) (calm_fold fun _ _ => rfl) (m.single w) _ _ rfl,
      captured_fold calm]
    rfl
  have go (incoming : Host.Output μ lim) (part : Machine σ μ ε ρ lim × Output μ ε)
      (shape : let work := keeping p m w i incoming
        part.1.state = {m.state with model := work.state.model.1, windows := m.state.windows.insert o {work.state with model := ()}
                                     serial := work.state.host.route.activation.issued} ∧
        part.1.todo = (if !incoming.retry.isEmpty then (o,.retry incoming.retry) :: tail
          else if !work.state.host.queue.items.isEmpty then (o,.pump) :: tail else tail) ∧
        part.1.staged = work.state.model.2.foldr (fun c acc => (o,c) :: acc) m.staged ∧
        part.1.pastes = queuePaste o incoming.reads m.pastes ∧ part.1.changed = (m.changed || !work.processed.isEmpty) ∧
        part.2 = {
          processed := work.processed.map (o,·), events := incoming.events.map (o,·)
          errors := (incoming.errors ++ work.errors).toArray, refused := (incoming.refused ++ work.refused).toArray})
      (rest : part.1.pending = m.pending ∧ part.1.clipboard = m.clipboard ∧ part.1.reopen = m.reopen ∧ part.1.added = m.added ∧
        part.1.pointed = m.pointed ∧ part.1.serializeClipboard = m.serializeClipboard ∧ part.1.drive = m.drive ∧
        part.1.scope = m.scope) :
      ServedInput o tail incoming (Runtime.update .ordinary p (m.single w) {incoming with clips := []} [] i m.drive) m part := by
    rw [same] at shape
    obtain ⟨state,todo,staged,pastes,changed,output⟩ := shape
    obtain ⟨a,b,c,d,e,f,g,h⟩ := rest
    refine ⟨state,?_,staged.trans (tagged ..),pastes,changed,a,b,c,d,e,f,g,h,output⟩
    rw [todo]
    unfold left
    dsimp only
    split
    · rfl
    · split <;> rfl
  unfold staged received worked
  cases profile with
  | none =>
    dsimp only
    unfold serve
    rw [first]
    dsimp only
    rw [there]
    have input : Runtime.receiveInput (captured p) {m.single w with model := (m.state.model,[])} i =
        Runtime.receiveInput p (m.single w) i := by cases i <;> rfl
    have done := fun part => go (Runtime.receiveInput (captured p) {m.single w with model := (m.state.model,[])} i) part
    rw [input] at done
    refine done _ ?_ ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    rw [← input]
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  | some cfg =>
    dsimp only
    unfold Restricted.stage
    rw [first]
    dsimp only
    rw [there]
    exact go (Restricted.cutInput cfg p (m.single w) i) _ ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- An input for a window that has gone is lost, with an error. Nothing else happens. -/
theorem staged_gone (profile : Option Restricted.Profile) (p : Program σ μ ε ρ) {m : Machine σ μ ε ρ lim} {o : Owner}
    {i : HostInput μ ρ} {tail : List (Owner × HostInput μ ρ)} (first : m.todo = (o,i) :: tail)
    (gone : m.state.windows[o]? = none) :
    staged profile .ordinary p m = ({m with todo := tail},{errors := #[.notFound "window continuation"]}) := by
  unfold staged
  cases profile <;> dsimp only <;> first | unfold serve | unfold Restricted.stage
  all_goals rw [first]; dsimp only; rw [gone]

/-- Without an input nothing happens. -/
theorem staged_idle (profile : Option Restricted.Profile) (p : Program σ μ ε ρ) {m : Machine σ μ ε ρ lim}
    (none_ : m.todo = []) : staged profile .ordinary p m = (m,{}) := by
  unfold staged
  cases profile <;> dsimp only <;> first | unfold serve | unfold Restricted.stage
  all_goals rw [none_]

end LeanGtk.Windows.History
