import LeanGtk.Backend.X11.RandRCaller

/-! # The bounds of an X11 session, also after its end (Plan.md §4.1 S-7, review/PLAN.md §7b)

A session is reached by its own steps while the connection lives. When the connection is lost the loop keeps
the session for the last turns of the application, with a closed client. This file shows that the bounds of
what a session keeps hold in both cases.
-/

namespace LeanGtk.X11.Multi.Ended
open MultiSession Admission

variable {σ μ ε ρ : Type} {lim : Limits} {s t : State σ μ ε ρ lim}

/-- The bounds of one session: its requests, its windows and its tables. -/
structure Small (w : MultiSession.State lim) : Prop where
  /-- Requests that wait, those without an answer, and events that wait for keys. -/
  queues : w.pending ≤ lim.eventQueue ∧ w.awaited ≤ lim.eventQueue ∧ w.postponed ≤ lim.eventQueue
  /-- Bytes of the requests, the windows, and the pixels that wait in the shared memory of all windows. -/
  carried : w.pendingBytes ≤ lim.eventQueue*lim.displayReply ∧ w.slots.length ≤ 2*lim.children ∧
    w.shares.length ≤ w.slots.length ∧ w.sharedPixels ≤ 2*lim.children*(4*(lim.side*lim.side))
  /-- Keys, the answers for the next ones, monitors, and keys of windows against a second opening. -/
  tables : w.keyBytes ≤ lim.displayReply ∧ w.answerBytes ≤ 2*lim.displayReply ∧
    w.monitorBytes ≤ lim.displayReply ∧ w.OneTable ∧ w.remembered ≤ lim.eventQueue
  /-- Segments of shared memory: two for each window. -/
  segments : w.segments.length ≤ 2*w.slots.length

private theorem reached {w : MultiSession.State lim} (path : PacketReachable w) : Small w :=
  ⟨path.queues,path.carried,path.tables,
    Nat.le_trans path.segments (Nat.mul_le_mul_left _ (List.length_filter_le _ _))⟩

-- The end changes only these three parts.
private theorem Small.other {w : MultiSession.State lim} (h : Small w) (client selections drops) :
    Small {w with client,selections,drops} := ⟨h.queues,h.carried,h.tables,h.segments⟩

private def All (s : State σ μ ε ρ lim) : Prop := ∀ w, s.session = some w → Small w

private theorem live (h : RandR.Link.Consistent s) (running : s.halted = false) : All s :=
  fun w found => reached (h running w found).1

private theorem iteration_all {b : Batch σ μ ε ρ lim} {r : ForInStep (Batch σ μ ε ρ lim)}
    (h : RandR.Link.Consistent b.1 ∧ All b.1) (ok : iteration b = .ok r) :
    RandR.Link.Consistent r.value.1 ∧ All r.value.1 := by
  have next := RandR.Link.iteration_consistent h.1 ok
  refine ⟨next,?_⟩
  cases stop : r.value.1.halted with
  | false => exact live next stop
  | true =>
    intro w found
    rcases Afterwards.iteration_ended ok stop with ⟨_,same⟩ | ⟨running,read⟩
    · exact h.2 w (same.symm.trans found)
    · cases read.link with
      | terminal prior packet _ _ gone =>
        have path := (h.1 running _ prior).1
        cases gone.session.symm.trans found
        exact (reached (.step path (RandR.Link.pointed_step packet))).other _ _ _

private theorem relinked (s : State σ μ ε ρ lim) : s.relink.session = s.session := by
  unfold State.relink
  dsimp only
  repeat' split
  all_goals rfl

private theorem completed {b : Batch σ μ ε ρ lim} {out : Output μ ε} (h : All b.1)
    (ok : completeBatch b = .ok (t,out)) : All t := by
  intro w found
  simp only [completeBatch,pure,Except.pure] at ok
  split at ok <;> cases ok
  · rw [relinked] at found
    obtain ⟨v,here,rfl⟩ := Option.map_eq_some_iff.mp found
    exact ⟨(h v here).queues,(h v here).carried,(h v here).tables,(h v here).segments⟩
  · rw [relinked] at found
    exact h w found

/-- After every run of successful steps, from every start: a session keeps its bounds, also when the
connection was lost. -/
theorem run_small {outs : List (Windows.Output μ ε)} (opened : Kept.Opened s) (run : Turns s outs t) :
    ∀ w, t.session = some w → Small w := by
  have none : s.session = none := (Staging.blank opened).2
  have start : RandR.Link.Consistent s := fun _ w found => nomatch none.symm.trans found
  suffices All t from this
  induction run with
  | refl => exact fun w found => nomatch none.symm.trans found
  | @step t u outs i out earlier ok ih =>
    have before := RandR.Link.turns_consistent start earlier
    obtain ⟨a,got,last,loop,done⟩ := step_body ok
    rw [Std.Legacy.Range.forIn_eq_forIn_range'] at loop
    have first : RandR.Link.Consistent a ∧ All a := by
      have next := RandR.Link.before_consistent before (.start got)
      refine ⟨next,?_⟩
      cases stop : a.halted with
      | false => exact live next stop
      | true =>
        intro w found
        obtain ⟨v,c,x,d,here,rfl⟩ := Afterwards.admitted_ended opened earlier got stop w found
        exact (ih v here).other c x d
    refine completed ?_ done
    revert loop
    generalize made : ((a,ByteArray.empty,#[],#[],[],#[]) : Batch σ μ ε ρ lim) = b
    have first : RandR.Link.Consistent b.1 ∧ All b.1 := by rw [← made]; exact first
    clear made
    generalize List.range' _ _ _ = xs
    intro loop
    induction xs generalizing b with
    | nil => cases loop; exact first.2
    | cons x xs more =>
      simp only [List.forIn_cons,bind,Except.bind,pure,Except.pure] at loop
      split at loop <;> try contradiction
      rename_i r e
      have k := iteration_all first e
      cases r with
      | done b => cases loop; exact k.2
      | yield b => exact more _ k loop

end LeanGtk.X11.Multi.Ended
