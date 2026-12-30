import LeanGtk.Spec.Correctness.WaylandCursor

/-! # Proofs of `LeanGtk.Spec.Correctness.WaylandCursor` (Plan.md §3.4, §4.10 B-4 to B-6)

`Tracks` ties the state to the history. What single functions do to it stands beside them in
`Backend/Wayland/`.
-/

namespace LeanGtk.Proofs
open Wayland Wayland.Cursor
open Wayland.Wire (Arguments.encoded)

-- The state before an event in the middle of a history.
private theorem run_cut {s t : Cursor.State} {xs ys : List Cursor.Event} {e : Cursor.Event}
    (h : Run s (xs ++ e :: ys) t) : ∃ u, Run s xs u ∧ u.Allows e := by
  generalize eq : xs ++ e :: ys = zs at h
  induction h generalizing ys with
  | refl => simp at eq
  | step run d ok ih =>
    rcases List.eq_nil_or_concat ys with rfl | ⟨zs,z,rfl⟩
    · obtain ⟨a,b⟩ := List.append_singleton_inj.mp eq
      subst a b
      exact ⟨_,run,ok⟩
    · refine ih (ys := zs) ?_
      exact (List.append_singleton_inj.mp (by simpa using eq : (xs ++ e :: zs) ++ [z] = _ ++ [d])).1

-- What the state remembers of the history.
private structure Tracks (xs : List Cursor.Event) (t : Cursor.State) : Prop where
  enter : t.inside.map (·.serial) = lastEnter xs
  sent : t.inside.bind (·.shown) = lastSent xs
  want : t.want = lastReport xs
  device : t.device.map (·.handle) = lastDevice xs
  owned : t.device.isSome → t.manager.isSome
  bound : (∀ m, .bound m ∉ xs) → t.manager = none

private theorem tracks {xs : List Cursor.Event} {t : Cursor.State} (h : Run {} xs t) :
    Tracks xs t := by
  generalize start : ({} : Cursor.State) = s at h
  induction h with
  | refl => subst start; exact ⟨rfl,rfl,rfl,rfl,nofun,fun _ => rfl⟩
  | @step t xs run e ok ih =>
    obtain ⟨a,b,c,d,o,m⟩ := ih
    have free (h : ∀ m, .bound m ∉ xs ++ [e]) : t.manager = none :=
      m fun x k => h x (List.mem_append_left _ k)
    cases e with
    | bound x =>
      refine ⟨?_,?_,?_,?_,fun _ => rfl,fun h => absurd (by simp) (h x)⟩ <;>
        simpa [lastEnter,lastSent,lastReport,lastDevice] using ‹_›
    | unbound =>
      have gone : t.device = none := ok
      refine ⟨?_,?_,?_,?_,fun h => absurd h (by simp [State.after,gone]),fun _ => rfl⟩ <;>
        simpa [lastEnter,lastSent,lastReport,lastDevice] using ‹_›
    | attached x =>
      refine ⟨?_,?_,?_,by simp [State.after,lastDevice],fun _ => ok.1,free⟩ <;>
        simpa [lastEnter,lastSent,lastReport] using ‹_›
    | detached =>
      refine ⟨?_,?_,?_,by simp [State.after,lastDevice],nofun,free⟩ <;>
        simpa [lastEnter,lastSent,lastReport] using ‹_›
    | enter n =>
      refine ⟨by simp [State.after,State.follow,lastEnter],by simp [State.after,State.follow,lastSent],
        ?_,?_,o,free⟩ <;> simpa [lastReport,lastDevice] using ‹_›
    | leave =>
      refine ⟨by simp [State.after,State.follow,lastEnter],by simp [State.after,State.follow,lastSent],
        ?_,?_,o,free⟩ <;> simpa [lastReport,lastDevice] using ‹_›
    | report x =>
      refine ⟨?_,?_,by simp [State.after,State.report,lastReport],?_,o,free⟩ <;>
        simpa [lastEnter,lastSent,lastDevice] using ‹_›
    | sent r =>
      have inside : t.inside.isSome := by
        simp only [State.Allows,State.next] at ok
        split at ok <;> simp_all
      obtain ⟨w,h⟩ := Option.isSome_iff_exists.mp inside
      refine ⟨?_,by simp [State.after,State.sent,lastSent,h],?_,?_,o,free⟩
      · rw [h] at a
        simpa [State.after,State.sent,lastEnter,h] using a
      · simpa [State.after,State.sent,lastReport] using c
      · simpa [State.after,State.sent,lastDevice] using d

/-- The state remembers the last events of the history. -/
theorem wayland_cursor_request : Spec.wayland_cursor_request := by
  intro before after t r run
  obtain ⟨u,run,ok⟩ := run_cut run
  have k := tracks run
  simp only [State.Allows,State.next] at ok
  split at ok <;> try contradiction
  split at ok <;> cases ok
  rename_i d c dev ins new
  refine ⟨?_,k.want,?_,?_⟩
  · simp [← k.enter,ins]
  · simpa [← k.sent,ins] using new
  · simp [← k.device,dev]

private def due (t : Cursor.State) : Nat :=
  match t.inside with
  | some c => if c.shown = some t.want then 0 else 1
  | none => 0

private theorem due_le (t : Cursor.State) : due t ≤ 1 := by
  unfold due; split <;> try split
  all_goals omega

/-- Each enter event and each report makes at most one request due. -/
theorem wayland_cursor_once : Spec.wayland_cursor_once := by
  intro xs t run
  suffices h : (requests xs).length + due t ≤ (enters xs).length + (reports xs).length by omega
  generalize start : ({} : Cursor.State) = s at run
  induction run with
  | refl => subst start; exact Nat.le_refl 0
  | @step t xs run e ok ih =>
    have := due_le (t.after e)
    cases e with
    | enter | report => simp [requests,enters,reports] at *; omega
    | sent r =>
      have now : due t = 1 ∧ due (t.sent r) = 0 := by
        simp only [State.Allows,State.next] at ok
        split at ok <;> try contradiction
        split at ok <;> cases ok
        simp_all [due,State.sent]
      simp [requests,enters,reports,State.after] at *
      omega
    | leave =>
      have : due (t.after .leave) = 0 := rfl
      simp [requests,enters,reports] at *
      omega
    | bound x =>
      have : due (t.after (.bound x)) = due t := rfl
      simp [requests,enters,reports] at *
      omega
    | attached x =>
      have : due (t.after (.attached x)) = due t := rfl
      simp [requests,enters,reports] at *
      omega
    | unbound =>
      have : due (t.after .unbound) = due t := rfl
      simp [requests,enters,reports] at *
      omega
    | detached =>
      have : due (t.after .detached) = due t := rfl
      simp [requests,enters,reports] at *
      omega

/-- A state without a missing request has the reported shape. -/
theorem wayland_cursor_last : Spec.wayland_cursor_last := by
  intro xs t run rest inside device
  have k := tracks run
  rw [← k.enter] at inside
  rw [← k.device] at device
  rw [← k.sent,← k.want]
  unfold State.next at rest
  split at rest
  · split at rest <;> simp_all
  · cases h : t.inside <;> cases g : t.device <;> simp_all

/-- A device needs a manager. -/
theorem wayland_cursor_absent : Spec.wayland_cursor_absent := by
  refine ⟨fun xs t run free => ?_,fun s r m d => ?_⟩
  · have k := tracks run
    have m := k.bound free
    refine ⟨?_,m,?_⟩
    · cases h : requests xs with
      | nil => rfl
      | cons r rs =>
        have mem : r ∈ requests xs := by simp [h]
        obtain ⟨e,he,hr⟩ := List.mem_filterMap.mp mem
        split at hr <;> cases hr
        obtain ⟨before,after,rfl⟩ := List.append_of_mem he
        obtain ⟨u,early,ok⟩ := run_cut run
        have k := tracks early
        have none := k.bound fun m h => free m (List.mem_append_left _ h)
        simp only [State.Allows,State.next] at ok
        split at ok <;> try contradiction
        rename_i dev _
        have := k.owned (by simp [dev])
        simp [none] at this
    · cases h : t.device with
      | none => rfl
      | some => have := k.owned (by simp [h]); simp [m] at this
  · refine ⟨fun no => by simp [State.bind,m,no],fun p => ⟨by simp [State.attach,m],by simp [State.detach,d]⟩,
      ?_,fun u eq => ?_⟩
    · simp [State.unbind,State.detach,d,m,bind,Except.bind,pure,Except.pure]
    · subst eq
      simp [Session.showPointer,State.next,d]

/-- By looking at every shape. -/
theorem wayland_cursor_value : Spec.wayland_cursor_value := by
  refine ⟨fun x v => ?_,fun x y => ?_,fun lim e r bytes ok => (Arguments.encoded ok).2.2⟩
  · unfold lastShape
    split <;> cases x <;> decide
  · cases x <;> cases y <;> first | (intro; rfl) | (intro h; exact absurd h (by decide))

/-- The seat says what each frame means. -/
theorem wayland_cursor_enter : Spec.wayland_cursor_enter := by
  refine ⟨fun s t title app f keymap ok => Session.receive_path ok,fun s al out => ?_⟩
  have : s.cursor.inside = none := by
    unfold Session.Aligned at al
    cases h : s.seat <;> simp_all
  simp [State.next,this]

/-- The manager is let go only without a device. -/
theorem wayland_cursor_closed : Spec.wayland_cursor_closed := by
  refine ⟨fun before after t run => ?_,fun s t ok => (Session.finish_path ok).2,fun s r out ok => ?_⟩
  · obtain ⟨u,run,ok⟩ := run_cut run
    rw [← (tracks run).device,show u.device = none from ok]
    rfl
  · obtain ⟨_,_,_,_,_,gone⟩ := State.unbind_run ok
    exact gone

private theorem answered_run {σ μ ε ρ : Type} {lim : Limits} {u : Session lim}
    {t : Backend.State σ μ ε ρ lim} {out : LeanGtk.Backend.Output μ ε} (h : Backend.Answered u t out) :
    (∃ xs, Run u.cursor xs t.session.cursor ∧ reports xs = Backend.told out) ∧
      (u.Aligned → t.session.Aligned) := by
  obtain ⟨xs,run,rep,_,_,al,_⟩ := h
  exact ⟨⟨xs,run,rep⟩,al⟩

private theorem turn_run {σ μ ε ρ : Type} {lim : Limits} {s t : Backend.State σ μ ε ρ lim}
    {out : LeanGtk.Backend.Output μ ε} (h : Backend.Turn s t out) :
    (∃ xs, Run s.session.cursor xs t.session.cursor ∧ reports xs = Backend.told out) ∧
      (s.session.Aligned → t.session.Aligned) := by
  rcases h with h | ⟨f,b,u,got,h⟩
  · exact answered_run h
  · obtain ⟨⟨xs,run,rep,_⟩,al⟩ := Session.receive_path got
    obtain ⟨⟨ys,run',rep'⟩,al'⟩ := answered_run h
    refine ⟨⟨xs ++ ys,run.trans run',?_⟩,fun a => al' (al a)⟩
    simp_all [reports]

private theorem turn_rests {σ μ ε ρ : Type} {lim : Limits} {s t : Backend.State σ μ ε ρ lim}
    {out : LeanGtk.Backend.Output μ ε} (h : Backend.Turn s t out) (rest : Backend.Rests t out) :
    t.session.cursor.next = none := by
  rcases h with ⟨_,_,_,_,_,_,_,h⟩ | ⟨_,_,_,_,_,_,_,_,_,_,_,h⟩ <;> exact h rest

private theorem extend {σ μ ε ρ : Type} {lim : Limits} {s t u : Backend.State σ μ ε ρ lim}
    {outs : List (LeanGtk.Backend.Output μ ε)} {out : LeanGtk.Backend.Output μ ε}
    (h : (∃ xs, Run s.session.cursor xs t.session.cursor ∧ reports xs = outs.flatMap Backend.told) ∧
      (s.session.Aligned → t.session.Aligned)) (k : Backend.Turn t u out) :
    (∃ xs, Run s.session.cursor xs u.session.cursor ∧
      reports xs = (outs ++ [out]).flatMap Backend.told) ∧
      (s.session.Aligned → u.session.Aligned) := by
  obtain ⟨⟨xs,run,rep⟩,al⟩ := h
  obtain ⟨⟨ys,run',rep'⟩,al'⟩ := turn_run k
  refine ⟨⟨xs ++ ys,run.trans run',?_⟩,fun a => al' (al a)⟩
  simp_all [reports]

/-- Turn by turn. -/
theorem wayland_cursor_loop : Spec.wayland_cursor_loop := by
  refine ⟨fun s t outs turns => ?_,fun s t input bytes result out ok => ?_,fun p cfg mode now _ _ s out ok => ?_⟩
  · induction turns with
    | refl => exact ⟨⟨[],.refl _,rfl⟩,id⟩
    | step _ input ok ih => exact extend ih (Backend.step_turn ok)
    | keymap _ bytes ok ih => exact extend ih (Backend.keymap_turn ok)
    | served _ ok ih => exact extend ih (Backend.served_turn ok)
    | pasted _ result ok ih => exact extend ih (Backend.pasted_turn ok)
    | repeated _ now ok ih => exact extend ih (Backend.repeated_turn ok)
    | denied _ source ok ih => exact extend ih (Backend.denied_turn ok)
  · have h := ok.elim Backend.step_turn fun ok => ok.elim Backend.keymap_turn fun ok =>
      ok.elim Backend.served_turn Backend.pasted_turn
    exact ⟨h,turn_rests h⟩
  · obtain ⟨_,u,new,al,told,xs,run,rep,ent,bnd,al',_⟩ := Backend.start_cursor ok
    rw [new] at run
    exact ⟨told,⟨xs,run,rep.trans told,ent,(wayland_cursor_absent.1 xs _ run bnd).1⟩,al' al⟩

end LeanGtk.Proofs
