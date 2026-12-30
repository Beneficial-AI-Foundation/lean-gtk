import LeanGtk.App.LoginTurn.Budget
import LeanGtk.App.EditorHistory

/-! # No host drops a message that waits (Plan.md §4.9 X-6, §4.11 C-5, review/PLAN.md §4b.host)

A message may belong to a view, as the one of a button that a screen reader presses. The host drops it if that view has gone.
Here it is said that this happens in no budget of a program without commands (`Arriving.budget`): a new view is drawn only
when nothing waits, and a view that goes leaves only messages that belong to nobody.

No running code uses this module. -/

namespace LeanGtk

variable {σ μ ε ρ : Type} {lim : Limits}

namespace Host

/-- **An input adds no message whose view has gone.** -/
theorem input_live (p : Program σ μ ε ρ) (model : σ) (cfg : Config μ lim) (s : State μ lim) (i : HostInput μ ρ) :
    ∀ x ∈ (input p model cfg s i).state.queue.items.toList ++ (input p model cfg s i).retry,
      x ∈ s.queue.items.toList ∨ x ∈ i.unread ∨ Commands.live s.route.session x.owner = true := by
  have plain {t : State μ lim} (same : t.queue = s.queue) (xs : List (Pending μ))
      (fine : ∀ x ∈ xs, x ∈ i.unread ∨ Commands.live s.route.session x.owner = true) :
      ∀ x ∈ (offer t xs).state.queue.items.toList ++ (offer t xs).retry,
        x ∈ s.queue.items.toList ∨ x ∈ i.unread ∨ Commands.live s.route.session x.owner = true := by
    intro x mem
    rw [offer_order,same] at mem
    exact (List.mem_append.mp mem).imp id (fine x)
  have loose {α : Type} (f : α → Pending μ) (free : ∀ a, (f a).owner = none) (xs : List α) :
      ∀ x ∈ xs.map f, x ∈ i.unread ∨ Commands.live s.route.session x.owner = true := by
    intro x mem
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp mem
    rw [free a]
    exact .inr rfl
  have none_ {t : State μ lim} (same : t.queue = s.queue) : ∀ x ∈ t.queue.items.toList ++ [],
      x ∈ s.queue.items.toList ∨ x ∈ i.unread ∨ Commands.live s.route.session x.owner = true :=
    fun x mem => .inl (by rw [← same]; simpa using mem)
  cases i with
  | native e => exact plain (t := {s with route := _}) rfl _ (loose _ (fun _ => rfl) _)
  | pasted ticket text => exact plain (t := {s with route := _}) rfl _ (loose _ (fun _ => rfl) _)
  | clock now =>
    obtain ⟨t,xs,same,queue,retry⟩ := clock_offers cfg (p.subscriptions model) s now .grid
    change ∀ x ∈ (clock cfg (p.subscriptions model) s now).state.queue.items.toList ++ (clock cfg (p.subscriptions model) s now).retry,_
    rw [queue,retry]
    exact plain same _ (loose _ (fun _ => rfl) xs)
  | taskDone id msg =>
    refine plain (t := {s with commands := _}) rfl _ fun x mem => .inr ?_
    obtain ⟨m,said,rfl⟩ := List.mem_map.mp mem
    have said := Option.mem_toList.mp said
    unfold Commands.taskDone at said
    cases found : s.commands.jobs.find? (fun j => j.id == id) with
    | none => rfl
    | some job =>
      rw [found] at said
      dsimp only [Option.bind]
      cases own : job.owner with
      | none => rfl
      | some owner =>
        dsimp only at said
        rw [own] at said
        dsimp only [Lifecycle.deliver] at said
        split at said
        · rename_i here; exact beq_iff_eq.mpr here
        · cases said
  | effectDone id response => exact plain (t := {s with commands := _}) rfl _ (loose _ (fun _ => rfl) _)
  | appearance a => exact plain rfl _ (loose _ (fun _ => rfl) _)
  | retry xs => exact plain rfl xs fun x mem => .inl mem
  | acknowledge id => exact none_ (t := {s with commands := _}) rfl
  | pump | scale _ | display _ => exact none_ rfl

end Host

namespace Windows.History
open WindowRoster

/-- Every message that waits in this machine reaches the program: it belongs to no view, or to one that is still there. -/
def Arriving (m : Machine σ μ ε ρ lim) : Prop :=
  ∀ (o : Owner) w, m.state.windows[o]? = some w →
    (∀ x ∈ w.host.queue.items.toList, Commands.live w.host.route.session x.owner = true) ∧
      ∀ y ∈ m.todo, y.1 = o → ∀ x ∈ y.2.unread, Commands.live w.host.route.session x.owner = true

/-- An input keeps the view on the screen and the lifetimes of its parts, also if the profile forbids a cut. -/
theorem received_shows (profile : Option Restricted.Profile) (p : Program σ μ ε ρ) (s : Runtime.State σ μ lim) (i : HostInput μ ρ) :
    Route.Shows (received profile p s i).state.route s.host.route := by
  cases profile with
  | none => exact (Runtime.receiveInput_shows ..).1
  | some cfg =>
    simp only [received,Restricted.cutInput,Restricted.deniedCut?]
    split
    · exact (Runtime.receiveInput_shows ..).1
    rename_i r eq
    split at eq <;> try contradiction
    split at eq <;> try contradiction
    split at eq <;> try contradiction
    cases eq
    exact ⟨rfl,rfl⟩

/-- Neither adds an input a message whose view has gone. -/
theorem received_live (profile : Option Restricted.Profile) (p : Program σ μ ε ρ) (s : Runtime.State σ μ lim) (i : HostInput μ ρ) :
    ∀ x ∈ (received profile p s i).state.queue.items.toList ++ (received profile p s i).retry,
      x ∈ s.host.queue.items.toList ∨ x ∈ i.unread ∨ Commands.live s.host.route.session x.owner = true := by
  have session : s.dispatchHost.route.session = s.host.route.session := (Route.State.arm_shows ..).1.2
  have ordinary : ∀ x ∈ (Runtime.receiveInput p s i).state.queue.items.toList ++ (Runtime.receiveInput p s i).retry,
      x ∈ s.host.queue.items.toList ∨ x ∈ i.unread ∨ Commands.live s.host.route.session x.owner = true := by
    intro x mem
    rcases Host.input_live {p with subscriptions := fun _ => s.subscriptions} s.model s.cfg.host s.dispatchHost (s.heed i) x mem with
      old | new | live
    · exact .inl old
    · unfold Runtime.State.heed at new
      split at new
      · split at new
        · exact .inr (.inl new)
        · split at new
          · exact .inr (.inl new)
          · obtain ⟨_,_,rfl⟩ := List.mem_map.mp new
            exact .inr (.inr rfl)
      · exact .inr (.inl new)
    · exact .inr (.inr (session ▸ live))
  cases profile with
  | none => exact ordinary
  | some cfg =>
    simp only [received,Restricted.cutInput]
    split
    · exact ordinary
    · intro x mem
      dsimp only [Host.enqueueTransactions] at mem
      rw [Host.offer_order] at mem
      rcases List.mem_append.mp mem with old | new
      · exact .inl old
      · obtain ⟨_,_,rfl⟩ := List.mem_map.mp new
        exact .inr (.inr rfl)

/-- The input and its messages. -/
theorem Arriving.staged (profile : Option Restricted.Profile) {p : Program σ μ ε ρ} (calm : ∀ msg m, (p.update msg m).2 = [])
    {m : Machine σ μ ε ρ lim} (h : Arriving m) : Arriving (History.staged profile .ordinary p m).1 := by
  cases todo : m.todo with
  | nil => rw [staged_idle profile p todo]; exact h
  | cons y tail =>
    obtain ⟨o,i⟩ := y
    cases there : m.state.windows[o]? with
    | none =>
      rw [staged_gone profile p todo there]
      exact fun q w here => ⟨(h q w here).1,fun y mem => (h q w here).2 y (by rw [todo]; exact .tail _ mem)⟩
    | some w =>
      have turn := staged_turn profile calm todo there
      have own := h o w there
      have session : (received profile p (m.single w) i).state.route.session = w.host.route.session :=
        (received_shows profile p (m.single w) i).2
      have live := received_live profile p (m.single w) i
      have fine : ∀ x ∈ (received profile p (m.single w) i).state.queue.items.toList ++ (received profile p (m.single w) i).retry,
          Commands.live w.host.route.session x.owner = true := fun x mem =>
        (live x mem).elim (own.1 x) (·.elim (own.2 _ (by rw [todo]; exact .head _) rfl x) id)
      have rest : ∀ x ∈ (Host.drain (received profile p (m.single w) i).state).state.queue.items.toList,
          x ∈ (received profile p (m.single w) i).state.queue.items.toList := fun x mem => by
        rw [← (Host.drain_order _).1]; exact List.mem_append_right _ mem
      intro q v here
      rw [turn.state] at here
      dsimp only at here
      rw [Std.HashMap.getElem?_insert] at here
      have todo' := turn.todo
      split at here
      · rename_i eq
        cases eq_of_beq eq
        cases here
        change (∀ x ∈ (Host.drain (received profile p (m.single w) i).state).state.queue.items.toList,
          Commands.live (received profile p (m.single w) i).state.route.session x.owner = true) ∧
          ∀ y ∈ (History.staged profile .ordinary p m).1.todo, y.1 = o → ∀ x ∈ y.2.unread,
            Commands.live (received profile p (m.single w) i).state.route.session x.owner = true
        rw [session]
        refine ⟨fun x mem => fine x (List.mem_append_left _ (rest x mem)),fun y mem eq x new => ?_⟩
        rw [todo'] at mem
        rcases List.mem_append.mp mem with mem | mem
        · unfold left at mem
          repeat' split at mem
          · cases List.mem_singleton.mp mem; exact fine x (List.mem_append_right _ new)
          · cases List.mem_singleton.mp mem; cases new
          · cases mem
        · exact own.2 y (by rw [todo]; exact .tail _ mem) eq x new
      · rename_i other
        refine ⟨(h q v here).1,fun y mem eq x new => ?_⟩
        rw [todo'] at mem
        rcases List.mem_append.mp mem with mem | mem
        · have : y.1 = o := by
            unfold left at mem
            repeat' split at mem
            all_goals first | (cases List.mem_singleton.mp mem; rfl) | cases mem
          exact absurd (by rw [← this,eq]; exact beq_self_eq_true _) other
        · exact (h q v here).2 y (by rw [todo]; exact .tail _ mem) eq x new

/-- What the publisher does with a window leaves only messages that belong to nobody, if none waited. -/
theorem paint_free (mode : Runtime.Mode μ) (failed changed : Bool) (native : WindowKey → List (Sub μ))
    (x : Slot μ × WindowState μ lim) (h : x.2.host.Free) :
    ∀ y ∈ (paint mode failed changed native x).state.host.queue.items.toList ++ (paint mode failed changed native x).retry,
      y.owner = none := by
  have eq : paint mode failed changed native x =
      if failed then
        let kept := x.2.keepView
        {kept with state.focus := none,state.renewal := .failed,state.host.route.behind := true}
      else if changed || x.2.dirty || x.2.cfg.target.force || x.2.focus.isSome then
        Runtime.publishWindow mode (offeredWindow changed x.2) x.1.window (native x.1.window.key)
      else {state := x.2} := rfl
  rw [eq]
  split
  · exact Host.enqueue_free h x.2.restoredNews
  split
  · exact Runtime.publishWindow_free mode (s := offeredWindow changed x.2) h _ _
  · intro y mem; exact h y (by simpa using mem)

/-- **After a whole budget every message still arrives**, if no command waits. -/
theorem Arriving.budget (profile : Option Restricted.Profile) {p : Program σ μ ε ρ} (calm : ∀ msg m, (p.update msg m).2 = [])
    {m : Machine σ μ ε ρ lim} (h : Arriving m) (kept : m.Kept) (none_ : (History.staged profile .ordinary p m).1.waiting = []) :
    Arriving (proceed profile p m .ordinary).1 := by
  have input := h.staged profile calm
  have kept' : (History.staged profile .ordinary p m).1.Kept := by
    cases profile with
    | none => exact (stage_kept .ordinary p m kept).1
    | some cfg => exact (stage_kept .ordinary p m kept).2 cfg
  rcases proceed_split profile p m none_ with ⟨state,todo,_⟩ | ⟨rest,t,out,same,empty,_,_,busy,state,todo,_⟩
  · intro o w here
    rw [state] at here
    rw [todo]
    exact input o w here
  · have free (o : Owner) (w : WindowState μ lim) (here : t.state.windows[o]? = some w) : w.host.Free := by
      rw [same] at here
      have idle := kept'.idle rest o w here
      intro x mem
      rw [idle] at mem
      cases mem
    have slot : ∀ x ∈ (selection p t).2.2.1.toList, x.2.host.Free := by
      intro x mem
      rcases selection_unused p t x mem with old | ⟨_,_,none_,_⟩
      · exact free _ _ old
      · intro y mem; rw [none_] at mem; cases mem
    have all : ∀ x ∈ (publication profile .ordinary p t out).1.todo, ∀ y ∈ x.2.unread, y.owner = none := by
      intro x mem y new
      rcases (publication_leaves profile .ordinary p t out busy).1 x mem with pump | ⟨z,here,rfl⟩ | ⟨w,here,eq⟩
      · rw [pump] at new; cases new
      · exact paint_free _ _ _ _ z (slot z here) y (List.mem_append_right _ new)
      · rw [eq] at new
        exact Runtime.shutdown_free (free _ w here) y (List.mem_append_right _ new)
    intro o v here
    rw [state] at here
    rw [todo]
    refine ⟨fun x mem => ?_,fun x mem _ y new => by rw [all x mem y new]; rfl⟩
    rcases (published_window profile p t out busy).2 o v here with ⟨z,found,rfl⟩ | ⟨w,old,rfl⟩
    · rw [paint_free _ _ _ _ z (slot z (paintedSlot_mem found).1) x (List.mem_append_left _ mem)]; rfl
    · rw [Runtime.shutdown_free (free _ w old) x (List.mem_append_left _ mem)]; rfl

end Windows.History
end LeanGtk
