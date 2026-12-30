import LeanGtk.App.LoginTurn.Ends

/-! # The new declaration in two runs (Plan.md §4.9 X-6, §4.11 C-5, review/PLAN.md §4b.turn, row 17)

After a turn the program declares its windows again. `Windows.History.selection` says which windows open, close and stay. For two
alike machines with two alike declarations these are the same, also if the declaration or a new window is refused
(`selection_alike`). The general part is for any program. `Related.selection` is for the sign-in program.

No running code uses this module. -/

namespace LeanGtk

namespace Pairs
variable {α β γ δ ε : Type} {r : α → β → Prop} {q : γ → δ → Prop}

/-- One call for each element, for two lists: both lists of calls succeed, or both end with the same first error. -/
theorem mapM {f : α → Except ε γ} {g : β → Except ε δ} (each : ∀ x y, r x y → Both q (f x) (g y)) {xs : List α} {ys : List β}
    (h : Pairs r xs ys) : Both (Pairs q) (xs.mapM f) (ys.mapM g) := by
  induction xs generalizing ys with
  | nil =>
    rcases h.elim with ⟨_,rfl⟩ | ⟨_,_,_,_,no,_⟩
    · exact .ok .nil
    · cases no
  | cons x xs ih =>
    rcases h.elim with ⟨no,_⟩ | ⟨a,b,us,vs,eq,rfl,head,tail⟩
    · cases no
    cases eq
    rw [List.mapM_cons,List.mapM_cons]
    exact (each _ _ head).bind fun _ _ one => (ih tail).bind fun _ _ rest => .ok (.cons one rest)

end Pairs

namespace Windows
open WindowRoster History

variable {σ μ ε ρ : Type} {lim : Limits} {r : μ → μ → Prop} {D : WindowSpec μ → WindowSpec μ → Prop}

/-- A slot in two runs: one window, two alike declarations, two alike states. -/
def SlotAlike (r : μ → μ → Prop) (D : WindowSpec μ → WindowSpec μ → Prop) (x y : Slot μ × WindowState μ lim) : Prop :=
  x.1.owner = y.1.owner ∧ D x.1.window y.1.window ∧ x.2.Alike r y.2

/-- **What the two runs do with their windows** is the same. -/
structure SelectionAlike (r : μ → μ → Prop) (D : WindowSpec μ → WindowSpec μ → Prop)
    (x y : WindowSet μ × Delta μ × Array (Slot μ × WindowState μ lim) × Option Error) : Prop where
  declared : Pairs D x.1.windows y.1.windows
  roster : x.2.1.state = y.2.1.state
  added : x.2.1.added = y.2.1.added
  removed : x.2.1.removed = y.2.1.removed
  /-- Whether no window is left. -/
  count : x.2.1.slots.isEmpty = y.2.1.slots.isEmpty
  slots : Pairs (SlotAlike r D) x.2.2.1.toList y.2.2.1.toList
  failed : x.2.2.2 = y.2.2.2

variable {m n : Machine σ μ ε ρ lim}

/-- The same windows open and close. -/
theorem change_alike (key : ∀ a b, D a b → a.key = b.key) (same : m.Alike r n) {ws vs : WindowSet μ}
    (stored : Pairs D m.state.declared.windows n.state.declared.windows) (declared : Pairs D ws.windows vs.windows)
    (reopen : List WindowKey) :
    let d := change m.state ws reopen
    let e := change n.state vs reopen
    d.state = e.state ∧ d.added = e.added ∧ d.removed = e.removed ∧
      Pairs (fun x y => x.owner = y.owner ∧ D x.window y.window) d.slots e.slots := by
  have stopping : m.state.stopping = n.state.stopping := same.part (·.state.stopping)
  have closing : (fun o : Owner => m.state.stopping || (m.state.windows[o]?.any (·.closing))) =
      fun o => n.state.stopping || (n.state.windows[o]?.any (·.closing)) := by
    funext o
    have at_ := same.window (·.closing) (fun _ _ h => h.part (·.closing)) o
    rw [stopping]
    refine congrArg (n.state.stopping || ·) ?_
    cases x : m.state.windows[o]? <;> cases y : n.state.windows[o]? <;> rw [x,y] at at_
    · cases at_
    · cases at_
    · exact Option.some.inj at_
  have chosen : Pairs D (if m.state.stopping then m.state.declared else ws).windows
      (if n.state.stopping then n.state.declared else vs).windows := by
    rw [← stopping]; split
    · exact stored
    · exact declared
  unfold change
  rw [closing,same.roster,← stopping] at *
  generalize (if m.state.stopping then m.state.declared else ws) = ws at chosen ⊢
  generalize (if m.state.stopping then n.state.declared else vs) = vs at chosen ⊢
  generalize ({close := _,reopen := _} : Changes) = c
  have next := advance_keys n.state.roster c (chosen.map_eq key)
  unfold WindowRoster.reconcile
  dsimp only
  rw [next]
  refine ⟨rfl,rfl,rfl,chosen.filterMap fun a b h => ?_⟩
  rw [key a b h]
  cases (advance n.state.roster vs c).owner? b.key with
  | none => exact .none
  | some o => exact .some ⟨rfl,h⟩

-- The new declaration with a state for each of its windows, or why it is refused.
private def declare (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim) : Result (WindowSet μ × List (Slot μ × WindowState μ lim)) :=
  (if m.changed && !m.state.stopping then p.windows m.state.model lim m.state.cfg.context.scale else .ok m.state.declared) >>= fun ws =>
    ((change m.state ws m.reopen).slots.mapM fun slot =>
      (m.state.windows[slot.owner]?.elim (newborn m.state slot.window.options) .ok).map (slot,·)) >>= fun live => .ok (ws,live)

/-- **The windows after a declaration** (`Windows.decide`, `Windows.arrange`). Two alike machines with two alike declarations open,
close and keep the same windows, with alike states, or both keep the old ones for the same error. -/
theorem selection_alike (refl : ∀ m, r m m) (key : ∀ a b, D a b → a.key = b.key ∧ a.options = b.options) (same : m.Alike r n)
    (p q : Program σ μ ε ρ) (stored : Pairs D m.state.declared.windows n.state.declared.windows)
    (scene : Both (fun a b => Pairs D a.windows b.windows) (p.windows m.state.model lim m.state.cfg.context.scale)
      (q.windows n.state.model lim m.state.cfg.context.scale)) :
    SelectionAlike r D (selection p m) (selection q n) := by
  have key' := fun a b h => (key a b h).1
  have cfg : m.state.cfg = n.state.cfg := same.part (·.state.cfg)
  have stopping : m.state.stopping = n.state.stopping := same.part (·.state.stopping)
  have changed : m.changed = n.changed := same.part (·.changed)
  have reopen : m.reopen = n.reopen := same.part (·.reopen)
  have outdated : m.state.outdated = n.state.outdated := by
    unfold State.outdated
    rw [same.roster]
    refine List.all_congr rfl fun o => ?_
    have at_ := same.window (·.renewal) (fun _ _ h => h.part (·.renewal)) o
    have eq (w : Option (WindowState μ lim)) : w.all (·.renewal == .failed) = (w.map (·.renewal)).all (· == .failed) := by
      cases w <;> rfl
    rw [eq,eq,at_]
  have born (options : WindowOptions) : newborn m.state options = newborn n.state options := by
    unfold newborn
    rw [outdated,cfg,same.global.clock,show m.state.appearance = n.state.appearance from same.part (·.state.appearance)]
  have empty {α β : Type} {q : α → β → Prop} {xs : List α} {ys : List β} (h : Pairs q xs ys) : xs.isEmpty = ys.isEmpty := by
    rw [Bool.eq_iff_iff,List.isEmpty_iff_length_eq_zero,List.isEmpty_iff_length_eq_zero,h.1]
  have one (x y : Slot μ) (h : x.owner = y.owner ∧ D x.window y.window) :
      Both (SlotAlike (lim := lim) r D) ((m.state.windows[x.owner]?.elim (newborn m.state x.window.options) .ok).map (x,·))
        ((n.state.windows[y.owner]?.elim (newborn n.state y.window.options) .ok).map (y,·)) := by
    have at_ := same.windows y.owner
    rw [h.1,(key _ _ h.2).2,born]
    cases a : m.state.windows[y.owner]? <;> cases b : n.state.windows[y.owner]? <;> rw [a,b] at at_
    · dsimp only [Option.elim]
      cases newborn n.state y.window.options with
      | error e => exact .error e
      | ok w => exact .ok ⟨h.1,h.2,.refl refl w⟩
    · cases at_
    · cases at_
    · cases at_ with | some alike => exact .ok ⟨h.1,h.2,alike⟩
  have declaration : Both (fun a b => Pairs D a.windows b.windows)
      (if m.changed && !m.state.stopping then p.windows m.state.model lim m.state.cfg.context.scale else .ok m.state.declared)
      (if n.changed && !n.state.stopping then q.windows n.state.model lim n.state.cfg.context.scale else .ok n.state.declared) := by
    rw [← changed,← stopping,← cfg]
    split
    · exact scene
    · exact .ok stored
  have fold (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim) : selection p m = match declare p m with
      | .ok (ws,live) => (ws,change m.state ws m.reopen,live.toArray,none)
      | .error e => (m.state.declared,change m.state m.state.declared [],
          ((change m.state m.state.declared []).slots.filterMap fun slot => m.state.windows[slot.owner]?.map (slot,·)).toArray,
          some e) := by
    rw [selection_eq]
    unfold declare
    cases m.changed && !m.state.stopping <;> rfl
  have all : Both (fun a b => Pairs D a.1.windows b.1.windows ∧ Pairs (SlotAlike (lim := lim) r D) a.2 b.2)
      (declare p m) (declare q n) := declaration.bind fun ws vs h =>
    (Pairs.mapM one (reopen ▸ (change_alike key' same stored h m.reopen).2.2.2)).bind fun _ _ live => .ok ⟨h,live⟩
  rw [fold,fold]
  revert all
  generalize declare p m = a
  generalize declare q n = b
  intro all
  cases all with
  | @ok a b h =>
    have d := change_alike key' same stored h.1 m.reopen
    dsimp only
    rw [← reopen]
    exact ⟨h.1,d.1,d.2.1,d.2.2.1,empty d.2.2.2,h.2,rfl⟩
  | error e =>
    have d := change_alike key' same stored stored []
    refine ⟨stored,d.1,d.2.1,d.2.2.1,empty d.2.2.2,d.2.2.2.filterMap fun x y h => ?_,rfl⟩
    have at_ := same.windows y.owner
    rw [h.1]
    cases a : m.state.windows[y.owner]? <;> cases b : n.state.windows[y.owner]? <;> rw [a,b] at at_
    · exact .none
    · cases at_
    · cases at_
    · cases at_ with | some alike => exact .some ⟨h.1,h.2,alike⟩

/-! ## What the application hears -/

/-- **`Windows.register`**: the shared timers and frames are the same, and so is the error with their number. -/
theorem registering_alike (global : m.state.global.Alike r n.state.global) (subs : List (Sub μ)) :
    let x := registering m.state subs
    let y := registering n.state subs
    x.1.global.Alike r y.1.global ∧ x.2 = y.2 := by
  have eq (s : State σ μ lim) : registering s subs =
      let now := Host.reconcile s.global.commands.timers s.global.clock.now subs
      ({s with subscriptions := subs,global := {(if Host.animation subs then
            {s.global with frameAnchor := s.global.frameAnchor <|> some s.global.clock.now}
          else {s.global with frameAnchor := none,clock.lastFrame := none}) with commands.timers := now.1}},
        if now.2.isEmpty then [] else [.limitExceeded .eventQueue (lim.eventQueue + now.2.length) lim.eventQueue]) := rfl
  rw [eq,eq]
  dsimp only
  rw [global.commands,global.clock,global.anchor]
  refine ⟨?_,rfl⟩
  split
  · exact global.with_ _ _ _
  · exact global.with_ _ _ _

end Windows

namespace Login
open WindowRoster Windows Windows.History

variable {lim : Limits} {m n : Machine lim}

/-- **The sign-in program declares its windows again.** The same windows open, close and stay in two related machines, whatever the
two checks say, and a refusal has the same error. -/
theorem Related.selection (same : Related m n) (account : String) (c d : String → Outcome) :
    SelectionAlike (Msg.Alike lim) (DeclaredAlike lim) (Windows.History.selection (program account c) m)
      (Windows.History.selection (program account d) n) := by
  refine selection_alike .same (fun a b h => ?_) same.machine _ _ same.declared ?_
  · have key := congrArg (fun x : WindowSpec Msg => (x.key,x.options)) h.rest
    exact ⟨congrArg Prod.fst key,congrArg Prod.snd key⟩
  · have scenes := scene_alike account c d same.shown same.secret
    have scale := congrArg (fun k : Machine lim => k.state.cfg.context.scale) (same.rest m.state.declared)
    rcases Scene.checked_alike lim m.state.cfg.context.scale
        (scenes.map_eq fun a b h => by
          have := congrArg (fun x : WindowSpec Msg => (x.title,x.key,x.options)) h.rest
          exact this)
        (scenes.map_eq fun a b h => by
          rw [← Node.validate_cover (veiled lim) lim a.content.one,← Node.validate_cover (veiled lim) lim b.content.one]
          refine congrArg (Node.validate lim) (Snapshot.one_alike _ ?_)
          rw [← show Node.veil (μ := Msg) lim = Node.cover (veiled lim) from funext Node.veil_cover]
          exact h.content) with ⟨e,left,right⟩ | ⟨a,b,left,right,eq,eq'⟩
    · unfold Program.windows
      rw [left,right]
      exact .error e
    · unfold Program.windows
      rw [left,right]
      refine .ok ?_
      rw [eq,eq']
      exact scenes

end Login
end LeanGtk
