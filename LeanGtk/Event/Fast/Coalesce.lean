import LeanGtk.Event.Validate

/-! # Per-window pointer motion coalescing (Plan.md §4.6 H-3, H-8, H-9, §8.4)

Run after stream validation within one window and presentation. Only
ordinary hover samples can be redundant. Keep every sample for secure
dwell observation, raw subscriptions, path-sensitive handlers, gestures
and any other consumer requiring intermediate hit tests. This candidate
does not change runtime dispatch.
-/

namespace LeanGtk.Coalesce
open Validator

/-- Callers must choose whether this entire batch admits lossy hover delivery.
Use everySample if any observer needs the path between positions. -/
inductive Mode where
  | everySample
  | hover
  deriving DecidableEq, Repr

/-- A genuine pointer motion, with no authority to synthesize transitions. -/
def move (p : Point) (mods : Modifiers) (time : Option UInt32) : Event :=
  ⟨.pointer ⟨.move,p,mods,time⟩,false⟩

-- Preserve modifier changes and changes between timed and untimed sources.
-- Times are gesture metadata, never evidence for authorization.
private def merge (s : State) : Event → Event → Bool
  | ⟨.pointer ⟨.move,_,m,t⟩,false⟩, ⟨.pointer ⟨.move,_,n,u⟩,false⟩ =>
    s.inside && s.held.isEmpty && m == n && t.isSome == u.isSome
  | _,_ => false

private def loop (s : State) (rev : List Event) : List Event → List Event
  | [] => rev.reverse
  | [a] => (a :: rev).reverse
  | a :: b :: rest =>
    if merge s a b then loop s rev (b :: rest)
    else loop (s.advance a) (a :: rev) (b :: rest)

/-- Keep the last sample of each eligible hover run. The exact mode is
the identity, including synthetic repairs and intermediate movements. -/
def run (mode : Mode) (s : State) (events : List Event) : List Event :=
  match mode with
  | .everySample => events
  | .hover => loop s [] events

/-- Validate before selecting samples. Always carry the validator's final
state into the next batch, including the last coordinate used for repairs. -/
def batch (mode : Mode) (lim : Limits) (s : State) (raw : List RawEvent) : Batch :=
  let b := Validator.run lim s raw
  ⟨b.state,run mode s b.events⟩

/-- Only a genuine move can disappear. This projection retains presses,
releases, keys, scrolls, crossing events, repairs and lifecycle boundaries. -/
def barrier : Event → Bool
  | ⟨.pointer ⟨.move,_,_,_⟩,false⟩ => false
  | _ => true

/-- Position supplied to pointer tracking. Leave and input loss clear
the pointer, scrolling supplies its own position, and keys preserve it. -/
def track (prior : Option Point) (e : Event) : Option Point :=
  if e.raw.resets then none else
  match e.raw with
  | .pointer p => if p.action == .leave then none else some p.position
  | .scroll p => some p.position
  | _ => prior

/-- Every deletion is immediately followed in the input by a genuine
hover replacement in the same modifier and timestamp context. -/
inductive Trace : State → List Event → List Event → Prop where
  | nil (s : State) : Trace s [] []
  | keep {s : State} {e : Event} {xs ys : List Event} :
    Trace (s.advance e) xs ys → Trace s (e :: xs) (e :: ys)
  | skip {s : State} {p q : Point} {m : Modifiers} {t u : Option UInt32} {xs ys : List Event} :
    s.inside → s.held = [] → t.isSome = u.isSome →
    Trace s (move q m u :: xs) ys →
    Trace s (move p m t :: move q m u :: xs) ys

private theorem same (s : State) (xs : List Event) : Trace s xs xs := by
  induction xs generalizing s with
  | nil => exact .nil _
  | cons _ _ ih => exact .keep (ih _)

private theorem skipped (s : State) (a b : Event) (xs ys : List Event)
    (ok : merge s a b) (tail : Trace s (b :: xs) ys) : Trace s (a :: b :: xs) ys := by
  unfold merge at ok
  split at ok
  · simp only [Bool.and_eq_true,List.isEmpty_iff,beq_iff_eq] at ok
    obtain ⟨⟨⟨inside,empty⟩,rfl⟩,clock⟩ := ok
    exact .skip inside empty clock tail
  · contradiction

private theorem loop_trace (s : State) (rev xs : List Event) :
    ∃ ys, loop s rev xs = rev.reverse ++ ys ∧ Trace s xs ys := by
  induction xs generalizing s rev with
  | nil => exact ⟨[],by simp [loop],.nil _⟩
  | cons a xs ih =>
    cases xs with
    | nil => exact ⟨[a],by simp [loop],.keep (.nil _)⟩
    | cons b xs =>
      rw [loop]
      split
      · rename_i h
        obtain ⟨ys,eq,tail⟩ := ih s rev
        exact ⟨ys,eq,skipped s a b xs ys h tail⟩
      · obtain ⟨ys,eq,tail⟩ := ih (s.advance a) (a :: rev)
        exact ⟨a :: ys,by simp [eq],.keep tail⟩

/-- The tail-recursive implementation only omits adjacent eligible moves. -/
theorem trace (mode : Mode) (s : State) (xs : List Event) : Trace s xs (run mode s xs) := by
  cases mode with
  | everySample => exact same _ _
  | hover =>
    obtain ⟨ys,eq,h⟩ := loop_trace s [] xs
    simpa [run,eq] using h

variable {s : State} {xs ys : List Event}

/-- No input is fabricated, duplicated or reordered, so a bounded batch
remains bounded by the original queue capacity. -/
theorem Trace.sublist (h : Trace s xs ys) : ys.Sublist xs := by
  induction h with
  | nil => exact .slnil
  | keep _ ih => exact .cons_cons _ ih
  | skip _ _ _ _ ih => exact .cons _ ih

/-- Preserve the complete ordered subsequence of non-hover input. -/
theorem Trace.order (h : Trace s xs ys) : ys.filter barrier = xs.filter barrier := by
  induction h with
  | nil => rfl
  | keep _ ih => simp only [List.filter_cons,ih]
  | skip _ _ _ _ ih => exact ih

/-- H-9 holds for any initial pointer, including a window with no pointer. -/
theorem Trace.position (h : Trace s xs ys) (p : Option Point) :
    ys.foldl track p = xs.foldl track p := by
  induction h generalizing p with
  | nil => rfl
  | keep _ ih => exact ih _
  | skip _ _ _ _ ih => exact ih p

-- Record the incoming position of each barrier in reverse delivery order.
private def observe (acc : Option Point × List (Event × Option Point)) (e : Event) :
    Option Point × List (Event × Option Point) :=
  (track acc.1 e, if barrier e then (e,acc.1) :: acc.2 else acc.2)

/-- Positions immediately before presses, releases, keys and other
barriers, paired with the original events in delivery order. -/
def checkpoints (p : Option Point) (events : List Event) : List (Event × Option Point) :=
  (events.foldl observe (p,[])).2.reverse

/-- A downstream consumer sees the same pointer at each boundary,
even if the final pointer is later cleared by a leave or reset. -/
theorem Trace.checkpoints_eq (h : Trace s xs ys) (p : Option Point) :
    checkpoints p ys = checkpoints p xs := by
  suffices ∀ acc, ys.foldl observe acc = xs.foldl observe acc by
    rw [checkpoints,checkpoints,this]
  induction h with
  | nil => intro; rfl
  | keep _ ih => exact fun _ => ih _
  | skip _ _ _ _ ih => exact fun acc => ih acc

/-- Preserve the validator's last physical coordinate, buttons and crossing
state independently of the visible pointer, even across synthetic events. -/
theorem Trace.state (h : Trace s xs ys) :
    ys.foldl State.advance s = xs.foldl State.advance s := by
  induction h with
  | nil => rfl
  | keep _ ih => exact ih
  | skip _ _ _ _ ih => exact ih

/-- Coalescing retains all H-3 preconditions and the original exit state. -/
theorem Trace.valid {lim : Limits} {t : State} (h : Trace s xs ys)
    (ok : Valid lim s xs t) : Valid lim s ys t := by
  induction h with
  | nil => exact ok
  | keep _ ih =>
    cases ok with
    | cons range allowed rest => exact .cons range allowed (ih rest)
  | skip _ _ _ _ ih =>
    cases ok with
    | cons _ _ rest =>
      cases rest with
      | cons range allowed tail => exact ih (.cons range allowed tail)

/-- Validity and final stream state for a real raw batch, after all
coordinate clamps, missing releases and lifecycle repairs. -/
theorem batch_valid (mode : Mode) (lim : Limits) (initial : State) (raw : List RawEvent) :
    Valid lim initial (batch mode lim initial raw).events (Validator.run lim initial raw).state :=
  (trace mode initial _).valid (Validator.run_valid lim initial raw)

end LeanGtk.Coalesce
