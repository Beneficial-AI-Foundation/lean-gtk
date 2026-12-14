import LeanGtk.Event.Input

/-! # Runtime queues (Plan.md §3.3, §4.1 S-7, §4.7 V-9)

Both queues use the event count limit for storage. The message budget limits only
the work per frame. A producer must retry a returned item before offering another.
-/

namespace LeanGtk

/-- A FIFO with a checked capacity, in delivery order. -/
structure BoundedQueue (lim : Limits) (α : Type) where
  items : Array α := #[]
  bounded : items.size ≤ lim.eventQueue := by simp

namespace BoundedQueue

variable {lim : Limits} {α : Type}

/-- Append one message, or return it for retry with the queue unchanged. -/
def offer (q : BoundedQueue lim α) (a : α) : BoundedQueue lim α × Option α :=
  if h : q.items.size < lim.eventQueue then
    (⟨q.items.push a, by simpa using Nat.succ_le_of_lt h⟩, none)
  else (q, some a)

/-- Remove up to the requested number of oldest entries. -/
def drain (q : BoundedQueue lim α) (n : Nat) : Array α × BoundedQueue lim α :=
  (q.items.extract 0 n, ⟨q.items.extract n q.items.size, by
    have := q.bounded
    simp only [Array.size_extract]
    omega⟩)

/-- Both raw input batches and message batches retain FIFO order. -/
theorem drain_spec (q : BoundedQueue lim α) (n : Nat) :
    (q.drain n).1.size = min n q.items.size ∧
    (q.drain n).1.toList ++ (q.drain n).2.items.toList = q.items.toList := by
  constructor
  · simp [drain]
  · simp [drain, Array.toList_extract]
    rw [List.take_of_length_le (l := q.items.toList.drop n) (by simp), List.take_append_drop]

/-- Take one frame's messages. The caller folds over the first result in order. -/
def drainFrame (q : BoundedQueue lim α) : Array α × BoundedQueue lim α :=
  q.drain lim.msgsPerFrame

end BoundedQueue

/-- Input awaiting validation in one window. -/
abbrev EventQueue (lim : Limits) := BoundedQueue lim RawEvent

/-- App messages awaiting update, in dispatch order. -/
abbrev MsgQueue (lim : Limits) (μ : Type) := BoundedQueue lim μ

namespace EventQueue

/-- Only pointer motion is replaceable. In particular enter and leave are barriers. -/
def motion : RawEvent → Bool
  | .pointer p => p.action == .move
  | _ => false

/-- Removing an older sample is legal only immediately before another motion.
The later position remains in its original place relative to all other events. -/
def Coalesces (xs ys : List RawEvent) : Prop :=
  ∃ pre a b post, motion a ∧ motion b ∧
    xs = pre ++ a :: b :: post ∧ ys = pre ++ b :: post

/-- Search oldest first for two consecutive motion samples. The accumulator holds
the reversed prefix already scanned. Called only on overflow. -/
def compact (rev : List RawEvent) : List RawEvent → Option (List RawEvent)
  | a :: b :: rest =>
    if motion a && motion b then some (rev.reverse ++ b :: rest)
    else compact (a :: rev) (b :: rest)
  | _ => none

/-- An overflow scan succeeds exactly when some adjacent pair can be merged. -/
theorem compact_spec (rev xs : List RawEvent) :
    match compact rev xs with
    | none => ∀ ys, ¬ Coalesces xs ys
    | some zs => ∃ ys, Coalesces xs ys ∧ zs = rev.reverse ++ ys := by
  induction xs generalizing rev with
  | nil =>
    simp [compact, Coalesces]
  | cons a tail ih =>
    cases tail with
    | nil =>
      simp [compact]
      rintro ys ⟨pre,x,y,post,_,_,h,_⟩
      have := congrArg List.length h
      simp at this
      omega
    | cons b rest =>
      rw [compact]
      by_cases h : (motion a && motion b) = true
      · rw [ite_eq_left h]
        obtain ⟨ha,hb⟩ := Bool.and_eq_true _ _ |>.mp h
        exact ⟨_, ⟨[],a,b,rest,ha,hb,rfl,rfl⟩,rfl⟩
      · rw [ite_eq_right h]
        specialize ih (a :: rev)
        cases he : compact (a :: rev) (b :: rest) with
        | some zs =>
          rw [he] at ih
          obtain ⟨ys, ⟨pre,x,y,post,hx,hy,h₁,h₂⟩, h₃⟩ := ih
          refine ⟨a :: ys, ⟨a :: pre,x,y,post,hx,hy,?_,?_⟩,?_⟩
          · exact congrArg (a :: ·) h₁
          · exact congrArg (a :: ·) h₂
          · simp [h₃]
        | none =>
          rw [he] at ih
          rintro ys ⟨pre,x,y,post,hx,hy,h₁,_⟩
          cases pre with
          | nil =>
            simp at h₁
            obtain ⟨rfl,rfl,_⟩ := h₁
            simp [hx,hy] at h
          | cons c pre =>
            exact ih _ ⟨pre,x,y,post,hx,hy,(List.cons.inj h₁).2,rfl⟩

end EventQueue

open EventQueue

/-- Offer raw input. Only a full queue attempts coalescing, including the incoming
event in the scan. Without a replaceable pair the producer gets the event back. -/
def BoundedQueue.offerRaw {lim : Limits} (q : EventQueue lim) (e : RawEvent) :
    EventQueue lim × Option RawEvent :=
  if h : q.items.size < lim.eventQueue then
    (⟨q.items.push e, by simpa using Nat.succ_le_of_lt h⟩, none)
  else
    match he : compact [] (q.items.toList ++ [e]) with
    | none => (q, some e)
    | some zs => (⟨zs.toArray, by
        have ok := compact_spec [] (q.items.toList ++ [e])
        rw [he] at ok
        obtain ⟨ys, ⟨pre,a,b,post,_,_,hp,rfl⟩,rfl⟩ := ok
        have hl := congrArg List.length hp
        have hq := q.bounded
        simp at hl ⊢
        omega⟩, none)

end LeanGtk
