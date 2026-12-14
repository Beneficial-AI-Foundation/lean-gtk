import LeanGtk.Text.Paragraph

/-!
# Grapheme-safe ellipsis (Plan.md §4.4 T-9)

Keep the source's shaped clusters and their measured advances, including any
pair adjustments. Append an independently shaped U+2026 at the same font size
and fallback chain. Reserve its advance before choosing the longest prefix.
-/

namespace LeanGtk

variable {lim : Limits}

namespace Truncate

/-- Width in logical subpixels of an ordered cluster sequence. -/
abbrev width (xs : List (ShapedCluster lim)) : Nat := LineBreak.width ShapedCluster.advance xs

/-- Tail-recursive count of the longest prefix fitting the remaining budget. -/
def count (xs : List (ShapedCluster lim)) (room taken : Nat) : Nat :=
  match xs with
  | [] => taken
  | x :: tail =>
    let w := x.advance
    if w ≤ room then count tail (room-w) (taken+1) else taken

/-- The scan returns exactly the greatest legal cut index. -/
theorem count_spec (xs : List (ShapedCluster lim)) (room taken : Nat) :
    ∃ k, count xs room taken = taken + k ∧ k ≤ xs.length ∧
      width (xs.take k) ≤ room ∧
      ∀ n, n ≤ xs.length → width (xs.take n) ≤ room → n ≤ k := by
  induction xs generalizing room taken with
  | nil => exact ⟨0,rfl,Nat.le_refl _,Nat.zero_le _,fun _ h _ => h⟩
  | cons x xs ih =>
    rw [count]
    split
    · next h =>
        obtain ⟨k,he,hk,hw,hm⟩ := ih (room-x.advance) (taken+1)
        refine ⟨k+1,by omega,by simpa,?_,?_⟩
        · simp only [List.take_succ_cons,width,LineBreak.width,List.map_cons,List.sum_cons] at hw ⊢
          omega
        · intro n hn hf
          cases n with
          | zero => omega
          | succ n =>
            simp only [List.take_succ_cons,width,LineBreak.width,List.map_cons,List.sum_cons] at hf
            exact Nat.succ_le_succ (hm n (by simpa using hn) (by unfold width LineBreak.width; omega))
    · next h =>
        refine ⟨0,rfl,Nat.zero_le _,Nat.zero_le _,?_⟩
        intro n hn hf
        cases n with
        | zero => exact Nat.le_refl _
        | succ n =>
          simp only [List.take_succ_cons,width,LineBreak.width,List.map_cons,List.sum_cons] at hf
          omega

/-- Failure for a width narrower than the shaped ellipsis. -/
def tooNarrow : Error := .invalidArgument "ellipsis exceeds line width"

/-- Replace an overflowing line's tail with a separately shaped ellipsis. -/
def append (l : TextLine lim) (mark : ShapedRun lim) (limit : Nat)
    (alignment : TextAlignment) : Result (TextLine lim) :=
  if mark.advance ≤ limit then
    let n := count l.clusters (limit - mark.advance) 0
    let clusters := l.clusters.take n ++ mark.clusters
    .ok {l with clusters, x := Paragraph.offset alignment limit (width clusters)}
  else .error tooNarrow

/-- The selected source prefix is maximal for this shaped suffix. -/
theorem append_spec {l out : TextLine lim} {mark : ShapedRun lim} {limit : Nat}
    {alignment : TextAlignment} (h : append l mark limit alignment = .ok out) :
    out.advance ≤ limit ∧ out.start = l.start ∧ out.baseline = l.baseline ∧
    out.x = Paragraph.offset alignment limit out.advance ∧
    ∃ k, k ≤ l.clusters.length ∧ out.clusters = l.clusters.take k ++ mark.clusters ∧
      ∀ n, n ≤ l.clusters.length →
        width (l.clusters.take n) + mark.advance ≤ limit → n ≤ k := by
  unfold append at h
  split at h
  · next hf =>
      obtain ⟨k,he,hk,hw,hm⟩ := count_spec l.clusters (limit-mark.advance) 0
      rw [Nat.zero_add] at he
      rw [he] at h
      cases h
      refine ⟨?_,rfl,rfl,rfl,k,hk,rfl,fun n hn hfit => hm n hn (by omega)⟩
      change width (l.clusters.take k ++ mark.clusters) ≤ limit
      rw [width,LineBreak.width_append]
      change width (l.clusters.take k) + mark.advance ≤ limit
      omega
  · contradiction

end Truncate

/-- Keep a fitting line verbatim. Otherwise shape an ellipsis using the run's
font chain and return a realigned, truncated line at the original baseline. -/
def TextLine.truncate (l : TextLine lim) (r : ShapedRun lim) (width : Len)
    (alignment : TextAlignment := .leading) : Result (TextLine lim) :=
  if width < 0 then .error (.invalidArgument "negative truncation width")
  else if l.advance ≤ width.units.toNat then .ok l
  else match shape r.fonts r.fontSize "…" with
    | .error e => .error e
    | .ok mark => Truncate.append l mark width.units.toNat alignment

/-- Truncate a single shaped line at the given logical width. -/
def ShapedRun.truncate (r : ShapedRun lim) (width : Len)
    (alignment : TextAlignment := .leading) : Result (TextLine lim) :=
  let l : TextLine lim :=
    ⟨0,r.clusters,Paragraph.offset alignment width.units.toNat r.advance,(r.metrics 0).baseline⟩
  l.truncate r width alignment

/-- Every successful truncation fits. The overflowing case preserves the exact
source clusters through a maximal cut and appends the shaped ellipsis. -/
theorem TextLine.truncate_spec {l out : TextLine lim} {r : ShapedRun lim} {w : Len}
    {a : TextAlignment} (h : l.truncate r w a = .ok out) :
    out.width ≤ w ∧ out.start = l.start ∧ out.baseline = l.baseline ∧
      ((l.width ≤ w ∧ out = l) ∨
       (w < l.width ∧ out.x = Paragraph.offset a w.units.toNat out.advance ∧
        ∃ mark k, shape r.fonts r.fontSize "…" = .ok mark ∧ k < l.clusters.length ∧
          out.clusters = l.clusters.take k ++ mark.clusters ∧
          ∀ n, n ≤ l.clusters.length →
            Truncate.width (l.clusters.take n) + mark.advance ≤ w.units.toNat → n ≤ k)) := by
  unfold truncate at h
  split at h
  · contradiction
  · next hw =>
      change ¬w.units < 0 at hw
      split at h
      · next hf =>
          cases h
          have le : l.width ≤ w := by change (l.advance : Int) ≤ w.units; omega
          exact ⟨le,rfl,rfl,.inl ⟨le,rfl⟩⟩
      · next hn =>
          split at h
          · contradiction
          · next mark hm =>
              obtain ⟨hf,hs,hb,hx,k,hk,he,hmax⟩ := Truncate.append_spec h
              refine ⟨?_,hs,hb,.inr ⟨?_,hx,mark,k,hm,?_,he,hmax⟩⟩
              · change (out.advance : Int) ≤ w.units
                omega
              · change w.units < (l.advance : Int)
                omega
              · apply Nat.lt_of_le_of_ne hk
                intro eq
                rw [eq,List.take_length] at he
                unfold advance at hf
                rw [he,LineBreak.width_append] at hf
                unfold advance at hn
                omega

end LeanGtk
