import LeanGtk.Graphics.Denote

/-! # Exact gradient tables (Plan.md §4.3, §8.4 P-1)

Cache every fixed-point parameter in [0,1], including both endpoints.
A forward cursor drops a stop only when the reference ramp would skip
it at this parameter and every later one. This works even with duplicate
or unsorted stops. Outside the table, sample the original quantized list
without clamping the parameter. Preparation is separate from sampling.
-/

namespace LeanGtk.FastPaint
open Gradient DisplayList

private abbrev Stops := List (Int × Rgba)

private def advance (t : Int) : Stops → Stops
  | (a,c) :: (b,d) :: more =>
    if a < t ∧ b ≤ t then advance t ((b,d) :: more)
    else (a,c) :: (b,d) :: more
  | xs => xs

private theorem advance_eq (t u : Int) (h : t ≤ u) (xs : Stops) :
    ramp16 (advance t xs) u = ramp16 xs u := by
  induction xs using advance.induct t with
  | case1 a c b d more skip ih =>
    rw [advance,Buf.ite_pos skip,ih]
    conv => rhs; rw [ramp16,Buf.ite_neg (by omega),Buf.ite_neg (by omega)]
  | case2 a c b d more stay => rw [advance,Buf.ite_neg stay]
  | case3 xs h => rw [advance.eq_def]; split <;> grind

private structure Builder where
  rest : Stops
  colors : Array Rgba

private def push (b : Builder) (i : Nat) : Builder :=
  let rest := advance i b.rest
  ⟨rest,b.colors.push (ramp16 rest i)⟩

private def Valid (xs : Stops) (i : Nat) (b : Builder) : Prop :=
  b.colors.size = i ∧
  (∀ t : Int, i ≤ t → ramp16 b.rest t = ramp16 xs t) ∧
  ∀ j (hj : j < b.colors.size), b.colors[j] = ramp16 xs j

private theorem valid_push {xs : Stops} {i : Nat} {b : Builder} (h : Valid xs i b) :
    Valid xs (i+1) (push b i) := by
  obtain ⟨size,rest,read⟩ := h
  refine ⟨by simp [push,size],fun t ht => ?_,fun j hj => ?_⟩
  · rw [push,advance_eq i t (by omega),rest _ (by omega)]
  · simp only [push,Array.size_push] at hj ⊢
    by_cases lt : j < b.colors.size
    · rw [Array.getElem_push_lt lt,read _ lt]
    · have eq : j = b.colors.size := by omega
      subst j
      rw [Array.getElem_push_eq,size,advance_eq i i (by omega),rest i (by omega)]

private def build (xs : Stops) (n : Nat) : Builder :=
  Fold.range 0 n ⟨xs,Array.mkEmpty n⟩ push

private theorem valid_build (xs : Stops) (n : Nat) : Valid xs n (build xs n) := by
  apply Fold.range_induction (Valid xs) (Nat.zero_le n)
  · simp [Valid]
  · exact fun _ _ _ _ h => valid_push h

/-- The original quantized stops plus a dense prefix of exact ramp values. -/
structure Table where
  stops : List (Int × Rgba)
  colors : Array Rgba

private def count : Stops → Nat
  | _ :: _ :: _ => 65537
  | _ => 0

/-- Prepare a full unit-interval table in a single forward pass. Empty
and singleton ramps need no storage. Stop positions never size the array. -/
def table (xs : List (Int × Rgba)) : Table :=
  ⟨xs,(build xs (count xs)).colors⟩

/-- At most one entry per 16-bit fraction, plus the endpoint at one. -/
theorem table_size (xs : List (Int × Rgba)) :
    (table xs).colors.size = if xs.length < 2 then 0 else 65537 := by
  unfold table
  rw [(valid_build xs (count xs)).1]
  cases xs with
  | nil => rfl
  | cons x xs => cases xs <;> rfl

/-- Out-of-table parameters use the exact original ramp. In particular
negative positions and values above one need not use the end colours. -/
def Table.lookup (q : Table) (t : Int) : Rgba :=
  if h : 0 ≤ t ∧ t.toNat < q.colors.size then q.colors[t.toNat]'h.2
  else ramp16 q.stops t

/-- All integer parameters preserve the exact fixed-point ramp, including
duplicate stops, reversed sequences and interpolation across either end. -/
theorem lookup_eq (xs : List (Int × Rgba)) (t : Int) :
    (table xs).lookup t = ramp16 xs t := by
  unfold Table.lookup
  split
  · rename_i h
    exact ((valid_build xs (count xs)).2.2 t.toNat h.2).trans
      (congrArg (ramp16 xs) (Int.toNat_of_nonneg h.1))
  · rfl

/-- A reusable paint operation. The map goes from pixel centres directly
to gradient space. Its quantized ramp is shared across samples. -/
inductive Sampler where
  | solid (c : Rgba)
  | gradient (shape : GradientShape) (map : Aff) (ramp : Table)

/-- Compose the inverse transform once and prepare the ramp before sampling. -/
@[noinline] def prepare (t : Aff) : Paint → Sampler
  | .solid c => .solid c
  | .gradient g => .gradient g.shape (t.inv * g.toGrad) (table (quantStops g.stops))

/-- Sample a prepared paint at a device pixel. -/
def Sampler.sample (op : Sampler) (p : Px) : Rgba :=
  match op with
  | .solid c => c
  | .gradient shape map ramp =>
    ramp.lookup (param16 shape (map.apply (pixelCentre p.1 p.2)))

/-- The prepared operation preserves actual display-list sampling for all
affine maps, pixels, solids, and linear or radial gradients. -/
theorem sample_eq (t : Aff) (paint : Paint) (p : Px) :
    (prepare t paint).sample p = samplePaint t p paint := by
  cases paint <;> simp only [prepare,Sampler.sample,samplePaint,lookup_eq,Aff.apply_mul,localPoint]

end LeanGtk.FastPaint
