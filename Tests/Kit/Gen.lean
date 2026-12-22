/-!
# Deterministic generators and shrinking

The random source of the property-testing kit (Plan.md §9, task 0.5): a SplitMix64 generator
(`Tests.Kit.Rng`), generators `Gen α = Rng → α × Rng` with the usual combinators, and
shrinking by halving (`Tests.Kit.Shrink`). Everything here is pure, so a seed fully determines
every generated value.
-/

namespace Tests.Kit

/-- SplitMix64 increment (the "golden gamma"). -/
def goldenGamma : UInt64 := 0x9e3779b97f4a7c15
/-- First SplitMix64 mixing multiplier. -/
def mixMul1 : UInt64 := 0xbf58476d1ce4e5b9
/-- Second SplitMix64 mixing multiplier. -/
def mixMul2 : UInt64 := 0x94d049bb133111eb

/-- The SplitMix64 output function (Stafford's "Mix13"). -/
def mix64 (z : UInt64) : UInt64 :=
  let z := (z ^^^ (z >>> 30)) * mixMul1
  let z := (z ^^^ (z >>> 27)) * mixMul2
  z ^^^ (z >>> 31)

/-- SplitMix64 state. Equal states produce equal streams. -/
structure Rng where
  /-- The 64-bit counter. -/
  state : UInt64
  deriving Repr, BEq, Inhabited

namespace Rng

/-- A generator started from `seed` (the seed is taken modulo 2⁶⁴). -/
def ofSeed (seed : Nat) : Rng := ⟨UInt64.ofNat seed⟩

/-- The next 64-bit output and the advanced state (reference SplitMix64). -/
def next (r : Rng) : UInt64 × Rng :=
  let s := r.state + goldenGamma
  (mix64 s, ⟨s⟩)

/-- Two independent-looking generators: the first is seeded from the next output of `r`
mixed once more, the second is `r` advanced by one step. -/
def split (r : Rng) : Rng × Rng :=
  let (a, r') := r.next
  (⟨mix64 (a ^^^ goldenGamma)⟩, r')

/-- The first `n` outputs from `r` (for tests and debugging). -/
def take (r : Rng) (n : Nat) : List UInt64 :=
  let rec go : Nat → Rng → Array UInt64 → Array UInt64
    | 0, _, acc => acc
    | k + 1, r, acc => let (x, r') := r.next; go k r' (acc.push x)
  (go n r #[]).toList

end Rng

/-- A generator: a pure function from a random state to a value and the next state. -/
def Gen (α : Type) : Type := Rng → α × Rng

namespace Gen

/-- Runs a generator from a seed and drops the final state. -/
def sample {α : Type} (g : Gen α) (seed : Nat) : α := (g (Rng.ofSeed seed)).1

/-- The generator that always returns `a`. -/
def pure {α : Type} (a : α) : Gen α := fun r => (a, r)

/-- Sequencing. -/
def bind {α β : Type} (g : Gen α) (f : α → Gen β) : Gen β := fun r =>
  let (a, r') := g r
  f a r'

instance : Monad Gen where
  pure := Gen.pure
  bind := Gen.bind

/-- A raw 64-bit output. -/
def uint64 : Gen UInt64 := Rng.next

/-- A natural number in `[lo, hi]` (both inclusive; if `hi < lo` the result is `lo`). -/
def natRange (lo hi : Nat) : Gen Nat := fun r =>
  let (x, r') := r.next
  if hi < lo then (lo, r') else (lo + x.toNat % (hi - lo + 1), r')

/-- A natural number in `[0, hi]`. -/
def nat (hi : Nat) : Gen Nat := natRange 0 hi

/-- An integer in `[lo, hi]` (both inclusive; if `hi < lo` the result is `lo`). -/
def intRange (lo hi : Int) : Gen Int := fun r =>
  let (x, r') := r.next
  if hi < lo then (lo, r') else (lo + Int.ofNat (x.toNat % (hi - lo + 1).toNat), r')

/-- An integer in `[-bound, bound]`. -/
def int (bound : Nat) : Gen Int := intRange (-(bound : Int)) bound

/-- A fair coin. -/
def bool : Gen Bool := fun r =>
  let (x, r') := r.next
  (x >>> 63 == 1, r')

/-- Picks one of `g :: gs` uniformly. -/
def oneOf {α : Type} (g : Gen α) (gs : List (Gen α)) : Gen α := fun r =>
  let (i, r') := nat gs.length r
  match i with
  | 0 => g r'
  | i + 1 => (gs.getD i g) r'

/-- Picks a generator with probability proportional to its weight; uses `dflt` when every
weight is zero. -/
def frequency {α : Type} (dflt : Gen α) (xs : List (Nat × Gen α)) : Gen α := fun r =>
  let total := xs.foldl (fun s p => s + p.1) 0
  if total = 0 then dflt r else
    let (k, r') := nat (total - 1) r
    let rec pick : Nat → List (Nat × Gen α) → Gen α
      | _, [] => dflt
      | k, (w, g) :: rest => if k < w then g else pick (k - w) rest
    pick k xs r'

/-- A pair of independent values. -/
def pair {α β : Type} (ga : Gen α) (gb : Gen β) : Gen (α × β) := fun r =>
  let (a, r1) := ga r
  let (b, r2) := gb r1
  ((a, b), r2)

/-- Exactly `n` values (an accumulating loop, so long lists do not use stack). -/
def vector {α : Type} (n : Nat) (g : Gen α) : Gen (List α) := fun r =>
  let rec go : Nat → Rng → Array α → Array α × Rng
    | 0, r, acc => (acc, r)
    | k + 1, r, acc => let (a, r') := g r; go k r' (acc.push a)
  let (xs, r') := go n r #[]
  (xs.toList, r')

/-- A list whose length is uniform in `[0, maxLen]`. -/
def listOf {α : Type} (maxLen : Nat) (g : Gen α) : Gen (List α) := fun r =>
  let (n, r') := nat maxLen r
  vector n g r'

end Gen

/-- Shrinking: `shrink x` lists simpler candidates, most aggressive first. A candidate list
never contains `x` itself, so greedy shrinking with fuel always makes progress. -/
class Shrink (α : Type) where
  /-- Simpler candidates for `x`. -/
  shrink : α → List α

/-- Halving candidates for `n` towards `0`: `0, n - n/2, n - n/4, …, n - 1`. Each is strictly
smaller than `n` and they are pairwise distinct (`n - d` for distinct `d` with `0 < d ≤ n/2`). -/
def shrinkNat (n : Nat) : List Nat :=
  if n = 0 then [] else
    let rec go : Nat → Nat → Array Nat → Array Nat
      | 0, _, acc => acc
      | fuel + 1, d, acc => if d = 0 then acc else go fuel (d / 2) (acc.push (n - d))
    (go 64 (n / 2) #[0]).toList

/-- Halving candidates for an integer towards `0`; a negative value also offers its absolute
value first. -/
def shrinkInt (i : Int) : List Int :=
  if i < 0 then
    let m := i.natAbs
    (m : Int) :: (shrinkNat m).map (fun (k : Nat) => -(k : Int))
  else
    (shrinkNat i.toNat).map (fun (k : Nat) => (k : Int))

/-- `xs` with the `k` elements starting at index `i` removed. -/
def dropChunk {α : Type} (xs : List α) (i k : Nat) : List α := xs.take i ++ xs.drop (i + k)

/-- Shrinks a list: first drop chunks of halving size (all, half, quarter, …, one element),
then shrink one element at a time. -/
def shrinkList {α : Type} (shrinkElem : α → List α) (xs : List α) : List (List α) :=
  let n := xs.length
  let rec sizes : Nat → Nat → Array Nat → Array Nat
    | 0, _, acc => acc
    | fuel + 1, k, acc => if k = 0 then acc else sizes fuel (k / 2) (acc.push k)
  let drops := (sizes 64 n #[]).foldl (fun acc k =>
    (List.range ((n + k - 1) / k)).foldl (fun acc j => acc.push (dropChunk xs (j * k) k)) acc) #[]
  let elems := (List.range n).foldl (fun acc i =>
    match xs[i]? with
    | none => acc
    | some x => (shrinkElem x).foldl (fun acc y => acc.push (xs.set i y)) acc) drops
  elems.toList

instance : Shrink Nat := ⟨shrinkNat⟩
instance : Shrink Int := ⟨shrinkInt⟩
instance : Shrink Bool := ⟨fun b => if b then [false] else []⟩
instance {α : Type} [Shrink α] : Shrink (List α) := ⟨shrinkList Shrink.shrink⟩
instance {α β : Type} [Shrink α] [Shrink β] : Shrink (α × β) :=
  ⟨fun (a, b) => (Shrink.shrink a).map (·, b) ++ (Shrink.shrink b).map (a, ·)⟩

end Tests.Kit
