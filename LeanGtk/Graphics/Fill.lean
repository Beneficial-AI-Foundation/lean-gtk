import LeanGtk.Graphics.Coverage

/-!
# The scanline filler (Plan.md §3.5, §4.3 R-7, §4.1 S-6; task 2.3)

The reference rasterizer: fill the polygon edges of `Graphics/Flatten.lean` (device subpixel
units, 256 per pixel) with a fill rule into a coverage `Mask` over the edges' bounding box
(in whole pixels) intersected with the clip rectangle.

For each pixel row the edges starting above the row's bottom are activated (the edges are
sorted by their top `y0`), the ones that ended above the row's top are dropped, and on each of
the `S = cfg.samples` sample lines (`Coverage.sampleY`) the crossings of the active edges
(half-open, `Edge.xAt`, rounded down to a subpixel) are sorted and swept left to right: the
span between two consecutive crossings is added to a difference accumulator when the running
winding number is inside the rule. A prefix sum over the accumulator gives each pixel its
total inside length over the `S` lines, turned into a byte by `covByte`.

* **R-7** (`FillLemmas.fill_eq_spec`): every pixel of `fill` is `Coverage.spec`.
* **S-6** (`fillCounted_steps_le`): the counted twin `fillCounted` does at most
  `h · (S · E + w + 1)` steps (`E` edges, `w × h` mask), and its mask is `fill`.

## Ported from safe-pdf

From `SafePdf/Core/Raster/Fill.lean` §5 at commit `c5e694d63eff613103037b9c273ecb072ad8a8ba`
(MIT, same organisation): `addSpan`, `crossings`, `sweep`, `sampleLoop`, `pushRow`
(+ `pushRow_size`), `activate` (+ `activate_inv`), `RState`, `rowStep` (+ `rowStep_inv`),
`rowLoop` (+ `rowLoop_inv`), `floorSub`, `ceilSub`, `edgeBBox`, `maskRect` (+ `maskRect_le`),
`fillEdgesCountedSpec` (here `fillCounted`) and `fillEdgesSpec` (here `fill`) with
`fillEdgesSpec_size` (here the `size_eq` field of the mask) and
`fillEdgesCountedSpec_steps_le` (here `fillCounted_steps_le`). Adaptations: `inside`,
`Config.samples`, `Edge.xAt`, `covByte` and `Mask` are reused from `Graphics/Coverage.lean`
and `Graphics/Mask.lean`; the fold steps of `crossings` and `sweep` are named definitions
(`crossStep`, `sweepStep`) and `maskRect` reads the box by projections (no tuple pattern),
which changes nothing computed; the bounding box sentinel is `defaultCoordLimit`.

safe-pdf's §6 (the fast rasterizer: bucketed crossings, sparse accumulation, 64-bit paths) is
**not** ported here; it is a performance task for later, to be proved equal to this filler.
-/

namespace LeanGtk

namespace Raster

/-- Add the span `[xa, xb)` (subpixel units, relative to the mask's left edge, clamped to
`[0, 256·w]`) to the difference accumulator `acc` (size `w + 2`): after a prefix sum, pixel
`i` receives the length of `[xa, xb) ∩ [256·i, 256·(i+1))`. -/
def addSpan (acc : Array Int) (w : Nat) (xa xb : Int) : Array Int :=
  let lim : Int := (w : Int) * subUnit
  let a := max 0 (min lim xa)
  let b := max 0 (min lim xb)
  if a < b then
    let ia := (a / subUnit).toNat
    let fa := a % subUnit
    let ib := (b / subUnit).toNat
    let fb := b % subUnit
    if ia = ib then
      (acc.modify ia (· + (b - a))).modify (ia + 1) (· - (b - a))
    else
      (((acc.modify ia (· + (subUnit - fa))).modify (ia + 1) (· + fa)).modify ib
        (· + (fb - subUnit))).modify (ib + 1) (· - fb)
  else acc

/-- One step of `crossings`: record the crossing `(x, winding)` of `e` with line `ys`, if
any (half-open: `y0 ≤ ys < y1`). -/
def crossStep (ys : Int) (cs : Array (Int × Int)) (e : Edge) : Array (Int × Int) :=
  if e.y0 ≤ ys ∧ ys < e.y1 then cs.push (e.xAt ys, e.wind) else cs

/-- Crossings `(x, winding)` of the active edges with the sample row `ys`, sorted by `x`. -/
def crossings (act : Array Edge) (ys : Int) : Array (Int × Int) :=
  (act.foldl (crossStep ys) #[]).mergeSort (fun a b => a.1 ≤ b.1)

/-- One step of `sweep`: state (running winding, previous crossing, accumulator); the span
from the previous crossing to `c` is added when the running winding is inside. -/
def sweepStep (rule : FillRule) (w : Nat) (bx : Int) (st : Int × Int × Array Int)
    (c : Int × Int) : Int × Int × Array Int :=
  let acc := if inside rule st.1 then addSpan st.2.2 w (st.2.1 - bx) (c.1 - bx) else st.2.2
  (st.1 + c.2, c.1, acc)

/-- Sweep sorted crossings left to right, adding the inside spans to `acc`. `bx` is the
mask's left edge in subpixel units. -/
def sweep (rule : FillRule) (w : Nat) (bx : Int) (cs : Array (Int × Int)) (acc : Array Int) :
    Array Int :=
  (cs.foldl (sweepStep rule w bx) (0, 0, acc)).2.2

/-- Accumulate the `fuel` sample rows `j, j+1, …` of the pixel row starting at `top`. -/
def sampleLoop (rule : FillRule) (S w : Nat) (bx top : Int) (act : Array Edge) :
    (fuel j : Nat) → Array Int → Array Int
  | 0, _, acc => acc
  | fuel + 1, j, acc =>
    let ys := top + ((2 * (j : Int) + 1) * (subUnit / 2)) / (S : Int)
    sampleLoop rule S w bx top act fuel (j + 1) (sweep rule w bx (crossings act ys) acc)

/-- Prefix-sum the accumulator into `fuel` coverage bytes appended to `out`. -/
def pushRow (acc : Array Int) (S : Nat) : (fuel i : Nat) → Int → ByteArray → ByteArray
  | 0, _, _, out => out
  | fuel + 1, i, cum, out =>
    let c := cum + acc.getD i 0
    pushRow acc S fuel (i + 1) c (out.push (covByte S c))

/-- `pushRow` appends exactly `fuel` bytes. -/
theorem pushRow_size (acc : Array Int) (S : Nat) : ∀ fuel i cum out,
    (pushRow acc S fuel i cum out).size = out.size + fuel
  | 0, _, _, _ => by simp [pushRow]
  | fuel + 1, i, cum, out => by
    simp only [pushRow]
    rw [pushRow_size acc S fuel, ByteArray.size_push]; omega

/-- Move the edges starting above `bot` (sorted by `y0`) from `es[idx …]` to `act`. -/
def activate (es : Array Edge) (bot : Int) : (fuel idx : Nat) → Array Edge → Nat × Array Edge
  | 0, idx, act => (idx, act)
  | fuel + 1, idx, act =>
    match es[idx]? with
    | some e => if e.y0 < bot then activate es bot fuel (idx + 1) (act.push e) else (idx, act)
    | none => (idx, act)

/-- `activate` keeps the active list within the consumed edges, and the index within `es`. -/
theorem activate_inv (es : Array Edge) (bot : Int) : ∀ fuel idx act,
    act.size ≤ idx → idx ≤ es.size →
      (activate es bot fuel idx act).2.size ≤ (activate es bot fuel idx act).1 ∧
        (activate es bot fuel idx act).1 ≤ es.size
  | 0, idx, act, h1, h2 => by simp [activate]; omega
  | fuel + 1, idx, act, h1, h2 => by
    simp only [activate]
    split
    · rename_i e he
      have hlt : idx < es.size := by
        rcases Nat.lt_or_ge idx es.size with h | h
        · exact h
        · rw [Array.getElem?_eq_none h] at he; cases he
      split
      · exact activate_inv es bot fuel (idx + 1) (act.push e) (by simp; omega) (by omega)
      · exact ⟨h1, h2⟩
    · exact ⟨h1, h2⟩

/-- Rasterizer state across pixel rows. -/
structure RState where
  /-- Next edge (in `y0` order) not yet activated. -/
  idx : Nat := 0
  /-- Active edges. -/
  active : Array Edge := #[]
  /-- Coverage bytes so far. -/
  out : ByteArray := ByteArray.empty
  /-- Counted work (S-6 cost model: `S · |active| + w + 1` per row). -/
  steps : Nat := 0
  deriving Inhabited

/-- Rasterize one pixel row `r` (absolute device row). -/
def rowStep (rule : FillRule) (es : Array Edge) (S w : Nat) (bx : Int) (r : Int) (st : RState) :
    RState :=
  let top := r * subUnit
  let ev := activate es (top + subUnit) es.size st.idx st.active
  let act := ev.2.filter (fun e => top < e.y1)
  let acc := sampleLoop rule S w bx top act S 0 (Array.replicate (w + 2) 0)
  { idx := ev.1, active := act, out := pushRow acc S w 0 0 st.out,
    steps := st.steps + (S * act.size + w + 1) }

/-- Rasterize `fuel` pixel rows starting at row `r`. -/
def rowLoop (rule : FillRule) (es : Array Edge) (S w : Nat) (bx : Int) :
    (fuel : Nat) → Int → RState → RState
  | 0, _, st => st
  | fuel + 1, r, st => rowLoop rule es S w bx fuel (r + 1) (rowStep rule es S w bx r st)

/-- One row keeps the activation invariant, appends `w` bytes and counts at most
`S · E + w + 1` steps. -/
theorem rowStep_inv (rule : FillRule) (es : Array Edge) (S w : Nat) (bx r : Int)
    (st : RState) (h1 : st.active.size ≤ st.idx) (h2 : st.idx ≤ es.size) :
    (rowStep rule es S w bx r st).active.size ≤ (rowStep rule es S w bx r st).idx ∧
      (rowStep rule es S w bx r st).idx ≤ es.size ∧
      (rowStep rule es S w bx r st).out.size = st.out.size + w ∧
      (rowStep rule es S w bx r st).steps ≤ st.steps + (S * es.size + w + 1) := by
  have ha := activate_inv es (r * subUnit + subUnit) es.size st.idx st.active h1 h2
  simp only [rowStep]
  generalize activate es (r * subUnit + subUnit) es.size st.idx st.active = ev at ha
  have hf := Array.size_filter_le (p := fun e => decide (r * subUnit < e.y1)) (xs := ev.2)
  refine ⟨by omega, ha.2, pushRow_size _ _ _ _ _ _, ?_⟩
  have : S * (ev.2.filter (fun e => decide (r * subUnit < e.y1))).size ≤ S * es.size :=
    Nat.mul_le_mul_left _ (by omega)
  omega

/-- **Row-loop invariant and S-6 work bound.** Starting from a state whose active list is no
longer than the number of edges consumed, after `fuel` rows: the active list stays within the
`E = es.size` edges, the output grew by exactly `fuel · w` bytes, and the counted work grew
by at most `fuel · (S · E + w + 1)`. -/
theorem rowLoop_inv (rule : FillRule) (es : Array Edge) (S w : Nat) (bx : Int) :
    ∀ (fuel : Nat) (r : Int) (st : RState), st.active.size ≤ st.idx → st.idx ≤ es.size →
      (rowLoop rule es S w bx fuel r st).active.size ≤ es.size ∧
      (rowLoop rule es S w bx fuel r st).out.size = st.out.size + fuel * w ∧
      (rowLoop rule es S w bx fuel r st).steps ≤ st.steps + fuel * (S * es.size + w + 1)
  | 0, _, st, h1, h2 => by simp [rowLoop]; omega
  | fuel + 1, r, st, h1, h2 => by
    simp only [rowLoop]
    have hs := rowStep_inv rule es S w bx r st h1 h2
    have ih := rowLoop_inv rule es S w bx fuel (r + 1) (rowStep rule es S w bx r st) hs.1 hs.2.1
    refine ⟨ih.1, ?_, ?_⟩
    · rw [ih.2.1, hs.2.2.1, Nat.succ_mul]; omega
    · have := ih.2.2; rw [Nat.succ_mul]; omega

/-- From the initial state, `rowLoop` writes exactly `w · fuel` bytes. -/
theorem rowLoop_out_size (rule : FillRule) (es : Array Edge) (S w : Nat) (bx : Int)
    (fuel : Nat) (r : Int) : (rowLoop rule es S w bx fuel r {}).out.size = w * fuel := by
  have := (rowLoop_inv rule es S w bx fuel r {} (by simp) (by simp)).2.1
  rw [this, Nat.mul_comm]; exact Nat.zero_add _

/-- `⌊a / 256⌋`. -/
def floorSub (a : Int) : Int := a / subUnit

/-- `⌈a / 256⌉`. -/
def ceilSub (a : Int) : Int := (a + subUnit - 1) / subUnit

/-- The box of `es[i …]` widened from `(a, b, c, d)` (four accumulators, no tuple per edge). -/
def edgeBBox.go (es : Array Edge) : (fuel i : Nat) → (a b c d : Int) → Int × Int × Int × Int
  | 0, _, a, b, c, d => (a, b, c, d)
  | fuel + 1, i, a, b, c, d =>
    if h : i < es.size then
      let e := es[i]
      go es fuel (i + 1) (min a (min e.x0 e.x1)) (min b e.y0) (max c (max e.x0 e.x1))
        (max d e.y1)
    else (a, b, c, d)

/-- Bounding box of the edges in subpixel units `(minx, miny, maxx, maxy)`. The start value
uses `defaultCoordLimit` only as a sentinel: for edges beyond it the box is a superset, which
`maskRect` then cuts to the clip. -/
def edgeBBox (es : Array Edge) : Int × Int × Int × Int :=
  edgeBBox.go es es.size 0 (defaultCoordLimit : Int) (defaultCoordLimit : Int)
    (-(defaultCoordLimit : Int)) (-(defaultCoordLimit : Int))

/-- The mask rectangle: bounding box of the edges (in whole pixels) ∩ `clip`, as
`(x0, y0, w, h)`. -/
def maskRect (es : Array Edge) (clip : IRect) : Int × Int × Nat × Nat :=
  let bb := edgeBBox es
  let px0 := max clip.x0 (floorSub bb.1)
  let py0 := max clip.y0 (floorSub bb.2.1)
  let px1 := min clip.x1 (ceilSub bb.2.2.1)
  let py1 := min clip.y1 (ceilSub bb.2.2.2)
  (px0, py0, (px1 - px0).toNat, (py1 - py0).toNat)

/-- The mask is never wider or taller than the clip window. -/
theorem maskRect_le (es : Array Edge) (clip : IRect) :
    ((maskRect es clip).2.2.1 : Int) ≤ max 0 (clip.x1 - clip.x0) ∧
      ((maskRect es clip).2.2.2 : Int) ≤ max 0 (clip.y1 - clip.y0) := by
  simp only [maskRect]
  constructor <;> omega

/-- The edges sorted by their top `y0` (the order `activate` consumes them in). -/
def sortEdges (edges : Array Edge) : Array Edge := edges.mergeSort (fun a b => a.y0 ≤ b.y0)

/-- **The scanline filler with its counted work** (safe-pdf's reference rasterizer
`fillEdgesCountedSpec`): fill the polygon `edges` with `rule` into a coverage mask over
(bounding box ∩ `clip`), and the number of counted steps (S-6 cost model). -/
def fillCounted (edges : Array Edge) (rule : FillRule) (clip : IRect) (cfg : Config := {}) :
    Mask × Nat :=
  let es := sortEdges edges
  let S := cfg.samples
  let rc := maskRect es clip
  let st := rowLoop rule es S rc.2.2.1 (rc.1 * subUnit) rc.2.2.2 rc.2.1 {}
  (⟨rc.1, rc.2.1, rc.2.2.1, rc.2.2.2, st.out,
    rowLoop_out_size rule es S rc.2.2.1 (rc.1 * subUnit) rc.2.2.2 rc.2.1⟩, st.steps)

/-- **The scanline filler** (safe-pdf's `fillEdgesSpec`): the coverage mask of the polygon
`edges` under `rule`, clipped to `clip`. Equal to `Coverage.spec` at every pixel
(`FillLemmas.fill_eq_spec`, R-7). -/
def fill (edges : Array Edge) (rule : FillRule) (clip : IRect) (cfg : Config := {}) : Mask :=
  (fillCounted edges rule clip cfg).1

/-- The counted twin computes the same mask. -/
theorem fillCounted_fst (edges : Array Edge) (rule : FillRule) (clip : IRect) (cfg : Config) :
    (fillCounted edges rule clip cfg).1 = fill edges rule clip cfg := rfl

/-- **S-6 work bound for the filler**: at most `h · (S · E + w + 1)` counted steps for a
`w × h` mask, `S = cfg.samples` sample lines per pixel row and `E` edges. -/
theorem fillCounted_steps_le (edges : Array Edge) (rule : FillRule) (clip : IRect)
    (cfg : Config) :
    (fillCounted edges rule clip cfg).2 ≤
      (fillCounted edges rule clip cfg).1.h *
        (cfg.samples * edges.size + (fillCounted edges rule clip cfg).1.w + 1) := by
  simp only [fillCounted]
  have := (rowLoop_inv rule (sortEdges edges) cfg.samples
    (maskRect (sortEdges edges) clip).2.2.1
    ((maskRect (sortEdges edges) clip).1 * subUnit)
    (maskRect (sortEdges edges) clip).2.2.2
    (maskRect (sortEdges edges) clip).2.1 {}
    (by simp) (by simp)).2.2
  simp only [sortEdges, Array.size_mergeSort] at this
  simpa [sortEdges] using this

/-- The filler's mask is never wider or taller than the clip. -/
theorem fill_dims_le (edges : Array Edge) (rule : FillRule) (clip : IRect) (cfg : Config) :
    ((fill edges rule clip cfg).w : Int) ≤ max 0 (clip.x1 - clip.x0) ∧
      ((fill edges rule clip cfg).h : Int) ≤ max 0 (clip.y1 - clip.y0) :=
  maskRect_le _ clip

end Raster

end LeanGtk
