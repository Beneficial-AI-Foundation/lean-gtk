import LeanGtk.Graphics.Fast.Parallel
import LeanGtk.Tree.Fast.Spans

/-! # Parallel rasterisation (Plan.md §4.12 P-4, §8.4 "cores") -/

namespace LeanGtk.Spec

/-- PRIMARY SPEC. P-4. Rendering a display list in parallel gives exactly
the surface that the sequential reference renderer gives, byte for byte.
This holds for every display list, clip region and surface, including empty
surfaces and noncanonical bytes, for every worker count (zero and one
included), for every grain, and for every partition into horizontal bands. -/
def parallel_sequential : Prop :=
  ∀ (d : DisplayList) (clip : IRegion) (s : Surface),
    (∀ workers grain, Parallel.render workers d clip s grain = render d clip s) ∧
    ∀ heights, Parallel.raster (Parallel.anyBytes d) heights clip s (fun _ _ => trivial) =
      render d clip s

/-- PRIMARY SPEC. P-4. For a painted tree and a premultiplied canvas, the
parallel renderer gives exactly the bytes of the sequential span renderer
that draws the application's frames, for every worker count, grain and
partition into horizontal bands. -/
def parallel_spans : Prop :=
  ∀ (t : PaintedTree) (clip : IRegion) (s : Surface) (hp : s.Premul),
    (∀ workers grain, Parallel.renderPremul workers t.displayList clip s hp grain =
      Spans.renderPremul t clip s hp) ∧
    ∀ heights, Parallel.raster (Parallel.spans t.displayList) heights clip s
      (Parallel.slice_premul hp) = Spans.renderPremul t clip s hp

/-- SECONDARY SPEC. P-4. The same result holds for any renderer that is
pixel-local on a band, whatever condition it puts on its input bytes, when
every group of whole rows of the surface meets that condition. -/
def parallel_painter : Prop :=
  ∀ (d : DisplayList) (good : Surface → Prop) (paint : Parallel.Painter d good)
    (heights : List Nat) (clip : IRegion) (s : Surface)
    (hs : ∀ y n, good (Parallel.slice s y n)),
    Parallel.raster paint heights clip s hs = render d clip s

/-- SECONDARY SPEC. P-4. The number of bands is bounded. A partition has at
most one band more than the list of heights that describes it, and an
automatic partition never has more bands than the requested workers. One
band runs on the calling thread, so there are fewer tasks than bands. -/
def parallel_bounded : Prop :=
  (∀ heights lo hi, (Parallel.bands heights lo hi).length ≤ heights.length + 1) ∧
  ∀ workers grain clip s lo hi, 1 < Parallel.count workers grain clip s →
    (Parallel.bands (Parallel.even (Parallel.count workers grain clip s) clip s) lo hi).length
      ≤ workers

/-- SECONDARY SPEC
S-4. Starting the bands of a parallel frame uses stack for each band. An automatic partition has at most as many
bands as workers, and at most as many as the surface has rows, whatever the number of workers. -/
def parallel_bands_bounded : Prop :=
  ∀ (workers grain : Nat) (clip : IRegion) (s : Surface) (lo hi : Nat),
    1 < Parallel.count workers grain clip s →
    let bands := Parallel.bands (Parallel.even (Parallel.count workers grain clip s) clip s) lo hi
    bands.length ≤ workers ∧ bands.length ≤ s.h

end LeanGtk.Spec
