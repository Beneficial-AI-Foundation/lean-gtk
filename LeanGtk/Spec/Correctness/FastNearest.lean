import LeanGtk.Graphics.Fast.Nearest

/-! # Exact device-centre image sampling (Plan.md §4.3 R-8, §8.4 P-1) -/

namespace LeanGtk.Spec

/-- PRIMARY SPEC
The axis-aligned nearest sampler equals the reference for every transform,
device pixel, image and filter, including transparent padding, singular
transforms and the bilinear fallback (P-1, R-8). -/
def fastNearest : Prop :=
  FastNearest.sampleImageFast = DisplayList.sampleImage

end LeanGtk.Spec
