import LeanGtk.Core.Basic
import LeanGtk.Core.Limits
import LeanGtk.Core.Error
import LeanGtk.Core.Lawful
import LeanGtk.Core.Fold
import LeanGtk.Core.Len
import LeanGtk.Core.Scale
import LeanGtk.Core.Color
import LeanGtk.Core.Geom
import LeanGtk.Core.Region
import LeanGtk.Core.Affine
import LeanGtk.Core.Bytes.Reader
import LeanGtk.Core.Bytes.Writer
import LeanGtk.Core.Bytes.Lemmas
import LeanGtk.Core.Value
import LeanGtk.Core.Storable
import LeanGtk.Dev.StorableDerive
import LeanGtk.Graphics.Composite
import LeanGtk.Graphics.Surface
import LeanGtk.Graphics.PixelFormat
import LeanGtk.Graphics.Path
import LeanGtk.Graphics.Flatten
import LeanGtk.Graphics.Checksum
import LeanGtk.Graphics.Deflate
import LeanGtk.Graphics.Png.Encode
import LeanGtk.Graphics.Mask
import LeanGtk.Graphics.Coverage
import LeanGtk.Graphics.Stroke
import LeanGtk.Graphics.StrokeLemmas
import LeanGtk.Graphics.Image
import LeanGtk.Graphics.Paint
import LeanGtk.Graphics.Fill
import LeanGtk.Graphics.FillLemmas
import LeanGtk.Graphics.Clip
import LeanGtk.Graphics.Blur
import LeanGtk.Graphics.Inflate
import LeanGtk.Spec.Correctness.Numbers
import LeanGtk.Spec.Correctness.Compositing
import LeanGtk.Spec.Correctness.Geometry
import LeanGtk.Spec.Correctness.Affine
import LeanGtk.Spec.Correctness.Surface
import LeanGtk.Spec.Correctness.Flatten
import LeanGtk.Spec.Correctness.CoverageSpec
import LeanGtk.Spec.Correctness.Sampling
import LeanGtk.Spec.Stability.Stroke
import LeanGtk.Spec.Correctness.Fill
import LeanGtk.Spec.Correctness.Blur
import LeanGtk.Spec.Stability.Inflate
import LeanGtk.Proofs.Correctness.Numbers
import LeanGtk.Proofs.Correctness.Compositing
import LeanGtk.Proofs.Correctness.Geometry
import LeanGtk.Proofs.Correctness.Affine
import LeanGtk.Proofs.Correctness.Surface
import LeanGtk.Proofs.Correctness.Flatten
import LeanGtk.Proofs.Correctness.CoverageSpec
import LeanGtk.Proofs.Correctness.Sampling
import LeanGtk.Proofs.Stability.Stroke
import LeanGtk.Proofs.Correctness.Fill
import LeanGtk.Proofs.Correctness.Blur
import LeanGtk.Proofs.Stability.Inflate
import LeanGtk.Text.Unicode.Utf8
import LeanGtk.Graphics.Png.Chunks
import LeanGtk.Graphics.Png.Pixels
import LeanGtk.Graphics.DisplayList
import LeanGtk.Graphics.Denote
import LeanGtk.Spec.Correctness.Denotation
import LeanGtk.Proofs.Correctness.Denotation
import LeanGtk.Spec.Stability.Utf8
import LeanGtk.Proofs.Stability.Utf8

/-!
# lean-gtk umbrella module

Imports every library module (Plan.md §3.1). The orchestrator maintains this list; tasks
report the lines they need added.
-/
