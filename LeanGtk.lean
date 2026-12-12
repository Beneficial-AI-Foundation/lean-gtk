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
import LeanGtk.Spec.Correctness.Numbers
import LeanGtk.Spec.Correctness.Compositing
import LeanGtk.Spec.Correctness.Geometry
import LeanGtk.Spec.Correctness.Affine
import LeanGtk.Spec.Correctness.Surface
import LeanGtk.Spec.Correctness.Flatten
import LeanGtk.Proofs.Correctness.Numbers
import LeanGtk.Proofs.Correctness.Compositing
import LeanGtk.Proofs.Correctness.Geometry
import LeanGtk.Proofs.Correctness.Affine
import LeanGtk.Proofs.Correctness.Surface
import LeanGtk.Proofs.Correctness.Flatten

/-!
# lean-gtk umbrella module

Imports every library module (Plan.md §3.1). The orchestrator maintains this list; tasks
report the lines they need added.
-/
