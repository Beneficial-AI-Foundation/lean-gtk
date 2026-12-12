import LeanGtk.Core.Basic
import LeanGtk.Core.Limits
import LeanGtk.Core.Error
import LeanGtk.Core.Lawful
import LeanGtk.Core.Fold
import LeanGtk.Core.Len
import LeanGtk.Core.Scale
import LeanGtk.Core.Color
import LeanGtk.Core.Bytes.Reader
import LeanGtk.Core.Bytes.Writer
import LeanGtk.Core.Bytes.Lemmas
import LeanGtk.Core.Value
import LeanGtk.Core.Storable
import LeanGtk.Core.StorableDerive
import LeanGtk.Graphics.Composite
import LeanGtk.Spec.Correctness.Numbers
import LeanGtk.Spec.Correctness.Compositing
import LeanGtk.Proofs.Correctness.Numbers
import LeanGtk.Proofs.Correctness.Compositing

/-!
# lean-gtk umbrella module

Imports every library module (Plan.md §3.1). The orchestrator maintains this list; tasks
report the lines they need added.
-/
