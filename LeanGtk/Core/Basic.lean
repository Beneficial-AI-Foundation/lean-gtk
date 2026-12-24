/-!
# `LeanGtk` basics

The root of the verified tree (Plan.md §3.1, layer `Core`): the namespace and the version of
the toolkit. Nothing here performs `IO`.
-/

namespace LeanGtk

/-- The toolkit's version as `(major, minor, patch)`; matches `lakefile.lean`. -/
def version : Nat × Nat × Nat := (1, 0, 0)

/-- What follows the version of a preview, e.g. `"rc1"`; empty for a release. -/
def preRelease : String := "rc1"

/-- The version as text, e.g. `"1.0.0"` or `"1.0.0-rc1"`. -/
def versionString : String :=
  s!"{version.1}.{version.2.1}.{version.2.2}" ++
    (if preRelease.isEmpty then "" else "-" ++ preRelease)

end LeanGtk
