/-!
# `LeanGtk` basics

The root of the verified tree (Plan.md §3.1, layer `Core`): the namespace and the version of
the toolkit. Nothing here performs `IO`.
-/

namespace LeanGtk

/-- The toolkit's version as `(major, minor, patch)`; matches `lakefile.lean`. -/
def version : Nat × Nat × Nat := (0, 1, 0)

/-- The version as a dotted string, e.g. `"0.1.0"`. -/
def versionString : String :=
  s!"{version.1}.{version.2.1}.{version.2.2}"

end LeanGtk
