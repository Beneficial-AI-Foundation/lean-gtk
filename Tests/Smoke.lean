import LeanGtk
import Tests.Kit.Suite

/-!
# Smoke suite

Checks that the library links into the test runner (task 0.1), and that its version is the one of
the package and of the changelog (task 21.6).
-/

namespace Tests.Smoke

/-- The skeleton's smoke checks. -/
def suite : Suite where
  name := "smoke"
  run := do
    let mut fails := 0
    let v := LeanGtk.versionString
    let has := fun (file text : String) => return ((← IO.FS.readFile file).splitOn text).length == 2
    fails := fails + (← expect "version in lakefile.lean" (← has "lakefile.lean" s!"version := v!\"{v}\""))
    fails := fails + (← expect "version in CHANGELOG.md" (← has "CHANGELOG.md" s!"\n## {v} "))
    return fails

end Tests.Smoke
