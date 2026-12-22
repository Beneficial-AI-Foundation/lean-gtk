import LeanGtk
import Tests.Kit.Suite

/-!
# Smoke suite

Checks that the library links into the test runner (task 0.1).
-/

namespace Tests.Smoke

/-- The skeleton's smoke checks. -/
def suite : Suite where
  name := "smoke"
  run := do
    let mut fails := 0
    fails := fails + (← expect "version string" (LeanGtk.versionString == "0.1.0"))
    return fails

end Tests.Smoke
