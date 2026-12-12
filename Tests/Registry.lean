import Tests.Kit.Suite
import Tests.Smoke

/-!
# Test registry

The list of suites `lake exe tests` runs. The orchestrator maintains this file; tasks report
the lines they need added.
-/

namespace Tests

/-- Every registered suite, in running order. -/
def registry : List Suite := [
  Smoke.suite
]

end Tests
