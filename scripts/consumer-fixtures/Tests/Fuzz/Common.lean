/-! # A module whose name lean-gtk has too (task 23.1)

It shares no definition with lean-gtk's `Tests.Fuzz.Common`, so `Tests.A` compiles only with this
one. -/

namespace Tests.Fuzz.Common

/-- Whose module this is. -/
def owner : String := "consumer"

end Tests.Fuzz.Common
