import LeanGtk.Text.Unicode.Tables.Properties

/-! # Characters that end a line (Plan.md §4.4 T-2, T-4, review/PLAN.md §4b.line)

Only definitions. `Text/Unicode/TableFacts.lean` proves `LineEndsAlone` from the tables. That proof imports `Lean`,
so the modules that running code imports do not use it. Their theorems take the fact as an instance argument, and
`LeanGtk/Proofs` gives it. -/

namespace LeanGtk.Unicode

/-- The character ends a line: one of the four classes of UAX #14 that always do. -/
def LineEnd (c : Char) : Prop := lineBreak c.toNat ∈ ["BK","CR","LF","NL"]

/-- What the tables say about line ends and clusters. -/
class LineEndsAlone : Prop where
  /-- A line end joins no neighbour, except for LF after CR. -/
  control : ∀ c, LineEnd c → graphemeBreak c.toNat ∈ ["CR","LF","Control"]
  /-- The character that LF may join is a line end itself. -/
  cr : ∀ c, graphemeBreak c.toNat = "CR" → LineEnd c
  /-- There are seven line ends. -/
  only : ∀ c, LineEnd c → c.toNat ∈ [10,11,12,13,0x85,0x2028,0x2029]

end LeanGtk.Unicode
