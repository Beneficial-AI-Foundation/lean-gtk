import LeanGtk.Text.Unicode.Tables.Properties

/-! # Characters that end a line (Plan.md §4.4 T-2, T-4, review/PLAN.md §4b.line)

Only definitions. `Text/Unicode/TableFacts.lean` proves `LineEndsAlone` from the tables. Modules that running code
imports take it as a hypothesis, because that proof imports `Lean`. -/

namespace LeanGtk.Unicode

/-- The character ends a line: one of the four classes of UAX #14 that always do. -/
def LineEnd (c : Char) : Prop := lineBreak c.toNat ∈ ["BK","CR","LF","NL"]

/-- What the tables say about line ends and clusters. -/
structure LineEndsAlone : Prop where
  /-- A line end joins no neighbour, except for LF after CR. -/
  control : ∀ c, LineEnd c → graphemeBreak c.toNat ∈ ["CR","LF","Control"]
  /-- The character that LF may join is a line end itself. -/
  cr : ∀ c, graphemeBreak c.toNat = "CR" → LineEnd c
  /-- What a field of one line puts in the place of a line end is none. -/
  space : ¬LineEnd ' '

end LeanGtk.Unicode
