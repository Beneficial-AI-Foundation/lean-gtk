import LeanGtk.Text.Unicode.Tables.Properties

/-!
# Unicode 17 default line breaks (Plan.md §4.4 T-4, §7 phase 11)

[UAX #14, revision 55, §6](https://www.unicode.org/reports/tr14/tr14-55.html#Algorithm).
Apply the ordered default rules to scalar positions before any tailoring
to extended grapheme boundaries. Use the pinned property tables. No locale
dictionary, hyphenation or normalization is involved.

A sliding window delays each boundary by two significant lookahead symbols.
Combining sequences, runs of spaces, numeric suffixes and RI parity take
constant state, including across arbitrarily long inputs.
-/

namespace LeanGtk.Unicode.LineBreak

private def hard (k : String) : Bool := k == "BK" || k == "CR" || k == "LF" || k == "NL"

-- LB1. Keep CB for LB20. Surrogates are unrepresentable in String.
private def classOf (cp : Nat) : String :=
  match lineBreak cp with
  | "AI" | "SG" | "XX" => "AL"
  | "SA" => if ["Mn","Mc"].contains (generalCategory cp) then "CM" else "AL"
  | "CJ" => "NS"
  | k => k

-- An empty class represents the outside of the input. For a sequence
-- resolved by LB9, cp is its base and joiner describes its last scalar.
private structure Symbol where
  kind : String := ""
  cp : Nat := 0
  index : Nat := 0
  joiner : Bool := false

private def Symbol.east (s : Symbol) : Bool :=
  ["F","W","H"].contains (eastAsianWidth s.cp)

private def Symbol.base (s : Symbol) : Bool :=
  s.kind == "AK" || s.kind == "AS" || s.cp == 0x25cc

private def letter (k : String) : Bool := k == "AL" || k == "HL"
private def hyphen (k : String) : Bool := k == "HY" || k == "HH"
private def close (k : String) : Bool := k == "CL" || k == "CP"
private def money (k : String) : Bool := k == "PR" || k == "PO"
private def ideograph (k : String) : Bool := k == "ID" || k == "EB" || k == "EM"
private def hangul (k : String) : Bool := ["JL","JV","JT","H2","H3"].contains k

-- Record the relevant suffixes of the significant input through left.
private structure Context where
  prev : Symbol := {}
  left : Symbol := {}
  nonspace : String := ""
  initialQuote : Bool := false
  numeric : Bool := false
  closedNumber : Bool := false
  oddRI : Bool := false

private def Context.push (c : Context) (s : Symbol) : Context :=
  let k := s.kind
  let prev := c.left.kind
  let quote := k == "QU" && generalCategory s.cp == "Pi" &&
    (prev.isEmpty || hard prev || ["OP","QU","GL","SP","ZW"].contains prev)
  {prev := c.left, left := s
   nonspace := if k == "SP" then c.nonspace else k
   initialQuote := if k == "SP" then c.initialQuote else quote
   numeric := k == "NU" || (c.numeric && (k == "IS" || k == "SY"))
   closedNumber := c.numeric && close k
   oddRI := k == "RI" && !c.oddRI}

private def allowed (c : Context) (right next after : Symbol) : Bool := Id.run do
  let p := c.prev.kind
  let l := c.left.kind
  let r := right.kind
  let n := next.kind
  -- LB2–LB8a. LB3 is emitted by the final flush.
  if l.isEmpty || (l == "CR" && r == "LF") then return false
  if hard l then return true
  if hard r || r == "SP" || r == "ZW" then return false
  if c.nonspace == "ZW" then return true
  if c.left.joiner then return false
  -- LB9 and LB10 run as symbols enter the lookahead window.
  if l == "WJ" || r == "WJ" || l == "GL" then return false
  if r == "GL" && l != "SP" && l != "BA" && !hyphen l then return false
  -- LB13–LB17, before letting a space end a line.
  if close r || r == "EX" || r == "SY" then return false
  if c.nonspace == "OP" || c.initialQuote then return false
  if r == "QU" && generalCategory right.cp == "Pf" &&
      (n.isEmpty || hard n || ["SP","GL","WJ","CL","QU","CP","EX","IS","SY","ZW"].contains n)
    then return false
  if l == "SP" && r == "IS" && n == "NU" then return true
  if r == "IS" then return false
  if close c.nonspace && r == "NS" then return false
  if c.nonspace == "B2" && r == "B2" then return false
  if l == "SP" then return true
  -- LB19–LB20a.
  if r == "QU" && (generalCategory right.cp != "Pi" || !c.left.east || !next.east)
    then return false
  if l == "QU" && (generalCategory c.left.cp != "Pf" || !right.east || !c.prev.east)
    then return false
  if l == "CB" || r == "CB" then return true
  if hyphen l && letter r && (p.isEmpty || hard p || ["SP","ZW","CB","GL"].contains p)
    then return false
  -- LB21–LB24.
  if r == "BA" || hyphen r || r == "NS" || l == "BB" then return false
  if p == "HL" && hyphen l && r != "HL" then return false
  if (l == "SY" && r == "HL") || r == "IN" then return false
  if (letter l && r == "NU") || (l == "NU" && letter r) then return false
  if (l == "PR" && ideograph r) || (ideograph l && r == "PO") then return false
  if (money l && letter r) || (letter l && money r) then return false
  -- LB25. The numeric suffix may include any number of separators.
  if (c.numeric || c.closedNumber) && money r then return false
  if money l && r == "OP" && (n == "NU" || (n == "IS" && after.kind == "NU"))
    then return false
  if (money l || l == "HY" || l == "IS" || c.numeric) && r == "NU" then return false
  -- LB26–LB28.
  if l == "JL" && ["JL","JV","H2","H3"].contains r then return false
  if (l == "JV" || l == "H2") && (r == "JV" || r == "JT") then return false
  if (l == "JT" || l == "H3") && r == "JT" then return false
  if (hangul l && r == "PO") || (l == "PR" && hangul r) then return false
  if letter l && letter r then return false
  -- LB28a, including U+25CC DOTTED CIRCLE.
  if l == "AP" && right.base then return false
  if c.left.base && (r == "VF" || r == "VI") then return false
  if c.prev.base && l == "VI" && (r == "AK" || right.cp == 0x25cc) then return false
  if c.left.base && right.base && n == "VF" then return false
  -- LB29–LB31.
  if l == "IS" && letter r then return false
  if (letter l || l == "NU") && r == "OP" && !right.east then return false
  if l == "CP" && !c.left.east && (letter r || r == "NU") then return false
  if c.oddRI && r == "RI" then return false
  if r == "EM" && (l == "EB" ||
      (generalCategory c.left.cp == "Cn" && extendedPictographic c.left.cp)) then return false
  return true

private structure Scan where
  context : Context := {}
  right : Symbol := {}
  next : Symbol := {}
  flags : Array Bool

private def shift (s : Scan) (after : Symbol) : Scan :=
  let flags := if !s.right.kind.isEmpty && allowed s.context s.right s.next after
    then s.flags.setIfInBounds s.right.index true else s.flags
  ⟨s.context.push s.right,s.next,after,flags⟩

private def step (s : Scan) (cp index : Nat) : Scan :=
  let k := classOf cp
  if k == "CM" || k == "ZWJ" then
    let base := s.next.kind
    if base.isEmpty || hard base || base == "SP" || base == "ZW" then
      shift s ⟨"AL",65,index,k == "ZWJ"⟩
    else {s with next.joiner := k == "ZWJ"}
  else shift s ⟨k,cp,index,false⟩

/-- One flag at every scalar boundary, including start and end. A true flag
permits a line break. The end always terminates a nonempty input. -/
def boundaries (text : String) : Array Bool := Id.run do
  let mut s : Scan := {flags := Array.replicate text.length false}
  let mut i := 0
  for c in text do
    s := step s c.toNat i
    i := i+1
  let done := shift (shift s {}) {}
  return done.flags.push true

end LeanGtk.Unicode.LineBreak
