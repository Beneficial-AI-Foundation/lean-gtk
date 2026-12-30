import LeanGtk.Text.Unicode.LineEnds

/-! # Facts about all characters, read from the tables (Plan.md §4.4 T-2, T-4, §4.9 X-6, review/PLAN.md §4b.line)

* A character that ends a line stands alone in every text: it joins no neighbour (`lineEndsAlone`).
* The printable ASCII characters join no neighbour and end no line (`ascii_plain`).

The kernel goes once through the entries of each table (`RangeTable.lookup_all`). It needs the literal of the table as a
list of characters, and the unifier finds that list when it compares the literal with `String.ofList _`. This takes about
half a minute for the three tables.

No running code uses this module.
-/

namespace LeanGtk.Unicode

/-- A claim about the label of each entry and its range is one about each code point. -/
private theorem claim (p : String → Nat → Nat → Bool) (cs : List Char) (labels : Array String) (fallback : String)
    (h : RangeTable.Entries (fun a b l => p (labels[l]?.getD fallback) a b) cs = true) :
    ∀ cp ≤ 0x10FFFF, ∃ a b, p (RangeTable.lookup ⟨(String.ofList cs).toUTF8,labels,fallback⟩ cp) a b = true ∧ a ≤ cp ∧ cp < b := by
  intro cp valid
  obtain ⟨a,b,l,ok,low,high,eq⟩ := RangeTable.lookup_all h labels fallback valid
  exact ⟨a,b,eq ▸ ok,low,high⟩

private def hard (s : String) : Bool := s == "BK" || s == "CR" || s == "LF" || s == "NL"
private def apart (a b first next : Nat) : Bool := Nat.ble b first || Nat.ble next a

private def lines (s : String) (a b : Nat) : Bool :=
  (!hard s || (Nat.ble 10 a && Nat.ble b 14) || (Nat.ble 0x85 a && Nat.ble b 0x86) || (Nat.ble 0x2028 a && Nat.ble b 0x202a)) &&
    (hard s || apart a b 13 14)

private def joins (s : String) (a b : Nat) : Bool :=
  (s == "CR" || s == "LF" || s == "Control" || (apart a b 10 14 && apart a b 0x85 0x86 && apart a b 0x2028 0x202a)) &&
    (s == "Other" || apart a b 32 127) && (!(s == "CR") || (Nat.ble 13 a && Nat.ble b 14))

private def links (s : String) (a b : Nat) : Bool := s == "None" || apart a b 32 127

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 2000000 in
private theorem lines_all : ∀ cp ≤ 0x10FFFF, ∃ a b, lines (lineBreak cp) a b = true ∧ a ≤ cp ∧ cp < b := by
  refine claim lines _ _ _ ?_
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 2000000 in
private theorem joins_all : ∀ cp ≤ 0x10FFFF, ∃ a b, joins (graphemeBreak cp) a b = true ∧ a ≤ cp ∧ cp < b := by
  refine claim joins _ _ _ ?_
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 2000000 in
private theorem links_all : ∀ cp ≤ 0x10FFFF, ∃ a b, links (indicConjunctBreak cp) a b = true ∧ a ≤ cp ∧ cp < b := by
  refine claim links _ _ _ ?_
  decide +kernel

private theorem valid (c : Char) : c.toNat ≤ 0x10FFFF := by
  have := c.valid
  simp only [UInt32.isValidChar,Nat.isValidChar] at this
  change c.val.toNat ≤ _
  omega

/-- **The printable ASCII characters** join no neighbour and end no line. -/
theorem ascii_plain (c : Char) (low : 32 ≤ c.toNat) (high : c.toNat < 127) :
    graphemeBreak c.toNat = "Other" ∧ indicConjunctBreak c.toNat = "None" ∧
      lineBreak c.toNat ∉ ["BK","CR","LF","NL"] := by
  obtain ⟨a,b,line,al,ah⟩ := lines_all c.toNat (valid c)
  obtain ⟨a',b',join,bl,bh⟩ := joins_all c.toNat (valid c)
  obtain ⟨a'',b'',link,cl,ch⟩ := links_all c.toNat (valid c)
  simp only [joins,apart,Bool.or_eq_true,Bool.and_eq_true,Nat.ble_eq,beq_iff_eq] at join
  simp only [links,apart,Bool.or_eq_true,Nat.ble_eq,beq_iff_eq] at link
  refine ⟨join.1.2.resolve_right (by omega),link.resolve_right (by omega),fun ends => ?_⟩
  have ends : hard (lineBreak c.toNat) = true := by simpa [hard,or_assoc] using ends
  simp only [lines,ends,Bool.not_true,Bool.false_or,Bool.or_eq_true,Bool.and_eq_true,Nat.ble_eq] at line
  have := line.1
  omega

/-- **A character that ends a line joins no neighbour**, except for LF after CR. For Unicode 17.0.0 and for each
character. -/
theorem lineEndsAlone : LineEndsAlone where
  control c ends := by
    obtain ⟨a,b,line,low,high⟩ := lines_all c.toNat (valid c)
    obtain ⟨a',b',join,low',high'⟩ := joins_all c.toNat (valid c)
    have ends : hard (lineBreak c.toNat) = true := by simpa [LineEnd,hard,or_assoc] using ends
    simp only [lines,ends,Bool.not_true,Bool.false_or,Bool.or_eq_true,Bool.and_eq_true,Nat.ble_eq] at line
    simp only [joins,apart,Bool.or_eq_true,Bool.and_eq_true,Nat.ble_eq,beq_iff_eq] at join
    rcases join.1.1 with ((h | h) | h) | h
    · simp [h]
    · simp [h]
    · simp [h]
    · omega
  cr c is := by
    obtain ⟨a,b,line,low,high⟩ := lines_all c.toNat (valid c)
    obtain ⟨a',b',join,low',high'⟩ := joins_all c.toNat (valid c)
    simp only [joins,is,beq_self_eq_true,Bool.not_true,Bool.false_or,Bool.and_eq_true,Nat.ble_eq] at join
    simp only [lines,apart,Bool.or_eq_true,Bool.and_eq_true,Nat.ble_eq] at line
    have ends : hard (lineBreak c.toNat) = true := line.2.resolve_right (by omega)
    simpa [LineEnd,hard,or_assoc] using ends
  only c ends := by
    obtain ⟨a,b,line,low,high⟩ := lines_all c.toNat (valid c)
    have ends : hard (lineBreak c.toNat) = true := by simpa [LineEnd,hard,or_assoc] using ends
    simp only [lines,ends,Bool.not_true,Bool.false_or,Bool.or_eq_true,Bool.and_eq_true,Nat.ble_eq] at line
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    omega

end LeanGtk.Unicode
