import LeanGtk.Core.Error
import LeanGtk.Text.Unicode.Tables.Properties

/-! # Explicit bidirectional levels (Plan.md §4.4 T-8)

[Unicode 17.0, UAX #9 revision 51](https://www.unicode.org/reports/tr9/tr9-51.html),
BD7–BD13, P1–P3 and X1–X10. Indices count Unicode scalars, never bytes.
Isolate matching and first-strong detection precede depth limiting. The
explicit stack and overflow counters are independent of those matches.
Each pass is linear, including runs split by many adjacent isolates.
-/

namespace LeanGtk.Bidi

/-- All Unicode 17 Bidi_Class abbreviations, also used in BidiTest.txt. -/
inductive Class where
  | L | R | AL | EN | ES | ET | AN | CS | NSM | BN | B | S | WS | ON
  | LRE | LRO | RLE | RLO | PDF | LRI | RLI | FSI | PDI
  deriving DecidableEq, Repr, Inhabited

/-- Parse a conformance class name without accepting unknown labels. -/
def Class.parse : String → Option Class
  | "L" => some .L | "R" => some .R | "AL" => some .AL
  | "EN" => some .EN | "ES" => some .ES | "ET" => some .ET
  | "AN" => some .AN | "CS" => some .CS | "NSM" => some .NSM
  | "BN" => some .BN | "B" => some .B | "S" => some .S
  | "WS" => some .WS | "ON" => some .ON | "LRE" => some .LRE
  | "LRO" => some .LRO | "RLE" => some .RLE | "RLO" => some .RLO
  | "PDF" => some .PDF | "LRI" => some .LRI | "RLI" => some .RLI
  | "FSI" => some .FSI | "PDI" => some .PDI
  | _ => none

/-- Use the pinned DerivedBidiClass data, including its range-specific defaults. -/
def Class.ofChar (c : Char) : Class := (parse (Unicode.bidiClass c.toNat)).getD .L

/-- Isolate initiators in the original input (BD8). -/
def Class.initiator : Class → Bool
  | .LRI | .RLI | .FSI => true
  | _ => false

/-- Original types omitted from all later level runs by X9. -/
def Class.removed : Class → Bool
  | .BN | .LRE | .RLE | .LRO | .RLO | .PDF => true
  | _ => false

/-- Automatic paragraph direction (P2/P3) or a higher-level override (HL1). -/
inductive Direction where
  | auto | ltr | rtl
  deriving DecidableEq, Repr, Inhabited

/-- Only the explicit phase is capped at 125. Implicit resolution may reach 126. -/
abbrev Level := Fin 126

/-- Direction of an embedding level, using L for even and R for odd. -/
def directionOf (n : Nat) : Class := if n % 2 == 0 then .L else .R

/-- Parallel to the source scalars. X9 items retain a placeholder level
for indexing only. A mate links an initiator and its PDI in both directions. -/
structure Item where
  index : Nat
  original : Class
  kind : Class
  level : Level
  mate : Option Nat
  deriving DecidableEq, Repr, Inhabited

/-- Logical source indices for one W/N/I pass. Run starts are also source
indices. Both boundary types were fixed before any implicit changes. -/
structure Sequence where
  indices : Array Nat
  runStarts : Array Nat
  level : Level
  sos : Class
  eos : Class
  deriving DecidableEq, Repr, Inhabited

/-- Local array indices include formatting codes. Use retained for L2 and
the individual isolating sequences for W1 through I2. Add start to convert
a local index to the scalar position in a multi-paragraph document. -/
structure Paragraph where
  start : Nat
  base : Fin 2
  items : Array Item
  retained : Array Nat
  sequences : Array Sequence
  deriving DecidableEq, Repr

private structure Matching where
  base : Fin 2
  mates : Array (Option Nat)
  rtl : Array Bool

-- The current first-strong search is suspended across each nested isolate,
-- including overflow isolates and unmatched ones. The first strong of an
-- unterminated FSI is recorded immediately, without a second scan.
private def matching (classes : Array Class) (direction : Direction) : Matching := Id.run do
  let mut mates : Array (Option Nat) := Array.replicate classes.size none
  let mut rtl := Array.replicate classes.size false
  let mut stack : List (Nat × Bool) := []
  let mut first : Option Bool := none
  for c in classes, i in [:classes.size] do
    if c.initiator then
      stack := (i,false) :: stack
    else if c == .PDI then
      if let (j,_) :: rest := stack then
        stack := rest
        mates := (mates.setIfInBounds j (some i)).setIfInBounds i (some j)
    else if c == .L || c == .R || c == .AL then
      match stack with
      | [] => if first.isNone then first := some (c != .L)
      | (j,false) :: rest =>
        stack := (j,true) :: rest
        rtl := rtl.setIfInBounds j (c != .L)
      | _ => pure ()
  let base : Fin 2 := match direction with
    | .auto => if first == some true then 1 else 0
    | .ltr => 0
    | .rtl => 1
  return ⟨base,mates,rtl⟩

private structure Frame where
  level : Level
  force : Option Class := none
  isolate : Bool := false

private structure Stack where
  current : Frame
  parents : List Frame := []
  overflowIsolates : Nat := 0
  overflowEmbeddings : Nat := 0

private def Stack.push (s : Stack) (right isolate : Bool) (force : Option Class) : Stack :=
  let level := s.current.level.val
  let next := level + (if (level % 2 == 1) == right then 2 else 1)
  if h : next < 126 ∧ s.overflowIsolates = 0 ∧ s.overflowEmbeddings = 0 then
    {s with current := ⟨⟨next,h.1⟩,force,isolate⟩,parents := s.current :: s.parents}
  else if isolate then {s with overflowIsolates := s.overflowIsolates + 1}
  else if s.overflowIsolates == 0 then {s with overflowEmbeddings := s.overflowEmbeddings + 1}
  else s

private def Stack.pdf (s : Stack) : Stack :=
  if s.overflowIsolates > 0 then s
  else if s.overflowEmbeddings > 0 then {s with overflowEmbeddings := s.overflowEmbeddings - 1}
  else if s.current.isolate then s
  else match s.parents with
    | parent :: rest => {s with current := parent,parents := rest}
    | [] => s

-- The explicit stack has at most 126 frames, independent of input length.
-- No valid isolate means that even an outstanding embedding is left intact.
private def Stack.pdi (s : Stack) : Stack :=
  if s.overflowIsolates > 0 then {s with overflowIsolates := s.overflowIsolates - 1}
  else match (s.current :: s.parents).dropWhile (fun f => !f.isolate) with
    | _ :: parent :: rest => {current := parent,parents := rest}
    | _ => s

private def assign (classes : Array Class) (m : Matching) (base : Level) : Array Item := Id.run do
  let mut stack : Stack := {current := {level := base}}
  let mut items := #[]
  for c in classes, i in [:classes.size] do
    -- X6a assigns the PDI *after* popping. X5a–c assign the initiator
    -- *before* pushing, including the enclosing directional override.
    if c == .PDI then stack := stack.pdi
    if c == .B then stack := {current := {level := base}}
    let f := stack.current
    let kind := if c.removed then c else f.force.getD c
    items := items.push (Item.mk i c kind f.level (m.mates[i]?.join))
    stack := match c with
      | .RLE | .LRE => stack.push (c == .RLE) false none
      | .RLO => stack.push true false (some .R)
      | .LRO => stack.push false false (some .L)
      | .LRI | .RLI | .FSI =>
        let right := c == .RLI || (c == .FSI && m.rtl[i]?.getD false)
        stack.push right true none
      | .PDF => stack.pdf
      | _ => stack
  return items

private structure Acc where
  indices : List Nat
  starts : List Nat
  level : Level
  sos : Class
  eos : Class

-- On reaching a PDI at a level boundary, resume the sequence saved by its
-- matching initiator. A PDI inside the same level run needs no special case.
-- Store indices reversed to append in constant time even for long sequences.
private def isolateRuns (items : Array Item) (retained : Array Nat) (base : Level) :
    Array Sequence := Id.run do
  let mut groups : Array Acc := #[]
  let mut resume : Array (Option Nat) := Array.replicate items.size none
  let mut previous := base
  let mut group := 0
  for i in retained, k in [:retained.size] do
    let x := items[i]?.getD default
    let first := k == 0 || previous != x.level
    if first then
      if let some id := resume[i]?.join then
        group := id
      else
        group := groups.size
        let sos := directionOf (max previous.val x.level.val)
        groups := groups.push ⟨[],[],x.level,sos,sos⟩
    if x.original.initiator then
      if let some j := x.mate then resume := resume.setIfInBounds j (some group)
    let following := if x.original.initiator then base else
      ((retained[k+1]?.bind (fun j => items[j]?)).map Item.level).getD base
    let eos := directionOf (max following.val x.level.val)
    groups := groups.modify group fun g =>
      {g with indices := i :: g.indices,starts := if first then i :: g.starts else g.starts,eos}
    previous := x.level
  return groups.map fun g => ⟨g.indices.reverse.toArray,g.starts.reverse.toArray,g.level,g.sos,g.eos⟩

/-- X1–X10 for a single paragraph, optionally terminated by B. This
class-based entry point accepts BidiTest vectors without inventing scalars. -/
def explicit (classes : Array Class) (direction : Direction := .auto) (start : Nat := 0) :
    Paragraph :=
  let m := matching classes direction
  let base : Level := ⟨m.base.val,by have := m.base.isLt; omega⟩
  let items := assign classes m base
  let retained := items.filterMap fun x => if x.original.removed then none else some x.index
  ⟨start,m.base,items,retained,isolateRuns items retained base⟩

/-- P1 for a document. Keep every paragraph separator in its preceding
paragraph and enforce the byte budget independently on each paragraph. -/
def ofString (lim : Limits) (text : String) (direction : Direction := .auto) :
    Result (Array Paragraph) := do
  let mut output := #[]
  let mut start := 0
  let mut bytes := 0
  let mut classes := #[]
  for c in text do
    bytes := bytes + c.utf8Size
    lim.check .paragraphBytes bytes
    let cls := Class.ofChar c
    classes := classes.push cls
    if cls == .B then
      output := output.push (explicit classes direction start)
      start := start + classes.size
      bytes := 0
      classes := #[]
  if !classes.isEmpty then output := output.push (explicit classes direction start)
  return output

/-- The explicit bound applies even to the indexed placeholders of X9. -/
theorem explicit_bound (classes : Array Class) (direction : Direction) (start : Nat)
    (x : Item) (_h : x ∈ (explicit classes direction start).items) : x.level.val ≤ 125 :=
  Nat.le_of_lt_succ x.level.isLt

/-- The same maximum applies to every sequence exposed to the implicit phase. -/
theorem sequence_bound (p : Paragraph) (s : Sequence) (_h : s ∈ p.sequences) :
    s.level.val ≤ 125 := Nat.le_of_lt_succ s.level.isLt

end LeanGtk.Bidi
