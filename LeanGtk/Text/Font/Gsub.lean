import LeanGtk.Text.Font.OpenTypeLayout
import Std.Data.TreeMap.Basic

/-!
# Bounded GSUB for a single LTR face run (Plan.md §3.7, §4.4 T-6)

[GSUB](https://learn.microsoft.com/en-us/typography/opentype/spec/gsub)
and [context tables](https://learn.microsoft.com/en-us/typography/opentype/spec/chapter2).

One input glyph per scalar. Each output retains an exact contiguous source
interval, so a shaper can preserve grapheme boundaries by coalescing only
those crossed by a ligature. Recompute metrics after substitution.

Support Single, Ligature, Context and Chained Context, including extension
wrappers. Context actions are limited to Single and Ligature within the
matched input. No recursive lookups, GDEF flags or multiple substitution.
Parse on demand, abort the run on malformed visited data or budget exhaustion.
-/

namespace LeanGtk.Sfnt.Gsub
open OpenTypeLayout

variable {lim : Limits} {n : Nat}

/-- A glyph replaces the nonempty half-open interval [first, stop). -/
structure Slot (n : Nat) where
  gid : Nat
  first : Nat
  stop : Nat
  valid : gid < n
  deriving DecidableEq, Repr

/-- No holes, reordering, overlap or empty glyph spans. -/
inductive Partition (n : Nat) : Nat → Nat → List (Slot n) → Prop where
  | nil (i : Nat) : Partition n i i []
  | cons {i j : Nat} {x : Slot n} {xs : List (Slot n)} :
      x.first = i → i < x.stop → Partition n x.stop j xs → Partition n i j (x :: xs)

private def covers (i j : Nat) : List (Slot n) → Bool
  | [] => i == j
  | x :: xs => if x.first == i && i < x.stop then covers x.stop j xs else false

private theorem covered {i j : Nat} {xs : List (Slot n)} (h : covers i j xs) :
    Partition n i j xs := by
  induction xs generalizing i with
  | nil =>
    simp [covers] at h
    subst i
    exact .nil j
  | cons x xs ih =>
    rw [covers] at h
    split at h
    · rename_i ok
      simp at ok
      exact .cons ok.1 ok.2 (ih h)
    · contradiction

/-- Each output uses at least one distinct input. -/
theorem Partition.bound {i j : Nat} {xs : List (Slot n)} (h : Partition n i j xs) :
    i + xs.length ≤ j := by
  induction h with
  | nil => simp
  | cons => rw [List.length_cons]; omega

/-- Substitution conserves the entire source interval. -/
structure Output (n chars : Nat) where
  glyphs : Array (Slot n)
  ordered : Partition n 0 chars glyphs.toList

/-- The expansion factor is one, including contextual applications. -/
theorem Output.size_le {chars : Nat} (out : Output n chars) : out.glyphs.size ≤ chars := by
  simpa using out.ordered.bound

private def err (pos : Nat) (msg : String) := Error.malformed "GSUB" pos msg

private structure Budget (n : Nat) where
  left : Nat
  maps : Std.TreeMap Nat (Coverage n) := ∅

private abbrev Read (n : Nat) := StateT (Budget n) Result

private def charge (cost : Nat := 1) : Read n Unit := do
  let s ← get
  if cost > s.left then throw (.unsupported "GSUB work budget exceeded")
  set {s with left := s.left-cost}

private def coverage (d : OpenTypeLayout.Directory lim n) (base field : Nat) : Read n (Coverage n) := do
  let p ← d.relative base field 4
  if let some c := (← get).maps[p]? then return c
  charge (1 + (← d.word (p+2)))
  let c ← d.coverage p
  modify fun s => {s with maps := s.maps.insert p c}
  return c

private def replacement (pos gid : Nat) (a b : Slot n) : Read n (Slot n) := do
  if ok : gid < n then return ⟨gid,a.first,b.stop,ok⟩
  throw (err pos "substitute outside font")

private def single (d : OpenTypeLayout.Directory lim n) (base : Nat) (x : Slot n) :
    Read n (Option (Slot n × Nat)) := do
  let c ← coverage d base (base+2)
  let some i ← c.index? x.gid | return none
  match ← d.word base with
  | 1 =>
    let gid := (x.gid + (← d.word (base+4))) % 65536
    return some (← replacement base gid x x,1)
  | 2 =>
    if (← d.word (base+4)) != c.count then throw (err base "single coverage count")
    let _ ← d.records (base+6) c.count 2
    return some (← replacement base (← d.word (base+6+2*i.val)) x x,1)
  | _ => throw (.unsupported "GSUB Single format")

private def ligature (d : OpenTypeLayout.Directory lim n) (base : Nat) (x : Slot n)
    (xs : Array (Slot n)) (atIdx : Nat) : Read n (Option (Slot n × Nat)) := do
  if (← d.word base) != 1 then throw (.unsupported "GSUB Ligature format")
  let c ← coverage d base (base+2)
  if (← d.word (base+4)) != c.count then throw (err base "ligature coverage count")
  let _ ← d.records (base+6) c.count 2
  let some i ← c.index? x.gid | return none
  let p ← d.relative base (base+6+2*i.val) 2
  let records ← d.records (p+2) (← d.word p) 2
  if records.count == 0 then throw (err p "empty ligature set")
  for k in [:records.count] do
    charge 1
    let r ← d.relative p (p+2+2*k) 4
    let count ← d.word (r+2)
    if count < 2 then throw (err r "short ligature")
    let _ ← d.records (r+4) (count-1) 2
    if atIdx+count > xs.size then continue
    charge count
    let mut matched := true
    for j in [1:count] do
      let gid ← d.word (r+2+2*j)
      if gid ≥ n then throw (err r "invalid component")
      if xs[atIdx+j]?.map Slot.gid != some gid then
        matched := false
        break
    if matched then
      let some last := xs[atIdx+count-1]? | throw (err r "missing component")
      return some (← replacement r (← d.word r) x last,count)
  return none

private abbrev Dir := OpenTypeLayout.Directory

private def direct (d : Dir lim n) (l : Lookup d.bytes.size) (xs : Array (Slot n))
    (i : Nat) : Read n (Option (Slot n × Nat)) := do
  if l.flags != 0 then throw (.unsupported "GSUB lookup flags")
  let some x := xs[i]? | throw (err l.base "action outside input")
  for k in [:l.offsets.count] do
    charge 1
    let base ← d.subtable l k 6
    let found ← match l.lookupType with
      | 1 => single d base x
      | 4 => ligature d base x xs i
      | _ => throw (.unsupported "GSUB direct lookup type")
    if found.isSome then return found
  return none

-- Class 0 covers all glyphs absent from ClassDef. Validate all ranges
-- before relying on ordering, including their aggregate work on aliases.
private def classOf (d : Dir lim n) (base gid : Nat) : Read n Nat := do
  match ← d.word base with
  | 1 =>
    let first ← d.word (base+2)
    let count ← d.word (base+4)
    if first+count > n then throw (err base "invalid class interval")
    let _ ← d.records (base+6) count 2
    if gid < first || gid ≥ first+count then return 0
    return ← d.word (base+6+2*(gid-first))
  | 2 =>
    let count ← d.word (base+2)
    let _ ← d.records (base+4) count 6
    charge count
    let mut next := 0
    let mut result := 0
    for i in [:count] do
      let p := base+4+6*i
      let lo ← d.word p
      let hi ← d.word (p+2)
      if lo < next || hi < lo || hi ≥ n then throw (err p "invalid class ranges")
      next := hi+1
      if lo ≤ gid && gid ≤ hi then result ← d.word (p+4)
    return result
  | _ => throw (.unsupported "GSUB class format")

private inductive Pattern where
  | glyphs
  | classes (base : Nat)
  | maps (base : Nat)

private def matchesAt (d : Dir lim n) (pattern : Pattern) (field gid : Nat) : Read n Bool := do
  match pattern with
  | .glyphs =>
    let expected ← d.word field
    if expected ≥ n then throw (err field "invalid contextual glyph")
    return gid == expected
  | .classes base => return (← classOf d base gid) == (← d.word field)
  | .maps base => return (← (← coverage d base field).index? gid).isSome

private def sequenceAt (d : Dir lim n) (pattern : Pattern) (field count : Nat)
    (xs : Array (Slot n)) (i : Nat) (backward := false) : Read n Bool := do
  let _ ← d.records field count 2
  if (if backward then count > i else i+count > xs.size) then return false
  charge count
  for j in [:count] do
    let some x := xs[if backward then i-1-j else i+j]? | return false
    if !(← matchesAt d pattern (field+2*j) x.gid) then return false
  return true

private structure Match where
  count : Nat
  actions : Nat
  records : Nat

-- Formats 1 and 2 put the first input glyph in the rule-set selector.
-- Format 3 instead includes that position in the coverage sequence.
private def rule (d : Dir lim n) (p : Nat) (chain maps : Bool)
    (back input ahead : Pattern) (left xs : Array (Slot n)) (i : Nat) :
    Read n (Option Match) := do
  let mut field := p
  if chain then
    let count ← d.word field
    if !(← sequenceAt d back (field+2) count left left.size true) then return none
    field := field+2+2*count
  let size ← d.word field
  if size == 0 then throw (err field "empty context input")
  let skip := if maps then 0 else 1
  let mut actions := 0
  if !chain then actions ← d.word (field+2)
  field := field + (if chain then 2 else 4)
  if !(← sequenceAt d input field (size-skip) xs (i+skip)) then return none
  field := field+2*(size-skip)
  if chain then
    let count ← d.word field
    if !(← sequenceAt d ahead (field+2) count xs (i+size)) then return none
    field := field+2+2*count
    actions ← d.word field
    field := field+2
  let _ ← d.records field actions 4
  return some ⟨size,actions,field⟩

private def context (d : Dir lim n) (base : Nat) (chain : Bool)
    (left xs : Array (Slot n)) (i : Nat) : Read n (Option Match) := do
  let format ← d.word base
  if format == 3 then
    return ← rule d (base+2) chain true (.maps base) (.maps base) (.maps base) left xs i
  if format != 1 && format != 2 then throw (.unsupported "GSUB context format")
  let some x := xs[i]? | return none
  let c ← coverage d base (base+2)
  let some index ← c.index? x.gid | return none
  let mut field := base+4
  let mut selector := index.val
  let mut back := Pattern.glyphs
  let mut input := Pattern.glyphs
  let mut ahead := Pattern.glyphs
  if format == 2 then
    if chain then
      back := .classes (← d.relative base field 4)
      field := field+2
    let classes ← d.relative base field 4
    input := .classes classes
    selector ← classOf d classes x.gid
    field := field+2
    if chain then
      ahead := .classes (← d.relative base field 4)
      field := field+2
  let count ← d.word field
  let _ ← d.records (field+2) count 2
  if (format == 1 && count != c.count) || selector ≥ count then
    throw (err field "context set count")
  let offset ← d.word (field+2+2*selector)
  if offset == 0 then return none
  let p ← target .gsub d.bytes.size base offset 2
  let rules ← d.records (p+2) (← d.word p) 2
  for k in [:rules.count] do
    charge 1
    let r ← d.relative p (p+2+2*k) 4
    if let some m ← rule d r chain false back input ahead left xs i then return some m
  return none

-- Charge the lookup's entire subtable array before Directory.lookup
-- resolves every wrapper. Nested contextual calls are never interpreted.
private def nested (d : Dir lim n) (index : Nat) : Read n (Lookup d.bytes.size) := do
  if index ≥ d.lookups.count then throw (err d.lookups.start "invalid nested lookup")
  let start := d.lookups.start
  let pos ← d.relative (start-2) (start+2*index) 6
  charge (1 + (← d.word (pos+4)))
  return ← d.lookup index

private def actions (d : Dir lim n) (m : Match) (xs : Array (Slot n)) (i : Nat) :
    Read n (Array (Slot n)) := do
  charge (m.count + m.actions)
  let mut run := xs.extract i (i+m.count)
  for k in [:m.actions] do
    let field := m.records + 4*k
    let j ← d.word field
    if j ≥ run.size then throw (err field "sequence index outside current match")
    let l ← nested d (← d.word (field+2))
    if let some (x,count) ← direct d l run j then
      -- Replacements consume the current sequence, including earlier edits.
      charge run.size
      run := (run.extract 0 j).push x ++ run.extract (j+count) run.size
  return run

private def pass (d : Dir lim n) (l : Lookup d.bytes.size) (xs : Array (Slot n)) :
    Read n (Array (Slot n)) := do
  if l.flags != 0 then throw (.unsupported "GSUB lookup flags")
  let contextual := l.lookupType == 5 || l.lookupType == 6
  if !contextual && l.lookupType != 1 && l.lookupType != 4 then
    throw (.unsupported "GSUB lookup type")
  charge (xs.size+1)
  let mut left := Array.emptyWithCapacity xs.size
  let mut next := 0
  for h : i in [:xs.size] do
    if i < next then continue
    if contextual then
      for k in [:l.offsets.count] do
        charge 1
        let base ← d.subtable l k 4
        if let some m ← context d base (l.lookupType == 6) left xs i then
          left := left ++ (← actions d m xs i)
          next := i+m.count
          break
    else if let some (x,count) ← direct d l xs i then
      left := left.push x
      next := i+count
    if next == i then
      left := left.push xs[i]
      next := i+1
  return left

private def execute {d : Dir lim n} (plan : Selection d) (input : Array Nat) :
    Read n (Array (Slot n)) := do
  let mut xs := Array.emptyWithCapacity input.size
  for h : i in [:input.size] do
    if ok : input[i] < n then xs := xs.push ⟨input[i],i,i+1,ok⟩
    else throw (.invalidArgument "GSUB input glyph outside font")
  for l in plan.lookups do
    xs ← pass d l xs
  return xs

/-- Apply the selected GSUB lookups in list order. Bound input by the
paragraph cap. In addition to linear input and output scans, allow up to
one work unit per permitted font byte for position visits, nested actions,
pattern elements, coverage construction and record copies. The caller can
lower this budget. Coverage queries are logarithmic in the validated map.
Unsupported lookups fail the entire run, allowing an explicit fallback. -/
def applyBudget {d : Dir lim n} (plan : Selection d) (input : Array Nat)
    (budget : Nat := lim.fontBytes) : Result (Output n input.size × Nat) := do
  if d.kind != .gsub then throw (.invalidArgument "GSUB table required")
  lim.check .paragraphBytes input.size
  let (xs,b) ← (execute plan input).run {left := min budget lim.fontBytes}
  if ok : covers 0 input.size xs.toList then return (⟨xs,covered ok⟩, b.left)
  throw (err 0 "source partition mismatch")

/-- Apply lookups to a standalone run, discarding the remaining budget. -/
def apply {d : Dir lim n} (plan : Selection d) (input : Array Nat)
    (budget : Nat := lim.fontBytes) : Result (Output n input.size) :=
  (applyBudget plan input budget).map Prod.fst

end LeanGtk.Sfnt.Gsub
