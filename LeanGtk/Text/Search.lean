import LeanGtk.Text.Buffer

/-!
# Literal find in a text snapshot (Plan.md §3.7, §4.4 T-2, T-3, R-PDF-6)

A Knuth–Morris–Pratt scan advances over whole graphemes. A full match
restarts at zero, so successive hits do not overlap. Empty queries have
no hits. Prefix-table and source scans account for actual comparisons.
Each fallback consumes a unit of previously accumulated prefix length.

A final check compares the original disjoint slices against the query.
This proves soundness independently of the skip table. It does not assert
completeness or Unicode case folding.
-/

namespace LeanGtk.TextSearch

/-- Literal comparison with optional ASCII case folding. No normalization. -/
inductive Mode where
  /-- Every character must be equal. -/
  | exact
  /-- As `exact`, but `A` to `Z` equal `a` to `z`. -/
  | ignoreAsciiCase
  deriving DecidableEq, Repr

/-- Preserve all non-ASCII characters and every grapheme boundary. -/
def Mode.key : Mode → String → String
  | .exact => id
  | .ignoreAsciiCase => String.toLower

/-- Half-open extended-grapheme offsets suitable for selection in a text buffer. -/
structure Range where
  /-- Clusters before the match. -/
  start : Nat
  /-- Clusters up to the end of the match. -/
  stop : Nat
  deriving DecidableEq, Repr

variable {lim : Limits}

/-- A hit is nonempty, selectable without clamping and equal to the whole
query under precisely the requested comparison. -/
def Matches (b : TextBuffer lim) (query : String) (mode : Mode) (r : Range) : Prop :=
  r.start < r.stop ∧ r.stop ≤ b.length ∧
    mode.key (b.slice r.start r.stop) = mode.key query

/-- Retain the searched snapshot, the checked ranges and the combined
number of grapheme comparisons in preprocessing and matching. -/
structure Results (lim : Limits) where
  private mk ::
  /-- The text that was searched. -/
  source : TextBuffer lim
  /-- The text that was looked for. -/
  query : String
  /-- How characters were compared. -/
  mode : Mode
  /-- The matches from start to end. They do not overlap. -/
  hits : Array Range
  /-- Number of cluster comparisons that the search made. -/
  comparisons : Nat
  queryBound : query.utf8ByteSize ≤ lim.paragraphBytes
  hitBound : hits.size ≤ lim.children
  work : comparisons ≤ 2 * ((Grapheme.clusters query).size + source.length)
  valid : ∀ r ∈ hits, Matches source query mode r

/-- Selecting a returned range recovers the query under the chosen mode. -/
theorem sound (res : Results lim) (r : Range) (h : r ∈ res.hits) :
    r.start < r.stop ∧ r.stop ≤ res.source.length ∧
    res.mode.key (res.source.select r.start r.stop).selected = res.mode.key res.query := by
  obtain ⟨lt,le,eq⟩ := res.valid r h
  refine ⟨lt,le,?_⟩
  simp only [TextBuffer.selected,TextBuffer.start,TextBuffer.stop,TextBuffer.select,
    Nat.min_eq_left (Nat.le_trans (Nat.le_of_lt lt) le),Nat.min_eq_left le,
    Nat.min_eq_left (Nat.le_of_lt lt),Nat.max_eq_right (Nat.le_of_lt lt)]
  exact eq

/-- Exact search returns the original query byte for byte as a valid String. -/
theorem exact_selected (res : Results lim) (mode : res.mode = .exact)
    (r : Range) (h : r ∈ res.hits) :
    (res.source.select r.start r.stop).selected = res.query := by
  have e := (sound res r h).2.2
  rw [mode] at e
  exact e

private structure Cursor (seen : Nat) where
  matched : Nat
  probes : Nat
  cost : probes + matched ≤ 2 * seen

private def zero : Cursor 0 := ⟨0,0,by decide⟩

-- A successful comparison consumes one symbol and grows the prefix by
-- one. Each unsuccessful fallback strictly decreases the prefix instead.
private def advance {seen : Nat} (keys : Array String) (table : Array Nat)
    (key : String) (c : Cursor seen) : Cursor (seen+1) :=
  if keys[c.matched]? == some key then
    ⟨c.matched+1,c.probes+1,by have := c.cost; omega⟩
  else if h : c.matched = 0 then
    ⟨0,c.probes+1,by have := c.cost; omega⟩
  else
    let back := min (c.matched-1) (table[c.matched-1]?.getD 0)
    advance keys table key ⟨back,c.probes+1,by have := c.cost; unfold back; omega⟩
termination_by c.matched
decreasing_by omega

private structure Pattern (n : Nat) where
  keys : Array String
  table : Array Nat
  size : keys.size = n
  cost : Nat
  bound : cost ≤ 2*n

private def compile (keys : Array String) (i : Nat) (c : Cursor i)
    (table : Array Nat) (bound : i ≤ keys.size) : Pattern keys.size :=
  if h : i+1 < keys.size then
    let next := advance keys table keys[i+1] c
    compile keys (i+1) next (table.push next.matched) (by omega)
  else
    ⟨keys,table,rfl,c.probes,by have := c.cost; omega⟩
termination_by keys.size-i
decreasing_by omega

private def scan (b : TextBuffer lim) {n : Nat} (p : Pattern n) (mode : Mode)
    (i : Nat) (c : Cursor i) (hits : Array Range) (bound : i ≤ b.length) :
    Result (Array Range × Cursor b.length) :=
  if h : i < b.length then
    let next := advance p.keys p.table (mode.key b.clusters[i]) c
    if next.matched == n then
      if hits.size < lim.children then
        let reset : Cursor (i+1) := ⟨0,next.probes,by have := next.cost; omega⟩
        scan b p mode (i+1) reset (hits.push ⟨i+1-n,i+1⟩) (by omega)
      else .error (.limitExceeded .children (hits.size+1) lim.children)
    else scan b p mode (i+1) next hits (by omega)
  else .ok (hits,(show i = b.length by omega) ▸ c)
termination_by b.length-i
decreasing_by all_goals omega


/-- Find leftmost nonoverlapping occurrences in source order. The source and
query each obey the paragraph byte limit. Exceeding the hit budget returns a
limit error instead of a truncated count. -/
def find (b : TextBuffer lim) (query : String) (mode : Mode := .exact) :
    Result (Results lim) := do
  if q : query.utf8ByteSize ≤ lim.paragraphBytes then
    let keys := (Grapheme.clusters query).map mode.key
    if keys.isEmpty || keys.size > b.length then
      return ⟨b,query,mode,#[],0,q,Nat.zero_le _,Nat.zero_le _,by simp⟩
    let p := compile keys 0 zero #[0] (Nat.zero_le _)
    let (hits,c) ← scan b p mode 0 zero #[] (Nat.zero_le _)
    if h : hits.size ≤ lim.children then
      let target := mode.key query
      if ok : hits.all (fun r => r.start < r.stop && r.stop ≤ b.length &&
          mode.key (b.slice r.start r.stop) == target) then
        return ⟨b,query,mode,hits,p.cost+c.probes,q,h,by
          have h₁ := p.bound
          have h₂ := c.cost
          simp only [keys,Array.size_map] at h₁
          omega,by
          intro r mem
          have e := Array.all_eq_true_iff_forall_mem.mp ok r mem
          simpa [Matches,target,and_assoc] using e⟩
      throw (.invalidArgument "invalid grapheme search result")
    throw (.limitExceeded .children hits.size lim.children)
  throw (.limitExceeded .paragraphBytes query.utf8ByteSize lim.paragraphBytes)

/-- Search a string using the same checked segmentation as an editor. -/
def inString (lim : Limits) (text query : String) (mode : Mode := .exact) :
    Result (Results lim) := do
  find (← TextBuffer.ofString lim text) query mode

end LeanGtk.TextSearch
