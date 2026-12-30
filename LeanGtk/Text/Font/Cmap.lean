import LeanGtk.Text.Font.Sfnt

/-!
# Unicode character maps (Plan.md §3.7, §4.4 T-5, task 3.4b)

Port of safe-pdf `SafePdf/Core/Font/TrueType.lean` at
`c5e694d63eff613103037b9c273ecb072ad8a8ba`. Keep the segment index proof,
glyph range proof and Unicode preference order. Check each supported subtable against
its own declared length, including indirect format 4 glyph runs. Store offsets into one
shared table so aliased encoding records do not multiply its memory footprint.
-/

namespace LeanGtk.Sfnt

/-- Maximum encoding records accepted, as in the source reader. -/
def maxCmaps : Nat := 64

/-- Supported subtable layouts, with counts from their headers. -/
inductive CmapSub where
  | f4 (segCount : Nat)
  | f6 (first count : Nat)
  | f12 (nGroups : Nat)
  deriving Repr, Inhabited

/-- Minimum size of a subtable, including all fixed arrays and excluding the optional
format 4 glyph array. -/
def CmapSub.minimum : CmapSub → Nat
  | .f4 seg => 16 + 8 * seg
  | .f6 _ count => 10 + 2 * count
  | .f12 n => 16 + 12 * n

/-- A supported encoding and the interval of its subtable within the cmap. -/
structure CmapRecord where
  platform : Nat
  encoding : Nat
  base : Nat
  length : Nat
  sub : CmapSub
  deriving Repr

/-- Both the subtable itself and its fixed arrays fit their enclosing buffers. -/
def CmapRecord.inBounds (r : CmapRecord) (size : Nat) : Bool :=
  r.base + r.length ≤ size && r.sub.minimum ≤ r.length

/-- The groups of a format 12 subtable are ranges in increasing order, from group `k` on, for `n` groups. The first
starts at `next` or later. -/
def groupsSorted (d : ByteArray) (base : Nat) : Nat → Nat → Nat → Bool
  | 0,_,_ => true
  | n+1,k,next =>
    match u32At d (base + 16 + 12*k),u32At d (base + 20 + 12*k) with
    | some start,some stop =>
      if start < next || stop < start || stop > 0x10FFFF then false else groupsSorted d base n (k+1) (stop+1)
    | _,_ => false

/-- A format 12 subtable has its groups in order. Nothing is said of the other formats. -/
def CmapRecord.InOrder (r : CmapRecord) (d : ByteArray) : Prop :=
  match r.sub with
  | .f12 n => groupsSorted d r.base n 0 0 = true
  | _ => True

/-- A character map keeps one table and a bounded list of validated views of its bytes. -/
structure Cmap where
  bytes : ByteArray
  numGlyphs : Nat
  records : List CmapRecord
  count_le : records.length ≤ maxCmaps
  ranges : ∀ r ∈ records, r.base + r.length ≤ bytes.size ∧ r.sub.minimum ≤ r.length
  inOrder : ∀ r ∈ records, r.InOrder bytes

/-- Check an indirect format 4 glyph address. The offset is relative to its own
idRangeOffset word. Only aligned words in this subtable's glyph array are readable. -/
def glyphAddress (base length seg i ro delta : Nat) : Option Nat :=
  let addr := base + 16 + 6 * seg + 2 * i + ro + 2 * delta
  if ro % 2 = 0 ∧ base + 16 + 8 * seg ≤ addr ∧ addr + 2 ≤ base + length then
    some addr
  else none

/-- Each accepted indirect glyph address identifies a complete aligned entry after
the segment arrays, before the subtable end. -/
theorem glyphAddress_bounds {base length seg i ro delta addr : Nat}
    (h : glyphAddress base length seg i ro delta = some addr) :
    base + 16 + 8 * seg ≤ addr ∧ addr + 2 ≤ base + length ∧ (addr - base) % 2 = 0 := by
  simp only [glyphAddress] at h
  split at h
  · cases h; omega
  · cases h

private def validate4 (d : ByteArray) (base length seg : Nat) : Bool := Id.run do
  if u16At d (base + 14 + 2 * seg) != some 0 then return false
  let mut next := 0
  for i in [:seg] do
    let some stop := u16At d (base + 14 + 2 * i) | return false
    let some start := u16At d (base + 16 + 2 * seg + 2 * i) | return false
    let some ro := u16At d (base + 16 + 6 * seg + 2 * i) | return false
    if start < next || stop < start then return false
    if ro != 0 && ((glyphAddress base length seg i ro 0).isNone ||
        (glyphAddress base length seg i ro (stop - start)).isNone) then return false
    next := stop + 1
  return next == 65536

private def parseRecord (d : ByteArray) (n i : Nat) : Result (Option {r : CmapRecord // r.InOrder d}) := do
  let pos := 4 + 8*i
  let err := fun off msg => Error.malformed "cmap" off msg
  let some p := u16At d pos | throw (err pos "missing platform")
  let some e := u16At d (pos+2) | throw (err (pos+2) "missing encoding")
  let some base := u32At d (pos+4) | throw (err (pos+4) "missing offset")
  if base < 4 + 8*n then throw (err (pos+4) "subtable inside directory")
  let some fmt := u16At d base | throw (err (pos+4) "bad subtable offset")
  if fmt != 4 && fmt != 6 && fmt != 12 then return none
  let some length := (if fmt == 12 then u32At d (base+4) else u16At d (base+2))
    | throw (err base "missing subtable length")
  let minimum := if fmt == 12 then 16 else if fmt == 4 then 16 else 10
  if length < minimum || base + length > d.size then
    throw (err base "invalid subtable length")
  if fmt == 4 then
    let some twice := u16At d (base+6) | throw (err base "missing segment count")
    let seg := twice / 2
    if seg == 0 || twice % 2 != 0 || length % 2 != 0 || 16 + 8*seg > length ||
        !validate4 d base length seg then throw (err base "invalid format 4 segments")
    return some ⟨⟨p,e,base,length,.f4 seg⟩,trivial⟩
  if fmt == 6 then
    let some first := u16At d (base+6) | throw (err base "missing first code")
    let some count := u16At d (base+8) | throw (err base "missing code count")
    if first + count > 65536 || 10 + 2*count > length then
      throw (err base "invalid format 6 range")
    return some ⟨⟨p,e,base,length,.f6 first count⟩,trivial⟩
  let some groups := u32At d (base+12) | throw (err base "missing group count")
  if u16At d (base+2) != some 0 || 16 + 12*groups > length ||
      groups > 0x110000 then
    throw (err base "invalid format 12 groups")
  if sorted : groupsSorted d base groups 0 0 = true then
    return some ⟨⟨p,e,base,length,.f12 groups⟩,sorted⟩
  else throw (err base "invalid format 12 groups")

private def parseRecords (d : ByteArray) : Result (List {r : CmapRecord // r.InOrder d}) := do
  if u16At d 0 != some 0 then throw (.malformed "cmap" 0 "invalid version")
  let some n := u16At d 2 | throw (.malformed "cmap" 2 "missing record count")
  if n > maxCmaps || 4 + 8*n > d.size then
    throw (.malformed "cmap" 2 "invalid encoding record count")
  let rs ← (List.range n).mapM (parseRecord d n)
  let supported := rs.filterMap id
  if supported.isEmpty then throw (.unsupported "no supported cmap subtable")
  return supported

/-- Parse a cmap table slice with the glyph count from maxp. Skip unsupported formats
and report malformed supported ones with table-relative byte offsets. -/
def parseCmap (d : ByteArray) (numGlyphs : Nat) : Result Cmap := do
  let rs ← parseRecords d
  if h : rs.length ≤ maxCmaps ∧ rs.all (fun r => r.val.inBounds d.size) = true then
    return ⟨d, numGlyphs, rs.map (·.val), by simpa using h.1, by
      have good := h.2
      simp only [List.all_eq_true, CmapRecord.inBounds, Bool.and_eq_true, decide_eq_true_eq] at good
      intro r mem
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp mem
      exact good x hx, by
      intro r mem
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp mem
      exact x.property⟩
  else throw (.malformed "cmap" 0 "out-of-bounds encoding records")

/-- A parsed character map uses exactly the original bytes and the supplied glyph bound. -/
theorem parseCmap_info {d : ByteArray} {numGlyphs : Nat} {c : Cmap}
    (h : parseCmap d numGlyphs = .ok c) : c.bytes = d ∧ c.numGlyphs = numGlyphs := by
  unfold parseCmap at h
  cases hr : parseRecords d with
  | error e => rw [hr] at h; cases h
  | ok rs =>
    rw [hr] at h
    simp only [Bind.bind, Except.bind] at h
    split at h
    · cases h; exact ⟨rfl, rfl⟩
    · cases h

/-- Read a font's cmap using its validated directory and maximum profile. -/
def Directory.cmap (d : Directory) : Result Cmap := do
  parseCmap (← d.requireTable "cmap") d.numGlyphs

/-- The glyph limit in a font's character map is the one from its maximum profile. -/
theorem Directory.cmap_glyphs {d : Directory} {c : Cmap} (h : d.cmap = .ok c) :
    c.numGlyphs = d.numGlyphs := by
  unfold cmap at h
  cases ht : d.requireTable "cmap" with
  | error e => rw [ht] at h; cases h
  | ok bytes =>
    rw [ht] at h
    exact (parseCmap_info (d := bytes) (numGlyphs := d.numGlyphs) h).2

/-- Format 4 segment search: the first segment `i ≥ i₀` with `endCode[i] ≥ c`, scanning at
most `fuel` segments (called with `fuel = segCount`). -/
def seg4Find (d : ByteArray) (base seg c : Nat) : Nat → Nat → Option Nat
  | 0, _ => none
  | fuel + 1, i =>
    if i < seg then
      match u16At d (base + 14 + 2 * i) with
      | some e => if c ≤ e then some i else seg4Find d base seg c fuel (i + 1)
      | none => none
    else none

/-- **Format 4 walk bound**: the segment found is a valid segment index (`< segCount`). -/
theorem seg4Find_lt (d : ByteArray) (base seg c : Nat) :
    ∀ (fuel i j : Nat), seg4Find d base seg c fuel i = some j → j < seg := by
  intro fuel
  induction fuel with
  | zero => intro i j h; simp only [seg4Find] at h; cases h
  | succ fuel ih =>
    intro i j h
    simp only [seg4Find] at h
    split at h
    · split at h
      · split at h
        · cases h; assumption
        · exact ih _ _ h
      · cases h
    · cases h

/-- The number of segments is enough fuel. More changes nothing. -/
theorem seg4Find_enough (d : ByteArray) (base seg c : Nat) :
    ∀ (fuel i more : Nat), seg ≤ i + fuel →
      seg4Find d base seg c (fuel + more) i = seg4Find d base seg c fuel i := by
  intro fuel
  induction fuel with
  | zero =>
    intro i more h
    cases more with
    | zero => rfl
    | succ more => rw [Nat.zero_add,seg4Find,seg4Find,ite_eq_right (by omega)]
  | succ fuel ih =>
    intro i more h
    rw [Nat.succ_add]
    simp only [seg4Find,ih (i+1) more (by omega)]

/-- Format 4 lookup (raw result; `0` = missing glyph). -/
def lookup4 (d : ByteArray) (base length seg c : Nat) : Option Nat := do
  let i ← seg4Find d base seg c seg 0
  let start ← u16At d (base + 16 + 2 * seg + 2 * i)
  if c < start then none else
  let delta ← u16At d (base + 16 + 4 * seg + 2 * i)
  let roPos := base + 16 + 6 * seg + 2 * i
  let ro ← u16At d roPos
  if ro = 0 then some ((c + delta) % 65536)
  else
    let addr ← glyphAddress base length seg i ro (c - start)
    let g ← u16At d addr
    if g = 0 then some 0 else some ((g + delta) % 65536)

/-- Format 12 group search over at most `fuel` groups (called with `fuel = nGroups`). -/
def group12Find (d : ByteArray) (base c : Nat) : Nat → Nat → Option Nat
  | 0, _ => none
  | fuel + 1, k =>
    match u32At d (base + 16 + 12 * k), u32At d (base + 20 + 12 * k),
        u32At d (base + 24 + 12 * k) with
    | some s, some e, some g =>
      if s ≤ c ∧ c ≤ e then some (g + (c - s)) else group12Find d base c fuel (k + 1)
    | _, _, _ => none

private def CmapRecord.lookup (m : CmapRecord) (d : ByteArray) (c : Nat) : Option Nat :=
  match m.sub with
  | .f4 seg => lookup4 d m.base m.length seg c
  | .f6 first count =>
    if first ≤ c ∧ c < first + count then u16At d (m.base + 10 + 2 * (c - first)) else none
  | .f12 n => group12Find d m.base c n 0

/-- Look `c` up in subtable `(p, e)`; a result `0` or `≥ numGlyphs` is no glyph. -/
def Cmap.lookupIn (f : Cmap) (p e c : Nat) : Option Nat :=
  match f.records.find? (fun m => m.platform == p && m.encoding == e) with
  | some m =>
    match m.lookup f.bytes c with
    | some g => if 0 < g ∧ g < f.numGlyphs then some g else none
    | none => none
  | none => none

/-! ### Search by halves in format 12

A font can have a group for each code point. The groups are in order, so the search needs one round for each bit of
their number. -/

/-- The first group from `lo` on, before `hi`, that ends at `c` or later. It is `hi` if there is none. -/
def groupSearch (d : ByteArray) (base c lo hi : Nat) : Nat :=
  if lo < hi then
    let mid := (lo + hi) / 2
    match u32At d (base + 20 + 12 * mid) with
    | some e => if e < c then groupSearch d base c (mid+1) hi else groupSearch d base c lo mid
    | none => lo
  else lo
termination_by hi - lo
decreasing_by all_goals omega

/-- `groupSearch` with the number of its rounds. Each round reads one word of the font. -/
def groupSearchW (d : ByteArray) (base c lo hi : Nat) : Nat × Nat :=
  if lo < hi then
    let mid := (lo + hi) / 2
    match u32At d (base + 20 + 12 * mid) with
    | some e =>
      let r := if e < c then groupSearchW d base c (mid+1) hi else groupSearchW d base c lo mid
      (r.1,r.2+1)
    | none => (lo,1)
  else (lo,0)
termination_by hi - lo
decreasing_by all_goals omega

/-- The count is of the search itself, and it is at most one more than the binary logarithm of the interval. -/
theorem groupSearchW_spec (d : ByteArray) (base c lo hi : Nat) :
    (groupSearchW d base c lo hi).1 = groupSearch d base c lo hi ∧
      (groupSearchW d base c lo hi).2 ≤ Nat.log2 (hi - lo) + 1 ∧
      (hi ≤ lo → (groupSearchW d base c lo hi).2 = 0) := by
  have half : ∀ n m w : Nat, 0 < n → m ≤ n / 2 → w ≤ Nat.log2 m + 1 → (m = 0 → w = 0) → w ≤ Nat.log2 n := by
    intro n m w pos le bound zero
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [zero h]; omega
    · have a := Nat.log2_self_le (n := m) (by omega)
      refine Nat.le_trans bound ((Nat.le_log2 (by omega)).2 ?_)
      rw [Nat.pow_succ]
      omega
  fun_induction groupSearch d base c lo hi with
  | case1 lo hi lt mid e he small ih =>
    rw [groupSearchW]
    simp only [lt,↓reduceIte,show (lo+hi)/2 = mid from rfl,he,small]
    exact ⟨ih.1,by have := half (hi-lo) (hi-(mid+1)) _ (by omega) (by omega) ih.2.1 (fun h => ih.2.2 (by omega)); omega,
      fun h => by omega⟩
  | case2 lo hi lt mid e he big ih =>
    rw [groupSearchW]
    simp only [lt,↓reduceIte,show (lo+hi)/2 = mid from rfl,he,big]
    exact ⟨ih.1,by have := half (hi-lo) (mid-lo) _ (by omega) (by omega) ih.2.1 (fun h => ih.2.2 (by omega)); omega,
      fun h => by omega⟩
  | case3 lo hi lt mid none =>
    rw [groupSearchW]
    simp only [lt,↓reduceIte,show (lo+hi)/2 = mid from rfl,none]
    exact ⟨by trivial,by omega,fun h => by omega⟩
  | case4 lo hi no =>
    rw [groupSearchW]
    simp [no]

/-- Groups in order do not overlap and end at the last code point, so there are at most as many as code points. -/
theorem groupsSorted_count {d : ByteArray} {base : Nat} : ∀ {n k next : Nat},
    groupsSorted d base n k next = true → n ≤ 0x110000 - next := by
  intro n
  induction n with
  | zero => intros; omega
  | succ n ih =>
    intro k next ok
    rw [groupsSorted] at ok
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    rename_i good
    simp at good
    have := ih ok
    omega

private def groupAt (d : ByteArray) (base c n : Nat) : Option Nat :=
  let k := groupSearch d base c 0 n
  if k < n then group12Find d base c 1 k else none

private def CmapRecord.lookupFast (m : CmapRecord) (d : ByteArray) (c : Nat) : Option Nat :=
  match m.sub with
  | .f12 n => groupAt d m.base c n
  | _ => m.lookup d c

/-- `Cmap.lookupIn` with a search by halves in the groups of format 12. Compiled code runs this one. -/
def Cmap.lookupInFast (f : Cmap) (p e c : Nat) : Option Nat :=
  match f.records.find? (fun m => m.platform == p && m.encoding == e) with
  | some m =>
    match m.lookupFast f.bytes c with
    | some g => if 0 < g ∧ g < f.numGlyphs then some g else none
    | none => none
  | none => none

private theorem u32At_ok {d : ByteArray} {i : Nat} (h : i + 3 < d.size) : ∃ v, u32At d i = some v := by
  simp [u32At,h]

-- The ends of ordered groups grow, and a group starts behind the end of each earlier one.
private theorem sorted_from {d : ByteArray} {base : Nat} : ∀ {n k next : Nat}, groupsSorted d base n k next = true →
    ∀ i, k ≤ i → i < k + n → ∃ s e, u32At d (base + 16 + 12*i) = some s ∧ u32At d (base + 20 + 12*i) = some e ∧
      next ≤ s ∧ s ≤ e := by
  intro n
  induction n with
  | zero => intro k next _ i a b; omega
  | succ n ih =>
    intro k next ok i a b
    rw [groupsSorted] at ok
    split at ok <;> try contradiction
    rename_i start stop h1 h2
    split at ok <;> try contradiction
    rename_i good
    simp at good
    rcases Nat.eq_or_lt_of_le a with rfl | lt
    · exact ⟨start,stop,h1,h2,by omega,by omega⟩
    · obtain ⟨s,e,x,y,le,se⟩ := ih ok i lt (by omega)
      exact ⟨s,e,x,y,by omega,se⟩

private theorem sorted_after {d : ByteArray} {base : Nat} : ∀ {n k next : Nat}, groupsSorted d base n k next = true →
    ∀ i j, k ≤ i → i < j → j < k + n → ∀ e s, u32At d (base + 20 + 12*i) = some e →
      u32At d (base + 16 + 12*j) = some s → e < s := by
  intro n
  induction n with
  | zero => intro k next _ i j a b c; omega
  | succ n ih =>
    intro k next ok i j a b c e s he hs
    rw [groupsSorted] at ok
    split at ok <;> try contradiction
    rename_i start stop h1 h2
    split at ok <;> try contradiction
    rcases Nat.eq_or_lt_of_le a with rfl | lt
    · obtain ⟨s',_,x,_,le,_⟩ := sorted_from ok j b (by omega)
      rw [hs] at x; rw [he] at h2
      cases x; cases h2; omega
    · exact ih ok i j lt b (by omega) e s he hs

-- All groups before the found one end before `c`, and the found one does not.
private theorem search_spec {d : ByteArray} {base c n : Nat} (ok : groupsSorted d base n 0 0 = true) :
    ∀ lo hi, lo ≤ hi → hi ≤ n → (∀ i < lo, ∀ e, u32At d (base + 20 + 12*i) = some e → e < c) →
      (hi < n → ∀ e, u32At d (base + 20 + 12*hi) = some e → c ≤ e) →
      let k := groupSearch d base c lo hi
      k ≤ n ∧ (∀ i < k, ∀ e, u32At d (base + 20 + 12*i) = some e → e < c) ∧
        (k < n → ∀ e, u32At d (base + 20 + 12*k) = some e → c ≤ e) := by
  intro lo hi
  fun_induction groupSearch d base c lo hi with
  | case1 lo hi lt mid e he small ih =>
    intro _ le before after
    refine ih (by omega) le (fun i hi' x hx => ?_) after
    rcases Nat.lt_or_ge i mid with less | ge
    · obtain ⟨s,e',hs,he',_,se⟩ := sorted_from ok mid (by omega) (by omega)
      have := sorted_after ok i mid (by omega) less (by omega) x s hx hs
      rw [he] at he'; cases he'; omega
    · obtain rfl : i = mid := by omega
      rw [he] at hx; cases hx; exact small
  | case2 lo hi lt mid e he big ih =>
    intro _ le before after
    refine ih (by omega) (by omega) before (fun _ x hx => ?_)
    rw [he] at hx; cases hx; omega
  | case3 lo hi lt mid none =>
    intro _ le _ _
    obtain ⟨_,e,_,he,_⟩ := sorted_from ok mid (by omega) (by omega)
    rw [none] at he; contradiction
  | case4 lo hi no =>
    intro a le before after
    obtain rfl : lo = hi := by omega
    exact ⟨le,before,after⟩

-- The search in order passes every group that ends before `c`.
private theorem find_skip {d : ByteArray} {base c n : Nat} (ok : groupsSorted d base n 0 0 = true)
    (room : base + 16 + 12*n ≤ d.size) (m : Nat) (le : m ≤ n)
    (before : ∀ i < m, ∀ e, u32At d (base + 20 + 12*i) = some e → e < c) :
    group12Find d base c n 0 = group12Find d base c (n-m) m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [ih (by omega) fun i h => before i (by omega)]
    obtain ⟨s,e,hs,he,_⟩ := sorted_from ok m (by omega) (by omega)
    obtain ⟨g,hg⟩ := u32At_ok (d := d) (i := base + 24 + 12*m) (by omega)
    have less := before m (by omega) e he
    rw [show n - m = (n - (m+1)) + 1 by omega,group12Find,hs,he,hg]
    simp only
    rw [ite_eq_right (by omega)]

-- Behind a group that starts after `c` nothing contains `c`.
private theorem find_none {d : ByteArray} {base c n : Nat} :
    ∀ fuel k, k + fuel ≤ n → (∀ i, k ≤ i → i < n → ∀ s, u32At d (base + 16 + 12*i) = some s → c < s) →
      group12Find d base c fuel k = none := by
  intro fuel
  induction fuel with
  | zero => intro k _ _; rfl
  | succ fuel ih =>
    intro k le late
    rw [group12Find]
    split
    · rename_i s e g hs _ _
      have := late k (Nat.le_refl _) (by omega) s hs
      rw [ite_eq_right (by omega)]
      exact ih (k+1) (by omega) fun i a => late i (by omega)
    · rfl

/-- The search by halves finds what the search in order finds, for groups in order that lie in the table. -/
private theorem groupAt_eq {d : ByteArray} {base c n : Nat} (ok : groupsSorted d base n 0 0 = true)
    (room : base + 16 + 12*n ≤ d.size) : groupAt d base c n = group12Find d base c n 0 := by
  obtain ⟨le,before,after⟩ := search_spec (c := c) ok 0 n (by omega) (Nat.le_refl _) (by omega) (by omega)
  rw [groupAt]
  rw [find_skip ok room _ le before]
  generalize groupSearch d base c 0 n = k at *
  split
  · rename_i lt
    obtain ⟨s,e,hs,he,_⟩ := sorted_from ok k (by omega) (by omega)
    obtain ⟨g,hg⟩ := u32At_ok (d := d) (i := base + 24 + 12*k) (by omega)
    have high := after lt e he
    have one (fuel : Nat) : group12Find d base c (fuel+1) k =
        if s ≤ c ∧ c ≤ e then some (g + (c - s)) else group12Find d base c fuel (k+1) := by
      rw [group12Find,hs,he,hg]
    have single := one 0
    rw [Nat.zero_add] at single
    rw [show n - k = (n - (k+1)) + 1 by omega,one (n - (k+1)),single]
    split
    · rfl
    · rw [group12Find,find_none (n := n) _ _ (by omega)]
      intro i a b s' hs'
      have := sorted_after ok k i (by omega) (by omega) (by omega) e s' he hs'
      omega
  · rw [show n - k = 0 by omega]; rfl

/-- Both searches give the same glyph for every accepted font. -/
@[csimp] theorem Cmap.lookupIn_eq_fast : @Cmap.lookupIn = @Cmap.lookupInFast := by
  funext f p e c
  unfold Cmap.lookupIn Cmap.lookupInFast
  split
  · rename_i m found
    have mem := List.mem_of_find?_eq_some found
    have same : m.lookupFast f.bytes c = m.lookup f.bytes c := by
      have range := f.ranges m mem
      have order := f.inOrder m mem
      unfold CmapRecord.InOrder at order
      unfold CmapRecord.lookupFast
      cases h : m.sub with
      | f12 n =>
        rw [h] at range order
        have plain : m.lookup f.bytes c = group12Find f.bytes m.base c n 0 := by simp only [CmapRecord.lookup,h]
        rw [plain]
        exact groupAt_eq order (by simp only [CmapSub.minimum] at range; omega)
      | f4 seg => simp [CmapRecord.lookup,h]
      | f6 first count => simp [CmapRecord.lookup,h]
    rw [same]
  · rfl

/-- First success of a list of lookups `(platform, encoding, code)`. -/
def Cmap.firstOf (f : Cmap) : List (Nat × Nat × Nat) → Option Nat
  | [] => none
  | (p, e, c) :: rest =>
    match f.lookupIn p e c with
    | some g => some g
    | none => f.firstOf rest

/-- A lookup succeeds only with a real glyph: `0 < gid < numGlyphs`. -/
theorem Cmap.lookupIn_lt {f : Cmap} {p e c g : Nat} (h : f.lookupIn p e c = some g) :
    0 < g ∧ g < f.numGlyphs := by
  unfold Cmap.lookupIn at h
  split at h
  · split at h
    · split at h
      · cases h; assumption
      · cases h
    · cases h
  · cases h

/-- The glyph of a Unicode scalar value through the Unicode cmaps. -/
def Cmap.glyphOfUnicode (f : Cmap) (u : Nat) : Option Nat :=
  f.firstOf [(3, 10, u), (0, 6, u), (0, 4, u), (3, 1, u), (0, 3, u), (0, 2, u), (0, 1, u),
    (0, 0, u)]

/-- Trying several encoding records cannot weaken the font's glyph bound. -/
theorem Cmap.firstOf_lt (f : Cmap) (queries : List (Nat × Nat × Nat)) (g : Nat)
    (h : f.firstOf queries = some g) : 0 < g ∧ g < f.numGlyphs := by
  induction queries with
  | nil => cases h
  | cons q qs ih =>
    obtain ⟨p, e, c⟩ := q
    rw [firstOf] at h
    cases hl : f.lookupIn p e c with
    | none => rw [hl] at h; exact ih h
    | some j => rw [hl] at h; cases h; exact lookupIn_lt hl

/-- A successful Unicode lookup always returns a nonzero in-range glyph id. -/
theorem Cmap.glyphOfUnicode_lt {f : Cmap} {u g : Nat} (h : f.glyphOfUnicode u = some g) :
    0 < g ∧ g < f.numGlyphs := f.firstOf_lt _ _ h

end LeanGtk.Sfnt
