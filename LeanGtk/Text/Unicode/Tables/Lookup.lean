/-!
# Unicode property lookup (Plan.md §3.1, §4.4 T-2, T-4, T-8)

A table records only changes of value, starting at U+0000. Each entry is eight ASCII
hex digits, six for the start code point and two for a label index. Keeping the encoded
ranges in a literal avoids thousands of Lean declarations per property. Binary search
takes logarithmic time with constant stack space.
-/

namespace LeanGtk.Unicode

/-- Generated range starts and their corresponding UCD property labels. -/
structure RangeTable where
  ranges : ByteArray
  labels : Array String
  fallback : String

namespace RangeTable

private def digit (b : ByteArray) (i : Nat) : Nat :=
  let c := (b[i]?.getD 48).toNat
  if c ≤ 57 then c - 48 else c - 87

private def octet (b : ByteArray) (i : Nat) : Nat :=
  16 * digit b i + digit b (i + 1)

private def start (b : ByteArray) (i : Nat) : Nat :=
  let pos := 8*i
  65536 * octet b pos + 256 * octet b (pos+2) + octet b (pos+4)

-- First entry strictly above the query, or the table size.
private def upperBound (b : ByteArray) (cp lo hi : Nat) : Nat :=
  if lo < hi then
    let mid := (lo + hi) / 2
    if start b mid ≤ cp then upperBound b cp (mid+1) hi
    else upperBound b cp lo mid
  else lo
termination_by hi - lo
decreasing_by all_goals omega

/-- Look up a code point. Numbers beyond U+10FFFF return the property's fallback label.
Out-of-bounds reads are total even for an empty table. -/
def lookup (t : RangeTable) (cp : Nat) : String :=
  if cp > 0x10FFFF then t.fallback
  else
    let limit := upperBound t.ranges cp 0 (t.ranges.size / 8)
    if limit == 0 then t.fallback
    else t.labels[octet t.ranges (8 * (limit-1) + 6)]?.getD t.fallback

/-! ## A claim about every code point from one walk over the entries

The kernel cannot run the search: it is no structural recursion, and the bytes of a long literal are expensive to make.
`lookup_all` replaces it. The label of a code point is that of an entry whose range has it, so a claim about each
entry is a claim about all code points. `Entries` checks a claim on the characters of the literal, once from
the left to the right. Nothing is assumed about the order of the entries. -/

private theorem upperBound_spec (b : ByteArray) (cp n lo hi : Nat) (le : lo ≤ hi) (top : hi ≤ n)
    (below : 0 < lo → start b (lo-1) ≤ cp) (above : hi < n → cp < start b hi) :
    let i := upperBound b cp lo hi
    i ≤ n ∧ (0 < i → start b (i-1) ≤ cp) ∧ (i < n → cp < start b i) := by
  induction lo,hi using upperBound.induct (b := b) (cp := cp) with
  | case1 lo hi less mid small ih =>
    rw [upperBound,ite_eq_left less]
    dsimp only
    rw [ite_eq_left small]
    exact ih (by omega) top (fun _ => by simpa using small) above
  | case2 lo hi less mid large ih =>
    rw [upperBound,ite_eq_left less]
    dsimp only
    rw [ite_eq_right large]
    exact ih (by omega) (by omega) below fun _ => by omega
  | case3 lo hi stop =>
    rw [upperBound,ite_eq_right stop]
    obtain rfl : lo = hi := by omega
    exact ⟨top,below,above⟩

private def digitOf (c : Char) : Nat := if c.toNat ≤ 57 then c.toNat - 48 else c.toNat - 87

private def startOf : List Char → Nat
  | a :: b :: c :: d :: e :: f :: _ =>
    65536 * (16 * digitOf a + digitOf b) + 256 * (16 * digitOf c + digitOf d) + (16 * digitOf e + digitOf f)
  | _ => 0x110000

/-- The claim holds for each entry: its first code point, the first one after its range, and the index of its
label. The table begins with U+0000 and has ASCII characters only. -/
def Entries (ok : Nat → Nat → Nat → Bool) (cs : List Char) : Bool :=
  startOf cs == 0 && cs.length % 8 == 0 && cs.all (fun c => c.toNat < 128) && walk cs
where
  /-- The claim for each entry from here on. -/
  walk : List Char → Bool
    | a :: b :: c :: d :: e :: f :: g :: h :: rest =>
      ok (startOf [a,b,c,d,e,f]) (startOf rest) (16 * digitOf g + digitOf h) && walk rest
    | _ => true

private theorem bytes_ascii (cs : List Char) (ascii : ∀ c ∈ cs, c.toNat < 128) (i : Nat) :
    (String.ofList cs).toUTF8[i]? = cs[i]?.map fun c => c.toNat.toUInt8 := by
  have all : (String.ofList cs).toUTF8.data = (cs.map fun c => c.toNat.toUInt8).toArray := by
    change (String.ofList cs).toByteArray.data = _
    rw [String.toByteArray_ofList]
    clear i
    induction cs with
    | nil => rfl
    | cons c cs ih =>
      have small : c.val.toNat < 128 := ascii c (.head _)
      have one : String.utf8EncodeChar c = [c.toNat.toUInt8] := by
        unfold String.utf8EncodeChar
        simp only [show c.val.toNat ≤ 0x7f by omega,↓reduceIte]
        rfl
      rw [List.utf8Encode_cons,List.utf8Encode_singleton,one,ByteArray.data_append,
        ih fun c mem => ascii c (.tail _ mem)]
      simp [List.toByteArray,List.toByteArray.loop,ByteArray.push]
  have get (b : ByteArray) : b[i]? = b.data[i]? := by
    by_cases room : i < b.size
    · rw [getElem?_pos b i room,Array.getElem?_eq_getElem room]; rfl
    · rw [getElem?_neg b i room,Array.getElem?_eq_none (Nat.le_of_not_lt room)]
  rw [get,all,List.getElem?_toArray,List.getElem?_map]

private theorem digit_eq (cs : List Char) (ascii : ∀ c ∈ cs, c.toNat < 128) (i : Nat) :
    digit (String.ofList cs).toUTF8 i = (cs[i]?.map digitOf).getD 0 := by
  unfold digit
  rw [bytes_ascii cs ascii]
  cases at' : cs[i]? with
  | none => rfl
  | some c =>
    have small := ascii c (List.mem_of_getElem? at')
    have : c.toNat.toUInt8.toNat = c.toNat := by simp; omega
    simp only [Option.map_some,Option.getD_some,this,digitOf]

private theorem startOf_eq (cs : List Char) (ascii : ∀ c ∈ cs, c.toNat < 128) (i : Nat) (room : 8*i+6 ≤ cs.length) :
    start (String.ofList cs).toUTF8 i = startOf (cs.drop (8*i)) := by
  have get (k : Nat) (h : k < 6) : cs[8*i+k]? = (cs.drop (8*i))[k]? := by rw [List.getElem?_drop]
  have long : 6 ≤ (cs.drop (8*i)).length := by rw [List.length_drop]; omega
  simp only [start,octet,digit_eq cs ascii,Nat.add_assoc]
  rw [show 8*i = 8*i+0 from rfl,get 0 (by omega),get 1 (by omega),get 2 (by omega),get (2+1) (by omega),
    get 4 (by omega),get (4+1) (by omega)]
  generalize cs.drop (8*i+0) = ds at *
  match ds,long with
  | a :: b :: c :: d :: e :: f :: _,_ => simp [startOf,Nat.add_assoc]

private theorem walk_spec {ok : Nat → Nat → Nat → Bool} {cs : List Char} (h : Entries.walk ok cs = true) (i : Nat)
    (room : 8*i+8 ≤ cs.length) :
    ok (startOf (cs.drop (8*i))) (startOf (cs.drop (8*(i+1))))
      (16 * ((cs[8*i+6]?.map digitOf).getD 0) + (cs[8*i+7]?.map digitOf).getD 0) = true := by
  induction i generalizing cs with
  | zero =>
    match cs,room with
    | a :: b :: c :: d :: e :: f :: g :: k :: rest,_ =>
      simp only [Entries.walk,Bool.and_eq_true] at h
      simpa [startOf] using h.1
  | succ i ih =>
    match cs,room with
    | a :: b :: c :: d :: e :: f :: g :: k :: rest,room =>
      simp only [Entries.walk,Bool.and_eq_true] at h
      have := ih h.2 (by simp only [List.length_cons] at room; omega)
      simpa [show 8*(i+1) = 8*i+1+1+1+1+1+1+1+1 by omega,show 8*(i+1+1) = 8*(i+1)+1+1+1+1+1+1+1+1 by omega,
        show 8*i+1+1+1+1+1+1+1+1+6 = 8*i+6+1+1+1+1+1+1+1+1 by omega,
        show 8*i+1+1+1+1+1+1+1+1+7 = 8*i+7+1+1+1+1+1+1+1+1 by omega] using this

/-- **Each code point is in the range of an entry that gives its label.** -/
theorem lookup_all {ok : Nat → Nat → Nat → Bool} {cs : List Char} (h : Entries ok cs = true) (labels : Array String)
    (fallback : String) {cp : Nat} (valid : cp ≤ 0x10FFFF) :
    ∃ first next label, ok first next label = true ∧ first ≤ cp ∧ cp < next ∧
      lookup ⟨(String.ofList cs).toUTF8,labels,fallback⟩ cp = labels[label]?.getD fallback := by
  simp only [Entries,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨zero,whole⟩,ascii⟩,walk⟩ := h
  have size : (String.ofList cs).toUTF8.size = cs.length := by
    have last (i : Nat) := bytes_ascii cs ascii i
    generalize (String.ofList cs).toUTF8 = b at last
    have one := last b.size
    have two := last cs.length
    rw [getElem?_neg b _ (Nat.lt_irrefl _)] at one
    rw [List.getElem?_eq_none (Nat.le_refl _)] at two
    have le := List.getElem?_eq_none_iff.mp (Option.map_eq_none_iff.mp one.symm)
    by_cases h : cs.length < b.size
    · rw [getElem?_pos b _ h] at two; cases two
    · omega
  have some_entry : 8 ≤ cs.length := by
    have : cs.length ≠ 0 := fun no => by
      rw [List.eq_nil_of_length_eq_zero no] at zero; exact absurd zero (by decide)
    omega
  have spec := upperBound_spec (String.ofList cs).toUTF8 cp (cs.length/8) 0 (cs.length/8) (Nat.zero_le _) (Nat.le_refl _)
    (fun no => absurd no (Nat.lt_irrefl _)) (fun no => absurd no (Nat.lt_irrefl _))
  unfold lookup
  rw [ite_eq_right (by omega)]
  dsimp only
  rw [size]
  generalize upperBound (String.ofList cs).toUTF8 cp 0 (cs.length/8) = limit at *
  obtain ⟨top,below,above⟩ := spec
  have start0 := startOf_eq cs ascii 0 (by omega)
  rw [Nat.mul_zero,List.drop_zero,zero] at start0
  cases limit with
  | zero => have := above (by omega); omega
  | succ i =>
    have entry := walk_spec walk i (by omega)
    refine ⟨_,_,_,entry,?_,?_,?_⟩
    · rw [← startOf_eq cs ascii i (by omega)]; exact below (by omega)
    · by_cases last : i+1 < cs.length/8
      · rw [← startOf_eq cs ascii (i+1) (by omega)]; exact above last
      · rw [List.drop_eq_nil_of_le (by omega)]; exact Nat.lt_succ_of_le valid
    · simp only [Nat.add_one_sub_one,Nat.add_one_ne_zero,beq_iff_eq,↓reduceIte,octet,digit_eq cs ascii]

end RangeTable
end LeanGtk.Unicode
