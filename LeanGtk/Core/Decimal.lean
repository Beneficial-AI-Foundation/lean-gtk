import Std.Data.String.ToNat

/-! # Decimal numbers in untrusted text (Plan.md §3.7, §4.10 B-6)

`String.toNat?` follows Lean's own syntax, which allows `_` between digits: it reads `7_01` as
701. No format that lean-gtk reads from outside has such separators, so text from a display
server, a bus, the environment or a user is read with `nat?`. It takes digits only. The caller
states the largest useful value. The reader stops growing the number once it is above that, so a
long run of digits costs one pass over the text and no big arithmetic.
-/

namespace LeanGtk.Decimal

/-- At least one character, and nothing but the digits `0` to `9`. -/
def digits (s : String) : Bool := !s.isEmpty && s.all Char.isDigit

/-- One more digit, unless the text is refused already. -/
def next (most : Nat) (value : Option Nat) (c : Char) : Option Nat :=
  match value with
  | none => none
  | some n =>
    if c.isDigit then
      let m := 10 * n + (c.toNat - '0'.toNat)
      if m ≤ most then some m else none
    else none

/-- The number that `s` writes with digits only, if it is at most `most`. Leading zeros are
allowed. Signs, spaces, separators and the empty text are refused. -/
def nat? (most : Nat) (s : String) : Option Nat :=
  if s.isEmpty then none else s.foldl (next most) (some 0)

/-- Like `nat?`, with an optional `-` in front. The bound holds for the magnitude. -/
def int? (most : Nat) (s : String) : Option Int :=
  if s.startsWith "-" then (nat? most (s.drop 1).toString).map fun n => -(n : Int)
  else (nat? most s).map fun n => (n : Int)

private theorem fold_none (most : Nat) (l : List Char) : l.foldl (next most) none = none := by
  induction l with
  | nil => rfl
  | cons _ _ ih => exact ih

private theorem le_ofDigitChars (l : List Char) (n : Nat) : n ≤ Nat.ofDigitChars 10 l n := by
  induction l generalizing n with
  | nil => simp
  | cons c l ih =>
    rw [Nat.ofDigitChars_cons]
    exact Nat.le_trans (by omega) (ih _)

private theorem fold_eq (most : Nat) (l : List Char) (n : Nat) (h : n ≤ most) :
    l.foldl (next most) (some n) =
      if l.all Char.isDigit = true ∧ Nat.ofDigitChars 10 l n ≤ most
      then some (Nat.ofDigitChars 10 l n) else none := by
  induction l generalizing n with
  | nil => simp [h]
  | cons c l ih =>
    rw [List.foldl_cons,Nat.ofDigitChars_cons,List.all_cons]
    by_cases d : c.isDigit = true
    · by_cases b : 10 * n + (c.toNat - '0'.toNat) ≤ most
      · simp only [next,d,↓reduceIte,b,Bool.true_and]
        exact ih _ b
      · have big := le_ofDigitChars l (10 * n + (c.toNat - '0'.toNat))
        simp only [next,d,↓reduceIte,b,fold_none]
        rw [ite_eq_right (fun k => b (Nat.le_trans big k.2))]
    · simp [next,d,fold_none]

/-- `nat?` accepts exactly the texts of digits only whose value is at most the bound, and gives
them the value that `String.toNat?` gives. -/
theorem nat?_eq (most : Nat) (s : String) :
    nat? most s = if digits s then s.toNat?.filter (· ≤ most) else none := by
  unfold nat? digits
  by_cases e : s.isEmpty = true
  · simp [e]
  · have all : s.all Char.isDigit = s.toList.all Char.isDigit := by simp
    simp only [e,Bool.false_eq_true,↓reduceIte,Bool.not_false,Bool.true_and]
    rw [String.foldl_eq_foldl_toList,fold_eq _ _ _ (Nat.zero_le _),all]
    by_cases d : s.toList.all Char.isDigit = true
    · have each := List.all_eq_true.mp d
      have ne : s ≠ "" := by intro h; subst h; simp at e
      have plain : s.toList.filter (· != '_') = s.toList := by
        apply List.filter_eq_self.mpr
        intro c hc
        have := each c hc
        by_cases u : c = '_'
        · subst u; exact absurd this (by decide)
        · simp [u]
      rw [String.toNat?_eq_some_ofDigitChars (String.isNat_of_isDigit ne each),plain]
      simp only [d,true_and,↓reduceIte,Option.filter]
      by_cases b : Nat.ofDigitChars 10 s.toList 0 ≤ most <;> simp [b]
    · simp [d]

/-- What `nat?` accepts was accepted before with the same value, and is within the bound. -/
theorem nat?_sound {most : Nat} {s : String} {n : Nat} (h : nat? most s = some n) :
    s.toNat? = some n ∧ n ≤ most ∧ ∀ c ∈ s.toList, c.isDigit = true := by
  rw [nat?_eq] at h
  split at h
  · rename_i d
    obtain ⟨a,b⟩ := Option.filter_eq_some_iff.mp h
    refine ⟨a,by simpa using b,?_⟩
    simp only [digits,Bool.and_eq_true] at d
    simpa using d.2
  · contradiction

end LeanGtk.Decimal
