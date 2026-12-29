/-!
# The storable universe

Plan.md §5.3 (local state "needs `Storable` (derivable): the store holds a typed universe of
values, so no unsafe cast is needed, and local state can be saved and restored"), task 1.9.

`LeanGtk.Value` is that universe: unit, booleans, integers, strings, byte strings, lists,
records (named fields, in order) and variants (a tag and a payload). It is a plain inductive
type, so values can be compared (`DecidableEq`, written by hand because the deriving handler
does not support nested inductives) and printed (`Repr`, written by hand and structurally: the derived one is compiled as a `partial`
function, which the environment scan rejects); nothing here performs any effect.
-/

namespace LeanGtk

/-- A value of the storable universe. Records keep their fields in order; a record may carry
any field names (the decoders of `Storable` look fields up by name). -/
inductive Value where
  /-- The single value of `Unit`. -/
  | unit
  /-- A boolean. -/
  | bool (b : Bool)
  /-- An integer (natural numbers are stored as non-negative integers). -/
  | int (i : Int)
  /-- A string. -/
  | string (s : String)
  /-- A byte string. -/
  | bytes (b : ByteArray)
  /-- A list of values. -/
  | list (xs : List Value)
  /-- A record: named fields in order. -/
  | record (fields : List (String × Value))
  /-- A variant: a constructor tag and its payload. -/
  | variant (tag : String) (payload : Value)
  deriving Inhabited

namespace Value

/-- The constructor name of a value, for messages and tests. -/
def kind : Value → String
  | unit => "unit"
  | bool _ => "bool"
  | int _ => "int"
  | string _ => "string"
  | bytes _ => "bytes"
  | list _ => "list"
  | record _ => "record"
  | variant _ _ => "variant"

/-- The position of a value's constructor in the declaration (0 to 7); used to rule out
equality between different constructors in `decEq`. -/
def tag : Value → Nat
  | unit => 0
  | bool _ => 1
  | int _ => 2
  | string _ => 3
  | bytes _ => 4
  | list _ => 5
  | record _ => 6
  | variant _ _ => 7

mutual

/-- Decides equality of two values. -/
def decEq (a b : Value) : Decidable (a = b) :=
  if ht : a.tag = b.tag then
    match a, b, ht with
    | unit, unit, _ => isTrue rfl
    | bool x, bool y, _ =>
      if h : x = y then isTrue (h ▸ rfl) else isFalse (fun e => by cases e; exact h rfl)
    | int x, int y, _ =>
      if h : x = y then isTrue (h ▸ rfl) else isFalse (fun e => by cases e; exact h rfl)
    | string x, string y, _ =>
      if h : x = y then isTrue (h ▸ rfl) else isFalse (fun e => by cases e; exact h rfl)
    | bytes x, bytes y, _ =>
      if h : x = y then isTrue (h ▸ rfl) else isFalse (fun e => by cases e; exact h rfl)
    | list xs, list ys, _ =>
      match decEqList xs ys with
      | isTrue h => isTrue (h ▸ rfl)
      | isFalse h => isFalse (fun e => by cases e; exact h rfl)
    | record xs, record ys, _ =>
      match decEqFields xs ys with
      | isTrue h => isTrue (h ▸ rfl)
      | isFalse h => isFalse (fun e => by cases e; exact h rfl)
    | variant s x, variant t y, _ =>
      if hs : s = t then
        match decEq x y with
        | isTrue h => isTrue (hs ▸ h ▸ rfl)
        | isFalse h => isFalse (fun e => by cases e; exact h rfl)
      else isFalse (fun e => by cases e; exact hs rfl)
  else isFalse (fun e => ht (e ▸ rfl))

/-- Decides equality of two lists of values. -/
def decEqList : (xs ys : List Value) → Decidable (xs = ys)
  | [], [] => isTrue rfl
  | [], _ :: _ => isFalse (fun e => by cases e)
  | _ :: _, [] => isFalse (fun e => by cases e)
  | x :: xs, y :: ys =>
    match decEq x y, decEqList xs ys with
    | isTrue h1, isTrue h2 => isTrue (h1 ▸ h2 ▸ rfl)
    | isFalse h, _ => isFalse (fun e => by cases e; exact h rfl)
    | _, isFalse h => isFalse (fun e => by cases e; exact h rfl)

/-- Decides equality of two lists of record fields. -/
def decEqFields : (xs ys : List (String × Value)) → Decidable (xs = ys)
  | [], [] => isTrue rfl
  | [], _ :: _ => isFalse (fun e => by cases e)
  | _ :: _, [] => isFalse (fun e => by cases e)
  | (s, x) :: xs, (t, y) :: ys =>
    if hs : s = t then
      match decEq x y, decEqFields xs ys with
      | isTrue h1, isTrue h2 => isTrue (hs ▸ h1 ▸ h2 ▸ rfl)
      | isFalse h, _ => isFalse (fun e => by cases e; exact h rfl)
      | _, isFalse h => isFalse (fun e => by cases e; exact h rfl)
    else isFalse (fun e => by cases e; exact hs rfl)

end

/-! ### Comparison without stack

A key, a local state and an environment value come from the application, and nothing limits how deep the lists
in them go. The recursion above uses stack for each level. Compiled code runs `sameWalk` instead, which keeps
the open comparisons in a list on the heap and stops at the first difference. -/

/-- Comparisons that are still to do. -/
inductive Pairs where
  /-- Two lists, item by item. -/
  | values (xs ys : List Value)
  /-- Two records, field by field. -/
  | fields (xs ys : List (String × Value))

/-- Both sides of an open comparison are equal. -/
def Pairs.Same : Pairs → Prop
  | .values xs ys => xs = ys
  | .fields xs ys => xs = ys

/-- A measure that falls with each round. -/
noncomputable def Pairs.cost : Pairs → Nat
  | .values xs _ => 1 + 2 * sizeOf xs
  | .fields xs _ => 1 + 2 * sizeOf xs

/-- Compare two values, and put what is inside them on the list. `none` is a difference. -/
@[inline] def enter (a b : Value) (rest : List Pairs) : Option (List Pairs) :=
  match a, b with
  | unit, unit => some rest
  | bool x, bool y => if x = y then some rest else none
  | int x, int y => if x = y then some rest else none
  | string x, string y => if x = y then some rest else none
  | bytes x, bytes y => if x = y then some rest else none
  | list xs, list ys => some (.values xs ys :: rest)
  | record xs, record ys => some (.fields xs ys :: rest)
  | variant s x, variant t y => if s = t then some (.values [x] [y] :: rest) else none
  | _, _ => none

private noncomputable def total (w : List Pairs) : Nat := (w.map Pairs.cost).sum

private theorem enter_cost {a b : Value} {rest out : List Pairs} (h : enter a b rest = some out) :
    total out < 2 * sizeOf a + 2 + total rest := by
  have pos (s : String) : 0 < sizeOf s := by cases s; simp; omega
  unfold enter at h
  split at h <;> try split at h
  all_goals first
    | contradiction
    | (cases h
       simp only [total,List.map_cons,List.sum_cons,Pairs.cost,Value.unit.sizeOf_spec,Value.bool.sizeOf_spec,
         Value.int.sizeOf_spec,Value.string.sizeOf_spec,Value.bytes.sizeOf_spec,Value.list.sizeOf_spec,
         Value.record.sizeOf_spec,Value.variant.sizeOf_spec,List.cons.sizeOf_spec,List.nil.sizeOf_spec]
       first
         | omega
         | (rename_i s _ _ _; have := pos s; omega)
         | (rename_i s _ _ _ _; have := pos s; omega))

private theorem enter_same {a b : Value} {rest : List Pairs} :
    (∃ out, enter a b rest = some out ∧ ∀ p ∈ out, p.Same) ↔ a = b ∧ ∀ p ∈ rest, p.Same := by
  unfold enter
  split <;> try split
  all_goals simp_all [Pairs.Same]
  intro same
  subst same
  cases a <;> simp_all
  rename_i no
  exact absurd rfl (no _ _ _ _ rfl rfl rfl)

/-- Work through the list of open comparisons. -/
def sameLoop (work : List Pairs) : Bool :=
  match work with
  | [] => true
  | .values [] [] :: rest => sameLoop rest
  | .values (x :: xs) (y :: ys) :: rest =>
    match _h : enter x y (.values xs ys :: rest) with
    | some out => sameLoop out
    | none => false
  | .fields [] [] :: rest => sameLoop rest
  | .fields ((s,x) :: xs) ((t,y) :: ys) :: rest =>
    if s = t then
      match _h : enter x y (.fields xs ys :: rest) with
      | some out => sameLoop out
      | none => false
    else false
  | _ => false
termination_by total work
decreasing_by
  all_goals first
    | (have := enter_cost _h
       simp only [total,List.map_cons,List.sum_cons,Pairs.cost,List.cons.sizeOf_spec,Prod.mk.sizeOf_spec] at this ⊢
       omega)
    | (simp only [total,List.map_cons,List.sum_cons,Pairs.cost]; omega)

private theorem sameLoop_iff (work : List Pairs) : sameLoop work = true ↔ ∀ p ∈ work, p.Same := by
  induction work using sameLoop.induct with
  | case1 => simp [sameLoop]
  | case2 rest ih => simp [sameLoop,ih,Pairs.Same]
  | case3 x xs y ys rest out h ih =>
    have e := enter_same (a := x) (b := y) (rest := .values xs ys :: rest)
    rw [sameLoop.eq_def]
    simp only
    split
    · rename_i h'
      cases h.symm.trans h'
      rw [ih]
      simp only [h,Option.some.injEq,exists_eq_left'] at e
      rw [e]
      simp [Pairs.Same,and_assoc]
    · rename_i h'; cases h.symm.trans h'
  | case4 x xs y ys rest h =>
    have e := enter_same (a := x) (b := y) (rest := .values xs ys :: rest)
    rw [sameLoop.eq_def]
    simp only
    split
    · rename_i h'; cases h.symm.trans h'
    · simp only [h,reduceCtorEq,false_and,exists_false,false_iff] at e
      simp only [Bool.false_eq_true,false_iff]
      intro all
      refine e ?_
      simp only [Pairs.Same,List.forall_mem_cons,List.cons.injEq] at all ⊢
      exact ⟨all.1.1,all.1.2,all.2⟩
  | case5 rest ih => simp [sameLoop,ih,Pairs.Same]
  | case6 x xs t y ys rest out h ih =>
    have e := enter_same (a := x) (b := y) (rest := .fields xs ys :: rest)
    rw [sameLoop.eq_def]
    simp only [↓reduceIte]
    split
    · rename_i h'
      cases h.symm.trans h'
      rw [ih]
      simp only [h,Option.some.injEq,exists_eq_left'] at e
      rw [e]
      simp [Pairs.Same,and_assoc]
    · rename_i h'; cases h.symm.trans h'
  | case7 x xs t y ys rest h =>
    have e := enter_same (a := x) (b := y) (rest := .fields xs ys :: rest)
    rw [sameLoop.eq_def]
    simp only [↓reduceIte]
    split
    · rename_i h'; cases h.symm.trans h'
    · simp only [h,reduceCtorEq,false_and,exists_false,false_iff] at e
      simp only [Bool.false_eq_true,false_iff]
      intro all
      refine e ?_
      simp only [Pairs.Same,List.forall_mem_cons,List.cons.injEq,Prod.mk.injEq,true_and] at all ⊢
      exact ⟨all.1.1,all.1.2,all.2⟩
  | case8 s x xs t y ys rest ne => simp [sameLoop,ne,Pairs.Same]
  | case9 work h₁ h₂ h₃ h₄ h₅ =>
    match work with
    | [] => exact (h₁ rfl).elim
    | .values [] [] :: _ => exact (h₂ _ rfl).elim
    | .values (_ :: _) (_ :: _) :: _ => exact (h₃ _ _ _ _ _ rfl).elim
    | .fields [] [] :: _ => exact (h₄ _ rfl).elim
    | .fields (_ :: _) (_ :: _) :: _ => exact (h₅ _ _ _ _ _ _ _ rfl).elim
    | .values [] (_ :: _) :: _ => simp [sameLoop,Pairs.Same]
    | .values (_ :: _) [] :: _ => simp [sameLoop,Pairs.Same]
    | .fields [] (_ :: _) :: _ => simp [sameLoop,Pairs.Same]
    | .fields (_ :: _) [] :: _ => simp [sameLoop,Pairs.Same]

private def sameAny (a b : Value) : Bool :=
  match enter a b [] with
  | some work => sameLoop work
  | none => false

private theorem sameAny_iff (a b : Value) : sameAny a b = true ↔ a = b := by
  have e := enter_same (a := a) (b := b) (rest := [])
  simp only [List.not_mem_nil,false_implies,implies_true,and_true] at e
  rw [← e,sameAny]
  split <;> simp_all [sameLoop_iff]

/-- Equality of two values, in constant stack. Numbers and strings, the usual keys, need no list. -/
def same (a b : Value) : Bool :=
  match a, b with
  | int x, int y => x == y
  | string x, string y => x == y
  | a, b => sameAny a b

/-- The loop decides equality. -/
theorem same_iff (a b : Value) : same a b = true ↔ a = b := by
  unfold same
  split
  · simp
  · simp
  · exact sameAny_iff ..

/-- `decEq` in constant stack. -/
def decEqWalk (a b : Value) : Decidable (a = b) := decidable_of_iff _ (same_iff a b)

/-- `decEqList` in constant stack. -/
def decEqListWalk (xs ys : List Value) : Decidable (xs = ys) :=
  decidable_of_iff (sameLoop [.values xs ys] = true) (by simp [sameLoop_iff,Pairs.Same])

/-- `decEqFields` in constant stack. -/
def decEqFieldsWalk (xs ys : List (String × Value)) : Decidable (xs = ys) :=
  decidable_of_iff (sameLoop [.fields xs ys] = true) (by simp [sameLoop_iff,Pairs.Same])

/-- Compiled code compares values with the loop. -/
@[csimp] theorem decEq_eq_decEqWalk : @decEq = @decEqWalk := by
  funext a b; exact Subsingleton.elim ..

/-- Compiled code compares lists with the loop. -/
@[csimp] theorem decEqList_eq_decEqListWalk : @decEqList = @decEqListWalk := by
  funext a b; exact Subsingleton.elim ..

/-- Compiled code compares records with the loop. -/
@[csimp] theorem decEqFields_eq_decEqFieldsWalk : @decEqFields = @decEqFieldsWalk := by
  funext a b; exact Subsingleton.elim ..

instance : DecidableEq Value := decEq

mutual

/-- Renders a value as Lean-like source text (structural, so the instance is not `partial`). -/
def toText : Value → String
  | unit => "Value.unit"
  | bool b => s!"(Value.bool {b})"
  | int i => s!"(Value.int {i})"
  | string t => s!"(Value.string {t.quote})"
  | bytes b => s!"(Value.bytes {b.data.toList})"
  | list xs => s!"(Value.list [{listText xs}])"
  | record fs => s!"(Value.record [{fieldsText fs}])"
  | variant t p => s!"(Value.variant {t.quote} {toText p})"

/-- Renders a list of values, comma-separated. -/
def listText : List Value → String
  | [] => ""
  | [x] => toText x
  | x :: xs => toText x ++ ", " ++ listText xs

/-- Renders a list of record fields as `(name, value)` pairs, comma-separated. -/
def fieldsText : List (String × Value) → String
  | [] => ""
  | [(n, x)] => s!"({n.quote}, {toText x})"
  | (n, x) :: fs => s!"({n.quote}, {toText x}), " ++ fieldsText fs

end

/-! ### Text without stack

The text of a key is also its hash. Compiled code runs `emit`, which appends to one string and keeps what is
still to print in a list. It is linear in the text, where the recursion copies the inside at each level. -/

/-- What is still to print. -/
inductive Piece where
  /-- Fixed text. -/
  | text (s : String)
  /-- One value. -/
  | value (v : Value)
  /-- The items of a list with commas. -/
  | values (xs : List Value)
  /-- The fields of a record with commas. -/
  | fields (fs : List (String × Value))

/-- The text that a piece stands for. -/
def Piece.toText : Piece → String
  | .text s => s
  | .value v => v.toText
  | .values xs => listText xs
  | .fields fs => fieldsText fs

private noncomputable def Piece.cost : Piece → Nat
  | .text _ => 1
  | .value v => 1 + 4 * sizeOf v
  | .values xs => 4 * sizeOf xs
  | .fields fs => 4 * sizeOf fs

/-- Append the pieces to `out`. -/
def emit (work : List Piece) (out : String) : String :=
  match work with
  | [] => out
  | .text s :: rest => emit rest (out ++ s)
  | .value v :: rest =>
    match v with
    | list xs => emit (.values xs :: .text "])" :: rest) (out ++ "(Value.list [")
    | record fs => emit (.fields fs :: .text "])" :: rest) (out ++ "(Value.record [")
    | variant t p => emit (.value p :: .text ")" :: rest) (out ++ "(Value.variant " ++ t.quote ++ " ")
    | v => emit rest (out ++ v.toText)
  | .values [] :: rest => emit rest out
  | .values [x] :: rest => emit (.value x :: rest) out
  | .values (x :: y :: xs) :: rest => emit (.value x :: .text ", " :: .values (y :: xs) :: rest) out
  | .fields [] :: rest => emit rest out
  | .fields [(n,x)] :: rest => emit (.value x :: .text ")" :: rest) (out ++ "(" ++ n.quote ++ ", ")
  | .fields ((n,x) :: y :: fs) :: rest =>
    emit (.value x :: .text "), " :: .fields (y :: fs) :: rest) (out ++ "(" ++ n.quote ++ ", ")
termination_by (work.map Piece.cost).sum
decreasing_by all_goals (simp [Piece.cost]; try omega)

private theorem emit_eq (work : List Piece) (out : String) :
    emit work out = out ++ String.join (work.map Piece.toText) := by
  have join (s : String) (xs : List String) : String.join (s :: xs) = s ++ String.join xs := by
    simp [String.join_cons]
  induction work, out using emit.induct with
  | case1 => simp [emit]
  | _ => simp_all [emit,Piece.toText,toText,listText,fieldsText,String.append_assoc,toString]

/-- `toText` in constant stack. A value without others inside needs no list. -/
def toTextWalk (v : Value) : String :=
  match v with
  | list _ | record _ | variant _ _ => emit [.value v] ""
  | v => v.toText

/-- Compiled code prints values with the loop. -/
@[csimp] theorem toText_eq_toTextWalk : @toText = @toTextWalk := by
  funext v
  unfold toTextWalk
  split <;> simp [emit_eq,Piece.toText]

instance : Repr Value := ⟨fun v _ => toText v⟩

/-- The value of the field `name` in a record's field list: the first field with that name. -/
def field? (fields : List (String × Value)) (name : String) : Option Value :=
  fields.lookup name

end Value

end LeanGtk
