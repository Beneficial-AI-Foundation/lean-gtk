/-!
# Lawful kit: lenses and monotone maps

Plan.md §6.3 (pattern 2, lawful classes) and §5.3 (bindings): a `Lens` focuses on a part `A`
of a whole `S`; `LawfulLens` states the three lens laws (get-set, set-get, set-set); lawful
lenses are closed under composition, and the identity and pair projections are lawful.
`Monotone` maps between preorders (`LE`) come with identity, constant and composition helpers.
Nothing here performs `IO`.
-/

namespace LeanGtk

/-- A lens focusing on a part of type `A` inside a whole of type `S`. -/
structure Lens (S A : Type) where
  /-- Read the focused part. -/
  get : S → A
  /-- Replace the focused part, keeping the rest of the whole. -/
  set : S → A → S

/-- The three lens laws. -/
class LawfulLens {S A : Type} (l : Lens S A) : Prop where
  /-- Reading after writing returns what was written. -/
  get_set : ∀ s a, l.get (l.set s a) = a
  /-- Writing back what was read changes nothing. -/
  set_get : ∀ s, l.set s (l.get s) = s
  /-- A second write overrides the first. -/
  set_set : ∀ s a b, l.set (l.set s a) b = l.set s b

namespace Lens

/-- Modify the focused part with a function. -/
def modify {S A : Type} (l : Lens S A) (f : A → A) (s : S) : S :=
  l.set s (f (l.get s))

/-- The identity lens: the whole is the focus. -/
def id (S : Type) : Lens S S where
  get s := s
  set _ a := a

/-- The lens onto the first component of a pair. -/
def fst (A B : Type) : Lens (A × B) A where
  get p := p.1
  set p a := (a, p.2)

/-- The lens onto the second component of a pair. -/
def snd (A B : Type) : Lens (A × B) B where
  get p := p.2
  set p b := (p.1, b)

/-- Composition: `l.comp m` focuses with `l` first, then with `m` inside that part. -/
def comp {S A B : Type} (l : Lens S A) (m : Lens A B) : Lens S B where
  get s := m.get (l.get s)
  set s b := l.set s (m.set (l.get s) b)

/-- The identity lens is lawful. -/
instance lawful_id (S : Type) : LawfulLens (Lens.id S) where
  get_set _ _ := rfl
  set_get _ := rfl
  set_set _ _ _ := rfl

/-- The first-projection lens is lawful. -/
instance lawful_fst (A B : Type) : LawfulLens (Lens.fst A B) where
  get_set _ _ := rfl
  set_get _ := rfl
  set_set _ _ _ := rfl

/-- The second-projection lens is lawful. -/
instance lawful_snd (A B : Type) : LawfulLens (Lens.snd A B) where
  get_set _ _ := rfl
  set_get _ := rfl
  set_set _ _ _ := rfl

/-- The composition of two lawful lenses is lawful. -/
instance lawful_comp {S A B : Type} (l : Lens S A) (m : Lens A B)
    [hl : LawfulLens l] [hm : LawfulLens m] : LawfulLens (l.comp m) where
  get_set s b := by
    simp only [comp, hl.get_set, hm.get_set]
  set_get s := by
    simp only [comp, hm.set_get, hl.set_get]
  set_set s a b := by
    simp only [comp, hl.set_set, hl.get_set, hm.set_set]

/-- `get` after `modify` applies the function to the old focus. -/
theorem get_modify {S A : Type} (l : Lens S A) [hl : LawfulLens l] (f : A → A) (s : S) :
    l.get (l.modify f s) = f (l.get s) := by
  simp only [modify, hl.get_set]

/-- Modifying with the identity function changes nothing. -/
theorem modify_id {S A : Type} (l : Lens S A) [hl : LawfulLens l] (s : S) :
    l.modify (fun a => a) s = s := by
  simp only [modify, hl.set_get]

/-- Two modifications fuse into one with the composed function. -/
theorem modify_modify {S A : Type} (l : Lens S A) [hl : LawfulLens l] (f g : A → A) (s : S) :
    l.modify g (l.modify f s) = l.modify (fun a => g (f a)) s := by
  simp only [modify, hl.get_set, hl.set_set]

/-- Composing with the identity lens on the left changes neither `get` nor `set`. -/
theorem id_comp {S A : Type} (l : Lens S A) : (Lens.id S).comp l = l := rfl

/-- Composing with the identity lens on the right changes neither `get` nor `set`. -/
theorem comp_id {S A : Type} (l : Lens S A) : l.comp (Lens.id A) = l := rfl

/-- Lens composition is associative. -/
theorem comp_assoc {S A B C : Type} (l : Lens S A) (m : Lens A B) (n : Lens B C) :
    (l.comp m).comp n = l.comp (m.comp n) := rfl

end Lens

/-- A map that preserves `≤`. -/
def Monotone {α β : Type} [LE α] [LE β] (f : α → β) : Prop :=
  ∀ ⦃a b : α⦄, a ≤ b → f a ≤ f b

namespace Monotone

/-- The identity map is monotone. -/
theorem id {α : Type} [LE α] : Monotone (fun a : α => a) :=
  fun _ _ h => h

/-- A constant map is monotone in a reflexive order. -/
theorem const {α β : Type} [LE α] [LE β] (refl : ∀ b : β, b ≤ b) (c : β) :
    Monotone (fun _ : α => c) :=
  fun _ _ _ => refl c

/-- A constant map into `Nat` is monotone. -/
theorem const_nat {α : Type} [LE α] (c : Nat) : Monotone (fun _ : α => c) :=
  const Nat.le_refl c

/-- The composition of monotone maps is monotone. -/
theorem comp {α β γ : Type} [LE α] [LE β] [LE γ] {g : β → γ} {f : α → β}
    (hg : Monotone g) (hf : Monotone f) : Monotone (fun a => g (f a)) :=
  fun _ _ h => hg (hf h)

/-- Adding a constant on the right is monotone on `Nat`. -/
theorem add_right_nat (c : Nat) : Monotone (fun n : Nat => n + c) :=
  fun _ _ h => Nat.add_le_add_right h c

/-- Truncated subtraction of a constant is monotone on `Nat`. -/
theorem sub_right_nat (c : Nat) : Monotone (fun n : Nat => n - c) :=
  fun _ _ h => Nat.sub_le_sub_right h c

/-- `max` with a constant is monotone on `Nat`. -/
theorem max_nat (c : Nat) : Monotone (fun n : Nat => max n c) :=
  fun _ _ h => by simp only [Nat.max_def]; split <;> split <;> omega

/-- `min` with a constant is monotone on `Nat`. -/
theorem min_nat (c : Nat) : Monotone (fun n : Nat => min n c) :=
  fun _ _ h => by simp only [Nat.min_def]; split <;> split <;> omega

end Monotone

end LeanGtk
