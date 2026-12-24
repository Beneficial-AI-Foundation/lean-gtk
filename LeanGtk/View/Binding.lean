import LeanGtk.Core.Lawful

/-! # Typed view bindings (Plan.md §4.7 V-4, §5.3)

A view observes a value and emits messages. For simple apps, evaluating the view at
each model state supplies the getter and setter of a lens. Dynamic array indices
and optional payloads expose a control only when the corresponding value exists.
-/

namespace LeanGtk

/-- Simple applications handle a message by transforming the current model. -/
abbrev Update (σ : Type) := σ → σ

/-- Current value and the message to send on an edit. -/
structure Binding (α μ : Type) where
  /-- The value to show. -/
  get : α
  /-- The message for an edit to a new value. -/
  set : α → μ

namespace Binding

variable {σ α β μ : Type}

/-- A reversible conversion between the stored and displayed values. -/
structure Iso (α β : Type) where
  /-- From the stored to the displayed value. -/
  forward : α → β
  /-- From the displayed back to the stored value. -/
  inverse : β → α
  left : ∀ a, inverse (forward a) = a
  right : ∀ b, forward (inverse b) = b

/-- Replacing the displayed value via the inverse conversion. -/
def Iso.lens (i : Iso α β) : Lens α β :=
  ⟨i.forward, fun _ b => i.inverse b⟩

instance (i : Iso α β) : LawfulLens i.lens where
  get_set _ := i.right
  set_get := i.left
  set_set _ _ _ := rfl

/-- Read from the snapshot, but apply the edit to the model at dispatch time. -/
def ofLens (l : Lens σ α) [LawfulLens l] (s : σ) : Binding α (Update σ) :=
  ⟨l.get s, fun a current => l.set current a⟩

/-- Focus a message binding on a field of its current value. For queued edits
to nested state, compose lenses before calling `ofLens` to read siblings at dispatch. -/
def field (b : Binding α μ) (l : Lens α β) [LawfulLens l] : Binding β μ :=
  ⟨l.get b.get, fun v => b.set (l.set b.get v)⟩

/-- Present an isomorphic value, reversing the conversion for edits. -/
def map (b : Binding α μ) (i : Iso α β) : Binding β μ := b.field i.lens

/-- An absent index supplies no binding. An existing index retains the other elements. -/
def index (b : Binding (Array α) μ) (i : Nat) : Option (Binding α μ) := do
  let x ← b.get[i]?
  return ⟨x, fun v => b.set (b.get.setIfInBounds i v)⟩

/-- Focus a present value, leaving an absent value without an editor. -/
def some (b : Binding (Option α) μ) : Option (Binding α μ) := do
  let x ← b.get
  return ⟨x, fun v => b.set (.some v)⟩

/-- The full lens induced by evaluating a model-dependent binding at each state. -/
def lens (b : σ → Binding α (Update σ)) : Lens σ α :=
  ⟨fun s => (b s).get, fun s v => (b s).set v s⟩

/-- A binding built from a lawful lens implements that lens exactly. -/
@[simp] theorem lens_ofLens (l : Lens σ α) [LawfulLens l] : lens (ofLens l) = l := rfl

instance (l : Lens σ α) [h : LawfulLens l] : LawfulLens (lens (ofLens l)) := h

/-- Field projection composes the model and field lenses (V-4). -/
theorem lens_field (b : σ → Binding α (Update σ)) (l : Lens α β) [LawfulLens l] :
    lens (fun s => (b s).field l) = (lens b).comp l := rfl

/-- Field projection and reversible conversions preserve the three lens laws. -/
@[instance] theorem lawful_field (b : σ → Binding α (Update σ)) [LawfulLens (lens b)]
    (l : Lens α β) [LawfulLens l] : LawfulLens (lens fun s => (b s).field l) := by
  rw [lens_field]
  infer_instance

/-- Isomorphic display units preserve all lens laws (V-4). -/
@[instance] theorem lawful_map (b : σ → Binding α (Update σ)) [LawfulLens (lens b)] (i : Iso α β) :
    LawfulLens (lens fun s => (b s).map i) := lawful_field b i.lens

/-- A checked editor, rebuilt from the current model before an update. -/
abbrev Checked (σ α : Type) := σ → Option (Binding α (Update σ))

/-- Look up the presently focused value, if any. -/
def read? (b : Checked σ α) (s : σ) : Option α := (b s).map Binding.get

/-- Apply an edit at dispatch time. If the focus disappeared, leave the model alone. -/
def write (b : Checked σ α) (v : α) (s : σ) : σ :=
  match b s with
  | none => s
  | .some editor => editor.set v s

/-- Retain a checked editor across model changes. Read the displayed value now
and resolve the path again when the message is delivered, so edits preserve the
latest siblings and do nothing if the path no longer exists. -/
def current? (b : Checked σ α) (s : σ) : Option (Binding α (Update σ)) :=
  (read? b s).map fun x => ⟨x, write b⟩

/-- A checked edit cannot manufacture a missing focus. -/
theorem write_missing (b : Checked σ α) (v : α) (s : σ) (h : read? b s = none) :
    write b v s = s := by
  cases hb : b s <;> simp [read?, write, hb] at *

/-- The lens laws wherever a checked editor exists. Repeated writes agree even
when the focus is absent, in which case neither write changes the model. -/
structure LawfulChecked (b : Checked σ α) : Prop where
  get_set : ∀ s a v, read? b s = .some a → read? b (write b v s) = .some v
  set_get : ∀ s a, read? b s = .some a → write b a s = s
  set_set : ∀ s v w, write b v (write b w s) = write b v s

/-- States on which the editor exists. -/
abbrev Present (b : Checked σ α) := { s : σ // (read? b s).isSome }

/-- Restriction to the present states yields an ordinary total lens. -/
def LawfulChecked.lens {b : Checked σ α} (h : LawfulChecked b) : Lens (Present b) α where
  get s := (read? b s.val).get s.property
  set s v := ⟨write b v s.val, by
    rw [h.get_set _ _ v (Option.some_get s.property).symm]
    rfl⟩

instance {b : Checked σ α} (h : LawfulChecked b) : LawfulLens h.lens where
  get_set s v := Option.get_of_eq_some _ (h.get_set _ _ v (Option.some_get s.property).symm)
  set_get s := Subtype.ext (h.set_get _ _ (Option.some_get s.property).symm)
  set_set s v w := Subtype.ext (h.set_set s.val w v)

/-- A checked array editor reads precisely the bounds-checked element. -/
theorem read_index (b : σ → Binding (Array α) (Update σ)) (i : Nat) (s : σ) :
    read? (fun t => (b t).index i) s = ((lens b).get s)[i]? := by
  cases h : (b s).get[i]? <;> simp [read?, index, lens, h]

private theorem write_index (b : σ → Binding (Array α) (Update σ)) [h : LawfulLens (lens b)]
    (i : Nat) (v : α) (s : σ) :
    write (fun t => (b t).index i) v s =
      (lens b).set s (((lens b).get s).setIfInBounds i v) := by
  by_cases hi : i < ((lens b).get s).size
  · change i < (b s).get.size at hi
    simp [write, index, lens, hi]
  · rw [write_missing _ _ _ (by rw [read_index, Array.getElem?_eq_none (by omega)])]
    simp [Array.setIfInBounds, hi, h.set_get]

/-- Array edits preserve availability and satisfy the lens laws at every valid index. -/
theorem lawful_index (b : σ → Binding (Array α) (Update σ)) [h : LawfulLens (lens b)]
    (i : Nat) : LawfulChecked (fun t => (b t).index i) := by
  constructor
  · intro s a v ha
    rw [read_index] at ha
    have hi := (Array.getElem?_eq_some_iff.mp ha).choose
    rw [read_index, write_index, h.get_set, Array.getElem?_setIfInBounds_self_of_lt hi]
  · intro s a ha
    rw [read_index] at ha
    obtain ⟨hi,rfl⟩ := Array.getElem?_eq_some_iff.mp ha
    rw [write_index]
    simp [Array.setIfInBounds, hi, h.set_get]
  · intro s v w
    simp only [write_index, h.get_set, h.set_set, Array.setIfInBounds_setIfInBounds]

/-- A checked optional editor reads the wrapped value exactly when it exists. -/
theorem read_some (b : σ → Binding (Option α) (Update σ)) (s : σ) :
    read? (fun t => (b t).some) s = (lens b).get s := by
  cases h : (b s).get <;> simp [read?, some, lens, h]

private theorem write_some (b : σ → Binding (Option α) (Update σ)) (s : σ) (a v : α)
    (h : (lens b).get s = .some a) :
    write (fun t => (b t).some) v s = (lens b).set s (.some v) := by
  change (b s).get = .some a at h
  simp [write, some, lens, h]

/-- Optional edits preserve availability and satisfy the lens laws when present. -/
theorem lawful_some (b : σ → Binding (Option α) (Update σ)) [h : LawfulLens (lens b)] :
    LawfulChecked (fun t => (b t).some) := by
  constructor
  · intro s a v ha
    rw [read_some] at ha
    rw [read_some, write_some b s a v ha, h.get_set]
  · intro s a ha
    rw [read_some] at ha
    rw [write_some b s a a ha, ← ha, h.set_get]
  · intro s v w
    cases ha : (lens b).get s with
    | none => rw [write_missing _ w s (by rw [read_some, ha])]
    | some a =>
      rw [write_some b s a w ha, write_some b _ w v (h.get_set _ _),
        h.set_set, write_some b s a v ha]

end Binding
end LeanGtk
