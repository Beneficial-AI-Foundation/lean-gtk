import LeanGtk.Tree.Cover

/-! # The secret fields of a tree (Plan.md §4.9 X-6, review/PLAN.md §4c)

If the program has declared a new view and it cannot be drawn, the old one would stay on the screen, with the text of a
password field that the program has given up. `Retained.loses` tells whether that is so. It asks for the identity of each secret
field and for nothing in it, so the answer is no secret. -/

namespace LeanGtk

variable {μ : Type}

/-- A field whose text nobody may see. -/
def Retained.isSecret (r : Retained μ) : Bool :=
  r.handlers.secretInput.isSome || r.props.accessibilityRole == some .secureField

/-- The identities of the secret fields, the last one first. -/
def Retained.secretsOnto (r : Retained μ) (a : List NodeId) : List NodeId :=
  r.children.attach.foldl (fun out c => c.val.secretsOnto out) (if r.isSecret then r.id :: a else a)
termination_by sizeOf r
decreasing_by
  have h := Array.sizeOf_lt_of_mem c.property
  cases r
  simp at h ⊢
  omega

/-- The identities of the secret fields. -/
def Retained.secrets (r : Retained μ) : List NodeId := r.secretsOnto []

/-- Whether the tree `old` has a secret field that `new` has not. -/
def Retained.loses (old new : Retained μ) : Bool := old.secrets.any fun i => !new.secrets.contains i

private theorem secretsOnto_plain (r : Retained μ) (a : List NodeId) :
    r.secretsOnto a = r.children.foldl (fun out c => c.secretsOnto out) (if r.isSecret then r.id :: a else a) := by
  rw [Retained.secretsOnto]
  exact Array.foldl_attach (f := fun out (c : Retained μ) => c.secretsOnto out)

private theorem mem_secretsOnto (i : NodeId) (r : Retained μ) (a : List NodeId) :
    i ∈ r.secretsOnto a ↔ i ∈ a ∨ i ∈ r.secrets := by
  rw [Retained.secrets,secretsOnto_plain,secretsOnto_plain,← Array.foldl_toList,← Array.foldl_toList]
  have step : ∀ (xs : List (Retained μ)) (_ : ∀ c ∈ xs, c ∈ r.children) (b : List NodeId),
      i ∈ xs.foldl (fun out c => c.secretsOnto out) b ↔ i ∈ b ∨ ∃ c ∈ xs, i ∈ c.secrets := by
    intro xs mem
    induction xs with
    | nil => simp
    | cons x xs ih =>
      intro b
      have here := mem x List.mem_cons_self
      rw [List.foldl_cons,ih (fun c h => mem c (List.mem_cons_of_mem _ h)),mem_secretsOnto i x b]
      simp [or_assoc]
  rw [step _ (fun c h => Array.mem_toList_iff.mp h),step _ (fun c h => Array.mem_toList_iff.mp h)]
  split <;> simp only [List.mem_cons,List.not_mem_nil,or_false,false_or]
  · exact ⟨fun h => h.elim (·.elim (.inr ∘ .inl) .inl) (.inr ∘ .inr),fun h => h.elim (.inl ∘ .inr) (·.elim (.inl ∘ .inl) .inr)⟩
termination_by sizeOf r
decreasing_by
  have h := Array.sizeOf_lt_of_mem here
  cases r
  simp at h ⊢
  omega

/-- The secret fields are the node itself, if it is one, and those of its children. -/
theorem Retained.mem_secrets (i : NodeId) (r : Retained μ) :
    i ∈ r.secrets ↔ (r.isSecret = true ∧ r.id = i) ∨ ∃ c ∈ r.children, i ∈ c.secrets := by
  have step : ∀ (xs : List (Retained μ)) (b : List NodeId),
      i ∈ xs.foldl (fun out c => c.secretsOnto out) b ↔ i ∈ b ∨ ∃ c ∈ xs, i ∈ c.secrets := by
    intro xs
    induction xs with
    | nil => simp
    | cons x xs ih => intro b; rw [List.foldl_cons,ih,mem_secretsOnto i x b]; simp [or_assoc]
  rw [Retained.secrets,secretsOnto_plain,← Array.foldl_toList,step]
  simp only [Array.mem_toList_iff]
  refine or_congr_left ?_
  split
  · rename_i yes; simp [yes,eq_comm]
  · rename_i no; simp [no]

/-- A secret field was lost if there is one whose identity the new tree has for no secret field. -/
theorem Retained.loses_iff (old new : Retained μ) : old.loses new = true ↔ ∃ i ∈ old.secrets, i ∉ new.secrets := by
  simp [Retained.loses]

/-- The private texts do not count. -/
theorem Retained.secretsOnto_cover (g : String → String) (r : Retained μ) (a : List NodeId) :
    (r.cover g).secretsOnto a = r.secretsOnto a := by
  rw [secretsOnto_plain,secretsOnto_plain,Retained.cover_children,Array.foldl_map]
  have own : (r.cover g).isSecret = r.isSecret := by simp [Retained.isSecret]
  rw [own,Retained.cover_id]
  have step : ∀ (xs : List (Retained μ)) (_ : ∀ c ∈ xs, c ∈ r.children) (b : List NodeId),
      xs.foldl (fun out c => (c.cover g).secretsOnto out) b = xs.foldl (fun out c => c.secretsOnto out) b := by
    intro xs mem
    induction xs with
    | nil => exact fun _ => rfl
    | cons x xs ih =>
      intro b
      have here := mem x List.mem_cons_self
      rw [List.foldl_cons,List.foldl_cons,Retained.secretsOnto_cover g x b]
      exact ih (fun c h => mem c (List.mem_cons_of_mem _ h)) _
  rw [← Array.foldl_toList,← Array.foldl_toList]
  exact step _ (fun c h => Array.mem_toList_iff.mp h) _
termination_by sizeOf r
decreasing_by
  have h := Array.sizeOf_lt_of_mem here
  cases r
  simp at h ⊢
  omega

/-- The answer is the same for two pairs of trees that differ in the private texts alone. -/
theorem Retained.loses_alike {g : String → String} {a b x y : Retained μ} (old : a.cover g = b.cover g)
    (new : x.cover g = y.cover g) : a.loses x = b.loses y := by
  have same {r t : Retained μ} (h : r.cover g = t.cover g) : r.secrets = t.secrets := by
    rw [Retained.secrets,← Retained.secretsOnto_cover g,h,Retained.secretsOnto_cover,Retained.secrets]
  rw [Retained.loses,Retained.loses,same old,same new]

end LeanGtk
