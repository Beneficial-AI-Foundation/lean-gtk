import LeanGtk.Spec.Security.SecretFields

/-! # Secure field noninterference (Plan.md §4.9 X-6)

Vary both the private editor initializer and the binding's setter. Show
that only the current source's handlers change at each stage. The child
sequence and even the validation failure paths stay identical.
-/

namespace LeanGtk.Proofs

variable {μ α : Type} {lim : Limits}

private def change (x : Binding String μ) (r : Retained μ) : Retained μ :=
  {r with handlers := {r.handlers with secretInput := some (fun _ => x.get), onChange := some (fun s => x.set (Field.singleLine s))}}

private def measured (x : Binding String μ) (t : MeasuredTree μ lim) : MeasuredTree μ lim :=
  {t with source := change x t.source}

private def placed (x : Binding String μ) (t : LaidOut μ lim) : LaidOut μ lim :=
  {t with source := change x t.source}

private theorem prepare (r : Retained μ) (x : Binding String μ) (fonts : LayoutFonts lim)
    (env : Env) (k : MeasuredTree μ lim → Result α) :
    ((change x r).toLayout fonts env >>= k) =
      (r.toLayout fonts env >>= fun t => k (measured x t)) := by
  unfold Retained.toLayout
  conv => lhs; rw [MeasuredTree.prepare]
  conv => rhs; rw [MeasuredTree.prepare]
  cases h : r.props.image <;> simp only [change,h,bind_assoc,pure_bind] <;> rfl

private theorem paint (t : LaidOut μ lim) (x : Binding String μ) (scale : Scale)
    (input : ControlInput) :
    (placed x t).paint scale input = t.paint scale input := by
  unfold LaidOut.paint
  conv => lhs; rw [LaidOut.buildPaint]
  conv => rhs; rw [LaidOut.buildPaint]
  rfl

private theorem attach (t : MeasuredTree μ lim) (x : Binding String μ) (box : Box)
    (origin : Point) (clip : Option Rect) (k : LaidOut μ lim → Result α) :
    (MeasuredTree.attach (measured x t) box origin clip >>= k) =
      (MeasuredTree.attach t box origin clip >>= fun p => k (placed x p)) := by
  conv => lhs; rw [MeasuredTree.attach]
  conv => rhs; rw [MeasuredTree.attach]
  cases h : (t.children.size != box.children.size) <;>
    simp only [measured,h,Bool.false_eq_true,↓reduceIte,bind_assoc,pure_bind] <;> rfl

private theorem matchesTree (t : LaidOut μ lim) (x : Binding String μ) (r : Retained μ) :
    (placed x t).matchesTree (change x r) = t.matchesTree r := by
  conv => lhs; rw [LaidOut.matchesTree]
  conv => rhs; rw [LaidOut.matchesTree]
  rfl

private theorem place (t : MeasuredTree μ lim) (x : Binding String μ) (c : Constraints)
    (origin : Point) (clip : Option Rect) (k : LayoutResult μ lim → Result α) :
    ((measured x t).place c origin clip >>= k) =
      (t.place c origin clip >>= fun p => k {p with root := placed x p.root}) := by
  unfold MeasuredTree.place
  dsimp only
  rw [bind_assoc,bind_assoc,attach]
  simp only [measured, matchesTree]
  congr 1
  funext p
  split <;> rfl

private theorem derive (a b : Binding String μ) (t : LaidOut μ lim) (focus : Option NodeId) :
    A11y.derive (placed a t) focus = A11y.derive (placed b t) focus := by
  simp only [A11y.derive,A11y.nodes_eq]
  conv => lhs; rw [A11y.preorder]
  conv => rhs; rw [A11y.preorder]
  simp only [List.map_cons]
  rfl

private theorem observe (r : Retained μ) (a b : Binding String μ) (fonts : LayoutFonts lim)
    (env : Env) (c : Constraints) (origin : Point) (clip : Option Rect)
    (scale : Scale) (input : ControlInput) :
    SecureField.observe (change a r) fonts env c origin clip scale input =
      SecureField.observe (change b r) fonts env c origin clip scale input := by
  simp only [SecureField.observe,prepare,place,paint]
  simp only [derive a b]
  rfl

private theorem built (label : String) (a b : Binding String μ)
    (same : (Grapheme.clusters a.get).size = (Grapheme.clusters b.get).size) :
    build (SecureField label a).one = change a (build (SecureField label b).one) := by
  unfold build
  conv => lhs; rw [Retained.buildAt]
  conv => rhs; rw [Retained.buildAt]
  simp only [SecureField,ViewM.one,ViewM.nodes,ViewM.emit,A11y.masked,same]
  rfl

/-- X-6 through the actual retained layout and painting pipeline. -/
theorem secret_fields : Spec.secret_fields := by
  intro μ lim label a b same fonts env c origin clip scale input
  rw [built label a b same]
  exact (observe (build (SecureField label b).one) a b fonts env c origin clip scale input).trans
    (congrArg (fun r => SecureField.observe r fonts env c origin clip scale input)
      (built label b b rfl).symm)

/-- The same mask is present even without a successful layout. -/
theorem secret_values : Spec.secret_values := by
  intro μ label a b same
  dsimp only
  constructor
  · unfold build
    rw [Retained.buildAt]
    rfl
  · rw [built label a b same]
    unfold build
    rw [Retained.buildAt]
    exact ⟨rfl,rfl,rfl⟩

/-- Even a valid activation cannot copy or cut a protected selection. -/
theorem secret_copy : Spec.secret_copy := by
  intro μ ε lim input token h
  exact ⟨TextField.copy_secret input _ h,TextField.cut_secret input _ h⟩

end LeanGtk.Proofs
