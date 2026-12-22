import LeanGtk.View.Binding

/-! # Binding laws (Plan.md §4.7 V-4, §5.3) -/

namespace LeanGtk.Spec

/-- PRIMARY SPEC
Read after write returns the requested value, writing back a read value changes
nothing, and a later write wins. A lens-backed binding can dispatch updates
against a model newer than the displayed snapshot (V-4). -/
def binding_laws : Prop :=
  ∀ (σ α : Type) (l : Lens σ α) [LawfulLens l] (shown s : σ) (v w : α),
    let b := Binding.ofLens l
    (b ((b shown).set v s)).get = v ∧
    (b shown).set (b s).get s = s ∧
    (b shown).set v ((b shown).set w s) = (b shown).set v s

/-- PRIMARY SPEC
Composing a lawful binding with any lawful field lens or reversible conversion
preserves the three laws. The field editor uses the composed lens exactly (V-4). -/
def binding_composition : Prop :=
  ∀ (σ α β : Type) (b : σ → Binding α (Update σ)) [LawfulLens (Binding.lens b)],
    (∀ (l : Lens α β) [LawfulLens l],
      Binding.lens (fun s => (b s).field l) = (Binding.lens b).comp l ∧
      LawfulLens (Binding.lens (fun s => (b s).field l))) ∧
    ∀ i : Binding.Iso α β, LawfulLens (Binding.lens (fun s => (b s).map i))

/-- PRIMARY SPEC
Index and optional editors read exactly the present elements of a lawful binding.
They satisfy the checked edit laws, and restriction to states with a present
value yields a total lawful lens (V-4). -/
def binding_checked : Prop :=
  ∀ (σ α : Type),
    (∀ (b : σ → Binding (Array α) (Update σ)) [LawfulLens (Binding.lens b)] (i : Nat),
      let editor := fun s => (b s).index i
      (∀ s, Binding.read? editor s = (b s).get[i]?) ∧
      ∃ h : Binding.LawfulChecked editor, LawfulLens h.lens) ∧
    (∀ (b : σ → Binding (Option α) (Update σ)) [LawfulLens (Binding.lens b)],
      let editor := fun s => (b s).some
      (∀ s, Binding.read? editor s = (b s).get) ∧
      ∃ h : Binding.LawfulChecked editor, LawfulLens h.lens)

/-- SECONDARY SPEC
A retained checked editor rechecks its path on delivery. A missing destination
leaves the model unchanged, even if the editor used to have a value (V-4). -/
def binding_missing : Prop :=
  ∀ (σ α : Type) (b : Binding.Checked σ α) (shown s : σ) (v : α) editor,
    Binding.current? b shown = some editor → Binding.read? b s = none → editor.set v s = s

end LeanGtk.Spec
