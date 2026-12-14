import LeanGtk.Widgets.SecureField
import LeanGtk.App.Field

/-! # Noninterference for secure fields (Plan.md §4.9 X-6) -/

namespace LeanGtk.Spec

/-- PRIMARY SPEC
X-6. At any public label, environment, size, placement, clip, scale and
interaction snapshot, equal grapheme counts produce identical validated
display lists, full default accessibility trees and diagnostic dumps.
This includes equality of any error from measurement or painting. -/
def secret_fields : Prop :=
  ∀ (μ : Type) (lim : Limits) (label : String) (a b : Binding String μ),
    (Grapheme.clusters a.get).size = (Grapheme.clusters b.get).size →
    ∀ (fonts : LayoutFonts lim) env c origin clip scale input,
      SecureField.observe (build (SecureField label a).one) fonts env c origin clip scale input =
        SecureField.observe (build (SecureField label b).one) fonts env c origin clip scale input

/-- PRIMARY SPEC
X-6. Before layout, the retained text, accessible value and diagnostic
dump of any two equally long secrets already agree. -/
def secret_values : Prop :=
  ∀ (μ : Type) (label : String) (a b : Binding String μ),
    (Grapheme.clusters a.get).size = (Grapheme.clusters b.get).size →
    let l := build (SecureField label a).one
    let r := build (SecureField label b).one
    l.props.text = A11y.masked a.get ∧ l.props.text = r.props.text ∧
    A11y.valueOf l = A11y.valueOf r ∧ SecureField.debug l = SecureField.debug r

/-- PRIMARY SPEC
X-6. For every selection, history, composition and activation, neither copy
nor cut on a secret editor can produce a clipboard command. -/
def secret_copy : Prop :=
  ∀ (μ ε : Type) (lim : Limits) (input : TextInput lim) (token : UserActivation),
    input.secret = true →
    TextField.copyCmd (μ := μ) (ε := ε) input token = none ∧
    TextField.cutCmd (μ := μ) (ε := ε) input token = .ok none

end LeanGtk.Spec
