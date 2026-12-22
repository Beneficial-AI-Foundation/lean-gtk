import Lean
import LeanGtk.View.Macros

/-!
# Field-path syntax (Plan.md §5.2–§5.3)

Parser and macro registration are elaborator effects. The generated expression
uses only ordinary structure updates and the pure binding constructor.
-/

namespace LeanGtk

/-- Bind a model field, including nested fields such as `bind% s.profile.first`. -/
syntax "bind% " term : term

open Lean in
macro_rules
  | `(bind% $x:ident) => do
    match x.getId.components with
    | root :: rest@(_ :: _) =>
      let model := mkIdentFrom x root
      let path := mkIdentFrom x (rest.foldl (· ++ ·) Name.anonymous)
      `(LeanGtk.Binding.ofField $model (fun $model => $x)
        (fun $model value => { $model with $path:ident := value }))
    | _ => Macro.throwErrorAt x "bind% expects a field path such as `s.name`"
  | `(bind% $x) => Macro.throwErrorAt x "bind% expects a field path such as `s.name`"

end LeanGtk
