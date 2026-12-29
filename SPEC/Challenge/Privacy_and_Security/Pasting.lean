import LeanGtk.Spec.Security.FieldPaste

namespace LeanGtk.Proofs

/-- Only the key for a paste (Control or ⌘ with V) makes the toolkit ask for the text of the
clipboard for a text field, and only while a text field has the keyboard. No other input does it,
and no command of the program can make this request. A program has another command of its own to
read the clipboard, which needs no action of the user. This claim is not about that one. -/
theorem field_paste_private : LeanGtk.Spec.field_paste_private := sorry

end LeanGtk.Proofs
