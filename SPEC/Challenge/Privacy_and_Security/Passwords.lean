import LeanGtk.Spec.Security.SecretFields
import LeanGtk.Spec.Security.FieldClipboard

namespace LeanGtk.Proofs

/-- What a password field (`SecureField`) shows depends on the password only through its number of
characters. For two passwords with equally many characters the toolkit makes the same drawing, the
same information for screen readers and the same diagnostic text, or gives the same error. This
compares the field on its own, with everything else equal: the label, the fonts, the colours, the
size, the place, the zoom, and what is selected, focused or still being typed. The number of
characters is not hidden. -/
theorem secret_fields : LeanGtk.Spec.secret_fields := sorry

/-- While a password field has the keyboard, no key, click or other input makes the toolkit itself
ask to put something on the clipboard. The most it can ask for is to read the clipboard, for a
paste. The keys for copy and cut leave the field as it is, unless a character is still being
composed in it (this claim does not say what they do then). A password field is a `SecureField` or a
view that the program marks as one for screen readers. The program knows the password, so it could
still copy it with a command of its own. -/
theorem field_copy_secret : LeanGtk.Spec.field_copy_secret := sorry

end LeanGtk.Proofs
