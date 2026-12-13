import LeanGtk.Text.Font.Face

/-! # Ordered font fallback for the simple shaper (Plan.md §4.4 T-5, T-6) -/

namespace LeanGtk

/-- A nonempty chain of already parsed faces. Index zero is the primary face. -/
structure Fallback (lim : Limits) where
  primary : Face lim
  others : Array (Face lim) := #[]

namespace Fallback

variable {lim : Limits}

/-- The chosen face and glyph. A missing character uses the primary face's .notdef. -/
structure Match (lim : Limits) where
  face : Face lim
  faceIndex : Nat
  gid : Nat
  missing : Bool

/-- Select the first face mapping this scalar, preserving the index for pair kerning. -/
def lookup (fonts : Fallback lim) (c : Char) : Match lim := Id.run do
  if let some gid := fonts.primary.glyphOfUnicode c.toNat then
    return ⟨fonts.primary, 0, gid, false⟩
  for f in fonts.others, i in [:fonts.others.size] do
    if let some gid := f.glyphOfUnicode c.toNat then
      return ⟨f, i + 1, gid, false⟩
  return ⟨fonts.primary, 0, 0, true⟩

end Fallback
end LeanGtk
