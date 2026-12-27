import LeanGtk.Backend.X11.XkbMap

/-! # Bounds of the XKB key map reply (Plan.md §4.10 B-1, B-2) -/

namespace LeanGtk.Spec

open X11 X11.XkbMap

/-- PRIMARY SPEC
B-1. The decoder never reads past the reply. When it succeeds, it has read exactly the 32
bytes that follow the common header and the records of the keys, nothing of its
window is left, and the window fits the display budget. Whatever lies outside the window
changes neither a result nor an error. -/
def x11_xkbmap_bounds : Prop :=
  ∀ lim lo hi (r : Bytes.Reader),
    (∀ m s, replyBody lim lo hi r = .ok (m,s) →
      r.Step (32 + m.wireSize) s ∧ s.pos = s.stop ∧ r.remaining ≤ lim.displayReply) ∧
    ∀ r', r.Agree r' →
      Bytes.Reader.SameResult (replyBody lim lo hi r) (replyBody lim lo hi r')

/-- PRIMARY SPEC
B-1. Every key of a decoded reply has exactly `layouts × width` symbols and at most four
layouts. There is at least one key, and all keycodes lie in the range of the setup. -/
def x11_xkbmap_counts : Prop :=
  ∀ lim lo hi r m s, replyBody lim lo hi r = .ok (m,s) →
    (∀ k ∈ m.keys, k.syms.size = k.layouts * k.width.toNat ∧ k.layouts ≤ 4) ∧
    0 < m.keys.size ∧ lo ≤ m.first ∧ m.first.toNat + m.keys.size ≤ hi.toNat + 1

/-- PRIMARY SPEC
B-1. A buffer is accepted only if it is one whole reply: 40 bytes and the records of the
keys, within the display budget, and with a valid map. -/
def x11_xkbmap_exact : Prop :=
  ∀ lim lo hi bytes m, decode lim lo hi bytes = .ok m →
    bytes.size = 40 + m.wireSize ∧ bytes.size ≤ lim.displayReply ∧ m.Valid lo hi

/-- PRIMARY SPEC
B-1. In a decoded reply, a layout `g` and a level `l` that the key has always name a symbol,
the one at `g × width + l` of the key's record. A layout that the key lacks reads as one that
it has, and a key without layouts has no symbol. -/
def x11_xkbmap_symbol : Prop :=
  ∀ lim lo hi r m s, replyBody lim lo hi r = .ok (m,s) →
    ∀ code k, m.key? code = some k →
      (∀ g l, g < k.layouts → l < k.width.toNat →
        ∃ x, k.syms[g * k.width.toNat + l]? = some x ∧ m.symbol code g l = some x) ∧
      (∀ g l, 0 < k.layouts → ∃ h < k.layouts, m.symbol code g l = m.symbol code h l) ∧
      (∀ g l, k.layouts = 0 → m.symbol code g l = none)

/-- SECONDARY SPEC
B-2. An accepted request has 28 bytes and an extension's opcode, and the model of the server
reads back the minor opcode 8 and the fields that ask for the key symbols alone. -/
def x11_xkbmap_request : Prop :=
  ∀ lim caps major bytes, encode lim caps major = .ok bytes →
    128 ≤ major ∧ bytes.size = 28 ∧
      Wire.decodeRequest lim caps bytes = .ok ⟨major,8,requestBody⟩

end LeanGtk.Spec
