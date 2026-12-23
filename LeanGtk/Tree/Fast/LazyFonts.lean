import LeanGtk.Tree.BundledFonts
import LeanGtk.Text.Fast.LazyFace

/-!
# Lazy linked font selection (Plan.md §3.4, §8.4 P-3, S8)

One slot per linked font, with the script, limits and byte source fixed for
the bank. Per-style reads force just the requested slot. Exporting a total
LayoutFonts validates all three required faces in startup error order.
-/

namespace LeanGtk.Driver.LazyFonts

/-- A cache scoped to the byte provider, budget and selected script. -/
structure Bank (lim : Limits) (bytes : FontAsset → ByteArray) (script : String) where
  slot : FontAsset → Thunk (Result (Face lim))
  valid : ∀ id, (slot id).get = Face.parse lim (bytes id) script

/-- Delay reading the asset bytes as well as parsing the selected face. -/
def create (lim : Limits) (bytes : FontAsset → ByteArray) (script : String := "latn") :
    Bank lim bytes script :=
  let entry := fun id => (⟨fun _ => ((LazyFace.load lim (bytes id)).face script).get⟩ :
    Thunk (Result (Face lim)))
  let regular := entry .interRegular
  let medium := entry .interMedium
  let strong := entry .interSemiBold
  let bold := entry .interBold
  let italic := entry .interItalic
  let mono := entry .jetBrainsMono
  ⟨fun
    | .interRegular => regular
    | .interMedium => medium
    | .interSemiBold => strong
    | .interBold => bold
    | .interItalic => italic
    | .jetBrainsMono => mono,
    by intro id; cases id <;> exact LazyFace.face_eq _ _⟩

/-- Font selected by the bundled style policy. -/
def asset : Font → FontAsset
  | .title | .headline => .interSemiBold
  | .monospaced => .jetBrainsMono
  | .body | .caption => .interRegular

variable {lim : Limits} {bytes : FontAsset → ByteArray} {script : String}

/-- Resolve a semantic style. Styles sharing a face force the same slot. -/
def Bank.lookup (bank : Bank lim bytes script) (font : Font) : Result (Face lim) :=
  (bank.slot (asset font)).get

/-- Validate every face required by the total layout interface. -/
def Bank.layout (bank : Bank .default bytes "latn") : Result (LayoutFonts .default) := do
  let body ← bank.lookup .body
  let strong ← bank.lookup .title
  let mono ← bank.lookup .monospaced
  return {face := fun
    | .title | .headline => {primary := strong}
    | .monospaced => {primary := mono}
    | _ => {primary := body}}

/-- A complete export agrees with the existing bundled loader, including
rejection of an unused but malformed required face. -/
theorem layout_eq (bank : Bank .default bytes "latn") :
    bank.layout = bundledFonts bytes := by
  simp only [Bank.layout,Bank.lookup,bank.valid]
  rfl

/-- Standalone adapter for a fresh bank at startup. -/
def startup (source : FontAsset → ByteArray) : Result (LayoutFonts .default) :=
  (create .default source).layout

/-- Inactive selector for the bundled startup call in the driver. -/
theorem bundledFonts_eq_startup : bundledFonts = startup := by
  funext source
  exact (layout_eq _).symm

end LeanGtk.Driver.LazyFonts
