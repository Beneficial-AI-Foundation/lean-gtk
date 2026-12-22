/-! # Linked font identities (Plan.md §3.4, §10). The order matches the generated font table. -/
namespace LeanGtk.Driver
/-- Font identifiers in the same order as the generated C array. -/
inductive FontAsset where
  | interRegular | interMedium | interSemiBold | interBold | interItalic | jetBrainsMono
  deriving Repr, DecidableEq
namespace FontAsset
/-- All bundled faces, in link order. -/
def all : List FontAsset :=
  [.interRegular, .interMedium, .interSemiBold, .interBold, .interItalic, .jetBrainsMono]
/-- The original filename relative to assets/fonts. -/
def fileName : FontAsset → String
  | .interRegular => "Inter-Regular.ttf"
  | .interMedium => "Inter-Medium.ttf"
  | .interSemiBold => "Inter-SemiBold.ttf"
  | .interBold => "Inter-Bold.ttf"
  | .interItalic => "Inter-Italic.ttf"
  | .jetBrainsMono => "JetBrainsMono-Regular.ttf"
end FontAsset
end LeanGtk.Driver
