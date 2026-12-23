import LeanGtk.Tree.Fast.LazyFonts
import LeanGtk.Style.Fast.LazyIcon
import LeanGtk.Widgets.Icon

/-! # Lazy startup resource guarantees (Plan.md §4.4 T-5/T-6, §8.4 P-3) -/

namespace LeanGtk.Spec
open Driver

/-- PRIMARY SPEC
P-3. Each independent table slot returns the same records or exact error as
its checked directory parser, even when a different slot would fail. -/
def lazy_face_slots : Prop :=
  ∀ {d : Sfnt.Directory} (s : LazyFace.Slots d),
    s.metrics.get = d.metrics ∧ s.names.get = d.names ∧ s.post.get = d.post ∧
      s.cmap.get = d.cmap

/-- PRIMARY SPEC
P-3. Cached directory, complete tables and script-specific face lookups
have the same results as the reference parsers for every file and limit. -/
def lazy_face_file : Prop :=
  ∀ {lim : Limits} {bytes : ByteArray} (f : LazyFace.File lim bytes),
    f.opened.get.map Sigma.fst = Sfnt.parseAt lim bytes 0 ∧
    f.tables.get = Sfnt.parseTables lim bytes ∧
    ∀ script, (f.face script).get = Face.parse lim bytes script

/-- PRIMARY SPEC
P-3. Each linked asset and semantic style uses the corresponding parser.
Export to the total layout interface reproduces all startup errors in order. -/
def lazy_face_fonts : Prop :=
  ∀ {source : FontAsset → ByteArray},
    (∀ {lim : Limits} {script : String} (bank : LazyFonts.Bank lim source script),
      (∀ id, (bank.slot id).get = Face.parse lim (source id) script) ∧
      ∀ font, bank.lookup font = Face.parse lim (source (LazyFonts.asset font)) script) ∧
    (∀ bank : LazyFonts.Bank .default source "latn", bank.layout = bundledFonts source)

/-- PRIMARY SPEC
P-3. The cached drawing is exactly the original symbol's display list at
this device frame for every foreground, including empty frames. -/
def lazy_face_icons : Prop :=
  ∀ {frame : IRect} (sheet : LazyIcon.Sheet frame) (s : Symbol) (ink : Rgba),
    sheet.draw s ink = s.draw frame ink

end LeanGtk.Spec
