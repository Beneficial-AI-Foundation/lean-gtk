import LeanGtk.Driver.Assets
import Tests.Kit.Suite

/-! # Embedded font identity (Plan.md §9, §10, task 3.6c) -/

namespace Tests.Font.Assets

open LeanGtk.Driver

/-- Compare the complete linked arrays to the six pinned originals, including zeros. -/
def suite : Suite where
  name := "Font.Assets"
  run := do
    let mut failures ← expect "six distinct embedded faces"
      ((FontAsset.all.map FontAsset.fileName).eraseDups.length == 6)
    for font in FontAsset.all do
      let file ← IO.FS.readBinFile ("assets/fonts" / (font.fileName : System.FilePath))
      failures := failures + (← expect font.fileName (file.size > 0 && font.bytes == file))
    return failures

end Tests.Font.Assets
