# Unicode 17.0.0

The inputs come from [unicode-org/unicodetools at dab2709cbea876ec702b6cb150921e8e611e4891](https://github.com/unicode-org/unicodetools/tree/dab2709cbea876ec702b6cb150921e8e611e4891/unicodetools/data/ucd/17.0.0).
The [Unicode License V3](LICENSE) is from the root of that commit. All other source paths below are relative to `unicodetools/data/ucd/17.0.0/`. We keep the upstream bytes and flatten the directory names here.

| Upstream directory | Files |
|---|---|
| `extracted/` | DerivedGeneralCategory.txt, DerivedBidiClass.txt |
| `auxiliary/` | GraphemeBreakProperty.txt, GraphemeBreakTest.txt, LineBreakTest.txt |
| `emoji/` | emoji-data.txt |
| UCD root | DerivedCoreProperties.txt, LineBreak.txt, EastAsianWidth.txt, Scripts.txt, BidiBrackets.txt, BidiMirroring.txt, BidiTest.txt, BidiCharacterTest.txt |

Run `python3 -I scripts/gen-unicode.py --check` at the repository root to verify every file against [SHA256SUMS](SHA256SUMS) and compare the generated Lean module byte for byte. Omit `--check` to regenerate offline. The generator applies the UCD defaults before explicit ranges, including the regional defaults for unassigned bidirectional characters. It extracts Indic_Conjunct_Break and Extended_Pictographic for the grapheme rules.

For an update, download the inputs into a fresh temporary directory, verify their Git blob hashes against the chosen upstream commit and their SHA-256 hashes against the new reviewed manifest, then copy the verified files here. Run the generator from the project root. Keep the licence, source revision, tests and generated tables on the same version.
