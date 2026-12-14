# Lucide symbols

[Lucide source at 7961637f99e08acb2077d3c1565582f0aec8cd5e](https://github.com/lucide-icons/lucide/tree/7961637f99e08acb2077d3c1565582f0aec8cd5e/icons)
provides these 75 unchanged SVG files. The upstream [LICENSE](LICENSE) contains
the ISC terms and the MIT notice for Feather-derived icons. Distribute this
notice with the generated outlines. The commit archive SHA-256 is
`e566dbd0c203a4135baabfcc6dcf36bd595cbecc82dec251132e9adac3ff9c32`.

Run `python3 -I scripts/gen-icons.py --check` from the project root for an
offline integrity and regeneration check. Without `--check` the script
regenerates `LeanGtk/Style/Symbols.lean`. The manifest selects the subset and
pins every SVG and the license. A fresh copy can be restored with

```sh
dir=$(mktemp -d)
curl -fsSL https://codeload.github.com/lucide-icons/lucide/tar.gz/7961637f99e08acb2077d3c1565582f0aec8cd5e -o "$dir/lucide.tar.gz"
python3 -I scripts/gen-icons.py --archive "$dir/lucide.tar.gz" --check
```

The generator verifies the archive before reading any members. It supports
the subset's path commands, lines, circles and rounded rectangles. Axis-aligned
elliptical arcs become cubic segments spanning at most 90 degrees each.
Control points use 1/10000 of the original 24-unit view box coordinate unit.
The warning icon maps `triangle-exclamation-point.svg` to
`.exclamationmarkTriangle`. Other names follow Lucide in lower camel case.

```lean
def toolbar : View Nat := HStack do
  Icon .chevronLeft (label := "Back")
  Icon .search (size := 20) (label := "Search")
  Icon .exclamationmarkTriangle (label := "Warning")
```
