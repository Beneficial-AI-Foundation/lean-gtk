# Ported code

lean-gtk reuses proved code from safe-pdf (MIT, same organisation) instead of re-deriving it
(Plan.md §6.3 item 9): geometry, flattening, fill, stroke, inflate, TrueType and similar
modules. A port keeps its proofs. Every ported file is recorded here, in the same commit that
adds it.

Rules:

* Copy the file together with its proofs and adapt only names, imports and numeric types
  (safe-pdf's decimal `Fixed` at the content stage becomes `Len`/`Rat`; its 1/256-pixel `Int`
  device stage is kept). Do not weaken a theorem to make a port fit: record the obstacle in
  the ledger instead.
* Ported files obey lean-gtk's integrity rules (`CLAUDE.md`), not safe-pdf's. A construct the
  rules forbid (`Float`, `!` accessors, `native_decide`, ...) must be removed in the port,
  with the proof repaired.
* The baseline is safe-pdf commit `c5e694d63eff613103037b9c273ecb072ad8a8ba` (branch
  `phase-14-signature-verification`), per the ledger's Decisions of 2026-12-12. A task that
  ports from a later commit records that commit in its row.
* Keep the upstream MIT notice where the file carries one.
* One row per lean-gtk file. If a file combines several sources, give one row per source.

| lean-gtk file | source repo | source commit | source file | notes |
|---|---|---|---|---|
| `scripts/hygiene.py`, `scripts/check-hygiene.sh`, `scripts/test-hygiene.sh` | safe-pdf | `17ee5870c85d53182e8fcacd99195873e75b8221` | `scripts/hygiene.py`, `check-hygiene.sh`, `test-hygiene.sh` | tooling, not proved code; rules adapted to lean-gtk (task 0.2) |
| `scripts/make_specs_csv.py`, `scripts/specgraph.lean` | nes-lean | `359e024d70121465856aab42316147600bb4aa9d` | `SRC/TOOLS/make_specs_csv.py`, `SRC/TOOLS/SpecGraph.lean` | tooling; dependency graph and ORDER file not ported (task 0.4) |
| `scripts/envscan.lean` | safe-pdf | `17ee5870c85d53182e8fcacd99195873e75b8221` | `scripts/envscan.lean` | tooling; axiom memo replaced by an SCC walk; `--reach` not ported (task 0.3) |
| `LeanGtk/Core/Affine.lean` | safe-pdf | `c5e694d63eff613103037b9c273ecb072ad8a8ba` | `SafePdf/Core/Raster/Geom.lean` | `Pt`, `Aff` (apply, mul, det, inv, translate, scale) with proofs, unchanged apart from the namespace; the 64-bit `mulW` fast path, `Fixed`/`Decimal` conversions and the view transform not ported; added `≫`/`⁻¹` notation, `inv?`, `rotate`, `Pt.ofLen` (task 1.4) |
| `LeanGtk/Graphics/Flatten.lean` | safe-pdf | `c5e694d63eff613103037b9c273ecb072ad8a8ba` | `SafePdf/Core/Raster/Fill.lean` | sections 1–4 (ℚ cubic model and bound, bezNum/roundDivI, 64-bit kernels with `@[csimp]`, FPt/DSeg/DPath, toSub, Edge/pushLine/polygonEdges, segCount, flatness, bezAt, cubicLoop, cubicFD(W), flattenCubic, flatten, flatten_size_le) with proofs; content stage (Fixed, ofContentPath, IAff, gcdW/lcmW) replaced by Path/Aff/Rat (`DPath.ofPath`, `flattenPath`); Config trimmed; IRect is `LeanGtk.IRect` (task 2.1). The filler (Fill.lean §5 line 1148, §6 line 1435) is for task 2.3 |
| `LeanGtk/Graphics/Flatten.lean` | safe-pdf | `c5e694d63eff613103037b9c273ecb072ad8a8ba` | `SafePdf/Core/Content/GState.lean` | fits31, fdivW, bmod64, fits31_iff, toInt64_toInt, fdivW_toInt (task 2.1) |
| `LeanGtk/Graphics/Deflate.lean` | safe-pdf | `c5e694d63eff613103037b9c273ecb072ad8a8ba` | `SafePdf/Core/Filter/Deflate.lean` | stored blocks (spec, with `storedBlock_size`, `le16`, `be32`, `shl_or_eq`, `getElem_mid`), fixed-Huffman encoder kept verbatim as `Deflate.Ref`, zlib wrapper; added in-place stored twin (`@[csimp]`), exact size theorems, a fast fixed encoder (tested equal to `Ref`, not proved); inflate round-trip theorems left for task 2.12 (task 1.8) |
| `LeanGtk/Graphics/Deflate.lean` | safe-pdf | `c5e694d63eff613103037b9c273ecb072ad8a8ba` | `SafePdf/Core/Filter/Flate.lean` | `lenBase`, `lenExtra`, `distBase`, `distExtra` (task 1.8) |
| `LeanGtk/Graphics/Checksum.lean` | safe-pdf | `c5e694d63eff613103037b9c273ecb072ad8a8ba` | `SafePdf/Core/Filter/Flate.lean`, `Deflate.lean` | `adlerStep`, `mod65521`, `adlerGo`, `adlerGo_eq_foldl`, `foldl_inv`, `adler32_lt`; `adler32` is the RFC fold with `adlerGo` as its `@[csimp]` fast path; `adlerU`/`adlerBlocks` not ported; CRC-32 is new (task 1.8) |
| `LeanGtk/Graphics/Mask.lean` | safe-pdf | `c5e694d63eff613103037b9c273ecb072ad8a8ba` | `SafePdf/Core/Raster/Fill.lean` | §5 Mask, Mask.get, Mask.total; size proof moved into the structure; added getIdx, ofFn, bounds (task 2.2) |
| `LeanGtk/Graphics/Coverage.lean` | safe-pdf | `c5e694d63eff613103037b9c273ecb072ad8a8ba` | `SafePdf/Core/Raster/Fill.lean` | §5 inside, Config.samples, Edge.xAt, covByte, covByte_full, covByte_zero, sampleLoop's sample-line formula; new per-pixel spec and R-7 corollaries; the filler (addSpan … fillEdgesSpec, §6) is left to task 2.3 (task 2.2) |
| `LeanGtk/Graphics/Coverage.lean` | safe-pdf | `c5e694d63eff613103037b9c273ecb072ad8a8ba` | `SafePdf/Core/Content/GState.lean` | FillRule (task 2.2) |
| `LeanGtk/Graphics/Stroke.lean` | safe-pdf | `c5e694d63eff613103037b9c273ecb072ad8a8ba` | `SafePdf/Core/Raster/Stroke.lean` | sections 1–8 (sqrtQ, frame grid, pen/circleTable(I)/arcCount, SegG with the reference `mkSegSpec` as `mkSeg`, Ctr/off, area2/emit/caps/dot/joins/mitre, subpaths/mkSegs, solidSub/dash walk/dashSetup/dashEstimate, Geo, strokeDPath); LineStyle/Fixed/content paths replaced by `StrokeStyle` (Rat) and `Path`/`Aff`/`DPath.ofPath` (`strokePath`); not ported: mkSegExact/IMat, 64-bit kernels, GeoTable, §9b streamed strokers (task 2.4) |
| `LeanGtk/Graphics/StrokeLemmas.lean` | safe-pdf | `c5e694d63eff613103037b9c273ecb072ad8a8ba` | `SafePdf/Core/Raster/Stroke.lean` | proofs sqrtQ_spec, sqrtQ_rel, gridQ_err, arcCountGoI_eq, arcCount_eq, §9 size lemmas through strokeDPath_size_le, subpaths_bound, Geo.make_polyCap; added strokePath_size_le and the counted twin (dashLoopC … strokePathC_steps_le) for S-6 (task 2.4) |
| `LeanGtk/Graphics/Fill.lean` | safe-pdf | `c5e694d63eff613103037b9c273ecb072ad8a8ba` | `SafePdf/Core/Raster/Fill.lean` | §5 addSpan, crossings, sweep, sampleLoop, pushRow(+size), activate(+inv), RState, rowStep(+inv), rowLoop(+inv), floorSub, ceilSub, edgeBBox, maskRect(+le), fillEdgesCountedSpec→fillCounted, fillEdgesSpec→fill (+size via Mask.size_eq, +steps_le); fold steps named; §6 fast rasterizer not ported (task 2.3) |
| `LeanGtk/Graphics/FillLemmas.lean` | safe-pdf | `c5e694d63eff613103037b9c273ecb072ad8a8ba` | `SafePdf/Core/Raster/Fill.lean` | new proof fill = Coverage.spec (R-7); no safe-pdf counterpart (task 2.3) |
| `LeanGtk/Graphics/Clip.lean` | safe-pdf | `c5e694d63eff613103037b9c273ecb072ad8a8ba` | `SafePdf/Core/Raster/Clip.lean` | §1–2 coverage product (mul255 → covMul = div255 (a·b), same values since no ties) with its lemmas (le_left/right, 0/255 laws), Mask.inter/covAt design; clips are a tree (rect/mask/both) over IRect/Mask instead of a list of filled clip paths; clip cache, counted fills and compositing not ported (task 2.6) |
| `LeanGtk/Graphics/Inflate.lean` | safe-pdf | `c5e694d63eff613103037b9c273ecb072ad8a8ba` | `SafePdf/Core/Filter/Flate.lean` | decoder with proofs (table `decodeSym` and `copyBackFast` `@[csimp]` kept); errors are `LeanGtk.Error` with a caller-chosen `LimitKind`; Adler-32 always checked; `adlerU`/`adlerBlocks`, `checkAdler`, `flateDecode` not ported; tables reused from Deflate (task 2.12a) |
| `LeanGtk/Graphics/Inflate.lean` | safe-pdf | `c5e694d63eff613103037b9c273ecb072ad8a8ba` | `SafePdf/Spec/FlateWork.lean` | counted twins and work bound; `flateDecodeW` replaced by `zlibDecodeW` (task 2.12a) |
| `LeanGtk/Graphics/Inflate.lean` | safe-pdf | `c5e694d63eff613103037b9c273ecb072ad8a8ba` | `SafePdf/Core/Filter/Deflate.lean` | `or4_mod_eight`, `readBits_storedBlock`, `stored_storedBlock`, `blocks_storedBlock`, `blocks_deflateStoredFrom`, `inflate_deflateStored`, `zlibDecode_zlibStored` (task 2.12a) |
| `LeanGtk/Text/Font/Sfnt.lean` | safe-pdf | `c5e694d63eff613103037b9c273ecb072ad8a8ba` | `SafePdf/Core/Font/TrueType.lean` | Bounded reads and directory lookup with original proofs, `Head`, `parseHead`, `parseAt` through maxp adapted to fontBytes and font errors. Added range checks for all records, duplicate rejection, header validation and `Directory.table_bounds` (3.4a) |
| `LeanGtk/Text/Font/Cmap.lean` | safe-pdf | `c5e694d63eff613103037b9c273ecb072ad8a8ba` | `SafePdf/Core/Font/TrueType.lean` | cmap formats 4/6/12, seg4Find and seg4Find_lt, lookup4, group12Find, lookupIn and lookupIn_lt, firstOf and glyphOfUnicode. Added subtable length, ordered range, indirect address and glyph bounds checks/proofs (3.4b) |
| `LeanGtk/Text/Font/Metrics.lean`, `LeanGtk/Text/Font/Name.lean` | safe-pdf | `c5e694d63eff613103037b9c273ecb072ad8a8ba` | `SafePdf/Core/Font/TrueType.lean` | `parseAdvances`, `advanceOfGlyph` with proof, `psNameAt` record selection adapted to checked name spans, UTF-16BE and Mac Roman. Added hhea, hmtx bearings and OS/2 v0–5 (task 3.4c) |
| `LeanGtk/Text/Font/Post.lean` | safe-pdf | `c5e694d63eff613103037b9c273ecb072ad8a8ba` | `SafePdf/Core/Font/TrueType.lean` | `stdMacNames`, Pascal string and `post` 1/2 parsing, `glyphOfName`, `glyphName?` adapted to checked name counts, signed metrics and formats 2.5/3 (3.4d) |
| `LeanGtk/Text/Font/Glyf.lean` | safe-pdf | `c5e694d63eff613103037b9c273ecb072ad8a8ba` | `SafePdf/Core/Font/TrueType.lean` | Point, Contour, Component, Shape, Glyph, decodeFlags through readGlyphs, numPoints. Checks complete loca ranges before on-demand glyph decoding with point caps, exact flag runs, bounded component IDs, checked instruction lengths and decreasing cursors (3.5a) |
| `LeanGtk/Text/Font/Outline.lean` | safe-pdf | `c5e694d63eff613103037b9c273ecb072ad8a8ba` | `SafePdf/Core/Font/TrueType.lean` | `Component.apply`, `offset`, `outlineAux` with depth and cycle proofs, `maxOutlineCalls`, `contourSegs`, glyph outlines. Checked decoding, cumulative visits/bytes/points, component preflight, indexed point attachment, exact Rat paths (3.5b) |
| `LeanGtk/Text/Font/Outline.lean` | safe-pdf | `c5e694d63eff613103037b9c273ecb072ad8a8ba` | `SafePdf/Core/Content/GState.lean` | `roundDiv` for F2Dot14 components (3.5b) |
