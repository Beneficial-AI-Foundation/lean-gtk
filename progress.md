# lean-gtk progress ledger

Maintained by `/next-wave`. The orchestrator is the only writer of this file.
Parallel limit: 6
Usage gate: 95%
Codex sessions use the current Codex thread’s rate_limits (limit_id codex) for this gate. Read each reported window by duration. Ignore Claude usage and never infer an unreported five-hour window.
Design document: Plan.md

## How to read this file
* Status: `todo` · `doing (date)` · `done (date)` · `blocked (why)` · `split (into …)`.
* Needs: task IDs that must be `done` before this one starts.
* Owns: the files or directories this task may create or modify. Tasks whose Owns
  overlap never run in the same wave unless both are `wt`. Paths without a leading
  directory are under `LeanGtk/`; `S/P <Category>/<Group>` means the pair
  `LeanGtk/Spec/<Category>/<Group>.lean` and `LeanGtk/Proofs/<Category>/<Group>.lean`.
  Every task also owns the test file(s) for its modules under `Tests/<Layer>/`.
* Par: `new` (creates only new files; shared checkout; single-file checks only) ·
  `wt` (edits existing files or must build and run things; own git worktree) ·
  `solo` (the orchestrator does it alone).
* At most 3 `wt` tasks per wave (CLAUDE.md, "Concurrent builds").
* Property IDs (G-1, R-0, …) refer to Plan.md §4; requirement IDs (R-PDF-n, R-NES-n) to §1.4.
* Phases 0–7 are specified task by task. Phases 8–21 are coarser on purpose: split each
  task (size check) when its phase becomes current, keeping its ID as the prefix.

## Current wave
Wave 148 (phase 21, PR #PRNUM): 21.1 (wt), 21.2 (wt), 21.4 (wt).

## Branches and PRs
| Phase | Branch | Base | PR | State |
|---|---|---|---|---|
| 0 | `phase-0-infra` | local `main` (178f1d7) | #1 | merged (2026-12-22) |
| 1 | `phase-1-foundations` | `phase-0-infra` | #2 | merged (2026-12-22) |
| 2 | `phase-2-raster` | `phase-1-foundations` | #3 | merged (2026-12-22) |
| 3 | `phase-3-text` | `phase-2-raster` | #4 | merged (2026-12-22) |
| 4 | `phase-4-layout` | `phase-3-text` | #5 | merged (2026-12-22) |
| 5 | `phase-5-views` | `phase-4-layout` | #6 | merged (2026-12-22) |
| 6 | `phase-6-runtime` | `phase-5-views` | #7 | merged (2026-12-22) |
| 7 | `phase-7-x11` | `phase-6-runtime` | #8 | merged (2026-12-22) |
| 8 | `phase-8-widgets` | `phase-7-x11` | #9 | merged (2026-12-22) |
| 9 | `phase-9-animation` | `phase-8-widgets` | #10 | merged (2026-12-22) |
| 10 | `phase-10-windows` | `phase-9-animation` | #11 | merged (2026-12-22) |
| 11 | `phase-11-text-editing` | `phase-10-windows` | #12 | merged (2026-12-22) |
| 12 | `phase-12-linux` | `phase-11-text-editing` | #13 | merged (2026-12-22) |
| 13 | `phase-13-platforms` | `phase-12-linux` | #14 | merged (2026-12-22) |
| 14 | `phase-14-consumers` | `phase-13-platforms` | #15 | merged (2026-12-22) |
| 15 | `phase-15-perf-baseline` | `phase-14-consumers` | #16 | merged (2026-12-22) |
| 16 | `phase-16-fast-kernels` | `origin/main` | #17 | merged (2026-12-22) |
| 17 | `phase-17-incremental` | `origin/main` | #19 | ready (2026-12-23) |
| 18 | `phase-18-data-structures` | `phase-17-incremental` | #21 | ready (2026-12-23) |
| 19 | `phase-19-parallel-present` | `phase-18-data-structures` | #22 | draft |
| 20 | `phase-20-sound` | `origin/main` (d7a0124) | #18 | merged (2026-12-22) |
| 21 | `phase-21-release` | `phase-19-parallel-present` | #PRNUM | draft |

States: none · draft · awaiting-ci · ready (<date>) · changes-requested · merged · closed.

---

## Phase 0 — Infrastructure
Plan.md §6, §9, §12. Exit: `lake build` and `lake exe tests` pass on the skeleton; `scripts/check-hygiene.sh` passes and `scripts/test-hygiene.sh` shows every planted violation is caught; `docs/probes/ViewDsl.lean` passes the single-file check; CI is green on the pull request.

| ID | Task | Needs | Owns | Par | Status |
|---|---|---|---|---|---|
| 0.1 | Lake skeleton: `lean-toolchain` (v4.36.0); `lakefile.lean` (package `«lean-gtk»`, `autoImplicit = false`, `lean_lib LeanGtk` and `lean_lib Tests` by globs, `lean_exe tests` with root `apps/TestsMain.lean`); umbrella `LeanGtk.lean`; `Core/Basic.lean` (namespace, version); `Tests/Kit/Suite.lean` (`Suite {name, run : IO Nat}`), `Tests/Registry.lean`, `Tests/Scenes.lean` (empty scene registry); `README.md`; `LICENSE` (MIT, as safe-pdf); `.mcp.json` (`uvx lean-lsp-mcp==0.33.0 --disable-tools lean_build`, `LEAN_PROJECT_PATH=.`) | — | repo root files, `LeanGtk.lean`, `Core/Basic.lean`, `Tests/Kit/Suite.lean`, `Tests/Registry.lean`, `Tests/Scenes.lean`, `apps/TestsMain.lean` | solo | done (2026-12-12) |
| 0.2 | Source-scan guard, ported from safe-pdf (`scripts/hygiene.py`, `check-hygiene.sh`, `test-hygiene.sh`, fixtures). Rules = CLAUDE.md "Integrity rules", including `Float` in the verified tree and `bv_decide` under `Proofs`; layer-import order of Plan.md §3.1 | 0.1 | `scripts/hygiene.py`, `scripts/check-hygiene.sh`, `scripts/test-hygiene.sh`, `scripts/hygiene-fixtures/` | wt | done (2026-12-12) |
| 0.3 | Environment scan, ported from safe-pdf `scripts/envscan.lean`: axiom gate for every theorem under `LeanGtk.Proofs`; no `sorryAx`, extern, `implemented_by`, unsafe or partial constant in the verified tree; capability scan (`--caps`): `IO` reachable from executables only through `LeanGtk.Driver`; planted fixtures; hook into `check-hygiene.sh` | 0.2 | `scripts/envscan.lean`, `scripts/envscan-fixtures/`, hook lines in `scripts/check-hygiene.sh` and `scripts/test-hygiene.sh` | wt | done (2026-12-12) |
| 0.4 | Spec tooling (Plan.md §6.1), ported from nes-lean `SRC/TOOLS`: `scripts/make_specs_csv.py` (reads `PRIMARY SPEC` docstrings, writes `specs.csv`), `scripts/check-specs.sh` (each `Spec` def has exactly one `Proofs` theorem of that type; csv in sync; works on an empty tree), `docs/specs-howto.md` | 0.1 | `scripts/make_specs_csv.py`, `scripts/check-specs.sh`, `scripts/specgraph.lean`, `docs/specs-howto.md`, `specs.csv` | wt | done (2026-12-12) |
| 0.5 | Test kit: deterministic generator (SplitMix64), generators and shrinking by halving (`Tests/Kit/Gen.lean`), `check` with seed reporting (`Tests/Kit/Prop.lean`), golden files with `LGTK_GOLDEN_UPDATE` (`Tests/Kit/Golden.lean`), self-tests | 0.1 | `Tests/Kit/Gen.lean`, `Tests/Kit/Prop.lean`, `Tests/Kit/Golden.lean`, `Tests/KitTests.lean` | new | done (2026-12-12) |
| 0.6 | CI: `.github/workflows/ci.yml`, one Ubuntu job: elan, `.lake` cache, `scripts/gate.sh` | 0.7 | `.github/workflows/ci.yml` | new | done (2026-12-12) |
| 0.7 | `scripts/with-xvfb.sh` (private display through `xvfb-run -a`; never `$DISPLAY`), `scripts/check-probes.sh` (single-file check of every `docs/probes/*.lean`), `scripts/gate.sh` (build, tests, every guard that exists) | 0.1 | `scripts/with-xvfb.sh`, `scripts/check-probes.sh`, `scripts/gate.sh` | wt | done (2026-12-12) |
| 0.8 | Docs: `docs/proof-patterns.md` (adapted from safe-pdf's: the triple, fuel, unreachable guard, counted twins, `@[csimp]`, in-place update pitfalls, Lean 4.36 pitfalls), `docs/ported-code.md` (provenance table, empty), `CONTRIBUTING.md` | — | `docs/proof-patterns.md`, `docs/ported-code.md`, `CONTRIBUTING.md` | new | done (2026-12-12) |

Exit criterion checked: [x] (2026-12-12: `scripts/gate.sh` PASS — build, 6 suites 0 failures, check-hygiene incl. envscan OK, test-hygiene 64/64, check-specs 18 specs, ViewDsl probe OK; CI `gate` job green on PR #1)

## Phase 1 — Foundations
Plan.md §3.5, §3.7, §4.2, §4.3. Exit: G-1…G-4, R-6 and R-10 are proved and listed in `specs.csv`; property tests run in `lake exe tests`; `lake exe lgtk-snap test-card` writes a PNG that equals its golden byte for byte and that `scripts/png-check.py` decodes to the same pixels.

| ID | Task | Needs | Owns | Par | Status |
|---|---|---|---|---|---|
| 1.1 | `Limits` (the table of Plan.md §3.7, with `Limits.default` and a well-formedness predicate) and `Error` | 0.1 | `Core/Limits.lean`, `Core/Error.lean` | new | done (2026-12-12) |
| 1.2 | `Len` (`Int`, 1/64 logical px; `OfNat`, `OfScientific`, ordered arithmetic), `Scale` (`Rat` device scale), `snap` and conversions to device subpixels; G-3, G-4 | 1.1 | `Core/Len.lean`, `Core/Scale.lean`, S/P `Correctness/Numbers` | new | done (2026-12-12) |
| 1.3 | `Point`, `Size`, `Rect`, `Insets`, `Region` (finite union of rectangles; reference representation = list); G-1 | 1.2 | `Core/Geom.lean`, `Core/Region.lean`, S/P `Correctness/Geometry` | new | done (2026-12-12) |
| 1.4 | Affine maps over `Rat`, ported from safe-pdf `Core/Raster/Geom.lean` (`Pt`, `Aff`); G-2; record in `docs/ported-code.md` (report the line) | 1.2 | `Core/Affine.lean`, S/P `Correctness/Affine` | new | done (2026-12-12) |
| 1.5 | `Rgba` (premultiplied, 8-bit), straight↔premultiplied conversion, `over_ℚ`, `over₈`; R-6 (a)–(c) | 0.1 | `Core/Color.lean`, `Graphics/Composite.lean`, S/P `Correctness/Compositing` | new | done (2026-12-12) |
| 1.6 | `Surface` (`w`, `h`, `ByteArray`, proof `size = 4·w·h`), `get`/`set`/`fillRect`/`copyRows` with `get_set` lemmas, tail-recursive loops; server pixel formats and R-10; S-7 for surfaces | 1.1, 1.3, 1.5 | `Graphics/Surface.lean`, `Graphics/PixelFormat.lean`, S/P `Correctness/Surface` | new | done (2026-12-12) |
| 1.7 | Bounded byte cursor: `Reader` (u8/u16/u32/i16/i32, LE and BE, slices, padding, `remaining`) and `Writer`, with totality, progress, bounds and `read (write x) = x` lemmas. Basis for fonts, PNG, X11, D-Bus, Wayland | 1.1 | `Core/Bytes/Reader.lean`, `Core/Bytes/Writer.lean`, `Core/Bytes/Lemmas.lean` | new | done (2026-12-12) |
| 1.8 | Deflate encoder (stored and fixed Huffman, ported from safe-pdf `Core/Filter/Deflate.lean`), CRC-32, Adler-32, PNG encoder (RGBA8); `scripts/png-check.py` (independent decode with Python's zlib, standard library only) | 1.6, 1.7 | `Graphics/Deflate.lean`, `Graphics/Checksum.lean`, `Graphics/Png/Encode.lean`, `scripts/png-check.py` | new | done (2026-12-13) |
| 1.9 | The storable universe: `Value` (unit, bool, int, string, bytes, list, record, variant), `class Storable` with `decode (encode x) = some x`, instances for core types, `deriving Storable` for structures and enumerations | 0.1 | `Core/Value.lean`, `Core/Storable.lean`, `Core/StorableDerive.lean` | new | done (2026-12-12) |
| 1.10 | Lawful kit: `LawfulLens` (the three laws and composition), monotone-map helpers; stack-safe folds over ranges, arrays and byte arrays with induction lemmas | 0.1 | `Core/Lawful.lean`, `Core/Fold.lean` | new | done (2026-12-12) |
| 1.11 | `lgtk-snap` executable (renders a named scene from `Tests/Scenes.lean` to PNG), the test-card scene (rectangles, alpha ramps, edges of the surface), its golden, the golden suite | 0.5, 1.6, 1.8 | `apps/Snap.lean`, `Tests/Scenes/TestCard.lean`, `Tests/golden/scenes/test-card.png`, `Tests/GoldenScenes.lean` | wt | done (2026-12-13) |

Exit criterion checked: [x] (2026-12-13: G-1 (12 specs), G-2 (6), G-3/G-4 (14), R-6 a–c (4), R-10 (with S-7, 5) proved and in `specs.csv`; property suites core.numbers/geometry/affine, Graphics.Composite/Surface run in `lake exe tests` (19 suites, 0 failures); `lake exe lgtk-snap test-card` → 13774-byte PNG, `cmp` byte-equal to `Tests/golden/scenes/test-card.png`; `png-check.py --compare` → match, sha256 8d0dda63…3412)

## Phase 2 — Raster and display lists (reference)
Plan.md §3.2, §4.3. Exit: G-5, R-0…R-5, R-7, R-8, R-11 are proved; at least 30 scene goldens match; PNG decode∘encode is proved the identity; `scripts/cairo-diff.sh` reports mean absolute error ≤ 2/255 over 1 000 random paths, or skips cleanly where Cairo is absent.

| ID | Task | Needs | Owns | Par | Status |
|---|---|---|---|---|---|
| 2.1 | `Path` (move, line, quadratic, cubic, close; builders for rectangle, rounded rectangle, ellipse, line) and Bézier flattening ported from safe-pdf `Core/Raster/Fill.lean` (`flatten_err_tol`, `flatten_size_le`); G-5 | 1.4 | `Graphics/Path.lean`, `Graphics/Flatten.lean`, S/P `Correctness/Flatten` | new | done (2026-12-12) |
| 2.1b | Raster caps into `Limits`: add `Raster.Config`'s caps (tolerance, curve segment cap, coordinate limit, arc segment cap, dash steps, vertical samples; safe-pdf defaults) to `LeanGtk.Limits` with `Raster.Config.ofLimits`, keeping `Limits.default_wellFormed` | 2.1 | `Core/Limits.lean`, `Graphics/Flatten.lean` (`Config` only) | wt | done (2026-12-13) |
| 2.2 | Coverage **specification** (Plan.md R-7): sample lines, non-zero and even-odd, half-open edges, exact area in subpixel units, rounding to a byte; `Mask` type; spec-side corollaries: range, pixel-aligned rectangle exactness, additivity for edge-sharing shapes, whole-pixel translation | 2.1 | `Graphics/Coverage.lean`, `Graphics/Mask.lean`, S/P `Correctness/CoverageSpec` | new | done (2026-12-13) |
| 2.3 | Scanline filler ported from safe-pdf `Fill.lean`; theorem `fill = Coverage.spec` for every pixel (R-7); counted twin with `steps ≤ h·(S·E + w + 1)` | 2.2 | `Graphics/Fill.lean`, `Graphics/FillLemmas.lean`, S/P `Correctness/Fill` | new | done (2026-12-13) |
| 2.4 | Stroker ported from safe-pdf `Stroke.lean` (width, caps, joins, mitre limit, dashes → polygons filled non-zero); size and work bounds; totality | 2.1 | `Graphics/Stroke.lean`, `Graphics/StrokeLemmas.lean`, S/P `Stability/Stroke` | new | done (2026-12-13) |
| 2.5 | Paints (solid; linear and radial gradients with a ℚ specification and fixed-point evaluation) and `Image` with nearest, letterbox and bilinear sampling; R-8 | 1.6 | `Graphics/Paint.lean`, `Graphics/Image.lean`, S/P `Correctness/Sampling` | new | done (2026-12-13) |
| 2.6 | Clips: rectangle clips and mask clips, intersection by coverage product, lemmas (commutative, monotone, confinement) | 2.2 | `Graphics/Clip.lean` | new | done (2026-12-13) |
| 2.7 | Box blur and shadows: three exact box filters over a `Mask`; R-11 | 2.2 | `Graphics/Blur.lean`, S/P `Correctness/Blur` | new | done (2026-12-13) |
| 2.8 | `DisplayList` (fill, stroke, rounded rectangle, border, shadow, image, glyph run as outlines, clip, transform, opacity group, container), well-formedness, and its denotation `⟦·⟧` with algebraic lemmas (container = composition, clip, opacity group; R-6 (d)) | 2.4, 2.5, 2.6, 2.7 | `Graphics/DisplayList.lean`, `Graphics/Denote.lean`, S/P `Correctness/Denotation` | new | done (2026-12-13) |
| 2.9 | Reference renderer over `Surface`; R-0 (`render_eq_denote`), R-1 | 2.3, 2.8 | `Graphics/Render.lean`, S/P `Correctness/Render` | new | done (2026-12-13) |
| 2.10 | `bounds`, `cull`, `opaqueRegion`; R-2, R-3, R-5 | 2.8 | `Graphics/Bounds.lean`, `Graphics/Cull.lean`, `Graphics/Opaque.lean`, S/P `Correctness/Culling` | new | done (2026-12-13) |
| 2.11 | `damage` between two display lists, `repaint`; R-4 and the frame equation | 2.9, 2.10 | `Graphics/Damage.lean`, S/P `Correctness/Damage` | new | done (2026-12-13) |
| 2.12 | Inflate ported from safe-pdf `Core/Filter/Flate.lean` (size and work bounds); PNG decoder (all colour types, bit depths to 8, filters, Adam7, limits, totality); `decode (encode img) = img` | 1.8 | `Graphics/Inflate.lean`, `Graphics/Png/Decode.lean`, S/P `Stability/Png` | new | split (into 2.12a, 2.12b) |
| 2.12a | Inflate ported from safe-pdf `Core/Filter/Flate.lean` (stored, fixed and dynamic Huffman; size and work bounds; output limit from `Limits`); `inflate (deflateStored b) = b` and a zlib round trip for the stored encoder, as safe-pdf proves | 1.8 | `Graphics/Inflate.lean`, S/P `Stability/Inflate` | new | done (2026-12-13) |
| 2.12b | PNG decoder (all colour types, bit depths to 8, filters, Adam7, limits, totality) on top of 2.12a; `decode (encode img) = img` for the stored encoder (and the fixed one if feasible) | 2.12a | `Graphics/Png/`, S/P `Stability/Png` | new | split (into 2.12b1–2.12b4) |
| 2.12b1 | Parse and validate the PNG signature, chunk framing, CRCs, IHDR and critical chunk order, PLTE/tRNS and consecutive IDAT payloads under limits; expose the validated metadata and compressed bytes to the decoder | 2.12a | `Graphics/Png/Chunks.lean`, `Tests/Graphics/PngChunks.lean` | new | done (2026-12-13) |
| 2.12b2 | Reconstruct filtered scanlines for every legal colour type and bit depth, including packed samples, transparency, palette expansion and Adam7, with exact length checks and bounded surface output | 2.12a | `Graphics/Png/Pixels.lean`, `Tests/Graphics/PngPixels.lean` | new | done (2026-12-13) |
| 2.12b3 | Integrate chunks, bounded inflate and pixels into the public decoder; check independent fixtures across the format and malformed inputs | 2.12b1, 2.12b2 | `Graphics/Png/Decode.lean`, `Tests/Graphics/PngDecode.lean` | new | done (2026-12-13) |
| 2.12b4 | Prove the public decode/encode identity for valid images with the stored encoder and investigate the fixed encoder; record the precise limit and pixel invariants | 2.12b3 | `Graphics/Png/RoundTrip.lean`, S/P `Stability/Png` | new | split (into 2.12b4a–d) |
| 2.12b4a | Prove reading an encoded chunk at an arbitrary prefix recovers the tag and payload, and header parsing recovers valid bounded dimensions | 2.12b3 | `Graphics/Png/ChunkLemmas.lean` | new | done (2026-12-13) |
| 2.12b4b | Prove pixel reconstruction from encoded scanlines equals the original premultiplied surface under the dimension limits | 2.12b3 | `Graphics/Png/PixelLemmas.lean` | new | done (2026-12-13) |
| 2.12b4c | Prove parseChunks on encodeWith recovers metadata and compressed bytes across any number of IDAT chunks | 2.12b4a | `Graphics/Png/ParseLemmas.lean` | new | done (2026-12-13) |
| 2.12b4d | Compose the public stored PNG round trip under precise invariants, investigate the fixed encoder and document its status | 2.12b4b, 2.12b4c | `Graphics/Png/RoundTrip.lean`, S/P `Stability/Png` | new | done (2026-12-13) |
| 2.13 | Work bound for rendering: counted renderer, `steps ≤` a bound in node count, clip area and edge count (S-6) | 2.9 | `Graphics/RenderCounted.lean`, S/P `Stability/RenderWork` | new | done (2026-12-13) |
| 2.14 | Scene gallery: at least 30 scenes (rectangles, rounded rectangles, borders, strokes and dashes, gradients, clips, opacity groups, shadows, scaled images) with goldens | 2.9, 1.11 | `Tests/Scenes/Gallery*.lean`, `Tests/golden/scenes/` | wt | done (2026-12-13) |
| 2.15 | Cairo differential check: small C program linking Cairo, random-path mode in `lgtk-snap`, `scripts/cairo-diff.sh` (skips cleanly without Cairo development files) | 2.9, 1.11 | `tools/cairo-diff/`, `scripts/cairo-diff.sh`, `apps/Snap.lean` | wt | done (2026-12-13) |

Exit criterion checked: [x] (2026-12-13, stored mode per 2.12b). scripts/gate.sh passed 37 suites, 64 hygiene fixtures and 107 specs, including G-5, R-0 through R-5, R-7, R-8, R-11 and png_stored_round_trip. All 34 scene goldens matched. scripts/cairo-diff.sh reported 0.529045/255 mean absolute error on 1,000 paths, Cairo 1.18.4. See Decisions on fixed compression.

## Phase 3 — Text (reference)
Plan.md §4.4. Exit: T-1…T-7 and T-9 are proved; `GraphemeBreakTest.txt` passes completely; the bundled fonts parse and 20 paragraph goldens match; 10⁵ mutated fonts yield only errors or valid outlines within the time bound.

| ID | Task | Needs | Owns | Par | Status |
|---|---|---|---|---|---|
| 3.1 | Pin the Unicode Character Database files and break-test files (from a GitHub-hosted mirror; record source, version and SHA-256 in a Decisions entry), `scripts/gen-unicode.py`, generated range tables with total lookup functions (general category, grapheme break, line break, bidi class, script, East Asian width) | 0.1 | `assets/unicode/`, `scripts/gen-unicode.py`, `Text/Unicode/Tables/` | wt | done (2026-12-13) |
| 3.2 | UTF-8 validation and decoding of untrusted bytes (WHATWG replacement); T-1 | 1.7 | `Text/Unicode/Utf8.lean`, S/P `Stability/Utf8` | new | done (2026-12-13) |
| 3.3 | Extended grapheme clusters (UAX #29); partition theorem T-2; conformance runner over the pinned test file | 3.1 | `Text/Unicode/Grapheme.lean`, S/P `Correctness/Grapheme`, `Tests/Unicode/GraphemeConformance.lean` | new | done (2026-12-13) |
| 3.4 | OpenType container and tables, ported from safe-pdf `Core/Font/TrueType.lean`: directory, `head`, `hhea`, `maxp`, `hmtx`, `OS/2`, `name`, `post`, `cmap` (formats 4, 6, 12); bounds theorems (T-5, table part) | 1.7 | `Text/Font/Sfnt.lean`, `Text/Font/Cmap.lean`, `Text/Font/Metrics.lean`, `Text/Font/Name.lean`, S/P `Stability/FontTables` | new | split (into 3.4a–d) |
| 3.4a | Port bounded TrueType byte readers, SFNT table directory, head and maxp with offset and size proofs from safe-pdf, enforce fontBytes and expose checked table slices for later tasks | 1.7 | `Text/Font/Sfnt.lean`, S/P `Stability/FontDirectory` | new | done (2026-12-13) |
| 3.4b | Port cmap formats 4, 6, 12 with checked relative offsets and glyph id bounds | 3.4a | `Text/Font/Cmap.lean`, S/P `Stability/FontCmap` | new | done (2026-12-13) |
| 3.4c | Parse hhea, hmtx, OS/2 and name tables with bounded reads and metric count guarantees | 3.4a | `Text/Font/Metrics.lean`, `Text/Font/Name.lean`, S/P `Stability/FontMetrics` | new | done (2026-12-13) |
| 3.4d | Parse the post table, integrate checked font tables and prove T-5 table guarantees for the combined parser | 3.4b, 3.4c | `Text/Font/Post.lean`, `Text/Font/Tables.lean`, S/P `Stability/FontTables` | new | done (2026-12-13) |
| 3.5 | `loca`/`glyf` outlines to `Path`, composite glyphs with depth limit and visited set, `kern` and GPOS pair adjustment (formats 1, 2); T-5 (outline part) | 3.4d, 2.1 | `Text/Font/Glyf.lean`, `Text/Font/Kern.lean`, S/P `Stability/FontOutlines` | new | split (into 3.5a–c) |
| 3.5a | Port checked loca offsets, simple glyph contour decoding and composite component records from safe-pdf. Check ranges, component glyph IDs and simple point limits | 3.4d, 2.1 | `Text/Font/Glyf.lean`, S/P `Stability/GlyphRecords` | new | done (2026-12-13) |
| 3.5b | Expand composite glyphs with visited set and limits, convert quadratic contours to Path and prove T-5 outline bounds | 3.5a | `Text/Font/Outline.lean`, S/P `Stability/FontOutlines` | new | done (2026-12-13) |
| 3.5c | Checked legacy kern and GPOS pair adjustment formats 1 and 2 with bounded glyph and table reads | 3.4d | `Text/Font/Kern.lean`, `Text/Font/Gpos.lean`, S/P `Stability/FontKerning` | new | done (2026-12-13) |
| 3.6 | Bundled fonts: fetch Inter (regular, medium, semibold, bold, italic) and JetBrains Mono from their GitHub releases by hash, licences, `scripts/fetch-fonts.sh`; `Face` (a validated parsed face); embedding for executables (`scripts/embed-assets.py` → generated C array, exposed through `Driver/Assets.lean`); tests read the files directly | 3.4d | `assets/fonts/`, `scripts/fetch-fonts.sh`, `scripts/embed-assets.py`, `Text/Font/Face.lean`, `Driver/Assets.lean`, `c/lgtk_assets.c` | wt | split (into 3.6a–c) |
| 3.6a | Pin and fetch Inter regular, medium, semibold, bold and italic and JetBrains Mono from GitHub releases with SHA-256 verification and licences | 3.4d | `assets/fonts/`, `scripts/fetch-fonts.sh` | wt | done (2026-12-13) |
| 3.6b | Validate Face with checked tables, outlines and kerning. Test the pinned fonts directly | 3.5b, 3.5c, 3.6a | `Text/Font/Face.lean`, `Tests/Font/Face.lean` | new | done (2026-12-13) |
| 3.6c | Embed bundled fonts into executables with generated C arrays and Driver access. Check bytes against disk | 3.6a | `scripts/embed-assets.py`, `Driver/Assets.lean`, `c/lgtk_assets.c`, `lakefile.lean` | wt | done (2026-12-13) |
| 3.7 | Simple shaper: characters → glyphs, advances, kerning, clusters, fallback chain over faces; T-6 | 3.3, 3.6b | `Text/Shape.lean`, `Text/Font/Fallback.lean`, S/P `Correctness/Shaping` | new | done (2026-12-13) |
| 3.8 | Break opportunities (UAX #14 subset: mandatory breaks, spaces, hyphens, ideographs) and the greedy breaker; T-4 | 3.1, 3.3 | `Text/Break.lean`, S/P `Correctness/LineBreak` | new | done (2026-12-13) |
| 3.9 | Paragraph layout (lines, alignment, line height, baselines), measurement, truncation with ellipsis, caret ↔ index mapping; T-6 (round trip), T-7 (advance), T-9 | 3.7, 3.8 | `Text/Paragraph.lean`, `Text/Measure.lean`, S/P `Correctness/Paragraph` | new | split (into 3.9a–c) |
| 3.9a | Paragraph lines over shaped clusters, alignment, line height, baselines, measurement and the T-7 advance law | 3.7, 3.8 | `Text/Paragraph.lean`, `Text/Measure.lean`, S/P `Correctness/Paragraph` | new | done (2026-12-13) |
| 3.9b | Caret and index conversion at LTR cluster boundaries, including equal advances and wrapped lines. Prove the T-6 round trip | 3.9a | `Text/Caret.lean`, S/P `Correctness/Caret` | new | done (2026-12-14) |
| 3.9c | Truncate at grapheme boundaries with a shaped ellipsis and prove fitting prefix and suffix laws T-9. Report an explicit error if the ellipsis alone cannot fit | 3.9a | `Text/Truncate.lean`, S/P `Correctness/Truncation` | new | done (2026-12-14) |
| 3.10 | Glyph runs to display lists, ink bounds; T-7 (ink), R-9 (containment); 20 paragraph goldens | 3.9a, 3.9b, 3.9c, 3.6b, 2.9 | `Text/Render.lean`, S/P `Correctness/TextPaint`, `Tests/Scenes/Text*.lean`, `Tests/golden/text/` | wt | split (into 3.10a–b) |
| 3.10a | Place shaped glyph runs on paragraph baselines as display lists and prove conservative ink bounds for T-7 and R-9 | 3.9a, 3.6b, 2.9 | `Text/Render.lean`, S/P `Correctness/TextPaint` | new | done (2026-12-14) |
| 3.10b | At least 20 paragraph scenes with bundled faces and checked golden images | 3.10a, 3.9b, 3.9c | `Tests/Scenes/Text*.lean`, `Tests/golden/text/` | wt | done (2026-12-14) |
| 3.11 | Text buffer (reference: array of grapheme clusters), caret and selection, editing commands (insert, delete backward/forward, move by cluster/word/line, select all), bounded undo history; T-3 | 3.3 | `Text/Buffer.lean`, `Text/Edit.lean`, `Text/History.lean`, S/P `Correctness/Editing` | new | done (2026-12-13) |
| 3.12 | Font fuzzing: mutators, corpus seeds from the bundled fonts, `lake exe fuzz font`, `scripts/fuzz.sh` | 3.6b | `Tests/Fuzz/Font.lean`, `apps/Fuzz.lean`, `scripts/fuzz.sh` | wt | done (2026-12-13) |

Exit criterion checked: [x] (2026-12-14). T-1 through T-7 and T-9 checked in the 159-spec gate. GraphemeBreakTest 766/766. All six fonts, 16,392 outlines and 20 text goldens verified. scripts/fuzz.sh font 100000 20261213 0 returned 32,433 parse errors, 10,405 outline errors and 57,162 valid results in 34.504 s, below 300 s.

## Phase 4 — Layout
Plan.md §4.5, §5.4. Exit: L-1…L-14 are proved for every built-in container; 40 layout goldens match; the executable checkers agree with the theorems on 10⁴ random trees.

| ID | Task | Needs | Owns | Par | Status |
|---|---|---|---|---|---|
| 4.1 | `Constraints` (well-formed by construction, unbounded maxima), `Box` (size, baseline, placed children, overflow flag), `constrain` lemmas | 1.3 | `Layout/Constraints.lean`, `Layout/Box.lean` | new | done (2026-12-13) |
| 4.2 | The protocol: `LayoutNode`, `class Layout`, `class LawfulLayout`, `Layout.clamped`, the single-pass driver with a call counter, intrinsic-size queries; global theorems parametric in lawful instances: L-1, L-2, L-5, L-6, L-14 | 4.1 | `Layout/Node.lean`, `Layout/Protocol.lean`, `Layout/Lawful.lean`, S/P `Correctness/LayoutCore` | new | done (2026-12-13) |
| 4.3 | Stacks: horizontal, vertical, depth; spacing, alignment, flex and priorities, `Spacer`; exact distribution of remainders; lawful instances; L-3, L-4 | 4.2 | `Layout/Stack.lean`, `Layout/Distribute.lean`, S/P `Correctness/Stacks` | new | split (into 4.3a–b) |
| 4.3a | Allocate nonnegative main sizes from minimum and natural lengths, flex, priorities, available space and gaps. Prove exact deterministic remainder distribution and L-4 allocation laws | 4.2 | `Layout/Distribute.lean`, S/P `Correctness/Distribution` | new | done (2026-12-13) |
| 4.3b | Lawful horizontal, vertical and depth stacks with spacing and alignment, Spacer and flex priority. Prove L-3 and L-4 for actual placements | 4.3a, 4.6 | `Layout/Stack.lean`, S/P `Correctness/Stacks` | new | done (2026-12-13) |
| 4.4 | Padding, fixed/min/max frames, aspect ratio, offset, safe-area insets; lawful instances; L-11 | 4.2 | `Layout/Frame.lean`, S/P `Correctness/Frames` | new | done (2026-12-13) |
| 4.5 | Grid: fixed, automatic and fractional tracks, spans, gaps; lawful instance; L-12 | 4.3b | `Layout/Grid.lean`, S/P `Correctness/Grids` | new | done (2026-12-13) |
| 4.6 | Overlay and background, alignment guides, baseline alignment; lawful instances | 4.2 | `Layout/Overlay.lean`, `Layout/Align.lean` | new | done (2026-12-13) |
| 4.7 | Scroll geometry: content and viewport, offset clamp, scroll bar thumb mapping; L-10 (static part) | 4.1 | `Layout/Scroll.lean`, S/P `Correctness/Scrolling` | new | done (2026-12-13) |
| 4.8 | Right-to-left mirroring; L-7 for all built-in containers | 4.3b, 4.4, 4.5, 4.6 | `Layout/Mirror.lean`, S/P `Correctness/Mirroring` | new | done (2026-12-14) |
| 4.9 | Device-pixel snapping of a laid-out tree; L-13 | 4.2 | `Layout/Snap.lean`, S/P `Correctness/Snapping` | new | done (2026-12-13) |
| 4.10 | Text as a layout leaf (height for width through `Text/Measure`), text scale in the environment; L-8 (layout part) | 4.2, 3.9a | `Layout/TextLeaf.lean`, S/P `Correctness/TextLayout` | new | done (2026-12-14) |
| 4.11 | Debug painter (a laid-out tree to a display list of labelled frames) | 4.2, 2.8 | `Layout/DebugPaint.lean` | new | done (2026-12-13) |
| 4.12 | Executable checkers for L-1…L-4 and L-12, random-tree generator, 10⁴-tree property test, 40 layout goldens | 4.3b, 4.4, 4.5, 4.6, 4.7, 4.8, 4.9, 4.11 | `Layout/Check.lean`, `Tests/Layout/`, `Tests/golden/layout/` | wt | split (into 4.12a–b) |
| 4.12a | Executable size, containment, stack and grid checkers for L-1 through L-4 and L-12. Cross-check actual driver output and the laws on 10,000 reproducibly generated trees | 4.3b, 4.4, 4.5, 4.6, 4.7, 4.8, 4.9 | `Layout/Check.lean`, `Tests/Layout/Check.lean` | new | done (2026-12-14) |
| 4.12b | 40 layout scenes with debug painting and byte-for-byte goldens covering built-in containers and pressure cases | 4.3b, 4.4, 4.5, 4.6, 4.7, 4.8, 4.9, 4.11 | `Tests/Scenes/Layout*.lean`, `Tests/golden/layout/` | wt | done (2026-12-14) |
| 4.13 | L-9 layout support for interactive targets. Provide a reusable minimum target wrapper, prove its 24×24 lower bound on successful checked placement and report explicit failure when parent constraints or the result prevent compliance. The built-in control and theme audit remains 8.14 | 4.2, 4.4 | `Layout/Target.lean`, S/P `Correctness/Targets` | new | done (2026-12-14) |

Exit criterion checked: [x] (2026-12-14). L-1 through L-14 at the container level, 40 registered layout goldens and 10,000 generated trees passed. See Decisions on the widget, painting and animation tasks.

## Phase 5 — Views, state, reconciliation
Plan.md §4.7, §5.1–§5.3. Exit: V-1…V-8 are proved; every code example of section 5 compiles in `Tests/Api/PlanExamples.lean` (elided parts `…` filled in; examples that need later phases are added by those phases); `#preview` renders a view to a PNG.

| ID | Task | Needs | Owns | Par | Status |
|---|---|---|---|---|---|
| 5.1 | `Node μ` (kind, properties, handlers, key, children), identity paths, `ViewM`, `View`, `Group`, following `docs/probes/ViewDsl.lean` | 4.2, 1.9 | `Tree/Id.lean`, `Tree/Node.lean`, `View/Basic.lean` | new | done (2026-12-14) |
| 5.2 | Containers that take blocks (`VStack`, `HStack`, `ZStack`, `Grid`, `ScrollView` placeholder), primitive `Text`, `Button`, `TextField`, `Image`, `Spacer`; `bind%`; DSL tests derived from the probe, including error-message checks | 5.1, 5.6 | `View/Builder.lean`, `View/Primitives.lean`, `View/Macros.lean`, `Tests/Api/Dsl.lean` | new | done (2026-12-14) |
| 5.3 | Retained tree and `reconcile` (matching by position, kind and state tag); `shape`; V-1 and V-2 (state part) | 5.1 | `Tree/Retained.lean`, `Tree/Reconcile.lean`, S/P `Correctness/Reconcile` | new | done (2026-12-14) |
| 5.4 | Keyed children and `ForEach`; duplicate-key policy with diagnostic; V-3 | 5.3 | `Tree/Keyed.lean`, `View/ForEach.lean`, S/P `Correctness/KeyedLists` | new | done (2026-12-14) |
| 5.5 | View-local state: typed store over `Value`, `stateful%` (state tag from the syntax position), preservation theorem | 5.3 | `Tree/State.lean`, `View/Stateful.lean`, S/P `Correctness/LocalState` | new | done (2026-12-14) |
| 5.6 | `Binding` and its combinators (`field`, `map`, `index`, `some`); V-4 | 1.10 | `View/Binding.lean`, S/P `Correctness/Bindings` | new | done (2026-12-14) |
| 5.7 | Typed environment keys, propagation, `.environment`; V-7 | 5.1, 5.3 | `Tree/Env.lean`, `View/Environment.lean`, S/P `Correctness/Environment` | new | done (2026-12-14) |
| 5.8 | Modifiers I (padding, frame, background, foreground, font, opacity, hidden, disabled, clipped, overlay, id, accessibility label, tap and hover handlers stored on the node) and `View.map`; V-8 | 5.1 | `View/Modifiers.lean`, `View/Map.lean`, S/P `Correctness/ViewMap` | new | done (2026-12-14) |
| 5.9 | Lifecycle: appear and disappear events, task ownership records; V-2 (lifecycle part) | 5.3 | `Tree/Lifecycle.lean`, S/P `Correctness/Lifecycle` | new | done (2026-12-14) |
| 5.10 | Retained tree → `LayoutNode`; laid-out tree → display list (backgrounds, borders, text, images); paint containment (L-2, visual part) | 5.3, 5.7, 4.10, 3.10a | `Tree/ToLayout.lean`, `Tree/Paint.lean`, S/P `Correctness/PaintContainment` | new | split (into 5.10a–b) |
| 5.10a | Convert retained view nodes to a layout tree, preserving identity, measured text, child order, environment overrides and constraints for the display and event passes | 5.3, 5.7, 5.8, 4.10 | `Tree/ToLayout.lean` | new | done (2026-12-14) |
| 5.10b | Paint laid-out nodes, backgrounds, borders, text and images. Prove visual and ancestor clip containment L-2 | 5.10a, 3.10a | `Tree/Paint.lean`, S/P `Correctness/PaintContainment` | new | done (2026-12-14) |
| 5.11 | `memo` with a lawful `BEq` key; V-6 | 5.3 | `View/Memo.lean`, S/P `Correctness/Memo` | new | done (2026-12-14) |
| 5.12 | `#preview`: render a view headlessly to PNG and show it in the infoview (`Lean.Widget`); outside the verified tree | 5.10b, 1.8 | `Dev/Preview.lean` | wt | done (2026-12-14) |
| 5.13 | `Tests/Api/PlanExamples.lean` (the examples of Plan.md §5 that this phase can support) with static goldens | 5.2, 5.5, 5.6, 5.8, 5.10b | `Tests/Api/PlanExamples.lean`, `Tests/golden/api/` | wt | done (2026-12-14) |
| 5.14 | V-5 snapshot construction. Fold a batch of messages and build one view, retained tree, layout and display list from the final model. Prove the frame equation for this stage. Runtime queue integration remains 6.9 | 5.10b, 5.4, 6.8 | `App/Snapshot.lean`, S/P `Correctness/Snapshot` | new | done (2026-12-14) |

Exit criterion checked: [x] (2026-12-14). V-1 through V-8 verified with 20 theorem checks including snapshot_frame and snapshot_local through paint. Runtime presentation follows in 6.9d. `lake env lean Tests/Api/PlanExamples.lean` compiled with a 7016-byte preview. All five API PNGs matched. Extracted a 115 × 76 counter PNG (3507 bytes) from the Lean widget message and validated with scripts/png-check.py. Supported examples covered, future APIs tracked in 6.11, 7.12, 8.15, 9.10 and 14.10.

## Phase 6 — Input, runtime, headless backend
Plan.md §3.3, §4.6, §4.7, §4.11, §5.7, §5.9. Exit: H-1…H-8, H-10, V-9, V-10, A-5, C-1 and C-2 are proved; the Counter, Form and Todo apps pass scripted headless tests with golden frames; replaying a recorded trace reproduces every frame; 10⁵ random raw event streams break no invariant checker.

| ID | Task | Needs | Owns | Par | Status |
|---|---|---|---|---|---|
| 6.1 | Event model (pointer, scroll, key with physical code, logical key, modifiers and repeat flag, text, window) and the validation automaton that repairs raw streams; H-3 | 1.3 | `Event/Input.lean`, `Event/Keys.lean`, `Event/Validate.lean`, S/P `Stability/EventStreams` | new | done (2026-12-14) |
| 6.2 | Hit testing over the laid-out, clipped tree; H-1 | 5.10b | `Event/HitTest.lean`, S/P `Security/HitTesting` | new | done (2026-12-14) |
| 6.3 | Dispatch: capture and bubble, handlers to messages, implicit grab, cancel on removal; H-2, H-4 | 6.1, 6.2 | `Event/Dispatch.lean`, `Event/Grab.lean`, S/P `Correctness/Dispatch` | new | done (2026-12-14) |
| 6.4 | Focus state, tab order, focus scopes; H-5 (without modal scopes, which arrive in 10.4) | 5.3, 5.10a | `Event/Focus.lean`, S/P `Correctness/Focus` | new | done (2026-12-14) |
| 6.5 | Gesture recognisers as Mealy machines (tap, double tap, long press, drag, hover) and the arena; H-6 | 6.1 | `Event/Gesture/`, S/P `Correctness/Gestures` | new | split (into 6.5a–c) |
| 6.5a | Total tap, double tap and long press machines with explicit stream finish, cancellation and timing and movement proofs for H-6 | 6.1 | `Event/Gesture/Press.lean`, S/P `Correctness/Press` | new | done (2026-12-14) |
| 6.5b | Total drag and hover machines with explicit finish and cancellation and drag displacement proof for H-6 | 6.1 | `Event/Gesture/Drag.lean`, S/P `Correctness/Drag` | new | done (2026-12-14) |
| 6.5c | Combine press, drag and hover in the gesture arena. Prove exclusive ownership through completion for H-6 | 6.5a, 6.5b | `Event/Gesture/Arena.lean`, S/P `Correctness/Gestures` | new | done (2026-12-14) |
| 6.6 | Key chords, shortcut tables, resolution, conflict report; H-7 | 6.1 | `Event/Shortcut.lean`, S/P `Correctness/Shortcuts` | new | done (2026-12-14) |
| 6.7 | Text-input state machine (commit, pre-edit, cancel) driving `Text/Edit`; H-10 | 6.1, 3.11 | `Event/TextInput.lean`, S/P `Correctness/TextInput` | new | done (2026-12-14) |
| 6.8 | `Program`, `Scene` (single window for now), `Cmd`, `Sub`, `App.simple`; `UserActivation` minted and checked by the runtime; C-1 (trace theorem), C-2 | 5.1, 6.1 | `App/Program.lean`, `App/Cmd.lean`, `App/Sub.lean`, `App/Activation.lean`, S/P `Security/Activation` | new | done (2026-12-14) |
| 6.9 | `Runtime.State`, `Runtime.step` (queue, validation, dispatch, update fold, view, reconcile, layout, paint, damage, output), frame scheduler and timers; V-5, V-9, V-10, A-5; S-7 for queues | 6.3, 6.4, 6.5c, 6.6, 6.7, 6.8, 5.9, 5.14, 2.11 | `App/Runtime.lean`, `App/Frame.lean`, `App/Scheduler.lean`, S/P `Correctness/Runtime` | new | split (into 6.9a–e) |
| 6.9a | Bounded raw event queue with motion coalescing and explicit backpressure. Message queue with ordered budgeted drain. S-7 and V-9 | 6.1 | `App/Queue.lean`, S/P `Stability/Queues` | new | done (2026-12-14) |
| 6.9b | Frame requests, timer scheduling, monotone clocks, wake and idle laws. A-5 and V-9 | 6.8 | `App/Scheduler.lean`, S/P `Correctness/Scheduler` | new | done (2026-12-14) |
| 6.9c | Route validated native inputs to dispatch, focus, shortcuts, gestures, text editing and activation. Preserve grab and task lifetimes between snapshots | 6.3, 6.4, 6.5c, 6.6, 6.7, 6.8, 5.9 | `App/Route.lean`, S/P `Correctness/Routing` | new | done (2026-12-14) |
| 6.9d | Present one frame from updated model, reconcile, layout, paint, damage, raster output. V-5 frame equation | 5.14, 2.11 | `App/Frame.lean`, S/P `Correctness/Presentation` | new | done (2026-12-14) |
| 6.9e | Integrate HostInput and HostOutput, Runtime.State and Runtime.step with bounded validation, routing, update, commands, scheduling and presentation. Prove V-5, V-9, V-10, A-5 and S-7 for the runtime | 6.9a, 6.9b, 6.9c, 6.9d | `App/Runtime.lean`, `App/Host.lean`, S/P `Correctness/Runtime` | new | split (into 6.9e1–e3) |
| 6.9e1 | Process the ordered command batch through Cmd.execute, timers, activation checks and host requests with stable task and effect ids. V-10, C-1, C-2 | 6.8, 6.9b, 5.9 | `App/Commands.lean`, S/P `Correctness/Commands` | new | done (2026-12-14) |
| 6.9e2 | HostInput handling for native events, clocks, subscriptions, tasks and effects. Reconcile periodic slots, validate through Route and SecureAction, preserve message overflow for retry. V-9, C-1, S-7 | 6.9a, 6.9b, 6.9c, 6.9e1, 6.12 | `App/Host.lean`, S/P `Correctness/HostInput` | new | done (2026-12-14) |
| 6.9e3 | Integrate HostOutput, Runtime.State and Runtime.step with validation, routing, bounded update and retry, commands, scheduling and presentation. Prove V-5, V-9, V-10, A-5 and S-7 for the runtime | 6.9a, 6.9b, 6.9c, 6.9d, 6.9e2 | `App/Runtime.lean`, S/P `Correctness/Runtime` | new | done (2026-12-14) |
| 6.10 | Headless backend and the public `UITest` harness (find by role and accessible name or text; tap, type, key, scroll, advance clock, expect, snapshot); trace record and replay | 6.9e3 | `Backend/Headless.lean`, `Test/Harness.lean`, `Test/Trace.lean` | new | done (2026-12-14) |
| 6.11 | Counter, Form and Todo apps with scripted tests, golden frames and a replay test and compile §5.9 counterTest in PlanExamples | 6.10 | `Tests/Apps/Counter.lean`, `Tests/Apps/Form.lean`, `Tests/Apps/Todo.lean`, `Tests/golden/apps/`, `Tests/Api/PlanExamples.lean` | wt | done (2026-12-14) |
| 6.12 | `SecureAction`: activation only after continuous visibility under the pointer; H-8 over traces | 6.3 | `Event/SecureAction.lean`, S/P `Security/SecureActions` | new | done (2026-12-14) |
| 6.13 | Executable invariant checkers for H-3, H-4, H-5 and the 10⁵-stream fuzz (`lake exe fuzz events`) | 6.9e3, 3.12 | `Event/Check.lean`, `Tests/Fuzz/Events.lean`, `apps/Fuzz.lean` | wt | done (2026-12-14) |

Exit criterion checked: [x] (2026-12-14). Checked 53 distinct proof references for H-1 through H-8, H-10, V-9, V-10, A-5, C-1 and C-2. Counter, Form, Todo and the §5.9 script replayed every frame. Six application goldens matched and passed independent PNG decoding. `lake exe fuzz events` seed 20261213 passed 100000 streams (1702063 inputs, 106455 downs = 20475 ups + 85980 cancels) in 21532 ms. Modal scope policy remains in 10.4.

## Phase 7 — X11 backend
Plan.md §3.4, §4.10, §4.11. Exit: B-1…B-6, B-8 and C-0 are established; `scripts/x11-smoke.sh` opens the Counter on a private Xvfb, clicks and types with `xdotool`, and the screenshot equals the headless golden in the content area; 10⁵ mutated server streams cause no crash and no allocation beyond the limit; the pixel demo presents 256×240 frames at an average of at least 60 per second.

| ID | Task | Needs | Owns | Par | Status |
|---|---|---|---|---|---|
| 7.1 | Wire basics (little-endian cards, padding, strings), the `.Xauthority` parser, connection setup request and the setup reply (formats, screens, depths, visuals) with limits; choice of a TrueColor visual | 1.7 | `Backend/X11/Wire/Types.lean`, `Backend/X11/Wire/Setup.lean`, `Backend/X11/Wire/Xauth.lean`, S/P `Stability/X11Setup` | new | split (into 7.1a–b) |
| 7.1a | Bounded wire basics (little-endian cards, padding, strings) and Xauthority record parser. B-1 | 1.7 | `Backend/X11/Wire/Types.lean`, `Backend/X11/Wire/Xauth.lean`, S/P `Stability/X11Wire` | new | done (2026-12-14) |
| 7.1b | Connection setup request and bounded reply decoding for formats, screens, depths, visuals and TrueColor choice. B-1 | 7.1a | `Backend/X11/Wire/Setup.lean`, S/P `Stability/X11Setup` | new | done (2026-12-14) |
| 7.2 | Request encoders (windows, attributes, properties, atoms, graphics contexts, `PutImage`, `CopyArea`, focus, keyboard mapping, extensions, BIG-REQUESTS, selections, cursors, `SendEvent`) and a model decoder; B-2 | 7.1b | `Backend/X11/Wire/Request.lean`, `Backend/X11/Wire/RequestModel.lean`, S/P `Correctness/X11Requests` | new | split (into 7.2a–c) |
| 7.2a | X11 request framing and model decoder, checked lengths, opcode, padding, normal and BIG-REQUESTS forms with round-trip proof B-2 | 7.1b | `Backend/X11/Wire/Request.lean`, `Backend/X11/Wire/RequestModel.lean`, S/P `Correctness/X11Requests` | new | done (2026-12-14) |
| 7.2b | Window and attribute operations, properties, atoms, focus, selections and SendEvent. Typed encoders and model decoding, opcode and padding laws B-2 | 7.2a | `Backend/X11/Wire/WindowRequest.lean`, S/P `Correctness/X11Windows` | new | done (2026-12-14) |
| 7.2c | Graphics contexts, pixmaps, PutImage, CopyArea, cursors, keyboard mapping, extension and BIG-REQUESTS negotiation. Typed encoders and model decoding, opcode and padding laws B-2 | 7.2a, 7.2b | `Backend/X11/Wire/GraphicsRequest.lean`, S/P `Correctness/X11Graphics` | new | done (2026-12-14) |
| 7.3 | Decoders for replies, errors and events (key, button, motion, crossing, focus, expose, configure, map, client message, property, selection, mapping, generic events); B-1 | 7.1b | `Backend/X11/Wire/Reply.lean`, `Backend/X11/Wire/Event.lean`, `Backend/X11/Wire/Error.lean`, S/P `Stability/X11Decode` | new | split (into 7.3a–b) |
| 7.3a | Incremental framing for replies, errors, fixed and generic events. Bounded typed replies and errors with strict progress B-1 | 7.1b | `Backend/X11/Wire/Reply.lean`, `Backend/X11/Wire/Error.lean`, S/P `Stability/X11Decode` | new | done (2026-12-14) |
| 7.3b | Bounded decoders for key, button, motion, crossing, focus, expose, configure, map, client message, property, selection, mapping and generic events. B-1 | 7.3a | `Backend/X11/Wire/Event.lean`, S/P `Stability/X11EventDecode` | new | done (2026-12-14) |
| 7.4 | The client as a pure state machine over bytes: sequence numbers and reply matching, resource-id allocation, atom cache, window table; B-3, B-4, B-5 | 7.2b, 7.2c, 7.3b | `Backend/X11/Client.lean`, `Backend/X11/Ids.lean`, `Backend/X11/Atoms.lean`, S/P `Correctness/X11Client` | new | split (into 7.4a–c) |
| 7.4a | Sequence numbers, pending requests, reply and error matching, forced synchronization before wrap. B-3 | 7.2b, 7.2c, 7.3b | `Backend/X11/Sequence.lean`, S/P `Correctness/X11Sequence` | new | done (2026-12-14) |
| 7.4b | Resource ID allocation under the setup mask, live resource and window table, delayed reuse after destroy. B-4, B-5 | 7.2b, 7.2c, 7.3b | `Backend/X11/Ids.lean`, S/P `Correctness/X11Ids` | new | done (2026-12-14) |
| 7.4c | Pure X11 client over byte streams, atom cache, resource checks, requests, synchronization and reply delivery. Integrated B-3, B-4, B-5 | 7.4a, 7.4b | `Backend/X11/Client.lean`, `Backend/X11/Atoms.lean`, S/P `Correctness/X11Client` | new | split (into 7.4c1–c2) |
| 7.4c1 | Check actual typed X11 operation operands against live resources including embedded mask values and grants, account for server-owned IDs, creation and destruction. B-4, B-5 | 7.4a, 7.4b | `Backend/X11/Resources.lean`, S/P `Correctness/X11Resources` | new | done (2026-12-14) |
| 7.4c2 | Integrate byte-stream X11 client and atom cache with resource checks, pending requests, synchronization, reply and event delivery. B-3, B-4, B-5 | 7.4c1 | `Backend/X11/Client.lean`, `Backend/X11/Atoms.lean`, S/P `Correctness/X11Client` | new | done (2026-12-14) |
| 7.5 | Keyboard: core keymap, modifiers, keysym → key and Unicode (table generated from a pinned `keysymdef.h`; Decisions entry for the pin) | 7.3b, 6.1 | `Backend/X11/Keymap.lean`, `Backend/X11/Keysym.lean`, `scripts/gen-keysyms.py`, `assets/x11/` | wt | done (2026-12-14) |
| 7.6 | Presentation: damage rectangles → chunked `PutImage` in the server format; B-8 | 7.2c, 1.6 | `Backend/X11/Present.lean`, S/P `Correctness/X11Present` | new | done (2026-12-14) |
| 7.7 | Event translation and validation into the core model; window-manager protocols (`WM_DELETE_WINDOW`, `_NET_WM_PING`, names, class, size hints, process id); scale factor from `Xft.dpi`; B-6 | 7.4c2, 7.5 | `Backend/X11/Translate.lean`, `Backend/X11/Wm.lean`, S/P `Stability/X11Events` | new | split (into 7.7a, 7.7b) |
| 7.7a | Core event translation and validation, keyboard and pointer input, mapping, synthetic-event policy and B-6 | 7.4c2, 7.5 | `Backend/X11/Translate.lean`, S/P `Stability/X11Events` | new | done (2026-12-14) |
| 7.7b | Window manager protocols, WM_DELETE_WINDOW, _NET_WM_PING, class, size hints, process id and Xft.dpi. Window name encoding in 7.11 | 7.4c2 | `Backend/X11/Wm.lean` | new | done (2026-12-14) |
| 7.8 | `Backend.Interface` (what any backend gives the runtime and takes from it) and the X11 backend as the pure composition `Runtime.step ∘ X11.Client` over bytes | 7.6, 7.7a, 7.7b, 7.11, 6.9e3 | `Backend/Interface.lean`, `Backend/X11/Backend.lean` | new | split (into 7.8a, 7.8b) |
| 7.8a | Pure X11 session over bytes. Setup, atoms, keyboard, DPI, top-level window and GC, mapping, ordered packets and synchronization | 7.6, 7.7a, 7.7b, 7.11, 6.9e3 | `Backend/X11/Session.lean`, `Backend/X11/Startup.lean` | new | done (2026-12-14) |
| 7.8b | Backend interface and pure Runtime.step composition with session, translation, WM, keymap refresh and presentation | 7.8a | `Backend/Interface.lean`, `Backend/X11/Backend.lean` | new | done (2026-12-14) |
| 7.9 | The C shim (`AF_UNIX` connect, non-blocking read and write, `poll` with timeout, monotonic clock; libc only) and the driver loop; `App.run`; lakefile lines for the shim (report them) | 7.8b | `c/lgtk_posix.c`, `Driver/Posix.lean`, `Driver/Run.lean`, `Driver/App.lean` | wt | split (into 7.9a, 7.9b) |
| 7.9a | Libc-only local AF_UNIX socket, nonblocking read/write, poll and monotonic clock. Lean wrappers and lakefile hookup (report changes) | 7.8a | `c/lgtk_posix.c`, `Driver/Posix.lean`, `lakefile.lean` | wt | done (2026-12-14) |
| 7.9b | Driver loop and App.run with local display configuration and bounded Xauthority lookup | 7.8b, 7.9a | `Driver/Run.lean`, `Driver/App.lean`, `Driver/Display.lean`, `Backend/Interface.lean`, `Backend/X11/{Backend,Startup}.lean` | wt | done (2026-12-14) |
| 7.10 | C-0: closed `HostOutput` statement, capability scan wired for the demo executables, first `docs/safety.md` (trusted base table with measured line counts) | 7.9b, 0.3 | S/P `Privacy/Footprint`, `docs/safety.md`, capability-scan configuration in `scripts/` | wt | done (2026-12-14) |
| 7.11 | Window title, icon and cursors (core cursor font) | 7.4c2 | `Backend/X11/Cursor.lean`, `Backend/X11/Icon.lean` | new | done (2026-12-14) |
| 7.12 | Demos: `demo-hello`, `demo-counter`, `demo-pixels` (256×240 animated buffer, prints measured frames per second) and compile §5.2 App.run in PlanExamples | 7.9b, 6.11 | `apps/DemoHello.lean`, `apps/DemoCounter.lean`, `Tests/Apps/Counter.lean`, `apps/DemoPixels.lean`, `Tests/Api/PlanExamples.lean` | wt | done (2026-12-14) |
| 7.13 | `scripts/x11-smoke.sh` (private Xvfb, `xdotool`, screenshot compared with the headless golden); recorded server streams and the 10⁵ mutated-stream fuzz (`lake exe fuzz x11`); Xvfb step in CI | 7.12, 6.13 | `scripts/x11-smoke.sh`, `Tests/Fuzz/X11.lean`, `apps/Fuzz.lean`, `Tests/X11/`, `.github/workflows/ci.yml` | wt | split (into 7.13a, 7.13b) |
| 7.13a | Capture bounded server reply and event fixtures on private Xvfb and run the 100000-stream X11 decoder campaign via lake exe fuzz x11 | 7.9b, 6.13 | `Tests/Fuzz/X11.lean`, `apps/Fuzz.lean`, `Tests/X11/Fixtures/` | wt | done (2026-12-14) |
| 7.13b | Private Xvfb xdotool smoke, scripted Counter screenshot comparison to headless golden, pixel throughput and CI dependencies | 7.12, 7.13a | `scripts/x11-smoke.sh`, `scripts/with-xvfb.sh`, `.github/workflows/ci.yml` | wt | done (2026-12-14) |

Exit criterion checked: [x] (2026-12-14). 44 verified references for B-1…B-6, B-8 and C-0. Exact Counter start and Ada RGBA under Xvfb. 553 native RGB24 submissions at 256×240 over 5.007 s (110.25 fps). 100000 mutated streams, no crash, peak logical buffer and packet 8192 B within the lowered bound, peak pending 8 of 64. The 136-suite gate passed.

---

## Phase 8 — Widgets I, themes, accessibility tree
Plan.md §4.9, §5.5. Exit: every Tier 1 control has scripted tests, including keyboard-only operation; X-1…X-6, X-8, L-8, L-9 are established; the gallery's goldens match in 3 themes × 2 text scales × 2 directions.

| ID | Task | Needs | Owns | Par | Status |
|---|---|---|---|---|---|
| 8.1 | Semantic tokens, the three themes (light, dark, high contrast), type scale and text-scale handling | 5.7 | `Style/Tokens.lean`, `Style/Theme.lean`, `Style/Typography.lean` | new | done (2026-12-14) |
| 8.2 | Conservative WCAG contrast bound (rational lower bound on relative luminance from a 256-entry table) and X-5 decided for every declared pair of every theme | 8.1 | `Style/Contrast.lean`, S/P `Correctness/Contrast` | new | done (2026-12-14) |
| 8.3 | Symbols: pinned Lucide subset (Decisions entry), `scripts/gen-icons.py` (SVG path data → `Path`), generated typed `Symbol` enumeration, `Icon` view | 2.1 | `assets/icons/`, `scripts/gen-icons.py`, `Style/Symbols.lean`, `Widgets/Icon.lean` | wt | done (2026-12-14) |
| 8.4 | `Text`, `Label`, `Link`, `Chip`, `Image`, `Divider` with theme styling | 8.1, 8.3 | `Widgets/Text.lean`, `Widgets/Image.lean`, `Widgets/Divider.lean` | new | done (2026-12-14) |
| 8.5 | Control state (hover, pressed, focused, disabled) and its visuals; `Button` family and button styles | 8.1, 6.5c | `Tree/ControlState.lean`, `Widgets/ControlState.lean`, `Widgets/Button.lean` | new | done (2026-12-14) |
| 8.6 | `Toggle`, `Checkbox`, `RadioGroup` | 8.5 | `Widgets/Toggle.lean` | new | done (2026-12-14) |
| 8.7 | `Slider`, `Stepper`, `ProgressView`, `Gauge` | 8.5 | `Widgets/Slider.lean`, `Widgets/Stepper.lean`, `Widgets/Progress.lean` | new | done (2026-12-14) |
| 8.8 | `TextField` and `SecureField` (single line; caret, selection, clipboard hooks); X-6 | 8.5, 6.7 | `Widgets/TextField.lean`, `Widgets/SecureField.lean`, S/P `Security/SecretFields` | new | split (into 8.8a, 8.8b) |
| 8.8a | Single-line TextField, caret, selection and explicit clipboard hooks | 8.5, 6.7 | `Widgets/TextField.lean` | new | done (2026-12-14) |
| 8.8b | SecureField with masked display, accessibility, debug and copying noninterference X-6 | 8.8a, 8.12 | `Widgets/SecureField.lean`, S/P `Security/SecretFields` | new | done (2026-12-14) |
| 8.9 | `ScrollView` with scroll bars, wheel and keyboard scrolling | 8.5, 4.7 | `Widgets/ScrollView.lean`, `Widgets/Scrollbar.lean` | new | done (2026-12-14) |
| 8.10 | `List`, `Section`, `Form`, `DisclosureGroup`, outline (tree) rows; eager | 8.9 | `Widgets/List.lean`, `Widgets/Form.lean`, `Widgets/Disclosure.lean` | new | done (2026-12-14) |
| 8.11 | `Picker` (inline and segmented; the pop-up variant waits for 10.2) | 8.5 | `Widgets/Picker.lean` | new | done (2026-12-14) |
| 8.12 | Roles, the derived accessibility tree, accessibility actions; X-1, X-3, X-4 | 5.10b, 6.9e3 | `A11y/Roles.lean`, `A11y/Tree.lean`, `A11y/Actions.lean`, S/P `Correctness/Accessibility` | new | done (2026-12-14) |
| 8.13 | `Canvas` (user display list, confined to its frame by R-1) and `PixelView` v0 (RGB24/RGBA buffer, nearest and letterbox scaling; R-NES-1) | 5.10b, 2.5 | `Widgets/Canvas.lean`, `Widgets/PixelView.lean` | new | done (2026-12-14) |
| 8.14 | Control audit over every control: X-2 (names), X-8 (activation parity), L-8 (no truncation at natural size), L-9 (targets); keyboard-only scripted tests | 8.4, 8.5, 8.6, 8.7, 8.8a, 8.8b, 8.9, 8.10, 8.11, 8.12 | S/P `Correctness/ControlAudit`, `Tests/Widgets/` | wt | split (into 8.14a, 8.14b, 8.14c) |
| 8.14a | X-2 nonempty accessible names and X-8 activation parity for all built-in control actions, including keyboard and assistive activation | 8.4, 8.5, 8.6, 8.7, 8.8a, 8.8b, 8.9, 8.10, 8.11, 8.12 | `A11y/Roles.lean`, `A11y/Tree.lean`, `Spec/Correctness/Accessibility.lean`, `A11y/Actions.lean`, `Event/Dispatch.lean`, S/P `Correctness/ControlAudit`, `Tests/Widgets/ControlAudit.lean` | wt | done (2026-12-14) |
| 8.14b | L-8 at natural size across text scales, L-9 target audit over built-in widgets in all themes | 8.4, 8.5, 8.6, 8.7, 8.8a, 8.8b, 8.9, 8.10, 8.11, 8.12 | `Tree/ToLayout.lean`, S/P `Correctness/ControlLayout`, `Tests/Widgets/ControlLayout.lean` | wt | done (2026-12-14) |
| 8.14c | Scripted control inventory including keyboard-only traversal, adjustment, editing and activation across all Tier 1 widgets | 8.14a, 8.14b | `Tests/Widgets/Keyboard.lean` | new | done (2026-12-14) |
| 8.15 | Gallery app, headless tests, golden matrix (3 themes × 2 text scales × 2 directions) and compile §5.2 Label and Chip in PlanExamples | 8.4, 8.5, 8.6, 8.7, 8.8a, 8.8b, 8.9, 8.10, 8.11, 8.13 | `apps/DemoGallery.lean`, `Tests/Apps/Gallery.lean`, `Tests/golden/gallery/`, `Tests/Api/PlanExamples.lean` | wt | split (into 8.15a, 8.15b) |
| 8.15a | Gallery program, headless tests and 12 reviewed golden images across 3 themes × 2 text scales × 2 directions | 8.4, 8.5, 8.6, 8.7, 8.8a, 8.8b, 8.9, 8.10, 8.11, 8.13 | `Tests/Apps/Gallery.lean`, `Tests/golden/gallery/` | wt | done (2026-12-14) |
| 8.15b | Gallery executable and compile §5.2 Label and Chip in PlanExamples | 8.15a, 7.9b, 7.12 | `apps/DemoGallery.lean`, affected `Tests/golden/api/`, `Tests/Api/PlanExamples.lean` | wt | done (2026-12-14) |
| 8.x1 | Keep real short pointer taps valid across slow rendering without changing the tap threshold or activation clock. Exercise release in a later batch and a genuine long hold, and reproduce the fast Gallery switch on private Xvfb. | 8.15b | `Event/Grab.lean`, `Backend/X11/Translate.lean`, `Event/Input.lean`, `Event/Validate.lean`, Dispatch and EventStreams statements and proofs, affected pointer constructor call sites and regression tests | wt | done (2026-12-14) |

Exit criterion checked: [x] (2026-12-14). Verified 23 proof references for X-1…X-6, X-8, L-8 and L-9. The keyboard inventory, 1728 widget configurations and 12 exact gallery goldens passed. Five native rapid switch states matched after the X11 timing fix. The gate passed with 139 suites and 324 specifications.

## Phase 9 — Animation
Plan.md §4.8, §5.6. Exit: A-1…A-4, A-6…A-8 and X-7 are proved; animated demos match goldens at fixed timestamps; an idle Counter on X11 presents 0 frames in 5 s.

| ID | Task | Needs | Owns | Par | Status |
|---|---|---|---|---|---|
| 9.1 | Easing curves in fixed point (cubic Bézier by bounded bisection), `lerp`; A-1 | 1.2 | `Anim/Curve.lean`, S/P `Correctness/Curves` | new | done (2026-12-14) |
| 9.2 | Springs: fixed-step integer integrator, deadline computed at start, snap at deadline, retargeting; A-2 (springs), A-3 | 9.1 | `Anim/Spring.lean`, S/P `Correctness/Springs` | new | done (2026-12-14) |
| 9.3 | `Animatable` and `LawfulAnimatable` with instances (`Len`, `Point`, `Size`, `Rect`, `Rgba`, opacity) | 9.1 | `Anim/Animatable.lean` | new | done (2026-12-14) |
| 9.4 | Timelines and transactions; `withAnimation`, `.animation (value := …)`; A-2, A-6 | 9.2, 9.3, 6.9e3 | `Anim/Timeline.lean`, `Anim/Transaction.lean`, `View/Animation.lean`, S/P `Correctness/Transactions` | new | split (into 9.4a, 9.4b, 9.4c) |
| 9.4a | Animation descriptors and finite timelines, curves, springs, zero duration, A-2 and continuous retargeting A-3 | 9.2, 9.3 | `Anim/Timeline.lean`, S/P `Correctness/Timelines` | new | done (2026-12-14) |
| 9.4b | Explicit withAnimation on typed actions and implicit .animation keyed by stored values, preserve metadata on mapping and reconciliation | 9.4a, 6.9e3 | `View/Animation.lean`, `Tree/Node.lean`, `View/Primitives.lean`, `View/Modifiers.lean` | wt | done (2026-12-14) |
| 9.4c | Compute transactions on stable identities from actual before and after trees. A-6 proof of exact changed attributes, scoped implicit and explicit animation | 9.4b | `Anim/Transaction.lean`, `Tree/Transaction.lean`, S/P `Correctness/Transactions` | new | done (2026-12-14) |
| 9.5 | Presentation values in the runtime: clock validation, presented geometry for paint and hit testing; A-4, A-7 | 9.4 | `Anim/Presentation.lean`, `App/Runtime.lean`, `Event/HitTest.lean`, S/P `Correctness/AnimatedFrames` | wt | split (into 9.5a, 9.5b, 9.5c, 9.5d) |
| 9.5a | Sample transaction tracks into presented layout, clips, text origins, styles and hit geometry, A-7 | 9.4c | `Anim/Presentation.lean`, `Tree/Presentation.lean`, S/P `Correctness/AnimatedFrames` | new | split (into 9.5a1, 9.5a2) |
| 9.5a1 | Typed per-attribute track lifecycle and sampling for actual transaction targets, including continuous retarget, unchanged targets and reduce motion | 9.4c, 9.9a | `Anim/Presentation.lean`, S/P `Correctness/Tracks` | new | done (2026-12-14) |
| 9.5a2 | Apply a sparse sample function to LaidOut nodes for frame, text origin, opacity and resolved colors. Rebuild clips and preserve hit geometry and scroll bounds. A-7 | 9.4c | `Tree/Presentation.lean`, S/P `Correctness/AnimatedFrames` | new | done (2026-12-14) |
| 9.5b | Monotone capped animation clock and frame demand. Prove A-4 and preserve A-5 | 9.4a | `App/Scheduler.lean`, S/P `Correctness/AnimationClock` | wt | done (2026-12-14) |
| 9.5c | Route animation requests with the accepted messages and preserve them through bounded queue and retries | 9.4b | `App/Route.lean`, `App/Host.lean`, `Event/Dispatch.lean`, `A11y/Actions.lean`, associated constructor sites and proofs | wt | done (2026-12-14) |
| 9.5d | Connect timelines and presented values to runtime publication, paint, accessibility and dispatch with end-to-end A-6/A-7 checks | 9.5a1, 9.5a2, 9.5b, 9.5c, 9.9a | `App/Runtime.lean`, `App/Snapshot.lean`, `App/Frame.lean`, S/P `Correctness/AnimationRuntime` | wt | split (into 9.5d1, 9.5d2) |
| 9.5d1 | Manage per-window tracks by owner, preserve model targets separately, advance the clock and project one target Snapshot.Frame to a repainted presented frame with exact deadlines | 9.5a1, 9.5a2, 9.5b, 9.5c, 9.9a | `App/Animation.lean`, S/P `Correctness/WindowAnimation` | new | done (2026-12-14) |
| 9.5d2 | Wire actual Runtime.step input batches, publication and scheduling to the animation state, install presented geometry for dispatch and A11y. End-to-end A-5 through A-7 | 9.5d1 | `App/Runtime.lean`, `App/Snapshot.lean`, `App/Frame.lean`, S/P `Correctness/AnimationRuntime`, affected Runtime proofs, root preservation lemmas in `App/Host.lean` and `App/Route.lean` | wt | done (2026-12-14) |
| 9.6 | Insert and remove transitions (opacity, move, scale, slide), leaving nodes; A-8 | 9.5d2 | `Anim/Transition.lean`, `Tree/Transition.lean`, `Tree/Reconcile.lean`, `Tree/Lifecycle.lean`, S/P `Correctness/Transitions` | wt | split (into 9.6a, 9.6b) |
| 9.6a | Typed transition descriptors, direction-aware move and slide, scale and opacity composition, .transition modifier on node properties | 9.4b | `Anim/Transition.lean`, `Tree/Node.lean`, `View/Transition.lean` | wt | done (2026-12-14) |
| 9.6b | Apply insertion and removal transitions in presentation. Keep leaving visuals until deadline outside focus, accessibility and hit testing. A-8 | 9.5d, 9.6a | `Tree/Transition.lean`, `Tree/Reconcile.lean`, `Tree/Lifecycle.lean`, `App/Runtime.lean`, S/P `Correctness/Transitions` | wt | split (into 9.6b1, 9.6b2) |
| 9.6b1 | Derive insertion and leaving visual tracks from successive lifetimes with no owner or handler in the leaving visual, end at deadline. A-8 | 9.6a, 9.5a2 | `Tree/Transition.lean`, S/P `Correctness/Transitions` | new | done (2026-12-14) |
| 9.6b2 | Install entering samples and draw retiring layers until deadline outside focus and hit testing, schedule and clean up with runtime A-8 proofs | 9.6b1, 9.5d2 | `Tree/Transition.lean`, `App/Animation.lean`, `App/Runtime.lean`, `App/Frame.lean`, `App/Host.lean`, `App/Route.lean`, S/P `Correctness/AnimationRuntime`, S/P `Correctness/Runtime`, S/P `Correctness/TransitionRuntime` | wt | done (2026-12-14) |
| 9.7 | Scroll physics (momentum, clamped overscroll, animated scroll-to); L-10 for presented offsets | 9.5d2 | `Anim/ScrollPhysics.lean`, `Widgets/ScrollView.lean`, S/P `Correctness/ScrollPhysics` | wt | split (into 9.7a, 9.7b) |
| 9.7a | Momentum, overscroll and animated scroll-to calculations with L-10 clamped presented offsets and thumb monotonicity across content or viewport changes | 9.4a | `Anim/ScrollPhysics.lean`, S/P `Correctness/ScrollPhysics` | new | done (2026-12-14) |
| 9.7b | Connect wheel momentum, animated scroll requests and presented scroll geometry to the runtime with L-10 checks | 9.7a, 9.5d2 | `Widgets/ScrollView.lean`, `App/Route.lean`, `App/Animation.lean`, `App/Runtime.lean` | wt | split (into 9.7b1, 9.7b2) |
| 9.7b1 | Owner-scoped scroll animation state with wheel, direct and animated scroll requests, lifecycle repair, sampling and wake deadlines for runtime integration | 9.7a, 9.5d2 | `App/ScrollMotion.lean` | new | done (2026-12-14) |
| 9.7b2 | Connect wheel, scrollbar and animated scroll requests to runtime, publish clamped offsets and verify input geometry L-10 | 9.7b1, 9.6b2 | `App/Cmd.lean`, `App/Commands.lean`, `App/Animation.lean`, `App/Runtime.lean`, associated runtime specs and proofs | wt | done (2026-12-14) |
| 9.8 | Control micro-interactions (press, hover, focus ring, toggle) through the animation system | 9.5d2 | `Widgets/ControlState.lean`, `Widgets/Toggle.lean`, `Widgets/Button.lean` | wt | split (into 9.8a, 9.8b) |
| 9.8a | Sample press, hover, focus ring and toggle motion by control lifetime with interrupted animations and reduce motion | 9.5d2 | `Tree/ControlMotion.lean` | new | done (2026-12-14) |
| 9.8b | Render control motion in normal runtime, integrate wake scheduling and verify the four interactions | 9.8a, 9.7b2 | `Tree/ControlState.lean`, `Tree/Paint.lean`, `App/Animation.lean`, `App/Runtime.lean`, widget painting | wt | split (into 9.8b1, 9.8b2) |
| 9.8b1 | Paint sampled hover, press, focus and switch states, preserving static colors, geometry and semantic endpoint behavior | 9.8a | `Tree/Paint.lean`, `Tree/ControlMotion.lean`, `Tree/ControlState.lean`, widget painting | wt | done (2026-12-14) |
| 9.8b2 | Start, retarget and settle control motion in runtime publications and arm the combined frame deadlines | 9.8b1, 9.7b2 | `App/Animation.lean`, `App/Runtime.lean`, `Backend/X11/Backend.lean`, related runtime specifications and proofs | wt | done (2026-12-14) |
| 9.9 | Reduce motion; X-7; `scripts/idle-test.sh` (counts presented frames of an idle app on Xvfb) | 9.4 | `Anim/ReduceMotion.lean`, S/P `Correctness/ReduceMotion`, `scripts/idle-test.sh` | wt | split (into 9.9a, 9.9b) |
| 9.9a | Resolve reduce motion for every animation descriptor, X-7 | 9.4a | `Anim/ReduceMotion.lean`, S/P `Correctness/ReduceMotion` | new | done (2026-12-14) |
| 9.9b | Measure X11 Counter idle uploads over five seconds after initial paint using actual driver statistics | 9.5d2, 9.8b2 | `scripts/idle-test.sh`, `apps/DemoCounter.lean`, related capability configuration | wt | done (2026-12-14) |
| 9.10 | Animation goldens at fixed timestamps; determinism test (same trace twice) and compile §5.2 and §5.6 transition, gesture and animation examples in PlanExamples | 9.6b2, 9.7b2, 9.8b2 | `Tests/Anim/`, `Tests/golden/anim/`, `Tests/Api/PlanExamples.lean` | wt | split (into 9.10a, 9.10b, 9.10c, 9.10d) |
| 9.10a | Expose §5.6 drag callbacks and typed gesture modifier backed by the routing arena, preserve handlers through mapping and repair | 9.5d2 | `View/Gesture.lean`, `View/Map.lean`, `Tree/Node.lean`, `Event/HitTest.lean`, `App/Route.lean`, `App/Host.lean` | wt | done (2026-12-14) |
| 9.10b | Expose §5.6 view offset in presented geometry without changing sibling allocation, support hit testing, clipping and animation | 9.10a | `View/Offset.lean`, `Tree/Node.lean`, `Tree/ToLayout.lean`, `Tree/Presentation.lean`, `Layout/Box.lean`, `Layout/Viewport.lean`, layout compatibility proofs | wt | done (2026-12-14) |
| 9.10c | Compile §5.2 and §5.6 in PlanExamples and run the drag example through the headless runtime | 9.6b2, 9.10a, 9.10b | `Tests/Api/PlanExamples.lean` | wt | done (2026-12-14) |
| 9.10d | Fixed timestamp animation demo goldens and deterministic repeated input traces | 9.6b2, 9.7b2, 9.8b2 | `Tests/Anim/`, `Tests/golden/anim/` | wt | done (2026-12-14) |

Exit criterion checked: [x] (2026-12-14). Checked 43 distinct Lean theorem references covering A-1 through A-8 and X-7, including spring_retarget, animation_runtime_frame and transition_runtime_isolation. The anim.demos suite replayed all samples and matched 12 visually reviewed fixed-time PNGs across route, files and audio. scripts/idle-test.sh on private Xvfb reported zero Counter uploads in five idle seconds (6000973503 ns observed after exact initial pixels, one second startup allowance). A delayed click triggered the expected failure. Both X11 Counter RGBA comparisons matched.

## Phase 10 — Windows, menus, dialogs, navigation
Plan.md §4.6, §4.10, §4.11; R-PDF-4…9, R-NES-5. Exit: H-5 (modal scopes), H-7, B-7, C-3 and C-4 are proved; the Notes demo (two windows, menus, shortcuts, sheet, file chooser, clipboard, drop) passes scripted tests headless and on Xvfb; a second Lean X11 client reads back the clipboard text.

| ID | Task | Needs | Owns | Par | Status |
|---|---|---|---|---|---|
| 10.1 | `Scene` with several windows; window state (title, size limits, full screen); multi-window support in the runtime and the X11 backend | 7.8b | `App/Scene.lean`, `App/Runtime.lean`, `Backend/X11/Backend.lean`, `Backend/X11/WmState.lean` | wt | split (into 10.1a, 10.1b, 10.1c) |
| 10.1a | Declarative Scene with stable window keys, titles, size limits and full-screen requests. Preserve the single Window API and validate window sets | 7.8b | `App/Scene.lean`, `App/Program.lean`, associated scene constructor sites | wt | done (2026-12-14) |
| 10.1b | Multiple runtime windows sharing one model and ordered effects, with independent focus, layout, redraw and lifecycle | 10.1a, 9.5d2 | `App/Windows.lean`, `App/Runtime.lean`, `Backend/Headless.lean` | wt | split (into 10.1b1, 10.1b2) |
| 10.1b1 | Reconcile validated scene windows by key and birth across add, remove, reorder, close and reopen. Project the shared program onto a live key | 10.1a | `App/WindowRoster.lean` | new | done (2026-12-14) |
| 10.1b2 | Step multiple windows with one shared model and ordered effects, independent focus, layout, redraw and lifecycle. Run headless traces | 10.1b1, 9.5d2 | `App/Windows.lean`, `App/Activation.lean`, `App/Runtime.lean`, `Backend/Headless.lean` | wt | done (2026-12-14) |
| 10.1c | X11 multi-window state, WM size and full-screen requests, per-window routing and uploads under shared resource accounting | 10.1b2 | `Backend/X11/Backend.lean`, `Backend/X11/WmState.lean`, `Backend/X11/Session.lean`, `Driver/Run.lean` | wt | split (into 10.1c1, 10.1c2, 10.1c3, 10.1c4) |
| 10.1c1 | ICCCM size hints and EWMH full-screen requests for initial and mapped windows, atom requirements, bounded encoded request checks | 10.1b2 | `Backend/X11/WmState.lean` | new | done (2026-12-14) |
| 10.1c2 | Manage several X11 windows on one client, shared IDs, request ordering, WM operations, per-window events, presentation and cleanup | 10.1c1 | `Backend/X11/Session.lean`, `Backend/X11/Windows.lean`, `Backend/X11/Startup.lean`, related X11 client modules | wt | done (2026-12-14) |
| 10.1c3 | Integrate multi-window session with shared application runtime, backpressure and owner-tagged display and host events | 10.1c2 | `Backend/X11/Backend.lean`, `Backend/X11/Multi.lean` | wt | done (2026-12-14) |
| 10.1c4 | Run multi-window programs on native X11 and test separate presentations, close, reopen and input with Xvfb. Document WM manual matrix | 10.1c3 | `apps/DemoCounter.lean`, `Backend/X11/Backend.lean`, `Driver/Run.lean`, `Driver/App.lean`, `scripts/`, `Tests/X11/`, `docs/`, S/P `Privacy/MultiFootprint` | wt | done (2026-12-14) |
| 10.2 | In-window layers: pop-overs and tooltips; placement inside the window with theorem `place_inside`; H-1 across layers | 6.2 | `Widgets/Layer.lean`, `Layout/Place.lean`, S/P `Correctness/Placement` | new | done (2026-12-14) |
| 10.3 | Commands table with shortcuts and model-computed enablement; `Menu`, menu bar, context menus; H-7 across scopes | 10.2, 6.6 | `App/MenuCommands.lean`, `Widgets/Menu.lean`, `Widgets/MenuBar.lean`, S/P `Correctness/MenuCommands` | new | done (2026-12-14) |
| 10.4 | `Alert`, `Sheet`, confirmation dialogs; modal focus scopes; default buttons as secure actions; H-5 (modal) | 10.2, 6.4, 6.12 | `Widgets/Alert.lean`, `Widgets/Sheet.lean`, `Event/ModalScope.lean`, S/P `Correctness/Modal`, orchestrator wiring in `Tree/Node.lean`, `App/Route.lean`, `App/Host.lean`, `A11y/Roles.lean` | new | done (2026-12-14) |
| 10.5 | `NavigationStack`, `NavigationSplitView` (sidebar), `TabView`, `Toolbar` with overflow | 10.3 | `Widgets/Navigation.lean`, `Widgets/SplitView.lean`, `Widgets/TabView.lean`, `Widgets/Toolbar.lean` | new | done (2026-12-14) |
| 10.6 | Clipboard commands and the X11 selection machine (`CLIPBOARD`, `PRIMARY`, `TARGETS`, `UTF8_STRING`, incremental transfers); B-7 | 7.4c2, 6.8 | `App/Clipboard.lean`, `Backend/X11/Selection.lean`, S/P `Security/Clipboard` | new | split (into 10.6a, 10.6b) |
| 10.6a | Bounded selection transfer state machine with TARGETS, UTF-8, PRIMARY, CLIPBOARD and INCR. B-7 | 7.4c2, 6.8 | `App/Clipboard.lean`, `Backend/X11/Selection.lean`, S/P `Security/Clipboard` | new | done (2026-12-14) |
| 10.6b | Connect the selection machine to actual X11 requests, ownership, events and guarded clipboard commands | 10.6a, 10.1c4 | `Backend/X11/Session.lean`, `Backend/X11/Backend.lean`, `Backend/X11/SelectionWire.lean` | wt | split (into 10.6b1, 10.6b2, 10.6b3) |
| 10.6b1 | Scoped X11 selection peer addresses from real SelectionRequest events and checked foreign reply operations including SelectionNotify and INCR watches. Preserve ordinary resource proofs, sequence tracking, revocation and grant disjointness | 10.6a, 10.1c2 | `Backend/X11/SelectionPeer.lean`, `Backend/X11/Client.lean`, `Backend/X11/Resources.lean`, related X11 proofs | wt | done (2026-12-14) |
| 10.6b2 | Encode and dispatch clipboard and primary selection requests and events through MultiSession, including bounded INCR, peer errors and expiry | 10.6b1, 10.1c3 | `Backend/X11/Windows.lean`, `Backend/X11/SelectionWire.lean`, `Backend/X11/Selection.lean` | wt | done (2026-12-14) |
| 10.6b3 | Connect guarded commands, clipboard responses and callbacks to the X11 runtime and exercise distinct clients using Xvfb | 10.6b2, 10.1c4 | `Backend/X11/Multi.lean`, `App/Clipboard.lean`, `App/Windows.lean`, `Tests/X11/Multi.lean`, `Tests/X11/ClipboardClient.lean`, `scripts/gate.sh`, `apps/DemoCounter.lean`, `scripts/x11-clipboard.sh`, S/P `Privacy/MultiFootprint`, `docs/safety.md` | wt | done (2026-12-14) |
| 10.7 | Drag and drop inside the app; file drops from other clients (XDND, receive only); C-4 | 6.5c, 7.4c2 | `Event/DragDrop.lean`, `Backend/X11/Xdnd.lean`, S/P `Security/Drops` | new | split (into 10.7a, 10.7b, 10.7c) |
| 10.7a | Internal drag and drop with accepting targets, bounded completed drops and C-4 | 6.5c, 7.4c2 | `Event/DragDrop.lean`, S/P `Security/Drops` | new | done (2026-12-14) |
| 10.7b | Receive-only XDND over actual X11 events with bounded validated file drops and app delivery | 10.7c, 10.6b3 | `Backend/X11/Xdnd.lean`, `Backend/X11/Session.lean`, `App/Route.lean`, S/P `Security/Xdnd` | wt | split (into 10.7b1, 10.7b2, 10.7b3, 10.7b4) |
| 10.7b1 | Receive-only XDND protocol state, bounded local file URI parsing, offer and completion checks on live accepting targets with C-4 | 10.7c, 10.6b2 | `Backend/X11/Xdnd.lean`, `Event/FileDrop.lean`, S/P `Security/Xdnd` | new | done (2026-12-14) |
| 10.7b2 | Advertise acceptance and transport bounded XDND client messages and selection data through the shared session with scoped peer replies | 10.7b1, 10.6b3 | `Backend/X11/XdndWire.lean`, `Backend/X11/Windows.lean`, `Backend/X11/Client.lean`, related X11 request and lifetime checks | wt | split (into 10.7b2a, 10.7b2b) |
| 10.7b2a | Decode XDND messages and issue scoped peer replies, type-list and position translation requests via Client with lifetime checks | 10.7b1, 10.6b3 | `Backend/X11/XdndPeer.lean`, `Backend/X11/Client.lean`, S/P `Correctness/X11Client`, related X11 wire request and lifetime checks | wt | done (2026-12-14) |
| 10.7b2b | Advertise XDND acceptance, drive negotiation and bounded URI selection transfer in MultiSession with deadline and teardown | 10.7b2a | `Backend/X11/XdndWire.lean`, `Backend/X11/Windows.lean`, related X11 selection checks | wt | done (2026-12-14) |
| 10.7b3 | Register typed file targets and gate delivery on actual presented hit geometry, enabled lifetime and completed transfer | 10.7b1 | `Core/FileDrop.lean`, `Event/FileDrop.lean`, `Tree/Node.lean`, `View/Map.lean`, `View/DragDrop.lean`, `App/Route.lean`, `App/Windows.lean`, `Backend/X11/XdndRoute.lean`, `Tests/App/FileDrop.lean` | wt | done (2026-12-14) |
| 10.7b4 | Wire file drops through the live backend and test a separate source with accepted and refused drops on private Xvfb | 10.7b2b, 10.7b3 | `Backend/X11/Multi.lean`, `Tests/X11/ExternalDrop.lean`, `scripts/x11-drop.sh`, `apps/DemoCounter.lean`, `scripts/gate.sh`, `scripts/xdnd-peer.py`, `docs/safety.md` | wt | done (2026-12-14) |
| 10.7c | Wire internal drag completion, owner repair and click suppression into app routing after guarded startDrag. Check actual command and delivery traces | 10.7a, 9.5d2 | `App/Route.lean`, `App/Runtime.lean`, `Tree/Node.lean`, `View/DragDrop.lean`, `View/Map.lean` | wt | done (2026-12-14) |
| 10.8 | File chooser view over `FsRequest` (host-interpreted directory listing) returning `Grant` values; C-3 | 8.10, 6.8 | `App/Fs.lean`, `Widgets/FileChooser.lean`, S/P `Security/Grants` | new | done (2026-12-14) |
| 10.9 | Full screen with an identity strip that content cannot cover (R-PDF-9); status line; tooltip timing | 10.1c1, 10.2 | `Widgets/WindowChrome.lean`, `Widgets/Tooltip.lean` | new | done (2026-12-14) |
| 10.9b | Install the trusted identity strip for full-screen runtime windows including motion, retired layers, input and resize. Test actual presented pixels | 10.9, 10.1b2 | `App/Windows.lean`, `App/Runtime.lean`, `App/Animation.lean`, related runtime specifications and proofs | wt | done (2026-12-14) |
| 10.10 | Settings persistence as explicit commands | 6.8 | `App/Storage.lean` | new | done (2026-12-14) |
| 10.11 | Notes demo; scripted tests headless and on Xvfb; clipboard read-back with a second Lean client | 10.1c4, 10.2, 10.3, 10.4, 10.5, 10.6b3, 10.7b4, 10.8, 10.9b, 10.10 | `apps/DemoNotes.lean`, `Tests/Apps/Notes.lean`, `Tests/X11/ClipboardClient.lean` | wt | split (into 10.11a, 10.11b) |
| 10.11a | Implement two-window Notes with menus, shortcuts, sheet, file chooser, clipboard and file drops, script all features headlessly | 10.1c4, 10.2, 10.3, 10.4, 10.5, 10.6b3, 10.7b4, 10.8, 10.9b, 10.10 | `Tests/Scenes/Notes.lean`, `Tests/Apps/Notes.lean` | new | done (2026-12-14) |
| 10.11b | Exercise Notes on private Xvfb, including separate Lean client clipboard readback and external file drop | 10.11a | `apps/DemoNotes.lean`, `lakefile.lean`, `scripts/x11-notes.sh`, `scripts/gate.sh`, `README.md`, related X11 helpers | wt | done (2026-12-14) |
| 10.c1 | Repair Notes copy on slow CI with unchanged authorization and exact readback | 10.11b | `Tests/Scenes/Notes.lean`, `scripts/x11-notes.sh`, supporting tests and runtime as needed | wt | done (2026-12-14) |

Exit criterion checked: [x] (2026-12-14). Lean checked 20 proof references for H-5, H-7, B-7, C-3 and C-4, including modal_focus, shortcut_consumer, selection_receive, chooser_grant and xdnd_completed. The Notes script passed headlessly and scripts/x11-notes.sh verified two windows, menus, keyboard shortcuts, a blocking rename sheet, file chooser, paste and two external file grants over INCR on private Xvfb. A separate Lean client matched all 165 copied bytes. Strict DemoNotes scan found zero violations across 12940 reachable constants. The corrected demo also passed under CPU throttling at roughly one-third speed.

## Phase 11 — Text editing and international text
Plan.md §4.4; R-PDF-6, R-PDF-12. Exit: T-3 (full editor), T-8 and H-10 are proved; `LineBreakTest.txt`, `BidiTest.txt` and `BidiCharacterTest.txt` pass for all implemented classes with exclusions listed; the editor demo passes scripted tests.

| ID | Task | Needs | Owns | Par | Status |
|---|---|---|---|---|---|
| 11.1 | `TextEditor` (multi-line): layout, caret and selection painting, scrolling to the caret | 8.9, 3.11 | `Widgets/TextEditor.lean`, `Text/EditorLayout.lean` | new | done (2026-12-14) |
| 11.2 | Selection by pointer (drag, double and triple click) and keyboard navigation (word, line, document); selectable `Text` | 11.1 | `Text/Navigate.lean`, `Widgets/TextSelection.lean` | new | done (2026-12-14) |
| 11.3 | Editor command set and undo coalescing; T-3 for the whole editor | 11.2 | `Text/EditCommands.lean`, S/P `Correctness/EditorInvariants` | new | done (2026-12-14) |
| 11.4 | Compose and dead keys from a pinned Compose table subset (Decisions entry) | 6.7 | `assets/compose/`, `scripts/gen-compose.py`, `Event/Compose.lean` | wt | done (2026-12-14) |
| 11.4b | Integrate local Compose and dead keys with native X11 translation, reset at focus or keymap changes, verify one commit per completed sequence | 11.4, 10.1c4 | `Backend/X11/Translate.lean`, `Backend/X11/Session.lean`, `Backend/X11/Windows.lean`, `Event/Keys.lean`, `App/Route.lean`, related editor input policy and constructors | wt | done (2026-12-14) |
| 11.5 | Full UAX #14 line breaking behind the interface of 3.8; conformance runner | 3.8 | `Text/Unicode/LineBreak.lean`, `Text/Break.lean`, `Text/Measure.lean`, `Text/Paragraph.lean`, associated proof updates, `Tests/Unicode/LineBreakConformance.lean` | wt | done (2026-12-14) |
| 11.6 | UAX #9: levels, reordering, visual caret movement; T-8; conformance runners | 3.9a, 3.9b, 3.9c | `Text/Unicode/Bidi.lean`, `Text/BidiLayout.lean`, S/P `Correctness/Bidi`, `Tests/Unicode/BidiConformance.lean` | new | split (into 11.6a, 11.6b, 11.6c, 11.6d) |
| 11.6a | UAX #9 paragraph direction, matching isolates, bounded explicit embedding levels and isolating run sequences through X10 with pinned Unicode properties | 3.9a, 3.9b, 3.9c | `Text/Unicode/BidiExplicit.lean` | new | done (2026-12-14) |
| 11.6b | UAX #9 weak, bracket, neutral and implicit resolution, L1 and L2 reordering over the pinned Unicode data | 11.6a | `Text/Unicode/Bidi.lean`, `Text/Unicode/BidiPairs.lean`, `scripts/gen-bidi-pairs.py` | new | done (2026-12-14) |
| 11.6c | Verify levels and permutation T-8. Integrate bidi layout with visual caret movement | 11.6b | `Text/BidiLayout.lean`, S/P `Correctness/Bidi` | new | done (2026-12-14) |
| 11.6d | Run both full pinned bidi conformance suites and fix discrepancies or document exclusions | 11.6b | `Tests/Unicode/BidiConformance.lean`, `Text/Unicode/Bidi.lean`, `Text/Unicode/BidiExplicit.lean` | wt | done (2026-12-14) |
| 11.7 | Attributed text (font, weight, colour, link, underline, strike spans) and inline Markdown subset | 3.9a, 3.9b, 3.9c | `Text/Attributed.lean`, `Text/Markdown.lean` | new | done (2026-12-14) |
| 11.8 | Shaper II: GSUB ligatures and contextual subset, GPOS mark positioning; T-6 kept | 3.7 | `Text/Font/Gsub.lean`, `Text/Font/Gpos.lean`, `Text/Shape2.lean` | wt | split (into 11.8a, 11.8b, 11.8c, 11.8d) |
| 11.8a | Bounded OpenType layout directory, script and feature selection, lookup and coverage readers shared by GSUB and GPOS | 3.7 | `Text/Font/OpenTypeLayout.lean` | new | done (2026-12-14) |
| 11.8b | GSUB ligatures and contextual substitution subset with bounded expansion and cluster preservation | 11.8a | `Text/Font/Gsub.lean` | new | done (2026-12-14) |
| 11.8c | GPOS mark attachment subset with checked anchors, indices and limits | 11.8a | `Text/Font/GposMarks.lean` | new | done (2026-12-14) |
| 11.8d | Integrate advanced substitution and mark positioning with the shaper while retaining T-6, test actual shaped glyphs | 11.8b, 11.8c | `Text/Shape2.lean`, `Text/Shape.lean`, `Text/Font/Gsub.lean`, `Text/Render.lean`, `Layout/TextLeaf.lean`, related specifications and proofs | wt | done (2026-12-14) |
| 11.9 | Search over text with a soundness theorem; find bar and highlight overlay API (R-PDF-6) | 11.1 | `Text/Search.lean`, `Widgets/FindBar.lean` | new | done (2026-12-14) |
| 11.3b | Wire multiline keyboard, pointer phases, text editing and IME into the retained runtime and verify T-3 and H-10 on the editor | 11.3, 11.4b | `Widgets/TextEditor.lean`, `App/Route.lean`, `Event/TextInput.lean`, `Tree/Node.lean`, `View/Map.lean`, related editor proofs | wt | split (into 11.3b1, 11.3b2) |
| 11.3b1 | Provide multiline editor controller for physical keys, pointer phases, Compose and IME against coalescing history, prove T-3 and H-10 | 11.3, 11.4b | `Event/EditorInput.lean`, `Event/TextSelection.lean`, `Widgets/TextSelection.lean`, S/P `Correctness/EditorInput` | new | done (2026-12-14) |
| 11.3b2 | Connect retained editor control to focus, pointer capture and text routing, test runtime editing, remounts, preedit and undo | 11.3b1 | `Widgets/TextEditor.lean`, `App/Route.lean`, `Tree/Node.lean`, `View/Map.lean`, `Tree/ControlState.lean`, `Tree/Paint.lean`, editor tests | wt | done (2026-12-14) |
| 11.10 | Editor demo with scripted tests and goldens (mixed-direction and wrapped text) | 11.1, 11.2, 11.3b2, 11.4b, 11.5, 11.6c, 11.6d, 11.7, 11.8d, 11.9 | `apps/DemoEditor.lean`, `Tests/Apps/Editor.lean` | wt | split (into 11.10a, 11.10b) |
| 11.10a | Extend BidiLayout for mirrored glyphs at odd levels using pinned Unicode data, preserve hit testing and caret geometry | 11.6c, 11.6d, 11.8d | `Text/BidiPaint.lean`, `Text/Unicode/Mirroring.lean`, `scripts/gen-mirroring.py` | new | done (2026-12-14) |
| 11.10b | Editor demo with scripted tests and goldens for wrapped and mixed-direction text | 11.1, 11.2, 11.3b2, 11.4b, 11.5, 11.6c, 11.6d, 11.7, 11.8d, 11.9, 11.10a | `apps/DemoEditor.lean`, `Tests/Apps/Editor.lean`, editor golden scenes | wt | split (into 11.10b1, 11.10b2) |
| 11.10b1 | Connect retained editor visual movement, pointer hits, selection geometry and mirrored glyph paint for mixed-direction paragraphs | 11.3b2, 11.10a | `Event/EditorInput.lean`, `Tree/Node.lean`, `App/Route.lean`, `Widgets/TextEditor.lean`, `Event/TextSelection.lean`, `Text/Navigate.lean`, S/P `Correctness/EditorInput`, related editor tests | wt | done (2026-12-14) |
| 11.10b2 | Run a wrapped and mixed-direction editor demo with scripted edits, search and reviewed golden frames | 11.10b1, 11.7, 11.9 | `apps/DemoEditor.lean`, `Tests/Apps/Editor.lean`, editor golden scenes, `Tests/Scenes/EditorType.lean`, shared `Tests/Scenes/EditorInk.lean`, `README.md`, `lakefile.lean` | wt | done (2026-12-14) |

Exit criterion checked: [x] (2026-12-14). Lean checked 11 distinct references covering T-3, T-8 and H-10, including editor_input_history, bidi_reordering and editor_input_commit. Unicode 17 passed all 19338 line-break cases, 770241 bidi directions and 91707 character cases without exclusions. Letterpress replayed search, visual selection, editing and undo. All four reviewed 744×552 frames matched on Xvfb. The final gate also verified Notes clipboard readback, bounded D-Bus signatures and framing, font discovery and RandR codecs.

## Phase 12 — Linux integration
Plan.md §4.9, §4.10. Exit: the D-Bus codec has B-1 and B-2; a Lean test client reads the Gallery's accessibility tree over AT-SPI and it equals the in-process tree; colour scheme, text scale, reduce-motion and scale factor changes re-render correctly in scripted tests.

| ID | Task | Needs | Owns | Par | Status |
|---|---|---|---|---|---|
| 12.1 | D-Bus wire codec (types, alignment, signatures, message framing) with B-1 and B-2 | 1.7 | `Backend/DBus/Wire/`, S/P `Stability/DBusCodec` | new | split (into 12.1a, 12.1b, 12.1c, 12.1d) |
| 12.1a | Bounded D-Bus signatures, type and alignment model, name validation, canonical signature round trips | 1.7 | `Backend/DBus/Wire/Signature.lean`, S/P `Stability/DBusSignature` | new | done (2026-12-14) |
| 12.1b | Bounded D-Bus values including strings, arrays, dictionaries, variants and structs with endian and padding checks | 12.1a, 12.1c | `Backend/DBus/Wire/Value.lean`, S/P `Stability/DBusValue` | new | done (2026-12-14) |
| 12.1c | D-Bus fixed header, exact framing, validation of lengths, padding and stream progress with B-1 | 1.7 | `Backend/DBus/Wire/Frame.lean`, S/P `Stability/DBusFrame` | new | done (2026-12-14) |
| 12.1d | D-Bus messages and required header fields over checked values and frames, B-1 and B-2 on the actual codec | 12.1b, 12.1c | `Backend/DBus/Wire/Message.lean`, S/P `Stability/DBusCodec` | new | done (2026-12-14) |
| 12.2 | D-Bus client state machine (EXTERNAL authentication, serials, method calls, signals, object export) and driver hookup for a second connection | 12.1d, 7.9b | `Backend/DBus/Client.lean`, `Backend/DBus/Auth.lean`, `Driver/Run.lean` | wt | split (into 12.2a, 12.2b, 12.2c, 12.2d) |
| 12.2a | Bounded incremental D-Bus EXTERNAL handshake and explicit local Unix bus address parsing | 12.1d, 7.9b | `Backend/DBus/Auth.lean`, `Backend/DBus/Address.lean` | new | done (2026-12-14) |
| 12.2b | Pure D-Bus Hello, serial allocation, tracked calls, replies, errors and signal dispatch with bounded state | 12.1d | `Backend/DBus/Client.lean`, S/P `Stability/DBusClient` | new | done (2026-12-14) |
| 12.2c | Object export, method routing, replies and signal match rules in a pure authenticated bus session | 12.2a, 12.2b | `Backend/DBus/Session.lean`, `Backend/DBus/Export.lean` | new | done (2026-12-14) |
| 12.2d | Second opt-in local bus connection in driver, bounded multiplexed polling and private bus integration tests | 12.2c, 7.9b | `Driver/`, related poll shim, capability fixtures and safety review | wt | split (into 12.2d1, 12.2d2, 12.2d3) |
| 12.2d1 | Extend POSIX transport for explicit local bus endpoint, effective UID and dual poll, with scoped handles, fixtures and capability review | 12.2c, 7.9b | `Driver/Posix.lean`, `c/lgtk_posix.c`, capability fixtures, `scripts/envscan.lean`, `docs/safety.md`, pure transport types | wt | done (2026-12-14) |
| 12.2d2 | Bounded pure desktop bus pump with explicit startup and application service callbacks, backpressure and read budgets | 12.2c | `Backend/DBus/Pump.lean` | new | done (2026-12-14) |
| 12.2d3 | Poll the opt-in bus alongside X11 in Driver.run, move pure scheduling outside the IO loop, test with private bus and Xvfb | 12.2d1, 12.2d2 | `Driver/Run.lean`, related pure backend configuration, scripts and integration tests | wt | done (2026-12-15) |
| 12.3 | AT-SPI bridge from `A11y/Tree` (Accessible, Component, Action, Text, Value; events); over-the-wire test client | 12.2d3, 8.12 | `Backend/AtSpi/`, `Tests/AtSpi/` | wt | split (into 12.3a, 12.3b, 12.3c, 12.3d) |
| 12.3a | AT-SPI accessible hierarchy, stable object references, roles, states, names and properties from checked A11y.Tree snapshots | 12.2d3, 8.12 | `Backend/AtSpi/Accessible.lean` | new | done (2026-12-15) |
| 12.3b | AT-SPI Component, Action, Text and Value methods over the presented snapshot, checked coordinate and action routing | 12.3a | `Backend/AtSpi/Interfaces.lean` | new | done (2026-12-15) |
| 12.3c | Export the AT-SPI application, object events, registry lifecycle and actions via the desktop bus and current presentation | 12.3b | `Backend/AtSpi/Bridge.lean`, related runtime and driver service events | wt | done (2026-12-15) |
| 12.3d | Independent Lean AT-SPI test client compares the full Gallery tree over a private bus with the in-process presentation | 12.3c | `Tests/AtSpi/`, Gallery fixture and integration scripts | wt | done (2026-12-15) |
| 12.4 | Appearance: XSETTINGS and the settings portal (colour scheme, contrast, text scale, reduce motion) into the environment | 12.2d3 | `Backend/X11/XSettings.lean`, `Backend/Portal/Settings.lean`, `App/Appearance.lean` | new | split (into 12.4a, 12.4b, 12.4c, 12.4d) |
| 12.4a | Bounded XSETTINGS wire decoding and preference projection for colour, contrast, text scaling and reduced motion | 12.2d3 | `Backend/X11/XSettings.lean` | new | done (2026-12-15) |
| 12.4b | Desktop settings portal ReadAll and SettingChanged over authenticated session, validated appearance projection | 12.2d3 | `Backend/Portal/Settings.lean` | new | done (2026-12-15) |
| 12.4c | Resolve appearance sources into environment and implement text scale and reduce-motion reflow across installed windows, scripted renders | 12.4a, 12.4b | `App/Appearance.lean`, related environment and runtime code | wt | done (2026-12-15) |
| 12.4d | Observe XSETTINGS selection/property changes in X11 and connect portal updates to appearance with fallback and tests | 12.4c | X11 session and desktop service integration | wt | split (into 12.4d1, 12.4d2, 12.4d3) |
| 12.4d1 | Settings portal service over DBus.Pump with owner discovery, initial read, updates, owner changes, disconnect and per-key fallback | 12.4c | `Backend/Portal/Appearance.lean` | new | done (2026-12-15) |
| 12.4d2 | XSETTINGS manager and property tracking over X11, selection acquisition, owner changes and bounded updates | 12.4c | X11 session, atoms and property tracking | wt | split (into 12.4d2a, 12.4d2b) |
| 12.4d2a | Pure XSETTINGS owner and property tracker, MANAGER selection races and bounded refresh with X11 wire transcripts | 12.4c | `Backend/X11/SettingsWatch.lean` | new | done (2026-12-15) |
| 12.4d2b | Hook XSETTINGS tracker into real X11 session, event masks, atoms and correlated replies with private server checks | 12.4d2a | X11 session and XSETTINGS integration | wt | done (2026-12-15) |
| 12.4d3 | Merge live portal and XSETTINGS preferences into the desktop service and verify application changes and fallback | 12.4d1, 12.4d2b | desktop settings integration and runtime scripts | wt | split (into 12.4d3a, 12.4d3b) |
| 12.4d3a | Connect the settings portal to the native X11 service, merge preferences with XSETTINGS and test fallback in runtime transcripts | 12.4d1, 12.4d2b | X11 Multi, Loop, driver settings integration and dedicated tests | wt | done (2026-12-15) |
| 12.4d3b | Verify live portal changes and fallback to XSETTINGS with an independent settings peer on a private bus and Xvfb | 12.4d3a | `Tests/Portal/SettingsLive.lean` and settings integration scripts | wt | done (2026-12-15) |
| 12.5 | System fonts: directory scan as a start-up grant, name-table matching, per-script fallback chains | 3.7, 7.9b | `Text/Font/Discovery.lean`, `Driver/Fonts.lean` | wt | split (into 12.5a, 12.5b) |
| 12.5a | Checked font name-table matching and deterministic per-script fallback chains over granted font bytes | 3.7 | `Text/Font/Discovery.lean` | new | done (2026-12-14) |
| 12.5b | Opt-in startup font directory grant, bounded file discovery and driver hookup with capability review | 12.5a, 7.9b | `Driver/Fonts.lean`, `Tree/FontDiscovery.lean`, driver configuration, `c/lgtk_posix.c`, capability fixtures, `scripts/envscan.lean`, `docs/safety.md` | wt | done (2026-12-14) |
| 12.6 | Scale factor: per-monitor detection (RandR), change at run time, re-layout and re-render | 7.7a, 7.7b | `Backend/X11/Scale.lean`, `App/Runtime.lean` | wt | split (into 12.6a, 12.6b, 12.6c) |
| 12.6a | Checked RandR wire requests, replies and events for per-monitor scale, deterministic monitor choice and fallback | 7.7a, 7.7b | `Backend/X11/Scale.lean`, `Backend/X11/RandR.lean` | new | done (2026-12-14) |
| 12.6b | Apply monitor scale changes to retained runtime, relayout and rerender in scripted tests | 12.6a | `App/Runtime.lean`, `App/Windows.lean`, `App/Host.lean`, `App/Route.lean`, related geometry and input constructors | wt | done (2026-12-14) |
| 12.6c | Enable RandR discovery, event subscription and live monitor changes through X11 session, verify on private Xvfb | 12.6b | `Backend/X11/Windows.lean`, `Backend/X11/Multi.lean`, related X11 checks and test scripts | wt | split (into 12.6c1, 12.6c2) |
| 12.6c1 | Negotiate RandR and track monitor snapshots and root events with correlated replies in the X11 session | 12.6b | `Backend/X11/Windows.lean`, related X11 session, state and reply handlers | wt | done (2026-12-14) |
| 12.6c2 | Apply negotiated monitor changes to X11 windows with correct pointer conversion and placement, test on private Xvfb | 12.6c1 | `Backend/X11/Multi.lean`, `Backend/X11/Backend.lean`, related X11 checks and scripts | wt | done (2026-12-14) |
| 12.7 | Input method through IBus (pre-edit, commit) into `Event/TextInput` | 12.2d3, 6.7 | `Backend/IBus/` | new | split (into 12.7a, 12.7b) |
| 12.7a | Checked IBus context messages, serializable Text and attributes, preedit, commit and key event codecs | 12.2d3, 6.7 | `Backend/IBus/Wire.lean` | new | done (2026-12-15) |
| 12.7b | IBus service lifecycle, focus, key filtering and preedit/commit delivery to TextInput via authenticated desktop service | 12.7a | `Backend/IBus/Service.lean`, runtime integration and tests | wt | split (into 12.7b1, 12.7b2) |
| 12.7b1 | Pure IBus session, focus generations, ProcessKeyEvent ordering, preedit and commit routing with secret-field exclusion | 12.7a | `Backend/IBus/Service.lean` | new | done (2026-12-15) |
| 12.7b2 | Connect IBus to real key input and TextInput via the authenticated desktop service, including fallback and focus tests | 12.7b1 | runtime and desktop service integration | wt | split (into 12.7b2a, 12.7b2b) |
| 12.7b2a | Bounded local IBus editor adapter matching retained focus, host key fallback and timeouts to validated TextInput | 12.7b1 | `Backend/IBus/Adapter.lean` | new | done (2026-12-15) |
| 12.7b2b | Route native X11 key input through optional IBus, schedule timeouts and publish replies to TextInput with private wire tests | 12.7b2a | X11 runtime and service loop integration | wt | split (into 12.7b2b1, 12.7b2b2) |
| 12.7b2b1 | Pure X11 key-to-IBus filter, service pump scheduling and native fallback contract over retained windows | 12.7b2a | `Backend/X11/InputMethod.lean` | new | done (2026-12-15) |
| 12.7b2b2 | Drive key filtering, deadlines and checked text delivery in X11.Multi and the host loop, test live with private IBus peer | 12.7b2b1 | X11.Multi and service loop, driver and integration tests | wt | split (into 12.7b2b2a, 12.7b2b2b, 12.7b2b2c) |
| 12.7b2b2a | Preserve the selected X11 keysym and the matching native key batch through generation checks and deferred replay | 12.7b2b1 | `Backend/X11/Translate.lean`, `Backend/X11/Keymap.lean`, `Backend/X11/Windows.lean`, `Backend/X11/InputMethod.lean` and focused tests | wt | done (2026-12-15) |
| 12.7b2b2b | Drive IBus filtering, deadlines and checked text delivery in Multi and Loop with native socket polling | 12.7b2b2a | X11.Multi, Loop, driver and integration tests | wt | split (into 12.7b2b2b1, 12.7b2b2b2) |
| 12.7b2b2b1 | Apply X11 input batches in Multi with optional IBus filtering and transport steps, preserve ordering, timeouts and focus through replay | 12.7b2b2a | `Backend/X11/Multi.lean`, `Backend/X11/InputMethod.lean` and focused transcript tests | wt | done (2026-12-15) |
| 12.7b2b2b2 | Drive the Multi IBus transport over a dedicated bus in Loop and Driver with bounded polling, cleanup and native fallback | 12.7b2b2b1 | `Backend/X11/Loop.lean`, `Backend/X11/Host.lean`, X11 driver, bundled font parsing and service integration tests | wt | done (2026-12-15) |
| 12.7b2b2c | Verify preedit, commit, native fallback and focus changes with XTest and an independent private IBus peer | 12.7b2b2b2 | `Tests/IBus/Live.lean` and private peer scripts | wt | done (2026-12-15) |
| 12.8 | Open-URI and notification portals as activation-gated commands; C-1 extended | 12.2d3 | `Backend/Portal/OpenUri.lean`, `Backend/Portal/Notify.lean`, S/P `Security/Portals` | new | split (into 12.8a, 12.8b) |
| 12.8a | Checked OpenURI and Notification portal payloads and correlated D-Bus responses, no execution authority | 12.2d3 | `Backend/Portal/OpenUri.lean`, `Backend/Portal/Notify.lean` | new | done (2026-12-15) |
| 12.8b | Require activation for portal effects and prove extended C-1 for actual dispatch, including stale and forged request tests | 12.8a | app commands, desktop dispatch, S/P `Security/Portals` | wt | split (into 12.8b1, 12.8b2) |
| 12.8b1 | Guard URI and notification commands with activation, prove C-1 at checked portal request creation and test forged and stale tokens | 12.8a | `App/Cmd.lean`, `Backend/Portal/Commands.lean`, S/P `Security/Portals` and command pattern matches | wt | done (2026-12-15) |
| 12.8b2 | Submit authorized commands via the live desktop service, recheck activation at send time, prove dispatch provenance and test with a private portal peer | 12.8b1 | desktop service, runtime dispatch, S/P `Security/PortalDispatch` | wt | split (into 12.8b2a, 12.8b2b) |
| 12.8b2a | Bounded pending portal operations with acknowledged matches, checked dispatch provenance and fresh activation at final request emission | 12.8b1 | `Backend/Portal/Dispatch.lean`, S/P `Security/PortalDispatch` | new | done (2026-12-15) |
| 12.8b2b | Connect runtime command receipts to the private desktop session, verify live portal dispatch timing and stale requests | 12.8b2a | desktop service, runtime dispatch, private peer tests | wt | split (into 12.8b2b1, 12.8b2b2) |
| 12.8b2b1 | Live desktop service scheduler and transport dispatch for runtime receipts with first-byte authorization and completion routing | 12.8b2a | `Backend/X11/Loop.lean`, `Driver/Run.lean`, related pure backend scheduler and tests | wt | done (2026-12-15) |
| 12.8b2b2 | Verify URI, notification and denied requests against a test-owned peer over a private daemon with Xvfb | 12.8b2b1 | `Tests/Portal/Live.lean`, integration scripts and fixtures | wt | done (2026-12-15) |
| 12.c1 | Fix Linux Wayland bridge link failure in CI run 49551650437 by avoiding a libc memfd_create symbol dependency | 13.8g2a | `c/lgtk_wl.c` | solo | done (2026-12-15) |
| 12.c2 | Synchronize the independent Gallery reader with publication and bound reads by one deadline after CI timeout 49560647106 | 12.3d | `Tests/AtSpi/Gallery.lean`, `Tests/AtSpi/Reader.lean` | solo | done (2026-12-15) |

Exit criterion checked: [x] (2026-12-15). Lean checked 37 B-1 and B-2 declarations including dbus_frame_progress and dbus_frame_roundtrip. scripts/test-bus-run.sh --desktop matched all 95 Gallery nodes, 94 edges and 76 actions through 806 AT-SPI calls. It also verified portal overrides and fallback pixels, activation expiry, IBus key handling and disconnect. scripts/gate.sh passed app.appearance and portal.appearance including reduced motion, text reflow, colour and live updates. scripts/x11-settings.sh checked DPI and fallback pixels. scripts/x11-scale.sh checked live RandR 1x and 2x transitions, pointer mapping and removal.

## Phase 13 — macOS and Wayland backends
Plan.md §3.4, B-9; R-PDF-11, R-NES-6. Exit: the macOS CI job builds, passes the headless suite and a native smoke test with frame read-back; the Wayland smoke test passes under a headless compositor, or a Blocked entry explains what is missing; the conformance suite (B-9) passes on every available backend.

| ID | Task | Needs | Owns | Par | Status |
|---|---|---|---|---|---|
| 13.1 | Freeze `Backend.Interface`; backend conformance suite (one scripted app, frames compared across backends) | 10.11b | `Backend/Interface.lean`, `Tests/Backend/Conformance.lean` | wt | done (2026-12-14) |
| 13.2 | AppKit shim: main-thread ownership solved once (R-NES-6), window, layer contents from a buffer, events as flat C structs; build script | 13.1 | `c/macos/lgtk_appkit.m`, `c/macos/lgtk_appkit.h`, `scripts/macos-build.sh` | new | done (2026-12-14) |
| 13.3 | macOS event codec (validation of the flat structs, pure) and driver | 13.2 | `Backend/Mac/Event.lean`, `Backend/Mac/Backend.lean`, `Driver/Mac.lean` | new | split (into 13.3a, 13.3b, 13.3c) |
| 13.3a | Validate the 128-byte AppKit event ABI with pure bounded decoding, map to native events and test malformed inputs | 13.2 | `Backend/Mac/Event.lean`, S/P `Stability/MacEvent` | new | done (2026-12-14) |
| 13.3b | Pure macOS backend lifecycle, event handling, frame publication and B-9 scripted adapter | 13.3a | `Backend/Mac/Backend.lean`, `Tests/Backend/Conformance.lean` | wt | done (2026-12-14) |
| 13.3c | Wire the macOS driver to AppKit with native event and frame IO and a capability review | 13.3b | `Driver/Mac.lean`, `c/macos/`, build and capability guards | wt | split (into 13.3c1, 13.3c2) |
| 13.3c1 | Lean ABI wrappers and build recipe for native AppKit window operations, bounded byte-array copies and status codes | 13.3b | `c/macos/lgtk_appkit_lean.c`, `scripts/macos-lean.sh` | new | done (2026-12-14) |
| 13.3c2 | Native AppKit IO driver, shared scheduling and capability review with macOS build linkage | 13.3c1, 12.2d3 | `Driver/Mac.lean`, related driver code, build and capability guards | wt | split (into 13.3c2a, 13.3c2b) |
| 13.3c2a | Pure AppKit host scheduling for event polling, deadlines, continuations, presentations and shutdown with transcript tests | 13.3c1, 12.2d3 | `Backend/Jobs.lean`, `Backend/Mac/Loop.lean`, `Tests/Mac/Loop.lean` | new | done (2026-12-15) |
| 13.3c2b | Native AppKit IO driver over checked scheduling, capability review and macOS build linkage | 13.3c2a | `Driver/Mac.lean`, related driver code, build and capability guards | wt | split (into 13.3c2b1, 13.3c2b2) |
| 13.3c2b1 | Make the headless suite link on macOS with Darwin clock and local socket support, preserve Linux transport and explicit font grant limits | 13.3c2a | `c/macos/lgtk_posix.c`, `c/lgtk_posix.c`, `c/lgtk_posix_common.h`, `lakefile.lean`, related portable test checks | wt | done (2026-12-15) |
| 13.3c2b2 | Native AppKit IO bindings over checked scheduling, driver capability review and executable linkage | 13.3c2b1 | `Driver/Mac.lean`, `Driver/Worker.lean`, driver entry points, build and capability guards | wt | done (2026-12-15) |
| 13.4 | macOS integration: native menu bar from the commands table, pasteboard, open and save panels as grant sources, appearance and text scale | 13.3c2b2 | `Backend/Mac/Menu.lean`, `Backend/Mac/Pasteboard.lean`, `Backend/Mac/Panels.lean`, `c/macos/lgtk_appkit_extras.m` | new | split (into 13.4a, 13.4b, 13.4c, 13.4d) |
| 13.4a | Checked native menu snapshot and action lookup from the command table, with stale and disabled action tests | 13.3c2b2 | `Backend/Mac/Menu.lean`, `Tests/Mac/Menu.lean` | new | done (2026-12-15) |
| 13.4b | Bounded pasteboard and open/save panel requests, grant delivery and cancellation policy | 13.3c2b2 | `Backend/Mac/Pasteboard.lean`, `Backend/Mac/Panels.lean`, dedicated tests | new | done (2026-12-21) |
| 13.4c | Native menu bar with command delivery and appearance, text scale and reduced motion updates | 13.4a, 13.6 | AppKit shim, Mac runtime and native integration tests | wt | split (into 13.4c1, 13.4c2) |
| 13.4c1 | Integrate committed menu snapshots, checked actions and environment updates in the Mac host with a typed service callback and transcript tests | 13.4a, 13.6 | `Backend/Mac/Loop.lean`, Mac backend, service and event codec, transcript tests | wt | done (2026-12-21) |
| 13.4c2 | Native AppKit menu bar, appearance, text scale and reduced motion monitoring, scoped binding and native integration test | 13.4c1, 13.c1 | AppKit shim, driver, capability review and native tests | wt | done (2026-12-21) |
| 13.4d | Connect pasteboard and open/save panels to the host with checked grants and private native smoke tests | 13.4b, 13.4c2 | AppKit services, Mac loop and native tests | wt | split (into 13.4d1, 13.4d2) |
| 13.4d1 | Schedule opt-in pasteboard and open/save operations, checked grants, cancellations and bounded replies in the pure Mac host with transcripts | 13.4b, 13.4c2 | Mac backend, service, loop and transfer tests | wt | done (2026-12-21) |
| 13.4d2 | Bind transfer requests to AppKit with activation expiry checks, a private pasteboard and panel smoke tests | 13.4d1 | Mac driver, shim, capability guard and native tests | wt | done (2026-12-21) |
| 13.5 | macOS accessibility bridge from `A11y/Tree` | 13.3c2b2 | `Backend/Mac/Ax.lean`, `c/macos/lgtk_ax.m` | new | split (into 13.5a, 13.5b) |
| 13.5a | Encode a bounded AppKit accessibility snapshot from the installed tree and validate native actions against live identities | 13.3c2b2 | `Backend/Mac/Ax.lean`, `Tests/Mac/Ax.lean` | new | done (2026-12-15) |
| 13.5b | Expose the tree via native AppKit accessibility and route checked actions with a native smoke test | 13.5a, 13.4c2 | AppKit accessibility shim, host and integration tests | wt | split (into 13.5b1, 13.5b2) |
| 13.5b1 | Publish accessibility snapshots from committed frames and route checked actions in the Mac host with transcript tests | 13.5a, 13.4c2 | Mac backend, service, loop and accessibility tests | wt | done (2026-12-21) |
| 13.5b2 | Expose the tree through native AppKit accessibility and test native actions and cleanup | 13.5b1 | Mac driver, accessibility shim, capability guard and native tests | wt | done (2026-12-21) |
| 13.6 | macOS CI job and native smoke test with frame read-back | 13.3c2b2 | `.github/workflows/ci.yml`, `scripts/macos-smoke.sh` | wt | done (2026-12-15) |
| 13.c1 | Fix native framework lookup and Objective-C runtime linkage on the macOS runner after run 49586263076 | 13.6 | `scripts/macos-lean.sh`, `scripts/macos-build.sh` and linker tests | wt | done (2026-12-15) |
| 13.7 | Wayland wire codec (objects, opcodes, fixed, arrays, file-descriptor slots) with B-1 and B-2 | 1.7 | `Backend/Wayland/Wire/`, S/P `Stability/WaylandCodec` | new | split (into 13.7a, 13.7b) |
| 13.7a | Wayland message framing and object headers, checked sizes, alignment, stream progress B-1 and B-2 | 1.7 | `Backend/Wayland/Wire/Frame.lean`, S/P `Stability/WaylandFrame` | new | done (2026-12-14) |
| 13.7b | Typed Wayland argument codec including objects, fixed values, strings, arrays and file-descriptor slots with bounded B-1 and B-2 | 13.7a | `Backend/Wayland/Wire/Arguments.lean`, S/P `Stability/WaylandCodec` | new | done (2026-12-14) |
| 13.8 | Wayland client: registry, compositor, `xdg-shell`, shared-memory buffers, seat (pointer, keyboard with an XKB keymap subset parser), frame callbacks, fractional scale; fd-passing shim; driver | 13.7b, 13.1 | `Backend/Wayland/Client.lean`, `Backend/Wayland/Shm.lean`, `Backend/Wayland/Seat.lean`, `Backend/Wayland/XkbKeymap.lean`, `c/lgtk_wl.c`, `Driver/Wayland.lean` | wt | split (into 13.8a, 13.8b, 13.8c, 13.8d, 13.8e, 13.8f, 13.8g) |
| 13.8a | Typed Wayland object registry, ID lifetimes, global announcements, version negotiation and binding | 13.7b, 13.1 | `Backend/Wayland/Registry.lean`, S/P `Stability/WaylandRegistry` | new | done (2026-12-14) |
| 13.8b | Wayland client lifecycle, compositor surfaces, xdg-shell, ping and configure acknowledgement | 13.8a | `Backend/Wayland/Client.lean` | new | done (2026-12-14) |
| 13.8c | Bounded Wayland shared-memory pools, ARGB frames and release tracking | 13.8a | `Backend/Wayland/Shm.lean` | new | done (2026-12-14) |
| 13.8d | Bounded XKB keymap subset decoder and keyboard translation for Wayland seats | 13.7b | `Backend/Wayland/XkbKeymap.lean` | new | done (2026-12-14) |
| 13.8e | Seat pointer and keyboard state, focus changes and validated input | 13.8b, 13.8d | `Backend/Wayland/Seat.lean` | new | done (2026-12-14) |
| 13.8f | Wayland backend, frame callbacks and fractional scaling, B-9 conformance adapter | 13.8b, 13.8c, 13.8e | `Backend/Wayland/Backend.lean`, `Tests/Backend/Conformance.lean` | wt | split (into 13.8f1, 13.8f2) |
| 13.8f1 | Wayland surface frame callbacks, viewporter and fractional scale negotiation, checked sizing and fallback | 13.8b, 13.8c | `Backend/Wayland/Presentation.lean` | new | done (2026-12-15) |
| 13.8f2 | Wayland backend, validated seat dispatch, frame scheduling, buffer publication and B-9 conformance adapter | 13.8f1, 13.8e | `Backend/Wayland/Backend.lean`, `Tests/Backend/Conformance.lean` | wt | done (2026-12-15) |
| 13.8g | File descriptor passing and shared memory shim, driver hookup and capability review | 13.8f2 | `c/lgtk_wl.c`, `Driver/Wayland.lean`, capability tests and guards | wt | split (into 13.8g1, 13.8g2) |
| 13.8g1 | Linux Wayland descriptor passing and bounded shared memory shim with isolated native tests | 13.8c | `c/lgtk_wl.c`, `c/lgtk_wl.h`, `Tests/Backend/WaylandTransport.c`, `scripts/test-wayland-transport.sh` | new | done (2026-12-15) |
| 13.8g2 | Native Wayland driver hookup, bounded descriptor queues, mapping cleanup and capability review | 13.8g1, 13.8f2, 12.2d3 | `Driver/Wayland.lean`, build, capability tests and guards | wt | split (into 13.8g2a, 13.8g2b) |
| 13.8g2a | Lean ABI bridge for Wayland endpoint, descriptor queue and shared buffers, checked ownership with portable Linux tests | 13.8g1, 13.8f2 | `c/lgtk_wl_lean.c`, `Tests/Backend/WaylandLean.c`, `scripts/test-wayland-lean.sh` | new | done (2026-12-15) |
| 13.8g2b | Native Wayland host driver, step and keymap execution, socket lifecycle, build integration and capability review | 13.8g2a, 12.2d3 | `Driver/Wayland.lean`, build and capability checks | wt | split (into 13.8g2b1, 13.8g2b2) |
| 13.8g2b1 | Pure Wayland transport scheduler for ordered buffer operations, short writes, keymaps, wakeups and cleanup with transcript tests | 13.8g2a, 12.2d3, 13.3c2a | `Backend/Wayland/Loop.lean`, `Tests/Wayland/Loop.lean` | new | done (2026-12-15) |
| 13.8g2b2 | Native Wayland host driver and socket lifecycle, build integration and capability review | 13.8g2b1 | `Driver/Wayland.lean`, build and capability checks | wt | done (2026-12-15) |
| 13.9 | Wayland smoke test under a headless compositor | 13.8g2b2 | `scripts/wayland-smoke.sh` | wt | done (2026-12-15) |
| 13.10 | Client-side window controls for compositors without server decorations | 13.8g2b2, 10.5 | `Widgets/WindowControls.lean` | new | done (2026-12-21) |
| 13.11 | Route opt-in minimize, maximize and restore controls to the live Wayland toplevel and publish compositor-confirmed state | 13.10, 13.9 | Wayland client, session, backend, host and protocol tests | wt | done (2026-12-21) |

Exit criterion checked: [x] 2026-12-21. CI 50807256042 on 0d54dbb passed 257 suites on both hosts, backend conformance, four native AppKit layer readbacks and exact initial and updated Weston pixels.

## Phase 14 — Consumer readiness
Plan.md §1.4, §5.8. Exit: every R-PDF and R-NES row has a passing test or demo named in `docs/migration/*.md`; `apps/PdfShellDemo` and `apps/NesShellDemo` run on X11 and headless; V-11 is proved; the public API is frozen as 0.9.

| ID | Task | Needs | Owns | Par | Status |
|---|---|---|---|---|---|
| 14.1 | `PixelView` final: indexed input with a palette, RGB24 and RGBA; integer and letterbox nearest scaling (R-8); the retained tree keeps a copy in its own store, never the app's buffer (R-NES-1, R-NES-4) | 8.13 | `Widgets/PixelView.lean`, `Tree/PixelStore.lean` | wt | done (2026-12-21) |
| 14.2 | Game-loop support: `Sub.frames` with monotonic timestamps, fixed-timestep helper with catch-up cap, polled physical key state and edge events with repeat flag (R-NES-2, R-NES-3) | 6.9e3 | `App/GameLoop.lean`, `Event/KeyState.lean` | new | done (2026-12-21) |
| 14.3 | Owned model: the runtime never holds a second reference to the model across `update`; sharing test with `dbgTraceIfShared`; guidance in the migration note (R-NES-4) | 14.1 | `App/Runtime.lean`, `Tests/Runtime/Ownership.lean` | wt | done (2026-12-21) |
| 14.4 | `TiledCanvas`: large zoomable content, app-supplied tiles arriving asynchronously, generations, placeholders, cache with a proved byte budget (R-PDF-1, R-PDF-2) | 8.9 | `Widgets/TiledCanvas.lean`, `Widgets/TileCache.lean`, S/P `Stability/TileCache` | new | split (into 14.4a, 14.4b) |
| 14.4a | Generation-aware asynchronous tile cache with a proved byte budget (R-PDF-2) | 8.9 | `Widgets/TileCache.lean`, S/P `Stability/TileCache`, tests | new | done (2026-12-21) |
| 14.4b | Zoomable TiledCanvas, visible requests, placeholders and asynchronous arrivals (R-PDF-1, R-PDF-2) | 14.4a | `Widgets/TiledCanvas.lean`, tests | new | done (2026-12-21) |
| 14.5 | `LazyVStack`, `LazyGrid` for rows of known size; V-11 (R-PDF-4) | 8.10 | `Widgets/Lazy.lean`, S/P `Correctness/Virtualization` | new | done (2026-12-21) |
| 14.6 | Overlay API in content coordinates (bands, highlights, ink, anchored notes) with content↔screen round-trip lemmas (R-PDF-3) | 14.4b | `Widgets/ContentOverlay.lean`, S/P `Correctness/ContentCoordinates` | new | done (2026-12-21) |
| 14.7 | `PdfShellDemo` with a mock document provider: sidebar (thumbnails, outline), toolbar, menus, find bar, zoom modes, page canvas, marks, dialogs; one test per R-PDF row | 14.4b, 14.5, 14.6, 11.9 | `apps/PdfShellDemo.lean`, `Tests/Apps/PdfShell.lean` | wt | split (into 14.7a, 14.7b) |
| 14.7a | Mock document program with zoom modes, tiled pages, highlights, sidebar, toolbar and navigation tests | 14.4b, 14.5, 14.6, 11.9 | App/PdfShell.lean, Tests/Apps/PdfShell.lean | wt | done (2026-12-21) |
| 14.7b | Add menus, find, dialogs, X11 and headless PdfShellDemo entry and R-PDF tests | 14.7a | apps/PdfShellDemo.lean, shell and integration tests | wt | done (2026-12-21) |
| 14.8 | `NesShellDemo` with a mock core; app-effect hook demonstrated with a PCM effect stub; one test per R-NES row; frame-pacing measurement | 14.1, 14.2, 14.3 | `apps/NesShellDemo.lean`, `Tests/Apps/NesShell.lean` | wt | split (into 14.8a, 14.8b) |
| 14.8a | Mock NES program, indexed frames, fixed timing, physical keys and PCM effect stub, tested headlessly | 14.1, 14.2, 14.3 | App/NesShell.lean, Tests/Apps/NesShell.lean | wt | done (2026-12-21) |
| 14.8b | Launch NesShellDemo on X11 and headless with file open, drop, title, quit, R-NES tests and frame pacing measurement | 14.8a | apps/NesShellDemo.lean, shell and integration tests | wt | done (2026-12-21) |
| 14.9 | Hosting guide and API for embedding `Runtime.step` in a host effect system (safe-pdf's `App`/`Op`); C-0 restated for embedded use (R-PDF-10) | 7.10 | `App/Embed.lean`, `docs/embedding.md`, S/P `Privacy/EmbeddedFootprint` | new | done (2026-12-21) |
| 14.10 | Migration notes with requirement checklists and evidence; public API review and freeze as 0.9 (list of exported names) and compile §5.8 document and emulator examples in PlanExamples | 14.7b, 14.8b, 14.9 | `docs/migration/safe-pdf.md`, `docs/migration/nes-lean.md`, `docs/api-0.9.md`, `Tests/Api/PlanExamples.lean` | wt | split (into 14.10a, 14.10b, 14.10c, 14.10d) |
| 14.10a | NES migration guide with R-NES checklist, evidence and 3× overhead measurement separating the mock core | 14.8b | docs/migration/nes*.md, NesShellDemo measurement and dedicated tests | wt | done (2026-12-21) |
| 14.10b | Compile both §5.8 examples with existing consumer APIs in PlanExamples | 14.7a, 14.8b, 14.9 | Tests/Api/PlanExamples.lean | wt | done (2026-12-21) |
| 14.10c | PDF migration guide with R-PDF checklist and evidence | 14.7b, 14.9 | docs/migration/safe-pdf.md | new | done (2026-12-21) |
| 14.10d | Review public API and freeze exported names as 0.9 | 14.7b, 14.8b, 14.9 | docs/api-0.9.md, export inventory tools | wt | done (2026-12-21) |

Exit criterion checked: [x] 2026-12-21. All 12 PDF and 8 NES rows name passing functional tests or demos. Both ran on private X11 and headless. lazy_pixels proves V-11. scripts/check-api.sh matched 13039 public names in 626 modules and 3 aliases. R-NES-8 performance remains scheduled for phases 16 and 19.

---

## Phase 15 — Performance baseline and tooling
Plan.md §8.1–§8.3. Exit: `scripts/bench.sh` runs scenes S1–S8 and writes `docs/perf/baseline.md` with times and profiles; the codegen guard and the fast-versus-reference differential fuzzer run in the gate; targets of section 8 are confirmed or amended by a Decisions entry.

| ID | Task | Needs | Owns | Par | Status |
|---|---|---|---|---|---|
| 15.1 | Benchmark executable with scenes S1–S8, idle and memory measurements; `scripts/bench.sh` (interleaved rounds, medians, intervals) | 14.10a, 14.10b, 14.10c, 14.10d | `apps/Bench.lean`, `Tests/Bench/`, `scripts/bench.sh` | wt | split (into 15.1a, 15.1b, 15.1c, 15.1d, 15.1e) |
| 15.1a | S1 cold settings at both sizes, S2 100k list scrolling, S7 alternating live resize | 14.10d | Tests/Bench/Layout.lean | wt | done (2026-12-21) |
| 15.1b | S3 indexed 3× frame times and jitter, S4 four scrolling page images at 150% | 14.10a, 14.10c | Tests/Bench/Images.lean | wt | done (2026-12-21) |
| 15.1c | S5 typing in a 10k-line editor and S6 animating opacity and offset on 50 layers | 14.10b | Tests/Bench/Motion.lean | wt | done (2026-12-21) |
| 15.1d | Counter process launch, idle and RSS measurement, benchmark dispatcher | 15.1a, 15.1b, 15.1c | apps/Bench.lean, Tests/Bench/Counter.lean, scripts/bench-counter.py | wt | done (2026-12-21) |
| 15.1e | Interleaved runner, medians, intervals, CSV and baseline report generation | 15.1a, 15.1b, 15.1c, 15.5 | scripts/bench.sh, scripts/bench.py | wt | done (2026-12-21) |
| 15.2 | Profiling: `scripts/profile.sh` (gdb sampling over all threads) and an aggregator | 15.1d, 15.1e | `scripts/profile.sh`, `scripts/profile_agg.py` | wt | done (2026-12-21) |
| 15.3 | Codegen guard: no `lean_cstr_to_nat` outside initialisers, no boxed arithmetic or array copies in the listed hot functions | 15.1d, 15.1e | `scripts/check-codegen.sh`, `scripts/codegen-hot.txt` | wt | split (into 15.3a, 15.3b, 15.3c, 15.3d, 15.3e) |
| 15.3a | Remove runtime parsing of large literals from X11, Wayland and Mac backend modules | 15.1e | Backend/{Mac,Wayland,X11}/Loop, X11/{Icon,InputMethod,Wire/WindowRequest} | wt | done (2026-12-21) |
| 15.3b | Remove runtime literal parsing from curves, app timing, number codecs and pointer grabs | 15.1e | Anim/Curve, App/NesShell, Backend/AtSpi/Interfaces, Backend/Portal/Settings, Event/Grab, apps/DemoPixels | wt | done (2026-12-21) |
| 15.3c | Preserve exact clock arithmetic without runtime literal parsing in Mac, Wayland, Counter and portal tests | 15.1e | Tests/{Mac/Loop,Mac/Transfers,Wayland/Loop,Bench/Counter,Driver/Portal} | wt | done (2026-12-21) |
| 15.3d | Preserve font and X11 edge values without runtime literal parsing | 15.1e | Tests/{Font/Kerning,X11/Decode,X11/XdndPeer} | wt | done (2026-12-21) |
| 15.3e | Integrate and run the strict generated C guard from local commit 41737dc after fixing existing violations | 15.3a, 15.3b, 15.3c, 15.3d | scripts/check-codegen.sh, scripts/codegen.py, scripts/codegen-hot.txt | solo | done (2026-12-21) |
| 15.4 | Differential fuzzer: random scenes and input traces through two pipelines, frames compared byte for byte (`lake exe fuzz diff`) | 15.1d, 15.1e | `Tests/Diff/` | wt | done (2026-12-21) |
| 15.5 | Experiment protocol and template; optional local regression gate | — | `docs/perf/protocol.md`, `docs/perf/experiments/TEMPLATE.md`, `scripts/perf-gate.sh` | new | done (2026-12-21) |
| 15.6 | Baseline report: times, profiles, ranked hot spots; confirm or amend the targets and re-order the rows of phases 16–19 (Decisions entry) | 15.1e, 15.2, 15.3e, 15.4 | `docs/perf/baseline.md` | solo | done (2026-12-21) |

Exit criterion checked: [x] 2026-12-21. scripts/bench.sh and scripts/profile.sh ran all scenes at c8329cd and wrote docs/perf/baseline.md. 1250 records checked across ten rounds. The full gate ran the generated C guard and differential fuzzing. Targets confirmed in Decisions.

## Phase 16 — Fast kernels
Plan.md §8.4 (arithmetic, fill, blend, images, paint, glyphs, text). Each task: fast version beside the reference, theorem P-1 (or P-3, P-6), `@[csimp]`, experiment record. Exit: each kernel has its P-1 theorem; all goldens are byte-identical; S1 full-frame raster is at least 10× faster than baseline; R-NES-8 holds for the blit path.

| ID | Task | Needs | Owns | Par | Status |
|---|---|---|---|---|---|
| 16.1 | Fixed-width arithmetic layer with range lemmas from `Limits` | 15.6 | `Core/FastInt.lean`, S/P `Correctness/FastInt` | new | done (2026-12-21) |
| 16.4 | Image kernels: integer-scale row replication, single-pass format conversion, palette expansion, fixed-point bilinear (R-NES-8) | 16.1 | `Graphics/Fast/Image.lean`, S/P `Correctness/FastImage` | wt | split (into 16.4a, 16.4b, 16.4c, 16.4d, 16.4e, 16.4f) |
| 16.4a | Integer zoom by expanding each source row once and replicating rows with unconditional Image.scaleNearest equivalence (P-1, R-8) | 16.1 | Graphics/Fast/Image.lean, S/P Correctness/FastImage | wt | done (2026-12-21) |
| 16.4b | Single-pass packed conversion and indexed palette expansion with exact PixelBuffer.decode equality (P-1) | 16.1 | Tree/Fast/PixelBuffer.lean, S/P Correctness/FastPixelBuffer | wt | done (2026-12-21) |
| 16.4c | Recognize axis-aligned nearest sampling with exact pixel-center mapping and prove equality to sampleImage including fallback (P-1) | 16.1 | Graphics/Fast/Nearest.lean, S/P Correctness/FastNearest | wt | done (2026-12-21) |
| 16.4d | Fixed-point bilinear with checked range and exact sample equality | 16.4c | Graphics/Fast/Bilinear.lean, S/P Correctness/FastBilinear | wt | done (2026-12-21) |
| 16.4e | Prove full-frame integer blit dispatch and fallback equality in the presentation path (R-NES-8) | 16.4a, 16.4b, 16.4c | Tree/Fast/Blit.lean, S/P Correctness/FastBlit, presentation path | wt | done (2026-12-21) |
| 16.4f | Compare same-commit arms under §8.2, check 3× blit time, byte equality and regressions before adopting compiler substitutions | 16.4d, 16.4e | image experiment, compiler substitutions, codegen manifest | solo | done (2026-12-21) |
| 16.4g | Specialize 3× horizontal expansion and reduce source reads, preserving all source bytes and P-1 | 16.4f | Graphics/Fast/Triple.lean, S/P Correctness/FastTriple | wt | done (2026-12-21) |
| 16.4h | Re-evaluate 3× presentation with full-surface improvements and enforce S1.4k and S3 targets | 16.4g, 16.2c | image experiment, substitutions and codegen inventory | solo | done (2026-12-21) |
| 16.4i | Prepare image grid once per draw with axis-aligned clipping and exact fallback for transformed nearest and bilinear draws | 16.4d, 16.4h | Graphics/Fast/GridDraw.lean, S/P Correctness/GridDraw | wt | done (2026-12-22) |
| 16.4j | Use a checked machine-word cursor and direct palette reads in indexed decoding with full error agreement | 16.4h, 16.3c | Tree/PixelStore.lean, S/P Correctness/IndexedCursor | wt | done (2026-12-22) |
| 16.4k | Check blit opacity with a bounded byte cursor and prove equivalence to the full scan | 16.4h, 16.3c | App/Fast/Blit.lean, S/P Correctness/BlitOpacity | wt | done (2026-12-22) |
| 16.4l | Evaluate the two console kernels with the fresh span renderer under §8.2 | 16.4j, 16.4k | presentation experiment and call sites | solo | done (2026-12-22) |
| 16.4m | Accelerate triple expansion using a bounded machine-word cursor with exact row equality | 16.4l | Graphics/Fast/TripleCursor.lean, S/P Correctness/TripleCursor | new | done (2026-12-22) |
| 16.4n | Measure triple expansion with the adopted renderer and check R-NES-8 | 16.4m | 3× blit experiment, call sites and codegen inventory | solo | done (2026-12-22) |
| 16.4o1 | Prove that an unchanged source row can reuse a certified previous 3× expansion | 16.4n | Graphics/Fast/RowReuse.lean, S/P Correctness/RowReuse | new | done (2026-12-22) |
| 16.4o2 | Recognize a previous 3× front and extract its source with a proof of exact scaling | 16.4n | App/Fast/Blit.lean, S/P Correctness/FrontZoom | wt | done (2026-12-22) |
| 16.4o3 | Integrate row reuse into the triple scaler and certify a previous-front raster choice | 16.4o1, 16.4o2 | Graphics/Fast/Image.lean, App/Fast/Reuse.lean, S/P Correctness/ReuseZoom | wt | done (2026-12-22) |
| 16.4p | Evaluate row reuse and R-NES-8 under §8.2 | 16.4o3 | reuse experiment, substitutions and codegen inventory | solo | done (2026-12-22) |
| 16.3 | Blend kernels: SWAR source-over, short cuts, in-place row loops | 16.1 | `Graphics/Fast/Blend.lean`, S/P `Correctness/FastBlend` | wt | split (into 16.3a, 16.3b, 16.3c) |
| 16.3a | Prove packed channel source-over and transparent/opaque shortcuts equal over₈ | 16.1 | Graphics/Fast/Blend.lean, S/P Correctness/FastBlend | wt | done (2026-12-21) |
| 16.3b | In-place blend row loops with exact same surface proof | 16.3a | Graphics/Fast/BlendRows.lean, S/P Correctness/FastBlendRows | wt | done (2026-12-21) |
| 16.3d | Skip the normalization pass on certified premultiplied canvases and prove equality for fresh surfaces | 16.2d2 | Tree/Fast/Spans.lean, S/P Correctness/FreshSpans | wt | done (2026-12-22) |
| 16.3c | Evaluate and record revised blend and span substitutions under §8.2 | 16.3d | blend experiment, substitutions, codegen manifest | solo | done (2026-12-22) |
| 16.2 | Span filler: sparse coverage accumulation, run-length spans, opaque row fills | 16.1 | `Graphics/Fast/Fill.lean`, S/P `Correctness/FastFill` | wt | split (into 16.2a, 16.2b, 16.2c, 16.2d) |
| 16.2a | Sparse coverage accumulation and run-length spans with exact coverage proof | 16.1 | Graphics/Fast/Fill.lean, S/P Correctness/FastFill | wt | done (2026-12-21) |
| 16.2b | Bulk opaque row and constant full-surface construction equivalent to reference fill and Image.ofFn | 16.1 | Graphics/Fast/Solid.lean, S/P Correctness/FastSolid | wt | done (2026-12-21) |
| 16.2c | Prove clipped full-surface raster shortcut and reuse exact packed uploads in Presentation | 16.2b | App/Fast/Surface.lean, S/P Correctness/FastSurface | wt | done (2026-12-21) |
| 16.2d | Integrate sparse spans into fill and evaluate under §8.2 with verified equivalent reference | 16.2a, 16.2c | Graphics/Fast/Fill, experiment and codegen inventory | wt | split (into 16.2d1, 16.2d2) |
| 16.2d1 | Compile raster spans and use coverage bounds to skip transparent mask work, with full prepared render equivalence | 16.2a, 16.2c | Tree/Fast/Spans.lean, S/P Correctness/SpanRender | wt | done (2026-12-22) |
| 16.2d2 | Measure span, grid and blend dispatch together under §8.2 before adoption | 16.2d1, 16.4i, 16.3b | raster experiment, substitutions, codegen inventory | solo | done (2026-12-22) |
| 16.8 | Shaping and paragraph caches; P-3 | 15.6 | `Text/Fast/ShapeCache.lean`, S/P `Correctness/TextCaches` | wt | split (into 16.8a, 16.8b, 16.8c) |
| 16.8a | Bounded shaping cache with P-3 lookup and invalidation proofs | 15.6 | Text/Fast/ShapeCache.lean, S/P Correctness/TextCaches | wt | done (2026-12-21) |
| 16.8b | Bounded paragraph cache with coherent wrapping, style and font invalidation | 16.8a | Text/Fast/ParagraphCache.lean, S/P Correctness/ParagraphCache | wt | done (2026-12-21) |
| 16.8c | Profile and evaluate cache integration on S5 and all control scenes under §8.2 | 16.8b | Text/Fast and pipeline wiring, experiment record | wt | split (into 16.8c1, 16.8c2) |
| 16.8c1 | Integrate the coherent text cache in a candidate real layout or editing pipeline with equality proof | 16.8b | Text/Fast/CachedLayout.lean, S/P Correctness/CachedLayout | wt | done (2026-12-22) |
| 16.8c2 | Profile the cache candidate and compare S5 and controls under §8.2 | 16.8c1 | text experiment, substitutions and codegen inventory | solo | done (2026-12-22) |
| 16.5 | Paint kernels: gradient tables, analytic rounded rectangles and borders | 16.2d2 | `Graphics/Fast/Paint.lean`, S/P `Correctness/FastPaint` | wt | split (into 16.5a, 16.5b, 16.5c, 16.5d) |
| 16.5a | Quantized gradient lookup tables with exact fallback for arbitrary stops and parameters | 16.2d2 | Graphics/Fast/Paint.lean, S/P Correctness/FastPaint | wt | done (2026-12-22) |
| 16.5b | Compute analytic rounded rectangle coverage with exact reference agreement on a supported class and fallback | 16.2d2 | Graphics/Fast/Rounded.lean, S/P Correctness/FastRounded | new | done (2026-12-22) |
| 16.5c | Combine outer and inner rounded coverage into exact border masks including degenerate cases | 16.5b | Graphics/Fast/Border.lean, S/P Correctness/FastBorder | new | done (2026-12-22) |
| 16.5d | Measure combined paint substitutions under §8.2 | 16.5a, 16.5c | paint experiment, call sites and codegen manifest | solo | done (2026-12-22) |
| 16.6 | Glyph coverage cache and atlas packing; P-3, P-6, R-9 | 16.2d2 | `Text/Fast/GlyphCache.lean`, `Text/Fast/Atlas.lean`, S/P `Correctness/GlyphCache` | wt | split (into 16.6a, 16.6b, 16.6c, 16.6d) |
| 16.6a | Bounded glyph coverage cache keyed by outline, size, position and subpixel phase with P-3 and R-9 | 16.2d2 | Text/Fast/GlyphCache.lean, S/P Correctness/GlyphCache | wt | done (2026-12-22) |
| 16.6b | Pack coverage masks in a bounded atlas with P-6 containment and disjointness | 16.2d2 | Text/Fast/Atlas.lean, S/P Correctness/Atlas | wt | done (2026-12-22) |
| 16.6c | Integrate cached atlas glyphs in a verified render path with exact mask reads | 16.6a, 16.6b | Text/Fast/AtlasRender.lean, S/P Correctness/AtlasRender | wt | split (into 16.6c1, 16.6c2) |
| 16.6c1 | Prove reads of inserted glyphs and preservation of older atlas regions on pack | 16.6b | Text/Fast/AtlasRead.lean, S/P Correctness/AtlasRead | wt | done (2026-12-22) |
| 16.6c2 | Render glyph runs from the coherent packed cache with reference equality | 16.6c1, 16.6a | Text/Fast/AtlasRender.lean, S/P Correctness/AtlasRender | new | done (2026-12-22) |
| 16.6d | Evaluate atlas path under §8.2 | 16.6c2 | atlas experiment, call sites and codegen manifest | solo | done (2026-12-22) |
| 16.7 | Flattening and stroking fast paths (forward differencing, integers only) | 16.1 | `Graphics/Fast/Flatten.lean`, `Graphics/Fast/Stroke.lean`, S/P `Correctness/FastPath` | wt | split (into 16.7a, 16.7b, 16.7c) |
| 16.7a | Integer forward differencing for flattening with exact reference fallback | 16.1 | Graphics/Fast/Flatten.lean, S/P Correctness/FastFlatten | new | done (2026-12-22) |
| 16.7b | Integer stroke generation with full reference equality | 16.7a | Graphics/Fast/Stroke.lean, S/P Correctness/FastPath | new | done (2026-12-22) |
| 16.7c | Evaluate path kernels under §8.2 | 16.7b | path experiment, call sites and codegen manifest | solo | done (2026-12-22) |
| 16.9 | Table-driven inflate and PNG filters | 16.1 | `Graphics/Fast/Inflate.lean`, S/P `Correctness/FastInflate` | wt | split (into 16.9a, 16.9b, 16.9c) |
| 16.9a | Table-driven inflate with exact decoding and rejection semantics | 16.1 | Graphics/Fast/Inflate.lean, S/P Correctness/FastInflate | new | done (2026-12-22) |
| 16.9b | Table-driven PNG filtering with exact row equivalence | 16.1 | Graphics/Fast/Filters.lean, S/P Correctness/FastFilters | new | done (2026-12-22) |
| 16.9c | Evaluate PNG substitutions under §8.2 | 16.9a, 16.9b | PNG experiment, call sites and codegen manifest | solo | done (2026-12-22) |

Exit criterion checked: [x] 2026-12-22. scripts/gate.sh passed all 23 steps, 297 suites including byte-identical CPU goldens, 512 specs and 462 differential frames. Kernel proofs include span_render, fresh_spans, reuse_zoom, fast_filters_unfilter and the FastInflate probe. The adopted binary matches the measured candidate in docs/perf/experiments/png-16.9c.md. Ten paired rounds gave S1 12.983 ms vs 218.429 ms baseline and S3 0.881 ms. The earlier reuse-16.4p run also cleared both thresholds.

## Phase 17 — Incremental pipeline
Plan.md §8.4 (display list, render, scroll, animation, overdraw, layout, views, lists, input). Exit: P-1/P-3 theorems for every cache; 10⁵ random frames identical between the fast and the reference pipeline; S2, S4, S5, S7 meet their targets; idle work is zero.

| ID | Task | Needs | Owns | Par | Status |
|---|---|---|---|---|---|
| 17.1 | Retained display lists per node and incremental paint = full paint | 16.3c | `Tree/Fast/Paint.lean`, S/P `Correctness/IncrementalPaint` | wt | split (into 17.1a, 17.1b) |
| 17.1a | Coherent per-node retained display lists with invalidation on paint inputs (P-3) | 16.3c | Tree/Fast/Paint.lean, S/P Correctness/IncrementalPaint | new | done (2026-12-22) |
| 17.1b | Integrate retained node paints and prove full frame equality on tree edits | 17.1a | Tree/Fast/PaintFrame.lean, S/P Correctness/IncrementalPaintFrame | new | done (2026-12-22) |
| 17.2 | Damage-driven repaint and partial present in the runtime (R-4 used live) | 17.1b | `App/Fast/Frame.lean`, `Backend/X11/Present.lean`, S/P `Correctness/IncrementalFrame` | wt | split (into 17.2a, 17.2b, 17.2c) |
| 17.2a | Prove and implement damage repaint on reusable fronts with packed clears, premultiplied spans and fast full RGBA transfer preserving the existing output | 17.1b | App/Fast/Frame.lean, S/P Correctness/IncrementalFrame | new | done (2026-12-22) |
| 17.2b | Verify partial X11 presentation from live damage, including offsets, exposure and fallback | 17.1b | Backend/X11/Present.lean, S/P Correctness/PartialPresent | wt | done (2026-12-22) |
| 17.2c | Measure certified runtime damage dispatch and validate live partial presentation | 17.2a, 17.2b | App/Runtime.lean, damage experiment | solo | done (2026-12-22) |
| 17.2d | Restrict damage dispatch to large surfaces and evaluate with the scroll selector after S6 regression | 17.2c, 17.3d | App/Fast/Scroll.lean, runtime selector, combined experiment | solo | done (2026-12-22) |
| 17.2e | Bypass page detection for small surfaces and direct images, re-evaluate damage and scroll with the animation cache | 17.2d, 17.4b, 17.5a | App/Fast/{Surface,Frame,Scroll}.lean, App/Runtime.lean and experiment | solo | done (2026-12-22) |
| 17.2f | Preserve the cold settings path and confine occlusion checks to damage repaint. Re-evaluate integrated presentation | 17.2e | App/Fast/Frame.lean, App/Fast/Scroll.lean, App/Runtime.lean and experiment | solo | done (2026-12-22) |
| 17.2g | Integrate the new text work with retained layers, damage, scroll and occlusion, check every control | 17.2f, 17.10i, 17.10j, 17.10k | runtime and integrated trial | solo | done (2026-12-22) |
| 17.12 | Include S9 eight-voice processor usage in paired controls, profiles and performance checks, retaining legacy CSV support | 20.22b | scripts/bench.py, scripts/perf-gate.sh, scripts/profile_agg.py, scripts/test-bench.py, Tests/Bench/Audio.lean, apps/Bench.lean, docs/perf/protocol.md | wt | done (2026-12-22) |
| 17.13 | Include PR #20 nested clip damage at 7af41a6 on the phase branch, verify X11 and Wayland, compare S1–S9 | 17.12 | Graphics/Damage.lean, Tests/Graphics/Damage.lean, Tests/X11/Multi.lean, timing evidence | solo | done (2026-12-23) |
| 17.2h | Prove packed server pixel conversion for native 32-bit uploads including clipped BGRX | 17.2g | Graphics/Fast/Transfer.lean, S/P Correctness/PackedTransfer | wt | done (2026-12-22) |
| 17.2i | Reuse unchanged expanded scanlines with direct bulk copies from the old 3× front and exact fallbacks | 17.2g | Graphics/Fast/RowBlocks.lean, S/P Correctness/RowBlocks | wt | done (2026-12-22) |
| 17.2j | Repeat the integrated trial against merged sound and all nine workloads with optimized native uploads and 3× row blocks | 17.2h, 17.2i, 17.12, 17.13 | integrated trial and runtime wiring | solo | done (2026-12-23) |
| 17.3 | Tile grid and tile cache for scrolled content; whole-pixel scroll blit (R-7 translation) | 17.2a | `Graphics/Fast/Tiles.lean`, S/P `Correctness/Tiles` | wt | split (into 17.3a, 17.3b, 17.3c, 17.3d, 17.3e) |
| 17.3a | Bounded pixel tile grid with exact containment and coherent reads | 17.2a | Graphics/Fast/Tiles.lean, S/P Correctness/Tiles | new | done (2026-12-22) |
| 17.3b | Whole-pixel vertical scroll copy from a previous front with certified clipped replacement rows | 17.2a | Graphics/Fast/Scroll.lean, S/P Correctness/Scroll | new | done (2026-12-22) |
| 17.3c | Prove translation for clipped axis-aligned image lists and detect integral vertical shifts | 17.2a | Graphics/Fast/PageShift.lean, S/P Correctness/PageShift | new | done (2026-12-22) |
| 17.3d | Compose scroll and tile reuse with exact frame equality and a certified presentation choice | 17.3a, 17.3b, 17.3c | App/Fast/Scroll.lean, S/P Correctness/ScrollFrame | wt | done (2026-12-22) |
| 17.3e | Evaluate whole-pixel scroll and tile reuse on S4 and controls | 17.3d | scroll experiment and runtime wiring | solo | split (into 17.2d) |
| 17.5 | Occlusion culling in the live pipeline (R-5) | 17.2a | `Graphics/Fast/Occlusion.lean`, S/P `Correctness/Occlusion` | wt | split (into 17.5a, 17.2e) |
| 17.5a | Prove executable occlusion culling and a selector for live integration | 17.2a | Graphics/Fast/Occlusion.lean, Tree/Fast/Cull.lean, S/P Correctness/Occlusion | wt | done (2026-12-22) |
| 17.6 | Layout cache and relayout boundaries = full layout (L-5) | 15.6 | `Layout/Fast/Cache.lean`, S/P `Correctness/LayoutCache` | wt | split (into 17.6a, 17.6b) |
| 17.6a | Bounded layout cache coherent with full layout for identical inputs (L-5) | 15.6 | Layout/Fast/Cache.lean, S/P Correctness/LayoutCache | wt | done (2026-12-21) |
| 17.6b | Prove relayout boundaries preserve full layout and evaluate cache integration under §8.2 | 17.6a | Layout/Fast/Boundaries.lean, S/P Correctness/Relayout, experiment record | wt | split (into 17.6b1, 17.6b2) |
| 17.6b1 | Prove relayout boundaries preserve full layout with exact invalidation of children (L-5) | 17.6a | Layout/Fast/Boundaries.lean, S/P Correctness/Relayout | new | done (2026-12-22) |
| 17.6c | Connect retained layout and child caches to real measured layouts and certify repeated resize work | 17.6b1 | Layout/Fast/Session.lean, Tree/Fast/LayoutSession.lean, S/P Correctness/LayoutSession | wt | done (2026-12-23) |
| 17.6b2 | Integrate and evaluate the layout cache under §8.2 | 17.6c | layout experiment and call sites | solo | split (into 17.14) |
| 17.8 | Virtualised lists with work proportional to the visible rows (cost theorem) | 17.6b1 | `Widgets/Fast/Lazy.lean`, S/P `Stability/LazyWork` | wt | done (2026-12-22) |
| 17.10 | Incremental paragraph re-layout after edits | 16.8c2 | `Text/Fast/Relayout.lean`, S/P `Correctness/IncrementalText` | wt | split (into 17.10a, 17.10b, 17.10c, 17.10d) |
| 17.10a | Reuse completed hard lines before a changed suffix with exact paragraph layout equality for line-local edits | 16.8c2 | Text/Fast/Relayout.lean, Text/Break.lean and Text/Paragraph.lean (helper visibility), S/P Correctness/IncrementalText | wt | done (2026-12-22) |
| 17.10b | Incremental shaping across hard lines after an edit with exact fallback and P-3 proof | 16.8c2 | Text/Fast/Reshape.lean, Text/Shape.lean (helper visibility), S/P Correctness/IncrementalShape | wt | done (2026-12-22) |
| 17.10c | Integrate incremental shaping, layout and editor geometry with reference equality | 17.10a, 17.10b | Text/Fast/Editor.lean, Text/Fast/Reshape.lean (certified segmentation), S/P Correctness/IncrementalEditor | wt | done (2026-12-22) |
| 17.10e | Eliminate redundant editor reflow for selection under exact equivalence | 17.10c | Tree/Fast/Reflow.lean, Text/Fast/Editor.lean, S/P Correctness/EditorReflow | wt | done (2026-12-22) |
| 17.10f | Cache ASCII Unicode classification and segment common text with exact extended grapheme equality | 17.10c | Text/Fast/Grapheme.lean, Text/Unicode/Grapheme.lean, S/P Correctness/FastGrapheme | wt | done (2026-12-22) |
| 17.10g | Prove direct end insert and selection agreement with full TextBuffer.apply for certified append boundaries | 17.10c | Text/Fast/Insert.lean, S/P Correctness/AppendEdit | wt | done (2026-12-22) |
| 17.10h | Carry certified prepared geometry through editing and paint with exact routing and retained widget behavior | 17.10e | Tree/Node.lean, Widgets/TextEditor.lean, Widgets/Fast/Editor.lean, App/Route.lean, S/P Correctness/PreparedControl | wt | done (2026-12-22) |
| 17.10d | Evaluate incremental editor on the unchanged 10000-line input and controls | 17.10f, 17.10g, 17.10h | editor experiment and pipeline wiring | solo | done (2026-12-22) |
| 17.10i | Prove a fast scan for Unicode line boundaries in simple hard-line documents, with exact fallback | 17.10d | Text/Unicode/LineBreak.lean, Text/Fast/Boundaries.lean, S/P Correctness/FastBoundaries | wt | done (2026-12-22) |
| 17.10j | Fuse contextual marking and segment packing without constructing intermediate marked lists | 17.10d | Text/Break.lean, Text/Fast/Segments.lean, S/P Correctness/FastSegments | wt | done (2026-12-22) |
| 17.10k | Reduce initialization costs of the certified Unicode fast tables | 17.10d | Text/Fast/Grapheme.lean, S/P Correctness/PropertyStartup | wt | done (2026-12-22) |
| 17.7 | Incremental reconcile: dirty flags, memo fast path, keyed diff with minimal moves = full reconcile | 15.6 | `Tree/Fast/Reconcile.lean`, S/P `Correctness/IncrementalReconcile` | wt | split (into 17.7a, 17.7b, 17.7c) |
| 17.7a | Incremental dirty flags and memo hit agreement with full reconcile | 15.6 | Tree/Fast/Reconcile.lean, S/P Correctness/IncrementalReconcile | new | done (2026-12-22) |
| 17.7b | Minimal moves for keyed children with a proof of the lower bound | 17.7a | Tree/Fast/Moves.lean, S/P Correctness/KeyedMoves | wt | done (2026-12-22) |
| 17.7d | Combine declared view memoization, retained node paints and minimal moves in a certified update session | 17.7b | Tree/Fast/Update.lean, App/Fast/Update.lean, S/P Correctness/UpdateSession | wt | done (2026-12-23) |
| 17.7c | Integrate incremental reconcile and measure under §8.2 | 17.7d | reconcile experiment and runtime wiring | solo | split (into 17.14) |
| 17.4 | Layer cache for subtrees animating opacity or offset | 17.2a | `Graphics/Fast/Layers.lean`, S/P `Correctness/Layers` | wt | done (2026-12-22) |
| 17.4b | Prove stateful layer presentation with exact output, bounded retention and certified fallback | 17.4 | App/Fast/LayerFrame.lean, S/P Correctness/LayerFrame | wt | done (2026-12-22) |
| 17.9 | Pointer-motion coalescing (H-9) and incremental accessibility updates | 15.6 | `Event/Fast/Coalesce.lean`, `A11y/Fast/Diff.lean`, S/P `Correctness/Coalescing` | wt | split (into 17.9a, 17.9b, 17.9c) |
| 17.9a | Coalesce pointer motion with H-9 order and final position proofs | 15.6 | Event/Fast/Coalesce.lean, S/P Correctness/Coalescing | new | done (2026-12-22) |
| 17.9b | Incremental accessibility updates and agreement with full accessibility tree | 15.6 | A11y/Fast/Diff.lean, S/P Correctness/IncrementalA11y | new | done (2026-12-22) |
| 17.9d | Connect opt-in safe coalescing and incremental accessibility to live host dispatch and publication | 17.9a, 17.9b | App/Fast/Input.lean, App/Fast/Accessibility.lean, S/P Correctness/IncrementalInput | wt | done (2026-12-23) |
| 17.9c | Integrate and measure coalescing and accessibility updates | 17.9d | runtime dispatch, input experiment | solo | split (into 17.14) |
| 17.14 | Evaluate resize, keyed update and motion plus accessibility sessions under §8.2 with common native harness | 17.6c, 17.7d, 17.9d | App/Fast/Input.lean (delay fallback), Mac/Panels and Pasteboard (qualify Transfer), scripts/session-probe.lean, scripts/session-bench.py, experiment | solo | done (2026-12-23) |
| 17.11 | Compare 100000 random frames through the integrated fast and reference pipelines, run all phase benchmarks and verify idle | 17.2j, 17.4b, 17.5a, 17.14, 17.8, 17.10d | differential campaign, phase exit report | solo | done (2026-12-23) |

Exit criterion checked: [x] 2026-12-23. [Full measurements and proof coverage](docs/perf/phase17.md). 104468 differential frames, S2 4.27 ms, S4 7.31 ms, S5 7.24 ms, S7 12.44 ms. All ten idle samples had zero frames and wake-ups.

## Phase 18 — Data structures and memory
Plan.md §8.4 (tree, text buffer, regions, memory, start-up). Exit: P-2, P-5, P-6 are proved; resident memory stays within 1 MiB over 10⁴ frames of S3 and S6; S8 meets its target.

| ID | Task | Needs | Owns | Par | Status |
|---|---|---|---|---|---|
| 18.6 | Scratch-buffer reuse in raster and layout; steady-state memory measurement | 18.2a, 18.2b | `Graphics/Fast/Scratch.lean`, `scripts/mem-test.sh` | wt | split (18.6a–c) |
| 18.6a | Reuse scratch storage for raster operations with P-1 | 18.2a, 18.2b | `Graphics/Fast/Scratch.lean`, S/P `Correctness/Scratch` | wt | done (2026-12-23) |
| 18.6b | Reuse scratch storage for layout operations with P-1 | 18.2a, 18.2b | `Layout/Fast/Scratch.lean`, S/P `Correctness/LayoutScratch` | wt | done (2026-12-23) |
| 18.6c | Measure steady state RSS on S3 and S6 and verify S8 | 18.2a | `Tests/Bench/Images.lean`, `Tests/Bench/Motion.lean`, `scripts/mem-test.sh`, `scripts/mem-test.py`, `docs/perf/phase18-memory.md` | wt | done (2026-12-23) |
| 18.2 | In-place update audit across the pipeline, guided by the codegen guard and sharing tests; structure of arrays for hot node data | 18.1 | hot-path files named by the audit (split per layer) | wt | split (18.2a–c) |
| 18.2a | Audit in-place updates across the pipeline with generated C, codegen guard and sharing tests | 18.1 | `docs/perf/sharing.md`, `Tests/Core/Sharing.lean` | wt | done (2026-12-23) |
| 18.2b | Structure of arrays for hot tree data with P-2 and P-5 | 18.1 | `Tree/Fast/Columns.lean`, `Tree/Fast/Arena.lean`, S/P `Correctness/Columns` | wt | done (2026-12-23) |
| 18.2c | Release old model before accessible updates and enforce unique ownership on both paths | 18.2a | `App/Fast/Input.lean`, `App/Fast/Accessibility.lean`, `Tests/Core/Sharing.lean`, `docs/perf/sharing.md` | wt | done (2026-12-23) |
| 18.5 | Banded region representation refining the list of rectangles (P-2) | 15.6 | `Core/Fast/Region.lean`, S/P `Correctness/FastRegion` | wt | done (2026-12-23) |
| 18.3 | Rope or piece-table text buffer refining the reference buffer (P-2) | 17.10c | `Text/Fast/Rope.lean`, S/P `Correctness/Rope` | wt | done (2026-12-23) |
| 18.1 | Arena retained tree with generational ids; representation refinement P-2; handle safety P-5 | 17.7b | `Tree/Fast/Arena.lean`, S/P `Correctness/Arena` | wt | done (2026-12-23) |
| 18.4 | Interning of strings, atoms and styles with lawful equality | 15.6 | `Core/Intern.lean`, S/P `Correctness/Intern` | wt | done (2026-12-23) |
| 18.7 | Start-up: lazy font tables and icons (P-3), first-frame time | 15.6 | `Text/Fast/LazyFace.lean`, `Tree/Fast/LazyFonts.lean`, `Style/Fast/LazyIcon.lean`, S/P `Correctness/LazyFace` | wt | done (2026-12-23) |

Exit criterion checked: [x] 2026-12-23. P-2: arena_tree, arena_checked, columns_*, rope_*, fastRegion_*, intern_*. P-5: arena_handles, columns_handles. P-6: atlas_contained, atlas_disjoint. RSS spread over 10,000 frames: S3 0 bytes, S6 16,384 bytes (limit 1 MiB). S8 median 36.9 ms (limit 100 ms), 24.4 MiB, no idle work. [Measurements](docs/perf/phase18-memory.md).

## Phase 19 — Parallelism and presentation
Plan.md §8.4 (cores, present, experiments). Exit: P-4 is proved; shared-memory presentation and vsync pacing work on X11 with fallbacks; S1 at 3840×2160, S3 jitter and S6 meet their targets.

| ID | Task | Needs | Owns | Par | Status |
|---|---|---|---|---|---|
| 19.1 | Parallel tile rasterisation on `Task`s; P-4 | 17.3d | `Graphics/Fast/Parallel.lean`, S/P `Correctness/Parallel` | wt | done (2026-12-23) |
| 19.2 | MIT-SHM presentation (C shim for the shared segment, one copy), with the `PutImage` path kept as fallback | 17.2j | `Backend/X11/Shm.lean`, `c/lgtk_shm.c`, `Driver/Posix.lean` | wt | split (19.2a, 19.2b) |
| 19.2a | MIT-SHM building blocks: extension query, segment attach and detach, `ShmPutImage` and completion events in Lean with bounded decoding; C shim for the segment; pool of segments whose busy ones are never written; opt-in | 17.2j | `Backend/X11/Shm.lean`, `Backend/X11/Wire/Shm.lean`, S/P `Correctness/X11Shm`, `c/lgtk_shm.c`, `Driver/Shm.lean`, `lakefile.lean` (C target), `scripts/test-shm.sh` | wt | done (2026-12-23) |
| 19.2b | Shared-memory presentation in the X11 loops: choose it when the server offers it on the same host, one copy per damaged row, `PutImage` fallback at start and on any failure, exact readback on Xvfb with and without the extension | 19.2a | `Backend/X11/{Client,Loop,Multi,Host,Session,Sequence,Resources,Ids,Shm}.lean`, `Backend/X11/Wire/Reply.lean`, S/P `Correctness/X11ShmLoop`, `Driver/{Display,Run,Posix}.lean`, `scripts/x11-smoke.sh` | wt | done (2026-12-23) |
| 19.3 | Present extension: vsync-driven frame clock, pacing and jitter measurement (R-NES-8) | 19.2b | `Backend/X11/PresentExt.lean`, `App/Scheduler.lean`, `scripts/pacing-test.sh` | wt | split (19.3a, 19.3b) |
| 19.3a | Present extension building blocks: version query, event selection, `NotifyMSC`/`PresentPixmap` as needed and completion events in Lean with bounded decoding; a pure vsync frame clock that falls back to the timer; `scripts/pacing-test.sh` measuring today's pacing, with a breakdown of the S3 jitter; opt-in | 19.2b | `Backend/X11/PresentExt.lean`, `Backend/X11/Wire/Present*.lean`, `App/Fast/Vsync.lean`, S/P `Correctness/{X11PresentExt,Vsync}`, `scripts/pacing-test.sh`, `docs/perf/pacing.md` | wt | done (2026-12-23) |
| 19.3b | Vsync pacing in the X11 loops, off by default, with the timer fallback, judged by missed and doubled frames (docs/perf/pacing.md, "Wiring"); R-NES-8 | 19.3a, 19.8, 19.11 | `Backend/X11/{Client,Loop,Multi,Windows,Host}.lean`, `App/Scheduler.lean`, S/P `Correctness/VsyncLoop`, `docs/perf/pacing.md` | wt | done (2026-12-23) |
| 19.6 | Background work for `TiledCanvas`: priorities, cancellation, starvation freedom of the visible tiles | 19.1 | `Widgets/TiledCanvas.lean`, `App/Tasks.lean` | wt | done (2026-12-23) |
| 19.4 | Input latency: late pointer latching, coalescing tuning, measurement | 17.9c | `App/Fast/Latency.lean`, `scripts/latency-test.sh` | wt | done (2026-12-23) |
| 19.4b | Wire late latching into the X11 loop (docs/perf/latency.md, "Wiring for the X11 loop"), with a router lemma that a genuine move sets `pointer`, and the paired evaluation of Plan.md §8.1 and §8.2 before it becomes the default | 19.4, 19.3b | `Backend/X11/Multi.lean`, `App/Route.lean`, `App/Fast/Latency.lean`, S/P `Correctness/LatencyLoop`, `docs/perf/latency.md` | wt | done (2026-12-24) |
| 19.8 | Bug: after a focus change X11 drops hover, motion and wheel input until the pointer leaves the window and returns (first reported, wrongly, as ignored clicks). Fix, regression test for one and two windows | 19.2b | `Backend/X11/Translate.lean`, `App/Route.lean`, `Event/`, S/P `Correctness/RestingPointer`, `Backend/X11/{Multi,Windows}.lean`, `scripts/x11-windows.sh` | wt | done (2026-12-23) |
| 19.9 | Fast conversion to the window's own pixel format: in-place, closure-free `.bgrx`, `.xrgb` and `.bgra` twins of `Transfer.rectBytes` and `toServerRow` with `fast = ref`; benchmark variants of S1, S1.4k, S3, S4 and S6 in `.bgrx` beside the existing ones | 19.2b | `Graphics/Fast/Transfer.lean`, `Graphics/Fast/PixelFormat.lean`, `Tests/Bench/`, S/P `Correctness/TransferFast`, `docs/perf/protocol.md`, `docs/perf/experiments/` | wt | done (2026-12-23) |
| 19.10 | Closure-free masked row for solid paint in `Spans.stamp`, and a row loop for images, with `fast = ref`; paired evaluation | 19.9 | `Tree/Fast/Spans.lean`, `Graphics/Fast/{SolidRow,ImageRow}.lean`, S/P `Correctness/SpansRow`, `docs/perf/experiments/` | wt | done (2026-12-23) |
| 19.11 | Keep the asked frame rate with the ordinary timer: waits finer than a millisecond and frame anchors on a grid, so that late wake-ups do not add up (Lantern Bay asks for 60.1 frames/s and gets 55.6 to 57.0); A-4, A-5, V-9 still hold | 19.3a | `App/Scheduler.lean`, `App/Runtime.lean`, `App/Host.lean`, `Backend/X11/{Loop,Host}.lean`, `Driver/Posix.lean`, `c/lgtk_posix.c`, `c/macos/lgtk_posix.c`, S/P `Correctness/Cadence`, `docs/perf/pacing.md` | wt | done (2026-12-23) |
| 19.12 | Less `Rat` normalisation on the way from a path to its edges (`lean_nat_gcd` is on the stack in 49.6 % of S1 and 57.4 % of S6 samples): find the callers, integer twins with `fast = ref`; paired evaluation | 19.7 | `Graphics/Fast/{PathInt,PathIntRect}.lean`, `Graphics/Stroke.lean`, S/P `Correctness/PathInt`, `docs/perf/experiments/` | wt | done (2026-12-23) |
| 19.13 | Less `Rat` in layout: `Scale.edge`, `Len.toRat` and `roundHalf` are about 13 % of S6 after 19.12; also why the first S6 publication converts 7,200 paths for 50 inputs | 19.12 | `Core/Fast/EdgeInt.lean`, `Layout/{Snap,TextLeaf}.lean`, `Graphics/Fast/Layers.lean`, S/P `Correctness/EdgeInt`, `docs/perf/experiments/` | wt | done (2026-12-23) |
| 19.14 | Give the opt-in renderers the closure-free rows too: `Parallel.stamp`, `Scratch.stamp` (its reused buffer can be larger than the mask, so `SolidRow.rows` must first accept a buffer), and `Layers.composite` | 19.10 | `Graphics/Fast/{Parallel,Scratch,Layers,SolidRow}.lean`, S/P `Correctness/SpansRowReuse` | wt | done (2026-12-23) |
| 19.15 | Font outlines without `Rat` normalisation: `midPt` makes 76 % of the gcd calls left in S1 (docs/perf/experiments/layout-19.13.md); S1 is at 7.3 ms against a target of 6 ms, so also profile what else is left in S1 | 19.12, 19.13 | `Text/Font/Outline.lean`, S/P `Correctness/OutlineInt`, `docs/perf/experiments/outline-19.15.*` | wt | done (2026-12-23) |
| 19.16 | Small arrays in the path filler (39 % of an S1 frame is sorting, docs/perf/experiments/outline-19.15.md): dense coverage changes for narrow masks, crossings sorted without a merge sort when tiny, mask bytes stored in place | 19.15 | `Graphics/Fast/{Fill,Scratch,DenseRow,SmallSort}.lean`, S/P `Correctness/FillSmall`, `docs/perf/experiments/fill-19.16.*` | wt | done (2026-12-24) |
| 19.5 | macOS zero-copy layer contents; Wayland buffer pool with damage | 17.2j | `c/macos/lgtk_appkit.m`, `Backend/Wayland/Shm.lean` | wt | split (19.5a, 19.5b) |
| 19.5a | Wayland buffer pool with damage: reuse released buffers, bring an older buffer up to date by copying only the damage it missed, and attach exact damage | 17.2j | `Backend/Wayland/Shm.lean`, `Backend/Wayland/Presentation.lean`, S/P `Correctness/WaylandPool` | wt | done (2026-12-23) |
| 19.5b | macOS zero-copy layer contents, checked by the macOS CI job | 17.2j | `c/macos/lgtk_appkit.m`, `c/macos/lgtk_appkit_lean.c`, `Backend/Mac/`, `Driver/Mac.lean` | wt | done (2026-12-23) |
| 19.7 | Experiments behind a Decisions entry: GPU compositing of cached layers; native SIMD kernels. Record verdicts; nothing enters the default build | 19.1 | `docs/perf/experiments/` | wt | done (2026-12-23) |

Exit criterion checked: [ ]

## Phase 20 — Sound
Plan.md §4.15, §5.10; design and evidence in `docs/sound-plan.md` (sections 4–9). Branch cut from `main`, not stacked (Decisions, 2026-12-22). Requirements in scope: R-NES-7. Exit: M-1…M-8 and M-10 are proved and listed in `specs.csv`, and M-9 holds by its closed types and the capability scan; `scripts/test-audio.sh` plays a known pattern through a private PulseAudio pipe sink and reads back exactly those bytes, and passes against pipewire-pulse where it is installed; 10⁵ mutated server streams and 10⁵ mutated WAV files cause no crash and no allocation beyond the limit; Lantern Bay plays 60 s at 60.0988 Hz on the private server with no underrun after the first second at the default latency, or the default is amended by a Decisions entry with the measurement; with no stream open the worker makes 0 wake-ups in 5 s; with no sound server the demo runs silently and reports why; the macOS job passes the offline-render comparison; the conformance suite (M-11) passes on every available path.

| ID | Task | Needs | Owns | Par | Status |
|---|---|---|---|---|---|
| 20.1 | New layer and limits: `Audio` in `LAYER_RANK` with fixtures; `Limits` gains `audioRate`, `audioQueue`, `audioWrite`, `audioReply`, `audioClip`, `audioStreams`, `audioVoices` with their `LimitKind`s and well-formedness; layout line in CLAUDE.md | — | `scripts/hygiene.py`, `scripts/hygiene-fixtures/layer-audio-*`, `Core/Limits.lean`, `CLAUDE.md` | solo | done (2026-12-22) |
| 20.2 | `SampleFormat`, `Channels`, `Spec` with a checked constructor; frame, byte and duration arithmetic with a carried remainder; M-1 | 20.1 | `Audio/Format.lean`, `Audio/Time.lean`, S/P `Correctness/AudioFormat` | new | done (2026-12-22) |
| 20.3 | PCM buffers of whole frames; sample decode and encode; format and channel conversion; M-1 round trips | 20.2 | `Audio/Pcm.lean`, `Audio/Convert.lean`, S/P `Correctness/Pcm` | new | done (2026-12-22) |
| 20.4 | Gain in 1/65536 units, fades, saturating mix; M-2 | 20.3 | `Audio/Gain.lean`, `Audio/Mix.lean`, S/P `Correctness/AudioMix` | new | done (2026-12-22) |
| 20.5 | Streaming resampler for a rational ratio: box average down, linear interpolation up; M-3 | 20.3 | `Audio/Resample.lean`, S/P `Correctness/Resample` | new | done (2026-12-22) |
| 20.6 | WAV decoder for untrusted bytes and canonical encoder; M-4 | 20.3 | `Audio/Wav.lean`, S/P `Stability/Wav` | new | done (2026-12-22) |
| 20.7 | Bounded frame queue with the three overflow policies, counters and silence on underrun; M-5 | 20.3 | `Audio/Queue.lean`, S/P `Stability/AudioQueue` | new | done (2026-12-22) |
| 20.8 | `Request`, `Status`, `StreamConfig`; the stream machine (queue, gain, conversion, device demand in credit and callback styles); a session of at most `Lim.audioStreams` streams; M-5, M-8 (pure), M-10 | 20.4, 20.7 | `Audio/Request.lean`, `Audio/Stream.lean`, `Audio/Session.lean`, S/P `Correctness/AudioDelivery` | new | split (into 20.8a, 20.8b) |
| 20.8a | `Request`, `Status`, `StreamConfig`; the stream machine: queue, gain, conversion to the device format, device demand in credit and callback styles, pause, flush, drain; M-5 and M-8 for the pure path | 20.4, 20.7 | `Audio/Request.lean`, `Audio/Stream.lean`, S/P `Correctness/AudioDelivery` | new | done (2026-12-22) |
| 20.8b | The session: at most `Lim.audioStreams` streams, requests to statuses, what a device has to do next; M-10 for the pure path | 20.8a | `Audio/Session.lean`, S/P `Stability/AudioSession` | new | done (2026-12-22) |
| 20.9 | Null device (clocked) and capture device; `Test.Audio.run`; golden WAV files; the request script of the conformance suite | 20.6, 20.8b | `Backend/Audio/Null.lean`, `Test/Audio.lean`, `Tests/golden/audio/` , S/P `Correctness/AudioDevices` | new | done (2026-12-22) |
| 20.10 | `docs/sound-protocol.md`; descriptor framing and tagged values; M-6 for both | 20.1 | `docs/sound-protocol.md`, `Backend/Pulse/Wire/Frame.lean`, `Backend/Pulse/Wire/Value.lean`, S/P `Stability/PulseFrame`, `Stability/PulseValue` | new | split (into 20.10a, 20.10b) |
| 20.10a | `docs/sound-protocol.md`: the facts of the native protocol at version 13 (descriptor, tagged values, the closed command set and its field orders, server messages), from the public headers and from observation, nothing ported; descriptor framing (the 20-byte descriptor, control and stream channels, incremental scan bounded by `Lim.audioReply`, encoder); M-6 for framing | 20.1 | `docs/sound-protocol.md`, `Backend/Pulse/Wire/Frame.lean`, S/P `Stability/PulseFrame` | new | done (2026-12-22) |
| 20.10b | Tagged values, written from `docs/sound-protocol.md`: the value kinds version 13 uses, total and bounded decoding, encoders, `decode (encode v) = v`; M-6 for values | 20.10a | `Backend/Pulse/Wire/Value.lean`, S/P `Stability/PulseValue` | new | done (2026-12-22) |
| 20.11 | The closed request type with encoders for version 13, its model decoder, and the server message decoder; M-6, M-9 | 20.10b | `Backend/Pulse/Wire/Request.lean`, `Backend/Pulse/Wire/RequestModel.lean`, `Backend/Pulse/Wire/Message.lean`, S/P `Stability/PulseCodec`, `Privacy/AudioFootprint` | new | split (into 20.11a, 20.11b) |
| 20.11a | The closed request type with encoders for version 13 and its model decoder; M-6 for requests, M-9 for the closed type | 20.10b | `Backend/Pulse/Wire/Request.lean`, `Backend/Pulse/Wire/RequestModel.lean`, S/P `Stability/PulseCodec`, `Privacy/AudioFootprint` | new | done (2026-12-22) |
| 20.11b | The server message decoder: replies by expected shape, errors, credit and stream events, anything else skipped; M-6 for server messages | 20.10b | `Backend/Pulse/Wire/Message.lean`, S/P `Stability/PulseMessage` | new | done (2026-12-22) |
| 20.12 | Server address and cookie as pure functions of environment values; handshake machine; tags and reply matching; M-7 (a) | 20.11a, 20.11b | `Backend/Pulse/Address.lean`, `Backend/Pulse/Client.lean`, S/P `Stability/PulseClient` | new | done (2026-12-22) |
| 20.13 | Playback stream over the client: creation, credit, chunked writes, cork, flush, drain, delete, latency, and the unsolicited messages; glue to `Audio.Stream`; M-7 (b)–(d), M-8 | 20.8b, 20.12 | `Backend/Pulse/Stream.lean`, S/P `Correctness/PulseStream` | new | done (2026-12-22) |
| 20.14 | Session loop over abstract operations: what to poll, deadlines, shutdown with a drain deadline, fallback to the null device with a recorded reason; scripted-operation tests; M-10 | 20.9, 20.13 | `Backend/Pulse/Loop.lean`, S/P `Stability/PulseLoop` | new | done (2026-12-22) |
| 20.15 | `scripts/with-pulse.sh` (private server; extraction fallback for the sandbox), the adversarial peer, the independent probe client moved from `docs/probes/sound/` | — | `scripts/with-pulse.sh`, `scripts/pulse-peer.py`, `scripts/pulse-probe.py` | wt | done (2026-12-22) |
| 20.16 | Linux driver: `lgtk_pair` in the shim, `Socket` pair and scoped connect, the session with its mutex and worker thread, bounded cookie read; capability-scan grants and a planted fixture for the audio driver | 20.14, 20.15 | `c/lgtk_posix_common.h`, `Driver/Posix.lean`, `Driver/Audio.lean`, `Tests/Backend/Posix.c`, `scripts/envscan.lean`, `scripts/envscan-fixtures/` | wt | done (2026-12-22) |
| 20.16b | Findings of the first runs on real servers: a prebuffer that does not underrun (half the latency) and still plays a sound shorter than it; no periodic wake-ups for an open, unfed stream on the silent device; a stream whose server grants no credit does not stay `playing` for ever | 20.16 | `Backend/Pulse/Stream.lean`, `Backend/Pulse/Loop.lean`, `Backend/Audio/Null.lean`, `Audio/Session.lean`, their S/P groups and tests | wt | done (2026-12-22) |
| 20.17 | `scripts/test-audio.sh` with the five end-to-end cases of `docs/sound-plan.md` section 9; gate and CI wiring (CI installs `pulseaudio`, `pipewire-pulse`, `wireplumber`) | 20.16 | `scripts/test-audio.sh`, `Tests/Driver/Audio.lean`, `scripts/gate.sh`, `.github/workflows/ci.yml` | wt | done (2026-12-22) |
| 20.18 | Fuzz targets `pulse` and `wav` with invariant checkers | 20.6, 20.14 | `Tests/Fuzz/Pulse.lean`, `Tests/Fuzz/Wav.lean`, `apps/Fuzz.lean` | wt | done (2026-12-22) |
| 20.19 | macOS: the AudioToolbox shim, the pure side, the driver entry, the portable ABI test, the offline-render test in CI, link arguments | 20.9 | `c/macos/lgtk_audio.c`, `c/macos/lgtk_audio.h`, `Backend/Audio/Mac.lean`, `Driver/MacAudio.lean`, `Tests/Backend/MacAudio.c`, `scripts/macos-lean.sh`, `scripts/test-macos-driver.sh`, `.github/workflows/ci.yml` | wt | split (into 20.19a, 20.19b) |
| 20.19a | macOS: the AudioToolbox shim, the pure side, the portable ABI test on Linux | 20.9 | `c/macos/lgtk_audio.c`, `c/macos/lgtk_audio.h`, `Backend/Audio/Mac.lean`, S/P `Correctness/MacAudio`, `Tests/Backend/MacAudio.c`, `Tests/Backend/MacAudio.lean`, `scripts/test-macos-driver.sh` | wt | done (2026-12-22) |
| 20.19b | macOS: the driver entry (the worker of 20.16 over the native commands), link arguments, the offline-render test in CI | 20.16, 20.19a | `c/macos/lgtk_audio_lean.c`, `Driver/MacAudio.lean`, `scripts/macos-lean.sh`, `scripts/macos-fixtures/`, `.github/workflows/ci.yml` | wt | done (2026-12-22) |
| 20.20 | App helpers; Lantern Bay plays through `Audio.Request` (signed 16-bit mono, 44 100 Hz); `demo-nes --mute`; §5.8 example; migration note; reviewed API additions (the additions list exists only on `phase-16-fast-kernels`: take `scripts/api-additions.py` and its `check-api.sh` change from there unchanged, and start `docs/api-additions.tsv` with the sound names only) | 20.16 | `App/Audio.lean`, `App/NesShell.lean`, `apps/NesShellDemo.lean`, `Tests/Apps/NesShell.lean`, `Tests/Api/PlanExamples.lean`, `docs/migration/nes-lean.md`, `docs/api-0.9.md`, `scripts/check-api.sh`, `scripts/api-additions.py`, `docs/api-additions.tsv` | wt | done (2026-12-22) |
| 20.21 | Clips and a bounded voice pool (play, stop, loop, per-voice gain and rate); a sound-board demo with tones synthesised in Lean, so no new asset is pinned | 20.5, 20.6, 20.8a | `Audio/Clip.lean`, `Audio/Voices.lean`, S/P `Correctness/Voices`, `apps/DemoSound.lean`, `lakefile.lean` | wt | split (into 20.21a, 20.21b) |
| 20.21a | Clips and a bounded voice pool (play, stop, loop, per-voice gain and rate) | 20.5, 20.6, 20.8a | `Audio/Clip.lean`, `Audio/Voices.lean`, S/P `Correctness/Voices` | new | done (2026-12-22) |
| 20.21b | A sound-board demo with tones synthesised in Lean, so no new asset is pinned | 20.16, 20.21a | `apps/DemoSound.lean`, `lakefile.lean` | wt | done (2026-12-22) |
| 20.22 | Fast kernels beside the references (in-place convert, gain, mix, resample) with P-1 and `@[csimp]`; bench scene S9; experiment record under §8.2 | 20.4, 20.5 | `Audio/Fast/`, S/P `Correctness/FastAudio`, `Tests/Bench/Audio.lean`, `scripts/codegen-hot.txt`, `docs/perf/experiments/audio.md` | wt | split (into 20.22a, 20.22b) |
| 20.22a | Fast kernels beside the references (convert, gain, fade, mix, resample) with P-1 and `@[csimp]` | 20.4, 20.5 | `Audio/Fast/`, S/P `Correctness/FastAudio` | new | done (2026-12-22) |
| 20.22b | The stream and voice paths import the fast kernels; bench scene S9; hot-function list; experiment record under §8.2 | 20.22a, 20.8a, 20.21a | `Tests/Bench/Audio.lean`, `scripts/codegen-hot.txt`, `docs/perf/experiments/audio.md`, imports in `Audio/Stream.lean` and `Audio/Voices.lean` | wt | done (2026-12-22) |
| 20.23 | Pacing measurement: 60 s of Lantern Bay on the private server; underruns, queue depth, wake-ups; defaults for `latency` and `maxQueue` confirmed or amended by a Decisions entry | 20.16b, 20.20 | `scripts/audio-pacing.sh`, `docs/perf/audio-pacing.md` | wt | done (2026-12-22) |
| 20.24 | `docs/sound.md` (architecture, platform matrix, testing, troubleshooting); M rows in `docs/safety.md`; `specs.csv`; exit criterion | 20.17, 20.18, 20.19b, 20.20, 20.21b, 20.22b, 20.23 | `docs/sound.md`, `docs/safety.md` | solo | done (2026-12-22) |

Tasks 20.17 and 20.19 both change `.github/workflows/ci.yml`: run them in different waves.

Exit criterion checked: [x] 2026-12-22, evidence below.

| Criterion | Evidence (2026-12-22) |
|---|---|
| M-1…M-8 and M-10 proved and listed | every primary sound statement is in `specs.csv`; `check-specs.sh`: 718 checked, 0 errors |
| M-9 by closed types and the capability scan | `pulse_closed_commands`, `pulse_create_plain_playback`; `check-hygiene.sh` OK |
| Known pattern through a private pipe sink, exact bytes | `scripts/test-audio.sh`: 14 of 14 jobs on PulseAudio 17.0 and PipeWire 1.4.2, here and in CI |
| 10⁵ mutated streams and 10⁵ mutated WAV files | `fuzz pulse 100000` and `fuzz wav 100000`: no failure |
| Lantern Bay, 60 s, default latency | no underrun on either server on an undisturbed machine; over all runs of 60 s or more, none in 14 of 16 on PulseAudio and 14 of 14 on PipeWire. The two others ran beside other work on the machine |
| 0 wake-ups in 5 s without a stream | `test-audio.sh`, jobs `quiet`, both servers |
| No sound server: silent, with the reason | `demo-nes` and `demo-sound`: "local connect (error code: 2)", exit 0 |
| macOS offline render | CI on macOS 15.8.3: byte-exact in four formats |
| Conformance (M-11) on every path | suites (null, capture, macOS machine) and `test-audio.sh` (real servers, peer) |

## Phase 21 — Release 1.0
Plan.md §4.13, §4.14, §9. Exit: fuzz campaigns run clean for 24 CPU-hours; shims pass ASan/UBSan; every property of section 4 is proved or listed as deferred with a reason in `docs/safety.md`; the final benchmark report is written; `v1.0.0-rc1` is tagged.

| ID | Task | Needs | Owns | Par | Status |
|---|---|---|---|---|---|
| 21.1 | Fuzz campaigns (fonts, PNG, events, X11, D-Bus, Wayland and sound-server streams, WAV files) with a kept corpus; fix findings | 19.6, 20.18 | `Tests/Fuzz/`, `Tests/fuzz-corpus/` | wt | doing (2026-12-24) |
| 21.2 | Sanitiser builds of every C shim, including `c/macos/lgtk_audio.c`; review against the line budgets of Plan.md §3.4 | 19.5, 20.19b | `scripts/sanitize.sh`, `.github/workflows/ci.yml` | wt | doing (2026-12-24) |
| 21.3 | Property audit: each ID of Plan.md §4 mapped to its theorem or to a deferred entry; `docs/safety.md` final; `specs.csv` final | 21.1 | `docs/safety.md`, `docs/property-map.md` | solo | todo |
| 21.4 | API documentation from docstrings, tutorial, gallery screenshots | 14.10a, 14.10b, 14.10c, 14.10d | `docs/api/`, `docs/tutorial.md`, `scripts/gen-api-docs.py` | wt | doing (2026-12-24) |
| 21.5 | Final benchmark report against the targets | 19.4 | `docs/perf/final.md` | wt | todo |
| 21.6 | Versioning, changelog, release tag `v1.0.0-rc1`; migration checklists re-checked against the heads of safe-pdf and nes-lean | 21.3, 21.4, 21.5 | `CHANGELOG.md`, `docs/migration/` | solo | todo |

Exit criterion checked: [ ]

---

## Gotchas (append-only; read before every wave, pasted into every brief)

Seeded on 2026-12-12 from the planning session's probes and from the surveys of safe-pdf and nes-lean.

* **Displays.** `DISPLAY=:99` in this sandbox is a stale socket. Start a private server (`scripts/with-xvfb.sh`, or `env -u DISPLAY xvfb-run -a …`). Xvfb here offers BIG-REQUESTS, MIT-SHM, Present, XFIXES, XInputExtension, XKEYBOARD, RANDR, RENDER, XTEST; it does not listen on TCP.
* **No Unix sockets in Lean's library.** `Std.Async` has TCP and UDP only; the X11 connection needs the C shim of task 7.9.
* **View DSL (verified in `docs/probes/ViewDsl.lean`).** (a) Declare block parameters as `ViewM μ PUnit`, not `View μ`: the `do` elaborator reads `View X` as the monad `View` applied to `X` and fails with "failed to synthesize Pure View". (b) A bare block needs `Group do …`. (c) A postfix `|>.modifier` after an unparenthesised `do` block attaches to the block's last statement: parenthesise the container. (d) The block must be the first positional parameter so named arguments can precede it (`VStack (spacing := 12) do`). (e) A coercion from a data type to a builder does not work: handler lambdas fail to elaborate because the message type is still unknown; make every view function return the builder type.
* **`Name.components`** needs `import Lean`.
* **`decide` on `Rat` equalities gets stuck** (well-founded `Nat.gcd`); use `grind` or `simp` with the `Rat` lemmas.
* **`bv_decide` adds an axiom** (`…_native.bv_decide.ax_…`); `native_decide` likewise. Neither is allowed under `Proofs`. `omega`, `grind` and `decide` add none.
* **Mathlib-only tactics do not exist here:** no `split_ifs`, `conv_lhs`, `norm_num`, `linarith`, `ring`. Use `by_cases` + `simp [h]`, `omega`, `grind`.
* **In-place updates.** Any later use of a field of the old state, even in another match arm, makes the compiler `inc` it before the call, so the `ByteArray` is shared and every write copies it. Return the buffer from the step in every outcome and bind projections before a call that consumes the structure. Check with `set_option trace.compiler.ir.result true` (look for `inc` before the call) or `dbgTraceIfShared`.
* **Boxing.** `ByteArray.mk (Array.replicate n v)` and `ByteArray.data` box every byte (8 bytes each). Pre-size with `ByteArray.emptyWithCapacity` and push, or use a fill loop. Keep `.data.toList` to specifications.
* **Big numbers.** Compiled `Nat <<<` and `Nat ^` go through GMP even for small values; multiply by constants or use a table. A `Nat`/`Int` literal ≥ 2³² inside a function body is re-parsed from a string on every call; keep such constants in closed top-level terms.
* **Deep recursion crashes.** Per-element non-tail recursion over a payload overflows the stack near 64 Mi elements; use folds or tail calls (`Core/Fold.lean`).
* **`@[export]` and `extern`.** Lean 4.36 `@[export]` rejects `@&` parameters; exports consume their arguments. `Bool` crosses as `uint8_t`, `Int64` as `uint64_t`; scalars inside a `Prod` are boxed; `IO` exports return `lean_io_result_*`.
* **Linking.** `extern_lib` links its object into every executable; attach C objects with `moreLinkObjs` instead. Lean's linker does not search system library directories, which is one reason the Linux backend links no system library.
* **Executables and modules.** A module must not be both a library module and an executable root; roots live in `apps/`.
* **`main` and threads.** Lean runs `main` on a separate thread; profile all threads. Returning from `main` joins every dedicated task; a path that can leave a task running must end with `IO.Process.exit`.
* **Profiling.** `perf` is broken in this sandbox; sample with `gdb -p PID -batch -ex "thread apply all bt 12"` in a loop and aggregate.
* **Lean MCP in the sandbox.** `lean_loogle`, `lean_leansearch`, `lean_leanfinder` are blocked; use `lean_local_search` and `exact?` through `lean_multi_attempt`. Pass absolute paths; in a worktree they must point inside it.
* **Network.** Egress is limited to GitHub, the Lean release host and the Debian mirrors. Pinned assets must come from GitHub; verify by SHA-256.
* **Ported code.** safe-pdf's geometry, fill, stroke, inflate and TrueType modules use its own `Fixed` (10⁻⁶ decimal) at the content stage and 1/256-pixel `Int` at the device stage; keep the device stage, replace the content stage by `Len`/`Rat`.
* **Module docs come after imports.** A `/-! -/` block before `import` fails with "invalid 'import' command, it must be used in the beginning of the file"; write `import …` first, then the module doc.
* **Docs mention banned words.** `docs/*.md` and comments talk about `sorry`, `partial` etc.; the hygiene guard must scan only `.lean` code under the source trees, with comments and strings stripped.
* **Lean MCP not available to subagents yet.** The `lean-lsp` server is unapproved on this machine (Blocked 7), so every wave-2 agent fell back to `lake env lean`; say so in briefs.
* **Single-file check of a file whose imports are new and unbuilt:** compile each new import with `lake env lean -o $S/<Mod>.olean -i $S/<Mod>.ilean <file>` into a scratch dir `$S`, copy the already-built `.olean`/`.ilean` files of the same package (e.g. `.lake/build/lib/lean/LeanGtk/Core/*`, `Tests/Kit/Suite.*`) into `$S` too (Lean resolves a package from the first `LEAN_PATH` entry holding its directory), then `lake env bash -c "LEAN_PATH=$S:\$LEAN_PATH lean <file>"`. Nothing is written to `.lake/`.
* **Lean 4.36 API.** `dif_pos`/`dif_neg` are deprecated: use `dite_eq_left_of_eq_true (eq_true h)` and `dite_eq_right_iff.mpr`. `String.trim` does not exist (`s.toNat?` works directly). `List.drop_eq_getElem_cons` may rewrite the wrong `drop`: pass `(i := i)`.
* **`termination_by` functions are irreducible to `decide`.** Rewrite with the `*_eq_list_foldl` lemma first. Proof recipe for such loops: induct on `n` in `∀ n i acc, size - i = n → …`, unfolding with `rw [loop]`.
* **`let rec` with `termination_by`** referring to an outer `let` variable fails with "Unknown identifier"; use a top-level function.
* **Fold lemma names (Core/Fold.lean):** `Fold.range_eq_list_foldl`, `Fold.range_induction`, `Fold.array_eq_foldl`, `Fold.array_induction`, `Fold.bytes_eq_list_foldl`, `Fold.bytes_induction`. Core lemmas: `Array.getElem_toList`, `ByteArray.getElem_eq_getElem_data`, `List.range'_succ`, `Array.foldl_toList`; `b.data.size = b.size` is `rfl`; `(Nat.lt_min.mp h).1`.
* **`decide` on a big conjunction** (18 `Limits` fields up to 6·10¹⁰) is fast and axiom-free; build the instance with `by unfold WellFormed; infer_instance`.
* **Spec naming (docs/specs-howto.md):** spec `LeanGtk.Spec.<name>` in `LeanGtk/Spec/<Cat>/<Group>.lean`, proof `theorem LeanGtk.Proofs.<name>` in the mirrored Proofs file; `LeanGtk.Spec.Parts.*` holds helper propositions exempt from the one-proof rule. `scripts/check-specs.sh` needs a fresh `lake build` (it runs `lake build --no-build` to refuse stale oleans).
* **Axioms from scripts:** `Lean.collectAxioms` works with a local `instance : MonadEnv (StateM Environment)`; `exportedAxiomsExt` is not visible. `Lean.findSimpleDocString? env n` reads docstrings of imported modules.
* **Hygiene fixtures** live under `scripts/hygiene-fixtures/`; only top-level `scripts/*.lean` is scanned. Each fixture's `EXPECT` requires `hygiene: 1 violation(s)`. Bans include `admit`, `unsafe\w*`, `decide (config := { native := true })`, `ofReduceBool`.
* **Golden files:** a missing golden FAILS unless `LGTK_GOLDEN_UPDATE=1` (exactly "1"); update mode writes it and passes with a notice. Property tests honour `LGTK_SEED`; a failure prints a rerun hint.
* **Xvfb:** `xvfb-run -a` picks a free display (e.g. `:101`); `scripts/with-xvfb.sh` unsets `DISPLAY` first.
* **`Rat` is in core** (`Init/Data/Rat`). Lemmas: `Rat.floor_monotone`, `Rat.floor_le`, `Rat.lt_floor_add_one`, `Rat.le_floor_iff`, `Rat.floor_lt_iff`, `Rat.floor_add_intCast`, `Rat.intCast_add/sub/neg/mul/inj`, `Rat.intCast_le_intCast`, `Rat.natCast_le_natCast`, `Rat.natCast_add/mul`, `Rat.mul_le_mul_of_nonneg_right`. After `push_cast`, `grind` closes linear `Rat` goals with division by numerals, and proves `(12.5 : Rat) = 25/2` where `simp [Rat.ofScientific_def]` does not.
* **Rounding helpers already proved:** `LeanGtk.roundHalf` (Core/Len.lean, ⌊q+½⌋), `snap` (Core/Scale.lean), `roundQ` and `div255`/`div255Fast` (Core/Color, Graphics/Composite). Device subpixel unit is 1/256 px (`subpxPerPx`). Reuse them; do not add another rounding function.
* **`opaque` is a keyword**; it cannot name a def (`Rgba.opaque` fails to parse).
* **UInt arithmetic proofs:** `UInt8.toNat_ofNat'` is the simp lemma for `(UInt8.ofNat n).toNat = n % 256`. Shift amounts on `UInt32` need `(8 : UInt32)`. For `omega` with `% 2^32`: `simp only [UInt32.toNat_shiftRight, UInt32.toNat_add, UInt32.reduceToNat]`, `Nat.shiftRight_eq_div_pow`, `simp only [Nat.reducePow, Nat.reduceMod]`, `rw [Nat.mod_eq_of_lt (a := …) (by omega)]`, then `omega`. Round trips: `apply UInt16.toNat.inj` then simp with `toNat_ofNat'`, `toNat_toUInt8`, `toNat_shiftRight`, `Nat.shiftRight_eq_div_pow`, then `omega`; `x.toUInt16.toInt16 = x` is `rfl`.
* **`if_pos`/`if_neg`/`if_false` are deprecated** in 4.36 like `dif_*`; use `simp [h]` or `ite_false`.
* **`omega` treats `w.size` and `w.bytes.size` as unrelated**; add `have : w.size = w.bytes.size := rfl`. After `push` chains add `Nat.add_assoc` to `simp`. ByteArray push indexing: `simp only [getElem?_def, ByteArray.size_push, ByteArray.getElem_eq_getElem_data]`, then `Array.getElem_push`.
* **Byte decoding (Core/Bytes):** every read goes through `Reader.take`; reads return `Result (α × Reader)` = `Decoder α := StateT Reader Result α`; errors are `Error.malformed source absOffset msg`; `align` counts from offset 0 of the buffer. Round-trip lemmas `<read>_write` (needs `(w.<op> x).Extends r.bytes`) and `<read>_ofBytesAt`.
* **`Except` has no `BEq`**; tests comparing `Result` values need a local instance.
* **Nested inductives:** `deriving DecidableEq` fails; write it by hand (compare a tag first with `if ht : a.tag = b.tag`, then match same-constructor cases). `ByteArray` has no `Repr`: use a file-local `@[instance_reducible] private def` + `attribute [local instance]`.
* **Deriving handlers:** `mkIdent (declName ++ `foo)` inside a namespace doubles the namespace; prefix `` `_root_ ``. Struct-instance quotation: `{ $[$fieldIds:ident := $locals:term],* }`. `deriving Storable` exists (Core/StorableDerive.lean) for structures and fieldless enumerations.
* **A structure with proof fields** gets a clean `@[ext]` over data fields; write `DecidableEq` from the field equalities (`Rgba`).
* **Environment scan (scripts/envscan.lean)** checks every constant of a verified-tree module, including generated ones: a derived `Repr` on a nested inductive compiles to a `partial` `repr` and is rejected (write it structurally, as `Value.toText`); `initialize` and elaborator code (`CommandElabM`) count as `IO` — meta code goes in `LeanGtk/Dev/`. Allowed generated twins: `f._unsafe_rec` of a safe `f`, `T.ctorIdx._impl`.
* **`native_decide` in 4.36** adds a per-use axiom `<thm>._native.native_decide.ax_1_1`, not `Lean.ofReduceBool`. Scripts must spell `sorryAx` as `.mkSimple "sorryAx"` (the source scan bans the identifier).
* **Lake freshness:** `lake build --no-build LeanGtk Tests` fails because `Tests.Scenes` is never built; check `+<Module>` targets. A rebuild is triggered by a content hash change, not by `touch`.
* **Geometry (Core/Geom.lean, Region.lean)** is generic over `Coord α` (order-, min/max-, ±-preserving injection into `Int`, with `ofKey`): `Point/Size/Rect/Insets/Region` over `Len`, `IPoint/ISize/IRect/IInsets/IRegion` over `Int` (device). Rects are half-open, stored by corners; every empty rect normalises to `GRect.empty`; `∩`/`∪` (hull, ignores an empty operand) return normal form; `translate`/`inset`/`ofOriginSize` do not normalise. Regions are lists (`∪` append, `∩` pairwise, `\` via `GRect.sub` into ≤ 4 pieces). Proof tactic macro: `coord_omega α`.
* **Generic simp lemmas over a class can loop** once an `Int` instance exists (`Coord.le_iff` rewrites `Int` comparisons to themselves): pin the type, `simp only [Coord.le_iff (α := α)]`. Generic `variable [LE α]` sections trip the unused-section-variables lint: `set_option linter.unusedSectionVars false`.
* **`and_self` is an equation** in 4.36; use `and_self_iff`. `List.decidableBEx` decides `∃ x, x ∈ l ∧ p x` (`unfold; infer_instance`). Core has `Union`, `Inter`, `SDiff`, `HasSubset`, `Inv`, `Zero Int`; core `Rat` has `0⁻¹ = 0`.
* **Affine (Core/Affine.lean, ported):** `Aff` is PDF/Cairo row-vector order (x' = a·x + c·y + e, y' = b·x + d·y + f); `t₁ ≫ t₂` = `t₁ * t₂` applies `t₁` first; `inv?` is `none` on det = 0. Recipe for Rat identities: `simp only [mul_def, …]; apply ext' <;> dsimp only <;> grind` (grind normalises ring identities, also with a `det ≠ 0` hypothesis). Scoped notation for `open LeanGtk` must be declared in `namespace LeanGtk` with fully qualified right-hand sides.
* **Random test generators rarely hit degenerate cases** (no singular maps in 200 samples; empty pieces in region difference were found only by a property test): build degenerate inputs on purpose.
* **Surface (Graphics/Surface.lean):** `{w h, bytes, size_eq : bytes.size = 4*w*h}`, row-major premultiplied R,G,B,A (PNG RGBA8 order); `Int` coordinates, out-of-range reads give transparent, writes are no-ops; `get` clamps colour to alpha, `Surface.Premul` is preserved by `set`/`fillRect`/`copyRows`; PNG input via `s.bytes` or `s.row y` (`row_spec`). Updates are in place (IR checked). Pixel formats: `rgba`, `bgra`, `bgrx` (pad 255), `argb`, `xrgb`.
* **Flatten (Graphics/Flatten.lean, namespace `LeanGtk.Raster`):** safe-pdf Fill.lean §1–4 with its `@[csimp]` 64-bit kernels; `flattenPath cfg clip t p` gives device subpixel `Edge`s; `toSub_eq_roundHalf`. Quadratics are elevated to cubics after the transform (elevating before it breaks transform invariance when the start point is the implicit origin). The filler for task 2.3 is Fill.lean §5 (line 1148) and §6 (line 1435) at c5e694d.
* **Proof recipes (wave 5):** `rw [ite_pos h]` with a local `by simp [h]` lemma replaces `if_pos`, but rewrites every `ite` with that condition. Do not unfold a predicate that has its own `Decidable` instance inside an `if` (motive becomes type-incorrect); rewrite with `_of_inB`-style lemmas. `omega` treats `y*w` as an atom: add `Nat.mul_le_mul_right w (succ_le_of_lt h)` with `Nat.succ_mul`, and `obtain ⟨rfl, rfl⟩` equalities first. `simp [ByteArray.size]` on `(b.set i v h).size` hits max recursion: `show (b.set i v h).data.size = b.data.size; simp`. A `def` matching on a structure whose let-values read its fields fails: compute from the destructured fields. `Fold.range_induction` with an explicit motive: `have key := Fold.range_induction (β := …) P …` (refine cannot infer it). Prove size facts as `have`s before `rw [lemma (by …)]`.
* **Rat lemma names:** `q.num / q.den = q` is `Rat.mkRat_eq_div` with `Rat.mkRat_self` (no `Rat.num_div_den`); no `Rat.div_le_iff`, use `Rat.not_lt.mp` with `Rat.lt_div_iff`. `≫` is `Aff.mul`, so `Aff.apply_mul` (stated with `*`) misses it: `funext` to `(t₁ ≫ t₂).apply` first.
* **Timing tests in `IO`:** wrap pure work in `IO.lazyPure fun _ => …` or the compiler may move it.
* **PNG (Graphics/Png/Encode.lean):** deterministic — signature, IHDR, IDAT (≤ 2²⁰ bytes each), IEND only; filter 0 on every row; fixed Huffman by default; pixels written as `Rgba.toStraight (s.get x y)`. Check with `python3 -I scripts/png-check.py <png> --compare <raw straight RGBA>` (also `--compare-png`, `--self-test`). 1024×768 encodes in ~50 ms compiled.
* **Coverage spec (Graphics/Coverage.lean):** edge crossings are rounded down to a whole subpixel (`Edge.xAt`, as safe-pdf's filler), so "exact length" = number of inside subpixel cells per sample line; cells right of every crossing are outside. Task 2.3 must reuse `inside`, `Config.samples`, `Edge.xAt`, `covByte` and prove `(fill …).get x y = Coverage.spec es rule clip cfg x y`; what it still needs from safe-pdf §5 is listed in the 2.2 log line's commit.
* **Stroke (Graphics/Stroke.lean):** only safe-pdf's Rat reference chord geometry is ported (correct, slow on large inputs); `strokePath cfg t style p : Array Edge` for the non-zero rule; counted twin `strokePathC`. Name fold steps and computed options as defs (`solidStep`, `dashOf`): a `match` inside a lemma statement gets its own matcher, and `split` splits only one side.
* **Sampling (Graphics/Image.lean, Paint.lean):** `Image` = `Surface`; resamplers go through `Image.generate`, which refuses sides > `lim.side`. Radial gradients are specified through t² (no square root in ℚ); `Nat.sqrt` is in core (`Nat.sqrt_le`, `Nat.lt_succ_sqrt`; `decide` gets stuck on it).
* **More core-lemma facts:** missing in core: `Rat.le_div_iff`, `Rat.div_nonneg`, `Rat.mul_self_nonneg`, `Rat.le_of_eq`, `Rat.add_div` (use `Rat.div_def, Rat.mul_add, Rat.add_mul`); `grind` cannot prove `0 ≤ x*x` (split on sign, `Rat.mul_nonneg`); `congr 1; grind` with `/ 65536` can hit kernel deep recursion (prove the numerator identity as a `have`). `Rat.natCast_le_natCast` takes `(a := …) (b := …)`. `Int.ediv_lt_iff_lt_mul`, `Int.natCast_ediv`. `(n : Nat).toUInt8.toNat`: `simp only [Nat.toUInt8, UInt8.toNat_ofNat']` then `Nat.mod_eq_of_lt`. `induction es.toList` needs `revert h` first. `simp` with `¬(a ∧ b)` fails: `by_cases` each atom.
* **Elaboration pitfalls:** indexing a closed `Array.ofFn 256` table with `t[i]'h` hits max recursion: mark it `@[irreducible]` and prove size/entries by `unfold`. `^^^` binds looser than `&&&`: parenthesise. In `decreasing_by`, body `let`s are local definitions `omega` misses (`simp only [x] at h; omega`). Bit-level `UInt32` without `bv_decide`: `apply UInt32.toBitVec_inj.mp; ext i hi; simp`.
* **Agent hygiene:** the scratchpad is shared by concurrent agents — use task-unique file names. `timeout` around `lake env bash -c "lean …"` leaves `lean` running: use `exec timeout N lean …`. `pkill -f <pattern>` kills the calling shell if the pattern is in its command line. Property tests via interpreted `#eval` with shrinking can take many minutes; use `checkWith … (fun _ => [])` for quick runs.
* **Stale build objects:** after moving a module (e.g. `Core/StorableDerive` → `Dev/`), its old `.lake/build/ir/…` objects remain and duplicate symbols when linking by hand; delete them.
* **Scenes and goldens (Tests/Scenes/):** `Scene` type in `Tests/Scenes/Scene.lean` (separate module: `Tests/Scenes.lean` imports the scene modules); register in `Tests.Scenes.all`; a scene's `render` takes `Unit` (else the closed term is computed at program start). `lake exe lgtk-snap <scene> [out.png] [--raw out.rgba]`, `--list`. The golden suite compares PNGs byte for byte and runs `png-check.py --compare`.
* **Executables:** every root defines `main`, so scripts must load each root in its own environment (check-hygiene does). A non-test executable must be `@[default_target]`, or `check-hygiene` refuses it as "build not up to date". The gate now takes ~8 minutes (interpreted-heavy suites compile once; the scans load every module).
* **Fill (Graphics/Fill.lean, FillLemmas.lean):** `Raster.fill_eq_spec` proves the ported §5 filler equals `Coverage.spec` at every absolute device pixel; `fillCounted` gives the S-6 bound `h·(samples·edges + w + 1)`. Anything that unifies with `natSum f 256` unfolds 256 terms (max recursion): rewrite with `natSum_congr`/`add_natSum_congr`. Core has `Array.mergeSort_perm`, `Array.pairwise_mergeSort`, `Array.mem_mergeSort`, `Array.perm_iff_toList_perm`; `perm_sum_int`/`perm_any` are in FillLemmas. Int division names: `Int.ediv_le_of_le_mul`, `Int.le_ediv_iff_mul_le`, `Int.ediv_nonpos_of_nonpos_of_neg`.
* **Clip (Graphics/Clip.lean):** `cov` product is `div255 (a*b)` (= safe-pdf's `(x+127)/255`, no ties); intersection is commutative and monotone, associative only within 1 (exact when one clip is `Hard`, e.g. rectangles); `cov_eq_zero_of_not_contains`, `bounds_inter` for R-0/R-1.
* **Blur (Graphics/Blur.lean):** box pass mean `(s+r)/(2r+1)` = `roundHalf`; fast sliding-window `hBox`, `vBox` = transpose∘hBox∘transpose, `@[csimp]` to the references; `blurR R` splits R into (R+2)/3, (R+1)/3, R/3; `Mask.shift`, `Mask.ofRect` live here. A def returning a closure over a `let` table rebuilds the table every call in the interpreter (eta-expansion): return the array and read it separately.
* **Inflate (Graphics/Inflate.lean):** `Inflate.zlibDecode (kind : LimitKind) (limit) (input) : Result ByteArray`; over-limit is `limitExceeded kind value limit`. For PNG pass the exact filtered size from IHDR (after checking sides against `imageSide`) with `kind = .imageSide`. Huffman decoding is tested, not proved (as in safe-pdf).
* **Long agent runs:** wave-7 agents on hard proofs took 2–3 h despite a 2 h budget; a wrap-up message after the budget works (they finish and report). Both 2.3 and 2.7 then closed every proof.

* **Display lists:** use mutual structural recursion over a node and its child list. A recursive call inside foldlM hides structural descent. The reference denotation samples one pixel at a time and recomputes blur and geometry.
* **PNG:** Rgba.ofStraight_toStraight is exact even for translucent valid premultiplied colours. Pixels.decode_plain reduces unfiltered RGBA8 to Image.ofFn for the stored round trip.
* **UTF-8:** use Fold.bytes_eq_list_foldl to reason about streaming state across byte-array concatenation.

* **Rendering:** Surface.mapRegion preserves raw bytes outside the region. Surface.ext_chanAt works on any surface, Surface.ext_get on premultiplied surfaces. Supply the pair (x,y) explicitly to render_eq_denote.
* **PNG decode:** decode_stored_of_parse plus Pixels.decode_plain reduces a stored PNG round trip to framing, scanline size and pixel equality.
* **Unicode:** python3 -I scripts/gen-unicode.py --check verifies the pinned input hashes and regenerated table content. Apply specific bidi defaults before explicit assignments.

* **PNG framing:** Chunks.parseChunks_ihdr starts readRest at 33. readRest_idat and readRest_iend take arbitrary prefixes. Use decide +kernel for validType on concrete tags. Png.decode_scanlines recovers valid premultiplied surfaces within both limits.
* **Damage:** changed root siblings contribute old and new extents separately. An unknown changed extent requests a full repaint. Surface.ext_get handles the premultiplied outputs even for a noncanonical starting canvas.
* **Cairo:** scripts/cairo-diff.sh uses LGTK_CAIRO_SEED (default 20261213), 1,000 paths and 32×32 A8 masks.

* **PNG multi-IDAT:** factor the growing accumulator out with idatGo_prefix before induction. parseChunks_encodeWith covers both encoder modes.
* **Graphemes:** Grapheme.clusters produces an Array String. Grapheme.partition proves lossless joining and nonempty clusters.
* **Font tables:** Directory.metrics returns Metrics d.numGlyphs. Directory.cmap_glyphs relates the checked cmap count to the directory count. NameTable.lookup decodes Unicode and Mac Roman records.

* **Text layout:** LineBreak.measureText takes advances in 1/64 px, treats hard breaks as zero and retains trailing spaces. The breaker emits no synthetic final empty line. Sfnt.parseTables validates the directory and exposes glyph and advance lookups.

* **Glyphs:** Tables.glyf checks all loca ranges before on-demand decoding. The six bundled faces have 16,392 records. Tables.kerning selects a GPOS kern feature with legacy fallback and returns both glyph adjustments.
* **Layout:** unfold MaxLen.admits and reduce and_true before coord_omega Len. Box.firstOverflow locates the offending child, and constraining again preserves an existing overflow flag.

* **Outlines:** Glyf.Font.outline returns contours, an exact Rat path and work counts. Depth counts component edges. The port caps visits at 4096 including empty glyphs and charges repeated bytes against fontBytes.
* **Assets:** Lake generates lgtk_assets.inc under .lake/build from checked TTF inputs. Driver.FontAsset.bytes needs native linking.
* **Scrolling:** Scroll.Bar uses floor scaling in 1/64 px. A stationary thumb maps to zero.

* **Layout protocol:** LayoutPlan.checked xs c raw restores child identity, proposals and overflow. Use LawfulLayout.ofSound with LayoutPlan.checked_sound. Layout nodes store a LayoutRule and ordered children. Visual containment is tracked in 5.10.

* **Face:** Face.parse lim bytes defaults to the latn script. Outline validation is on demand, with exact paths available through Face.outline.
* **Frames:** FrameLimit.natural hugs, .finite caps, .infinity fills finite space. BaselineSpan.ofBoxes combines ascent and descent. leadingX handles RTL alignment. LayoutNode.insets combines padding, borders and safe areas.
* **Distribution:** Distribute.sizes xs (·.w) available spacing reserves minima and gaps. It grants natural demand by priority then source order and apportions flex surplus by cumulative quotients. Mixed priorities use stable sorting, uniform priority is linear.
* **Snapping:** accumulate logical origins before snapping absolute edges once with Box.snap. Positive rational scale literals work with decide +kernel.

* **Shaping:** Fallback uses the first face covering each scalar and primary glyph zero for missing scalars. The left glyph advance already includes same-face kerning in 1/64 px. Skip invisible glyphs but advance the cursor.
* **Font campaign:** scripts/fuzz.sh font 100000 20261213 0 builds first and limits execution to 300 s. Use case count 1 and the original start index to replay. Each case checks one glyph after successful parsing.

* **Stacks:** LinearStack.run_fits applies to any prepared child and prior diagnostics. layout_eq, measured_main and children_eq connect actual grants to placed boxes. Use LayoutNode.hstack_layout and vstack_layout for environment resolution.

* **Attribution:** include the Co-Authored-By trailer for the agent on every commit including worktree commits and merges. For Codex use OpenAI Codex <noreply@openai.com>. Check all outgoing commits before pushing and verify the linked account on GitHub.
* **Paragraphs:** Paragraph.layout adds a final empty line after a terminal hard break. Explicit widths reserve the line box. The natural width is (Paragraph.layout r).size.w.
* **Grid:** Grid.checked rejects invalid or overlapping spans once at construction. Grid.node checks arity and resolves RTL. Short space shrinks gaps before reserving fixed, automatic and fractional tracks.

* **Text painting:** Paragraph.paint returns TextPaint. Its render method compiles via csimp to a proved mask renderer with one clipped fill per glyph. Calling render on the display list directly uses the slower reference.
* **Scene registry:** Scene.group defaults to .scenes. Set .text or .layout for separate golden directories. Names remain unique across all groups.
* **Carets and truncation:** caret affinity and occurrence distinguish shared positions. A truncated line reserves an independently shaped U+2026 and retains prefix advances. A too-narrow ellipsis returns an explicit error.

* **Reflection:** LayoutNode.mirror reflects the placement policy recursively, retaining paint order and summary data. Native RTL stack equivalence requires direction-aware children and reflection-stable guides. Nonpositive text scaling falls back to 1.

* **Scene tests:** text uses the linked fonts and TextPaint.render. All registered groups share the golden suite and independent Python PNG check. Text images are 320×148 and layout debug images are 52×36.

* **Layout validation:** LayoutCheck.pass replays proposals using matching Schema annotations for erased stack and grid policies. All-pairs checks can take quadratic time. The 10,000 mixed trees run under layout.check and support LGTK_SEED.

* **Target layout:** LayoutNode.minimumTarget reserves a 24×24 logical hit box. Target.place rejects incompatible constraints. Use Target.check to audit existing placements.
* **Views:** ViewM.nodes preserves source order and Group flattens a block. Node.identity uses reversed IdPath components. ViewM.checked validates tree and payload limits.
* **Bindings:** Binding.ofLens supports live updates. For delayed checked array/option edits, Binding.current? rechecks presence at dispatch. Arbitrary handler results are external to the V-4 laws.

* **DSL:** export View (Grid Image Spacer) resolves by expected type alongside the geometry names. The bind% syntax is registered in Dev/ViewMacros. Use explicit ViewM μ PUnit for local do blocks. NodeProps carries font, foreground/background, digit style and environment.
* **Reconciliation:** Retained.shape reconstructs nodes including handlers. Reconcile.withResolver accepts a sibling matcher returning a candidate and effective key. NodeId combines the path with the local kind and state tag.
* **Environment:** names identify typed EnvKey slots. The nearest override wins and malformed values produce errors. Retained.propagate preserves the layout bridge.
* **Events:** thread Validator.Batch.state across batches. On focus loss or shutdown it releases held buttons in reverse press order and emits a leave before the window event.

* **Program:** Activation.State.tick uses monotone host nanoseconds. Observe validated events then use Cmd.execute against the runtime record at dispatch. User activation requires host-provided input provenance. Use qualified LeanGtk.Sub or LeanGtk.Task when core names overlap.

* 2026-12-14 — Use `Keyed.resolve` for both retained children and deferred local state. A duplicate key switches the entire sibling list to positions and emits a diagnostic. Returning to unique keys begins new keyed lifetimes.

* 2026-12-14 — `stateful%` uses a module and UTF-8 byte offset as its declaration tag. Source edits can reset state. Use `LocalState.dispatch` followed by `LocalState.render` with the same resolver. The nested `LocalMsg` type disables `genSizeOfSpec` locally because Lean cannot derive size equations through its delayed node bodies.

* 2026-12-14 — `Memo buildView` ties a cache to the exact builder. Put changing inputs in the key or use a fresh cache for changed captures. Cache emitted nodes and reconcile with the current retained tree on every hit.

* 2026-12-14 — Scope `Lifecycle.Ticket` to a single window session. Route queued callbacks through `Lifecycle.deliver` so removal permanently invalidates a ticket even if the identity reappears.

* 2026-12-14 — Rebuild `Focus.Scope.ofTree` from the presented subtree after layout and call `.repair` before dispatch. Building the scope deduplicates eligible identities with a quadratic worst-case scan. Each Tab traversal is linear.

* 2026-12-14 — Gesture machines cover one attempt. Send `.finish` at stream end and reset after termination. Feed Press monotone nanoseconds and slop in 1/64 pixel units. Include the physical release delta in drag totals. Synthetic releases cancel.

* 2026-12-14 — Use `PaintedTree.render (.ofRect dst.bounds) dst` for headless frames. Prepared masks last for one render and cover the clip hull. `render_eq` proves agreement with the display list reference renderer.

* 2026-12-14 — Use `Shortcut.routeEvent` to exclude synthetic events and resolve text composition before shortcuts and widget handlers. Pass active scopes in priority order. Conflict detection is quadratic in the number of bindings.

* 2026-12-14 — `TextInput.step` returns a result. Keep the previous history on error. Pre-edit cursor positions count Unicode scalars and pre-edit text has its own byte budget.

* 2026-12-14 — Use `Snapshot.runLocal` to apply setter messages before rebuilding keyed stateful views. `Snapshot.run` handles ordinary messages. Both defer scene evaluation until the complete batch has updated the model.

* 2026-12-14 — Construct one `Gesture.Arena` per routed sequence. The first simultaneous claimant wins. Hover can win on enter, and drag with threshold zero claims on down. Positive thresholds emit the full initial displacement upon crossing.

* 2026-12-14 — Lean can expand a function-valued result into additional arguments and move preprocessing into a per-pixel loop. `PaintedTree.prepare` returns a structure and uses `@[noinline]` boundaries on recursive clip and opacity operations. Check generated C for arity two and benchmark the interpreted preview.

* 2026-12-14 — Retry the unchanged input returned by `offerRaw` or `offer` before accepting later events. `eventQueue` limits both queues. `drainFrame` takes at most `msgsPerFrame` once per frame. Only adjacent pointer moves coalesce at capacity.

* 2026-12-14 — Pass the actual presented geometry to `hitTest`, including any animated offsets. `HitTarget.path` is root-first for dispatch, and `ancestors` is parent-first.

* 2026-12-14 — Before assigning a new task, compare every owned path and its Spec and Proofs module paths with `git ls-files`. Layout already owns Correctness/Frames. The runtime uses Correctness/Presentation. Task 11.8 must edit the existing Gpos module in a worktree.

* 2026-12-14 — `Scheduler.Clock.tick` advances absolute time. `Clock.frame` starts animation time at zero and caps the delta. Keep periodic timer slots stable, cancel obsolete slots and only consume a due timer when there is room to deliver its message.

* 2026-12-14 — Keep the front returned by `Presentation.present` for reuse. Set `Target.force` after an exposure or discard. The proof field `Snapshot.Frame.displayList_eq` ties damage calculation to the prepared renderer.

* 2026-12-14 — Bound the X11 wire reader to one complete transport message before decoding. `Wire.str` uses a CARD8 length, and `paddedField` takes the unpadded field length. Xauthority records use big-endian lengths and no padding. `Xauth.fold` validates the full stream without storing a record array.

* 2026-12-14 — Call `Grab.repair` after every presentation change and `Grab.finish` on shutdown. Cancellation uses the last live route. A secondary button during a grab is a chord observation, and a synthetic release cancels without tapping.

* 2026-12-14 — On a secure window use `SecureAction.observe` at every pointer and presentation change, including loss, and `SecureAction.permit` on genuine down. Preserve every motion until observed, or invalidate dwell if samples are coalesced. Never carry dwell between window sessions.

* 2026-12-14 — `Commands.run` returns ordered receipts and an untouched suffix for retry at the current activation time. Use `Commands.acknowledge` for effects with no reply. Call `cancelDead` after presentation and `taskDone` against the current session.

* 2026-12-14 — Use `X11.Wire.Setup.read` for a framed reply in a stream and `decode` to require exact consumption. `choose` prefers a compatible root visual. A missing `defaultColormap?` requires creating a colormap for the selected visual.

* 2026-12-14 — Protect the intended target in `Route.Config.secure`. A protected ancestor also blocks descendant taps. Call `Route.present` once per committed view with the new subscriptions and include `Route.deadline` when choosing the next wake-up. Editor history currently follows the active field.

* 2026-12-14 — Set `Request.Caps.big` only after BIG-REQUESTS negotiation. Use `Request.encodePayload` and `payload? n` with the typed field count. Packet length includes four-byte alignment, so trailing payload zeros cannot be inferred from the header.

* 2026-12-14 — On `Packet.inspect` returning `.need`, keep the unread bytes and append within `displayReply`. On `.ready` use the full packet window and expected reply kind from the pending request. KeymapNotify has no sequence number.

* 2026-12-14 — Feed `.retry out.retry` before accepting fresh host inputs. Use `.pump` to drain further budgets and defer presentation until `Host.Output.settled`. `Host.present` refreshes recurring payloads without moving unchanged deadlines. Route raw `.display` through the protocol backend.

* 2026-12-14 — `Wire.ServerEvent` preserves the sent flag, timestamps and masks for translation. Do not use peer timestamps as the activation clock. The backend must filter synthetic and unknown inputs, then validate translated events.

* 2026-12-14 — `Runtime.step` accepts the previous command retry suffix. Feed `.retry` for pending message overflow before fresh input, then `.pump` until the FIFO is empty. Use `startLocal` and `stepLocal` throughout for local-state apps.

* 2026-12-14 — Use `Runtime.continuation s out` before taking new input, passing `out.retryCommands` on every step including acknowledgments, timer samples and completion events. Render errors leave the previous front in place. An unsubscribed window closes by default on a close request.

* 2026-12-14 — `GraphicsRequest.putImage` uses the negotiated 32bpp ZPixmap layout with depth 24 or 32. Its pixel bytes follow the request header and 20 fixed bytes. Supply the server-assigned major opcode for BIG-REQUESTS Enable.

* 2026-12-14 — The source scanner rejects the token `admit` even as an ordinary definition name. Use `Runtime.receiveInput` for the validated batch.

* 2026-12-14 — `UITest` must send pointer enter on initial arrival or re-entry before motion or scroll. The validator suppresses both outside an ungrabbed window. Recheck the target after hover messages. Use `report.replay ()` for every sample and `report.snapshots` for named PNG bytes.

* 2026-12-14 — Refresh both keyboard and modifier mappings on MappingNotify. Core X11 key repeat is supplied by the event loop. The generated fallback table only infers case pairs present in the pinned header.

* 2026-12-14 — The event campaign checks the final shutdown state separately. Window teardown clears the validator position and pointer ownership. Replay a single trial with `lake exe fuzz events 1 <seed> <index>`.

* 2026-12-14 — Use `Present.Target.ofChoice` with a copy GC and the server format. `Present.encode` returns ordered full-width bands or partial rows that fit both the negotiated request size and local packet limit.

* 2026-12-14 — Track client resource handles with their generation and absolute request serial. Pass `sequence.next` to ID operations and `sequence.acknowledged` to retirement, include a local parent for child windows, and commit the table only after encoding succeeds.

* 2026-12-14 — `Sequence.State.issue` may return a synchronization request in the last free slot. Keep the original operation for retry after its response. `.read` handles replies and errors only. A zero capacity rejects all requests, and a single slot cannot queue a void request.

* 2026-12-14 — `Resources.issue` takes zero for newly allocated XIDs and generation handles for local references. Queue bytes and commit both returned states atomically. A sync packet has no created handle. Retry the operation after acknowledgment. Check atom-specific payloads such as `_NET_WM_PING` at the WM layer.

* 2026-12-14 — Use the same A11y.nodes preorder and A11y.Policy default predicate for keyboard focus and accessible actions. Supply matching overrides to both for custom focusability or protected controls. Tree.Paint prepares stroke and fill masks once per clipped draw, with prepare_eq covering both.

* 2026-12-14 — Handle Wm.handle before Translate.step. Ignore synthetic core input, respond to ping with the root as both destination and event window, and keep the requesting window handle for generation checks. Tag paired keymap replies with Translate.State.revision. Cursor and Icon requests can hit a barrier, so retain the unsent suffix.

* 2026-12-14 — ControlInput.ofRoute uses a captured pointer only while over the same recipient. Key up clears the activating physical key and reset clears keyboard, focus and editor. Widget modules consume Tree.ControlState, while the Route-dependent theorems live in App.ControlState.

* 2026-12-14 — X11.Startup.begin and .connect feed X11.Session.State. Drain poll while writable. Retry means the session retained the original operation behind a synchronization request. Send each returned packet once. Continue receive with unread tail and Client.append on incomplete frames. Dispatch translated events in order. State.close queues release and a final round trip.

* 2026-12-14 — Wheel input needs a preceding enter in Validator.State. ScrollView stores requested vertical units as Value.int in the retained scroll node. The placed Box.scrollState is authoritative after clamping. The runtime applies the staged scroll before reconciliation and clears it on presentation. Drag captures until release or cancellation.

* 2026-12-14 — Field.hit and Field.paint share displacement from the active grapheme endpoint. Use the normalized Field.singleLine value for editor comparisons. The selected interval is directed. Reviewed counter-ada.png with the new focus stroke and caret, the only change across six application goldens.

* 2026-12-14 — MappingNotify can land immediately before the first Shift+A, even on a fresh Xvfb. Keep window events in a bounded queue through superseded refresh replies and deliver them after both mapping halves install. Tests.X11.Session covers ordering and the eventQueue limit. The first temporary live Counter run typed da, then three fresh displays matched counter-ada.png pixel for pixel after the fix.

* 2026-12-14 — X11.Backend.start captures program and mode. Supply absolute monotone ns as now, feed clock immediately before external input, respect readLimit, queue each display batch once, .pump while more, wait until absolute wakeAt otherwise. EOF uses .native (.window .disconnected). Wait for final close acknowledgement or EOF.

* 2026-12-14 — Driver.Posix.withSocket takes a local display number. Socket.read returns none for would-block and some empty for EOF. Socket.write takes the preserved offset. Poll uses milliseconds. Lean 4.36 generated FFI calls have no extra world argument. To exercise the live tests use scripts/with-xvfb.sh sh -c 'LGTK_TEST_DISPLAY="$DISPLAY" LGTK_TEST_AUTH="$XAUTHORITY" lake exe tests'.

* 2026-12-14 — The secure editor source is a handler and never a presentation property. TextInput.secret survives selection, history and composition. The editor restarts on a policy change even if retained identity and text match. Eager outline keys must be unique across visible nodes. Use View.List or ListView to avoid shadowing Lean List.

* 2026-12-14 — Use `MeasuredTree.controlParagraph` and `controlOffset` together for buttons and fields. The 24 px minimum can leave extra space inside the padding. Reusing the natural paragraph and aligning the block avoids reflow at natural size. Odd centered multiline remainders can shift by 1/64 px, with no golden changes.

* 2026-12-14 — `Driver.run` counts complete nonempty uploads after flushing the socket. Compute client fps from `frames - 1` intervals over `elapsed` nanoseconds. Use a private Xvfb for all live checks, with `LGTK_TEST_DISPLAY` and `LGTK_TEST_AUTH` set inside the wrapper for opt-in native suites. Alternate buffered display input with waiting task or effect replies so continuous events cannot starve completions.

* 2026-12-14 — Shipped demos and their reachable helpers need direct imports. The umbrella imports the `LeanGtk.Dev.StorableDerive` compiler initializer and the strict demo capability scan correctly rejects it. Keep compiler examples in Tests.Api.PlanExamples. Only DemoPixels.main may print its own usage and measured throughput.

* 2026-12-14 — Run live tests via `scripts/with-xvfb.sh sh -c 'LGTK_TEST_DISPLAY="$DISPLAY" LGTK_TEST_AUTH="$XAUTHORITY" lake exe tests'`. A direct tests binary invocation without the Lake environment leaves the preview suite unable to locate LeanGtk. `scripts/x11-smoke.sh` also starts a private server if called outside the wrapper.

* 2026-12-14 — A 1024×644 software repaint can put seconds of host time between separate reads of a short X11 click. The fast private Gallery test reproduced a down with no tap on release. Do not loosen the 250 ms gesture threshold or derive activation timestamps from the peer. See 8.x1.

* 2026-12-14 — X11 pointer samples carry optional gestureTimeMs. Use wrapping deltas only for tap recognition within a stroke. Activation checks and timers use host time. Use named PointerEvent fields or supply the new optional fourth argument to positional constructors.

* 2026-12-14 — The layer scan puts Anim below Layout and Tree. Keep generic animation logic in Anim and put traversal and adapters that need LaidOut, Retained or NodeId in Tree, with runtime orchestration in App.

* 2026-12-14 — For internal drops call DragDrop.start only after C-1 accepts startDrag, repair against the presented grab after layout, and pass the pre-event grab to DragDrop.step. Consume terminal delivery before click dispatch. Recheck the target owner including its birth at final XDND delivery. Payload.decode checks UTF-8, the byte cap and NUL. Decode file URIs separately.

* 2026-12-14 — An INCR header supplies a lower bound. After deleting the last data chunk, wait for the empty terminal property. Validate UTF-8 only after bounded assembly because a scalar can cross property boundaries. Board.offer expects the negotiated payload allowance excluding wire headers.

* 2026-12-14 — Use fresh FileChooser dialog IDs and echo listing tickets. Host adapters own directory resolution, allowed roots, symlink and overwrite policy. Grant values describe provenance and never open a file.

* 2026-12-14 — The plain TapAction instance uses a low-priority default and outParam to preserve unannotated Button lambdas and constructor inference. Tap animation metadata lives on NodeProps and ordinary handler replacement clears it. Implicit triggers are stored innermost first.

* 2026-12-14 — Use a distinct Scheduler.Clock for animated presentation. Advance on host samples, armTracks on publication, and merge planTracks with the host plan after timers and gestures. frameCap zero intentionally freezes movement.

* 2026-12-14 — Default alert buttons use the reserved LeanGtk.Alert.default tag on .button nodes. Host.routing adds that classification to app policy. Keep distinct keys for different confirmations and do not give the default a separate Enter shortcut. Install the presented modal focus filter for custom policies.

* 2026-12-14 — Build menu entries and scoped shortcuts together with MenuCommands.build for each model snapshot. Route with Table.install, keep keys distinct and use an explicit binding for the open menu. Settings responses are checked by operation, address and schema version before decoding.

* 2026-12-14 — Measure the toolbar again after item, font or environment changes. Its overflow popup shares command snapshots and callers dismiss it after activation. Bind navigation paths and tab selection in the model.

* 2026-12-14 — Keep the animation target separate from the presented layout. Tracks.sample returns a mask then values. Pass samples into target.present with the original window clip, preserve target shaping and baselines, and do not feed projected geometry back into transaction matching. Read Tracks.diagnostic before prune clears it.

* 2026-12-14 — Use `open LeanGtk` to bring the scoped `|>.combined` notation into scope for the §5.6 anonymous receiver. Ordinary Transition.combined and receiver field notation also work. Apply Transition.Pose.deviceMap once to a subtree, skip singular zero-scale paint, and apply group opacity only at the root.

* 2026-12-14 — For WindowAnimation, advance on each host clock and mark the frame dirty on the final tick too. Accept Host.Portion.transactions across retries, use the prospective lifecycle session, and install state only on successful presentation. Clear active tracks on host reduce-motion changes.

* 2026-12-14 — Retain an unflattened transition source with matching presented geometry, paint, scale and initial clip. Use State.live for input and accessibility and State.paint for visuals. The outer transitioning group owns the branch. Removals paint above current content in departure order.

* 2026-12-14 — ScrollPhysics.State.wake supplies the optional animation deadline. Sample even on the final tick and resize against current content and viewport before painting. Resizing a clamped active segment stops motion so rejected travel cannot replay.

* 2026-12-14 — A flattened transition display list loses the identity of its children. Preserve the unflattened paint plus the current entry transforms in Runtime.Cache.capture so removal during entry starts at the last presented pose. Only the live geometry goes to Host.present.

* 2026-12-14 — Cmd.scrollTo resolves against the installed window. Before first layout a request for an unknown owner is diagnosed. The terminal write must survive presentation repair even though the clock can disarm.

* 2026-12-14 — WindowRoster.prepare checks the post-update model once. Attach retained window state only by full owner including birth. A projected program is scoped to a single publication. Recheck selection after an update removes the window.

* 2026-12-14 — A direct scroll child can have a visual offset separate from the viewport position. Keep .offset ⟨0,0⟩ declared when animating a return to origin so the presentation pass can preserve its independent motion.

* 2026-12-14 — Sample controls with root.paint cfg.scale cfg.controls (ControlMotion.lookup live session now) before composing transition layers. Use the prospective session and presentation clock. Keep semantic switch labels and selection on their current model state.

* 2026-12-14 — Window control paint is staged on the matched layout before transition capture. Runtime.Config.controlMotion defaults to false for immediate low-level and headless rendering. X11.Backend.Config.controlMotion defaults to true for native apps. Explicit and implicit view animations are independent of this switch.

* 2026-12-14 — scripts/idle-test.sh measures complete flushed Counter uploads on private Xvfb. It requires exact initial pixels, verifies the process remains alive for at least six seconds, and permits only the first second for startup. A delayed click produced the expected failure code 4.

* 2026-12-14 — Use MultiSession.canOpen to serialize window creation, preserve request ownership across barriers, and wait for MapWindow submission before metadata or uploads. Use one shared Client for the connection.

* 2026-12-14 — WindowChrome.composite must run after all motion and retired layers using trusted bars at the actual size. Tooltip expiry and dwell use the live owner and monotone time. Merge wakeAt into the host schedule when using Tooltip.State.

* 2026-12-14 — Use full window owners when dispatching X11 receipts, completions and cancellations. Pump Multi.step while more is true. Retain unsent bytes and keep reading when sequence barriers block writes.

* 2026-12-14 — Internal text drops deliver once to the foremost visible accepting leaf. A covering decoration blocks completion. Start transfers only from a physical primary press with current activation.

* 2026-12-14 — EditorLayout uses grapheme positions and caret affinity across soft wraps. Supply the actual logical viewport at fractional scales. Multiline editing must bypass single-line normalization.

* 2026-12-14 — Bidi explicit indices count paragraph-local scalars. X9 placeholders preserve indices in items. Use retained for reordering and sequences for W, N and I resolution.

* 2026-12-14 — Attributed text and non-nesting inline Markdown use a common em size. Resolve fonts explicitly. Link hit boxes are paragraph-local and half-open. Link metadata performs no external action.

* 2026-12-14 — The native driver uses X11.Multi for all programs. Keep asynchronous completions tagged by owner. scripts/x11-windows.sh checks the two-window fixture in demo-counter --windows-test, including the identity strip before WM acknowledgement.

* 2026-12-14 — The host sets applicationName independently of window titles. The strip follows requested full screen even if the WM declines or delays a request. Window-manager behavior remains a manual matrix in docs/x11-windows.md.

* 2026-12-14 — Bidi.Line.levels is line-local with none for X9. Bidi.Line.order indexes paragraph-local scalars. Check BidiPairs.lean with python3 -I scripts/gen-bidi-pairs.py --check.

* 2026-12-14 — Install TextSelection.handler and scoped bindings for each presentation. Reset pointer history on owner loss or external text change. Search returns nonoverlapping whole-grapheme ranges with optional ASCII case folding.

* 2026-12-14 — Interleave MultiSession.pollSelection with ordinary poll. Advance selectionTick before submission, input and selectionDeadline. Take each completion once, drain cleanup and preserve queue order through sync barriers. A matched BadWindow still disconnects the full client under the existing error policy.

* 2026-12-14 — Use LineBreak.segments or segmentsBy to obtain full-context decisions at grapheme boundaries. The pairwise opportunity API describes only an isolated pair.

* 2026-12-14 — Preserve BidiLayout.Stop.affinity at direction seams. Caret indices are absolute grapheme boundaries. Shaping and glyph mirroring are separate from the level and order conformance files.

* 2026-12-14 — Editor undo restores directed selection, soft-wrap affinity and preferred column. A zero history limit disables recording. Navigation splits coalescing and no-op edits preserve redo.

* 2026-12-14 — XDND: keep Xdnd.State generations across resets and use .repair on presentation changes and deadlines. Complete a ticket only with a matching source, selection, requestor, property and complete URI bytes. Queue incoming positions during type negotiation. Xdnd.step rechecks the current node and window at delivery.

* 2026-12-14 — X11.Multi serializes clipboard commands in Windows.Machine.clipboard. Preserve the pending producer suffix. Paste via retry carries neither activation nor an effect ID. scripts/x11-clipboard.sh uses two demo-counter processes on private Xvfb. F2 copies and reads back locally, F3 pastes and Escape exits.

* 2026-12-14 — For Compose, keep Route.Editor.compose only across an unchanged owner and model. X11.Translate reserves the entire physical key via KeyEvent.composition. Route.Editor.commit_once checks the single text edit. Preserve replay boundary markers on buffered keymap changes in both session types.

* 2026-12-14 — Shape2: Sfnt.Gsub.apply accepts contiguous same-face glyph IDs. Its output spans are half-open input offsets with ordered coverage and no expansion. GposMarks.Plan.attach queries a specific base, ligature component or prior mark. dx and dy are relative to the positioned parent in design units, positive y up.

* 2026-12-14 — View.onFileDrop receives a DroppedFiles record, onDropFiles only its grant array. Call Windows.Machine.fileTargets on a settled presentation and fileDrop at completion, then Windows.resume. FileDrop.Grant and the parser live in Core to avoid an import cycle. XdndRoute.Receiver provides direct protocol tests with an erased trace.

* 2026-12-14 — XDND v5 Finished carries the action in data.l[2], Status in data.l[4]. Check literal bytes for each. A valid Leave can predate the serial of a queued Status and still cancel that drag. Use Client.issueXdnd for scoped peer operations and the normal sequence fence.

* 2026-12-14 — shape2 opts in to checked GSUB and GPOS on LTR runs. By default it partitions lookups at all wrap opportunities. Use singleLine := true only on unwrapped lines and reshape after slicing. Carry Gsub.applyBudget across spans. GlyphPosition.shares_sum preserves total advance.

* 2026-12-14 — BidiLayout.paintMirrored substitutes or reflects odd-level glyphs without changing the source or advance. For hit testing subtract b.scroll from Stop.point. Regenerate via python3 -I scripts/gen-mirroring.py and verify with --check. Import Event.TextSelection for pointer and key handling without importing Widgets.

* 2026-12-14 — EditorInput.State.handle returns state and consumed flag. Retain state even for a passed key. Use present only for the same committed text, paint preedit separately and reset on owner loss. Plain Tab inserts a tab, Shift+Tab and Ctrl+Tab pass through for navigation.

* 2026-12-14 — Native XDND loop: setXdnd on active file targets, tick xdndTick with absolute host time, include xdndDeadline in wakeups. For xdndOwner? resolve fresh fileTargets, driveXdnd until none before sending or after receiving, repair once on presentation change, pollXdnd while xdndWritable. Commit a delivery via fileDrop exactly once. Keep ordinary clipboard polling independent.

* 2026-12-14 — For a private Xvfb file source use python3 -I scripts/xdnd-peer.py --window ID --x X --y Y --mode direct or incr and repeat --uri for escaped file URIs. Coordinates are local. Server-visible ownership, deadlines and exact title checks matter. LGTK_XVFB comes from scripts/with-xvfb.sh.

* 2026-12-14 — TextEditor.editable label layout onChange requires the same limits as the runtime. Echo committed text in the next presentation. Preserve the key for undo on blur and change it for a new document. Navigation, pointer capture and IME share EditorInput. Tests.App.Editor covers retained behavior.

* 2026-12-14 — TextEditor.editable with (bidi := some .auto) uses the same resolved cells and affinity for movement, selection, hit and mirrored paint. Fixed .ltr and .rtl bases are supported. Word and delete commands retain logical order. Omitting bidi keeps the original geometry.

* 2026-12-14 — Tests.Scenes.Notes.program drives both Field Notes windows. Tests.Apps.Notes.inspect writes six PNGs and prints control centers for native scripting. Keep test setup parameterized to avoid expensive module initialization and cache the static landscape. Use the live clipboard reader to compare the original whole note.

* 2026-12-14 — scripts/x11-notes.sh waits for XGetSelectionOwner on the private server before asking demo-notes --clipboard-reader to read. A model acknowledgement that copy was requested can precede actual ownership. The independent reader compares UTF-8 bytes, using a separate Lean connection.

* 2026-12-14 — DBus.Wire.Frame.scan lim bytes start returns need with an absolute end offset or done with the next offset. Frame.fields starts at byte 16 and excludes the array length word. Body alignment is relative to the message start. Endian.read32 and write32 handle both orders.

* 2026-12-14 — DBus.Wire.Ty.dict is the whole dictionary array, aligned to 4 and with element alignment 8 even for an empty dictionary. Variant signatures use Signature.single. Enforce dynamic nesting depth including variants separately when decoding values.

* 2026-12-14 — The Letterpress demo uses a five-letter Hebrew fixture font for the sample. Its 744×552 scripted frames use Tests.Kit.golden. F3 and Shift+F3 change the active search hit. Paging moves through a longer proof. Use local ink bounds for short runs only after comparing with the original raster.

* 2026-12-14 — FontDiscovery.load accepts ID-tagged byte grants. Bound total bytes by fontBytes, grant IDs by paragraphBytes and file count by children. Catalog.find? matches family plus optional style, full name or PostScript name. Catalog.forScript and forChar return a Fallback.

* 2026-12-14 — RandR discovery uses QueryExtension then version negotiation. X11.MonitorScale.resolve takes the host override and original fallback scale, active monitors and optional root-relative window bounds. Never feed it the previous monitor scale as fallback.

* 2026-12-14 — Lean deriving BEq or Repr for a nested recursive type containing List of itself can generate partial helpers. Use the existing total canonical encoding for equality and formatting in DBus.Wire.Ty. Check the full environment scan after adding recursive instances.

* 2026-12-14 — Notes copy lost its five-second deadline on slower runners during redraw. Clip manuscript glyph groups to ink bounds and copy the unscaled coast by rows. Recheck all six PNGs and preserve both activation and transfer deadlines.

* 2026-12-14 — Pass Frame.fields directly to DBus.Wire.Value.decodeFields and the body plus parsed signature to Value.decode. Validate UNIX_FD indices against the enclosing message.

* 2026-12-14 — Wayland.Wire.Frame.scan takes explicit host byte order. Both need and done use absolute offsets. Argument padding is unspecified.

* 2026-12-14 — For a scale rollback fixture use an invalid device target. An empty view is a valid group and will publish.

* 2026-12-14 — The Linux startup font grant pins entries before opening them for reading. Test special files with an isolated FIFO and verify capability rejection with scripts/envscan-fixtures.

* 2026-12-14 — DBus.Wire.Message.scan takes the actual descriptor count for that frame (default 0). Unknown fields and flags survive decoding. Dispatch must ignore unknown message kinds.

* 2026-12-14 — Wayland.Wire.Arguments.scan returns absolute needBytes or total needFDs. Consume bytes and slots together only on done. Dynamic new_id includes interface name, version and ID.

* 2026-12-14 — MultiSession.State.monitors tracks the latest RandR snapshot. State.scale remains the override or Xft fallback. Match extension errors on major and minor opcodes.

* 2026-12-14 — Compile only the generated Lean executable root with -Dmain=lgtk_appkit_client_main. The AppKit shim owns main and the event loop. Run scripts/macos-build.sh --test on a Mac with WindowServer.

* 2026-12-14 — DBus.Address.parse accepts one explicit Unix endpoint. Send Auth.start, consume the complete OK line with Auth.feed, then send BEGIN and deliver the preserved suffix to Message.scan.

* 2026-12-14 — Client.hello starts the binary session. Resolve well-known names to the expected unique owner for tracked calls. Only the bus can substitute a routing error.

* 2026-12-14 — Wayland.Registry.start emits get_registry with ID 2. Retire client handles before delete_id and preserve generation checks on reuse.

* 2026-12-14 — Xvfb does not signal SetMonitor alone. Trigger a screen millimeter change at fixed pixel dimensions with XRRSetScreenSize to exercise RandR delivery.

* 2026-12-14 — XKB compiled keymaps on the Wayland wire include the terminal NUL. Add it to libxkbcommon keymap strings before testing.

* 2026-12-14 — Session.start returns AUTH bytes. Feed reads within State.capacity, drain with .feed ByteArray.empty until .need, queue each step.send atomically with its state and check .eof at disconnect. Rebuild subscriptions on owner changes.

* 2026-12-14 — Wayland.Client.start sends registry and sync. Bind after .ready, commit the empty surface, and queue the configure acknowledgement before submitting an image.

* 2026-12-14 — Wayland.Shm uses one fd per pool and two tightly packed slots. Wait for release before reuse and keep old mappings alive until both slots are idle.

* 2026-12-14 — Mac.Backend.start consumes the initial geometry record. Send one 128-byte record per display input, honor readLimit and pump more before waiting.

* 2026-12-14 — Build portable Lean FFI stubs against system headers with cc and the pinned Lean include path, then link via lake env leanc. On Linux the bundled compiler lacks errno.h.

* 2026-12-14 — Wayland.Seat needs one keymap fd matched to the declared size. Close the descriptor even when discarding input. Preserve Validator synthetic markers and retire the seat after global removal.

* 2026-12-14 — DBus.Pump needs alternating ready reads and writes, even during a blocked write. Acknowledge the actual short count, drain .more before blocking, and enforce a host stall deadline.

* 2026-12-14 — Socket.pollPair orders locks by descriptor while returning readiness in caller order. Never poll an alias against itself. Use Posix.withBus for scoped address and effective UID access.

* 2026-12-15 — For Codex runs use the active thread’s token_count event with limit_id codex. Classify windows by window_minutes. A 10080-minute primary is weekly. Disregard Claude status-line data.

* 2026-12-15 — Call Wayland.Presentation.start once per surface and submit only after configure acknowledgement and frame callback completion. Publication.requests already includes commit. Retire callbacks locally before closing.

* 2026-12-15 — Wayland descriptor queues advance independently of bytes. After a positive send omit all descriptors from the suffix. Consume the keymap descriptor even on rejection.

* 2026-12-15 — Lean explicit @Driver.run callers do not insert defaults for new parameters. Keep run as a forwarding wrapper and use runWithBus for the opt-in local connection.

* 2026-12-15 — When testing Export.Table.route assign an outgoing serial before encoding the reply, as Client.emit does. REPLY_SERIAL still names the incoming call.

* 2026-12-15 — AtSpi.build preserves paths only for uninterrupted owner and NodeId pairs. Only enable reversible AccessibleId for parity on a private bus. Add further interfaces via Snapshot.methods companions.

* 2026-12-15 — XSETTINGS Gdk/UnscaledDPI takes priority over Xft/DPI adjusted by Gdk/WindowScalingFactor. The Settings portal uses an authenticated unique sender and optional GNOME fallbacks.

* 2026-12-15 — IBus context messages require the resolved owner and object path. Retire contexts on owner loss and never send keys from secret fields.

* 2026-12-15 — Group Wayland pointer enter and button samples through wl_pointer.frame. Preserve queued scale choices until publication even after a new preference arrives.

* 2026-12-15 — Compose AtSpi.Snapshot.interfaces into Snapshot.methods. Resolve Session.Event.action against the exporting snapshot and revalidate owner and current presentation before performing the intent. Options.authorizeAction defaults to deny.

* 2026-12-15 — Use IBus.Service.Target.ofEditor and keep native key fallback events locally. Stamp focus changes, schedule key timeouts and apply Output.forFocus just before delivery. Reconnect after owner loss.

* 2026-12-15 — Use Portal.Commands.prepare against the current activation ledger, including for delayed receipts. Repeat the authorization check before transport dispatch.

* 2026-12-15 — Wayland endpoint keys must be strictly increasing nonzero UInt64 generations. The native bridge owns at most two pools and 28 descriptors. Poll at most 60 seconds per call and recompute timeouts.

* 2026-12-15 — The source hygiene guard rejects admit even as a record field. Use Options.authorizeAction for the AT-SPI authorization predicate.

* 2026-12-15 — Listen for settings owner changes and acknowledge the match before ReadAll. Replay bounded early signals over the reply and reset individual keys on owner loss.

* 2026-12-15 — IBus.Adapter.sync must run after each publication and before delivery. Keep original native events locally for fallback. Never treat forwarded keys as real activation.

* 2026-12-15 — Submit portal work only when canStart, drive needsCheck with current windows and time, validate firstByte before each offset-zero write, and retain the exact suffix after a short write.

* 2026-12-15 — The Linux Lean linker on GitHub could not resolve memfd_create in run 49551650437. Use syscall(SYS_memfd_create, ...) in the Wayland shim and check the Lean-linked fixture as well as the system C compiler.

* 2026-12-15 — AT-SPI actions use Lifecycle.birth to detect replacements between settled presentations. Private mode requests the service name only after exporting a snapshot.

* 2026-12-15 — Use scripts/test-atspi-gallery.sh for exact native Gallery parity. The independent Lean client reads 95 nodes, 94 ordered edges and 76 actions in 806 calls on the initial light LTR presentation at 100%.

* 2026-12-15 — During an XSETTINGS grab prioritize watch traffic. A forced GetInputFocus fence on the same connection remains runnable. Releasing after a partial write or expired deadline requires immediate disconnect.

* 2026-12-15 — Driver.runWithPortals generates 16 fresh bytes for an OpenURI handle. Socket.writeChecked samples time while locked before the first write and every offset-zero retry. A suffix must finish with the original bytes.

* 2026-12-15 — Keep the XSETTINGS grab deadline absolute across fragmented writes. While the server is grabbed, drain display traffic without running unrelated application or bus callbacks. Track this in Multi.State so the privacy footprint stays unchanged.

* 2026-12-15 — Capture the original keysym with the pre-event X11 translation state, including deferred replay. Drain each checked IBus input before another key can change focus.

* 2026-12-15 — CI run 49560647106 timed out in the Gallery reader. Start it after the installed tree is available. Give all socket reads one shared 30-second deadline from host startup and report the call count on timeout.

* 2026-12-15 — For native Mac.Loop retain the latest completed state in a reference for cleanup on exceptions. Test timeout saturation at 4294967295 milliseconds, converting from nanoseconds before comparison.

* 2026-12-15 — Pass the selected X11 keysym alongside the translation batch through receiveBatches. Preserve the owner and batch order even when deferred events are replayed.

* 2026-12-15 — With IBus enabled, wait for Multi continuations, sample the clock before transport results and observe inputReadLimit, inputWrite?, inputWaiting and inputRetired. A zero display read limit may indicate an unresolved key. Pause IBus traffic during an XSETTINGS grab.

* 2026-12-15 — Wayland.Loop takes a checked absolute socket path. Allow both live mappings in the resize pool budget and retain the last completed scheduler state for endpoint cleanup.

* 2026-12-15 — Catch only optional IBus connection errors before application startup. Never catch an application failure and relaunch it in display-only mode. Test both cases on a private X server.

* 2026-12-15 — Count c/lgtk_posix_common.h in both platform totals. The Darwin socket path permits 103 bytes plus a terminator and excludes Linux abstract names. Run scripts/test-posix.sh on each platform.

* 2026-12-15 — Run scripts/macos-lean.sh --driver Root.lean Output for an AppKit client. Explicitly import LeanGtk.Driver.Mac in that root. Keep native platform bindings out of the cross-platform umbrella.

* 2026-12-15 — A declined Backspace during preedit should leave committed text intact. Removing only the preedit signal in the private IBus fixture produced an extra edit. A second declined Backspace after a commit checks ordinary editing.

* 2026-12-15 — Install a Mac.Menu snapshot only for a committed presentation. Preserve its UInt64 revision and positive tag through native callbacks. Validate that pair against the current snapshot and keep shortcut hints display-only.

* 2026-12-15 — Use the Linux-only Driver.Wayland import in the executable root. The private worker test links the Lake static archive and covers a malformed descriptor stream, a fresh connection, shared pixels and cleanup.

* 2026-12-15 — Native macOS linking with the bundled leanc needs the xcrun SDK path, explicit framework and library directories and the Objective-C runtime. Keep each path as a single argument.

* 2026-12-15 — Keep Mac.Ax snapshots for the window lifetime. Preserve revision and handle in callbacks and recheck the installed frame, owner and allowed actions before dispatch.

* 2026-12-15 — Use Activation.State.deadline? to obtain the inclusive expiry of a still-authorized token. Convert it to the native clock with the runtime epoch and recheck before presenting a panel or writing the pasteboard. Do not restart the window on cancellation.

* 2026-12-15 — AppKit event 17 contains a menu revision and tag. Event 18 contains preference bits and scale in 64ths. Reject invalid reserved bytes even for a stale revision.

* 2026-12-21 — AppKit service revision zero registers appearance monitoring. Positive revisions replace menus using borrowed typed rows. Driver is at the 300-line limit.

* 2026-12-21 — xdg-shell v1 has no minimized state or unminimize request. Wait for xdg_surface.configure before publishing maximized or fullscreen state, even on same-size changes.

* 2026-12-21 — Sub.frames supplies capped animation time. Pass FrameInfo.time to Clock.advance and window events to KeyState.window to clear held keys on blur.

* 2026-12-21 — Loop.perform accepts a fourth argument for Service.TransferCall. Bound replies before copying, recheck deadlines on the main thread and isolate callbacks per window. Empty panel replies leave the request pending.

* 2026-12-21 — Use PixelView.ofStore to reuse an owned frame. Integer nearest scaling falls back to letterbox below 1×.

* 2026-12-21 — Keep TileCache across pans. Invalidate on zoom, device scale or content changes. Keys use zero-based page, column and row with 512-device-pixel tiles.

* 2026-12-21 — Check AppKit expiry before clearing and again before writing. Expiry between operations can leave an empty pasteboard. Scope callbacks to one window lifetime.

* 2026-12-21 — Use Runtime.startOwned with a fresh session. Retaining a seed through Program.init or a callback can alias the first model.

* 2026-12-21 — Dispatch jobs from both TiledCanvas.State.update and State.receive because FIFO eviction can remove an older visible tile. Size the budget for all visible tiles.

* 2026-12-21 — Identify Mac accessibility callbacks by LAA1 magic, since valid edits can be exactly 128 bytes. Mac.Loop.perform argument five accepts a revision and Ax.Rows with 56-byte prefixes.

* 2026-12-21 — Derive overlay origin from the first visible tile to avoid trailing-edge rounding shifts.

* 2026-12-21 — Use List.range'_append_1 to split eager traversals and denote_clip_rect and render_eq_denote to lift the visible interval argument to pixels.

* 2026-12-21 — Mac AX callbacks carry their original revision and handle. Point and wheel samples stay on the ordinary input path.

* 2026-12-21 — Schedule NesShell.tickTime 1 and use absolute time scaled by 150247/2500 for 60.0988 Hz. NesShell.consume returns the PCM sample count.

* 2026-12-21 — Embed.start skips Program.init. Supply a fresh model and commands. Dispatch batch.ops once and use .resume while session.more holds.

* 2026-12-21 — Tight device clips per annotation using ContentOverlay.placement reduce replay time. Count upload intervals as uploads minus one.

* 2026-12-21 — For the optional perf gate export metric,round,reference,candidate for 13 metrics. S6.fps alone uses higher-is-better ordering.

* 2026-12-21 — Print successful PDF replay status in the test script. PdfShellDemo.main has no output exception. Runtime.publishWindow owns fullscreen identity, and Embed.start delegates trusted presentation to its host.

* 2026-12-21 — Use Layer.stack for a context menu and .onTap to make an indexed PixelView focusable.

* 2026-12-21 — Keep executable capability scans in separate Lean processes to release imported environments. Run scripts/check-api.sh after a full build. It checks names and modules, not signatures.

* 2026-12-21 — Use even S7 frame counts to alternate directions. S6 throughput divides frames by total measured seconds. Exclude setup from scrolling and image timing. S3 jitter includes inter-frame checks and scheduling, excluding scanout.

* 2026-12-21 — S8 measures launch to first completed socket upload. Linux leader voluntary switches between sleeping observations estimate idle wakes. Late uploads invalidate the run.

* 2026-12-21 — Use --resume with the same benchmark settings. A partial pair reruns both arms. Runner and dispatcher developed in parallel against a fixed CSV interface.

* 2026-12-21 — GDB sampling may miss short scenes. Use --resume --profiles after collecting timings. The unmerged codegen guard found 64 runtime literal conversions in 20 linked modules. All ten named hot functions passed.

* 2026-12-21 — Use private @[noinline] Nat constants for large literals. Lean emits one conversion in an initializer. For dependent simp use a typed bound to restore numeric pattern matching.

* 2026-12-21 — scripts/check-codegen.sh needs the current library, executable and test builds. Register generated worker symbols explicitly in scripts/codegen-hot.txt.

* 2026-12-21 — Reference results at c8329cd include S1 218.429 ms and S3 2376.770 ms. The S4 p95 of 8450.826 ms dominates the benchmark runtime. Run timing and debugger passes separately.

* 2026-12-21 — Use FastInt.Fits for the fixed-width domain and the reference on larger limits. ShapeCache keys belong to an immutable fallback chain. Layout cache entries are typed by subtree and environment. Fresh inputs need fresh caches.

* 2026-12-21 — The S3 expected frame is precomputed outside timing. Accelerate Presentation.present to change the measured path. Prepare FastNearest.Grid once per draw. Indexed decoding reserves output after dimension checks and before validating every index.

* 2026-12-21 — The full-frame shortcut needs a compiler substitution visible to App.Runtime. The code for Presentation.fastPresent lives in App/Fast/Blit because it depends on App.Frame. The fallback retains the reference renderer.

* 2026-12-21 — Time CPU readiness separately from direct demo replay. Keep substitutions local in isolated experiment worktrees. Reach the candidate before compiling Runtime and PixelStore callers.

* 2026-12-21 — Install Image.Fast.scaleNearest_eq_triple before compiling App.Fast.Blit for the trial. FastSolid.image_eq handles constant Image.ofFn and Blend.rows preserves bytes outside arbitrary clips.

* 2026-12-21 — Use Presentation.present_eq_surfacePresent for the combined clipped raster and blit trial. S1 visual bounds are 264×250. Sparse runs split at change points. Paragraph styles count separately toward the cache capacity.

* 2026-12-21 — Check the bench SHA-256 against the measured arm after installation. Keep the frozen inventory unchanged and list exact additive names with their module in docs/api-additions.tsv.

* 2026-12-22 — The span renderer normalizes raw surface bytes even for transparent paint. Layered commands fall back to preserve group opacity. Each new editor paragraph text misses the whole-paragraph cache.

* 2026-12-22 — S3 uses the earlier direct blit, yet jitter regressed in the span trial. Keep the entire verdict. Task 16.3d targets a separate redundant full clip pass on fresh premultiplied canvases before 16.3c.

* 2026-12-22 — Spans.renderFresh skips normalization on a solid premultiplied canvas. Raw input still needs normalization. FastPaint.prepare belongs outside loops. Exact glyph cache keys miss across translation or clipping changes.

* 2026-12-22 — The 10 ms S3 sampling profile spends most stops in setup. Tasks 16.4j and 16.4k target the repeated palette and opacity traversals before a new combined trial.

* 2026-12-22 — The machine-word candidates fall back for unaddressable inputs. Atlas handles are page-local. Mask read equivalence still belongs to 16.6c.

* 2026-12-22 — The host had load 30.49 on eight cores and 213 MiB available at diagnosis. The interrupted 89 pairs cannot be reused. Repeat the entire 16.4l trial on a quiet host. Use shared new-file checks for rounded coverage and filters to reduce concurrent build pressure.

* 2026-12-22 — FastRounded uses intervals from the reference cubic flattening. Rows with more than two crossings retain scanline fallback. PNG filter substitution must precede reconstruct in the Pixels module.

* 2026-12-22 — The baseline cubic path already uses guarded integer forward differences. The candidate avoids setup for one chord and emits the last endpoint directly. Atlas misses bypass retention when full.

* 2026-12-22 — The first full pass measured S3 below 2 ms, but replacing both load-affected rounds raised its median to 2.110 ms. Use the final result. 16.4m–n address the remaining R-NES-8 gap.

* 2026-12-22 — The production inflate already has a nine-bit table. FastInflate uses a bounded two-byte peek. FastStroke accelerates cubic subdivision while retaining rational pen and dash geometry.

* 2026-12-22 — Advancing a word-sized input offset still rewrites every expanded row. A certified previous front can supply identical rows without expanding them again.

* 2026-12-22 — Source recovery still scans previous alpha bytes. Row equality compares the exact source slices and permits unequal heights. The retained cache currently starts at PaintNode construction.

* 2026-12-22 — Hover batching omits intermediate hit tests. Keep every sample for path-sensitive observers and secure dwell. Retained painting visits every node.

* 2026-12-22 — The reused front improves S3 toolkit time to 1.513 ms. Its 4.531 ms p95 jitter remains a phase 19 gap.

* 2026-12-22 — Each novel edit changes the full paragraph cache key. Incremental reflow needs a narrower unit of reuse in 17.10.

* 2026-12-22 — A curried sampler can be eta-expanded so that preparation runs per pixel. Inspect the generated caller before timing. Close obsolete Lean servers for deleted worktrees to release memory.

* 2026-12-22 — An atlas allocated per glyph run has few hits when exact placement is part of the key. Shared load limits precise attribution. No cross-frame speedup is claimed.

* 2026-12-22 — For the path trial, select flattenPath before DisplayList.edges compiles and strokePath in both Denote and Spans. Load-affected pairs were repeated in both arms.

* 2026-12-22 — The standard bench binary does not link the PNG decoder. Compare a direct fixture executable linked against each freshly rebuilt LeanGtk:static archive. Repeat whole pairs affected by host contention.

* 2026-12-22 — Damage repaint clears the cropped upload hull including gaps, and leaves the exact damage intact. presentWith computes damage again for transfer.

* 2026-12-22 — Relayout.run uses List.foldl_hom to replay the preceding sibling log. Cold misses currently prepare children twice.

* 2026-12-22 — TextRelayout.layout needs a shaped run. Pass the returned checkpoint into the next call. Width or prefix changes and new hard breaks invalidate it.

* 2026-12-22 — X11 already forwards live partial uploads through Session.frameRequests on both paths. The runtime probe splits damage at (5,7) into four ordered requests.

* 2026-12-22 — Scroll.raster uses positive dy for movement down. Supply Spans.renderPremul as Scroll.Painter and prove agreement at source y - dy.

* 2026-12-22 — TextReshape.get re-segments the whole string and shapes through the last separator to check kerning context. Pass the checkpoint with its indexed fallback fonts.

* 2026-12-22 — PageShift.detect needs stationary clips covering the viewport, unchanged paint order and exact image bytes. Pass the existing surface bounds. Cache.retain only needs agreement on kept tiles.

* 2026-12-22 — IncrementalReconcile.step requires .dirty entry current after an external edit. A clean memo hit skips the builder and reconciliation.

* 2026-12-22 — S4 leaves margins, so scrollBytes copies narrow RGBA transfers row by row. ScrollTiles.retain reuses an existing cache, normal front reuse allocates no tiles.

* 2026-12-22 — TextReshape.getSegmented consumes the TextBuffer certificate. EditorVisual.reflow can still rewrap in multilineInput, syncMultiline and TextEditor.retained.

* 2026-12-22 — A11y snapshots include policy as well as layout. Changing a callback requires a fresh snapshot.

* 2026-12-22 — Damage-only dispatch regressed animation on small surfaces. Evaluate a size cutoff with packed subrectangle uploads and page reuse in 17.2d and 17.3e.

* 2026-12-22 — Check the small-surface cutoff before page detection and bypass it entirely on direct images. The rejected 17.2d arm applied its cutoff only on page misses.

* 2026-12-22 — Layers.paint? needs the previously published cache and a clear premultiplied canvas. Stationary groups and translated solid rounded rectangles are certified. Other motion can miss.

* 2026-12-22 — KeyedMoves.forChildren? requires unique keys on both sides. Reordered survivors use quadratic dynamic programming. Ordered survivors skip it.

* 2026-12-22 — LazyWork counts scheduled rows including vertical overlaps at zero width, excluding work inside user callbacks.

* 2026-12-22 — Presentation.layerPresent_ok recovers the complete output given a fallback equality. Install its layer cache only on successful publication.

* 2026-12-22 — Occlusion.renderPremul and renderFresh recognize a covered sibling prefix. An eligible miss can cost display-list compilation.

* 2026-12-22 — EditorVisual.reflowFast handles arbitrary base layouts. Reusing wrapping requires a Prepared certificate with matching clamped width.

* 2026-12-22 — Keep scrollChoice available on tiny page frames even when the dispatcher chooses a different strategy. Occlusion on fresh frames was present in the rejected 4K trial.

* 2026-12-22 — Keep the precise median cutoff even when S1 rounds to 2.0%. S5 profiles show repeated Unicode.RangeTable lookup and glyph mapping.

* 2026-12-22 — EditorControl gained an optional route. Named fields and ordinary three-argument .mk work, anonymous positional construction and patterns need adjustment. See docs/migration/editor-control.md.

* 2026-12-22 — Activate Grapheme.clusters_eq_fast in Buffer before ofString compiles and TextBuffer.apply_eq_applyFast in EditCommands. Multibyte strings and CR use reference segmentation.

* 2026-12-22 — S5 still traverses Unicode.LineBreak and segmentsBy for every prepared update. Editor-only startup rose 5.50%. Check property table initialization and use the exact same measurement interval in follow-ups.

* 2026-12-22 — Compile Fast.Segments with the boundary selector and Measure with the segmentsBy selector. Delay scalar properties individually. Rebuild callers after changing inlined table access.
* 2026-12-22 — **Sound servers.** The sandbox has no `/dev/snd` and no sound server. Start a private one (`scripts/with-pulse.sh`, task 20.15; until then `docs/probes/sound/private-server.sh`). Never use `$PULSE_SERVER` or `$XDG_RUNTIME_DIR/pulse`.

* 2026-12-22 — **`apt-get install pulseaudio` fails in the sandbox** (`libpulse0` version skew). Use `apt-get download` and `dpkg -x`; the daemon also needs `libtdb1`, and the modules directory must be on `LD_LIBRARY_PATH` for `libprotocol-native.so`. `pipewire`, `pipewire-pulse` and `wireplumber` install cleanly; pipewire-pulse needs WirePlumber running to link a stream to a sink.

* 2026-12-22 — **Sound-server cookie.** The auth cookie value must be exactly 256 bytes even when it is all zeros. Zero-cookie auth on PulseAudio is racy (1 of 614 attempts denied under load; `uid=65534 … success=0` in its log); send the real cookie when it can be read.

* 2026-12-22 — **Exact PCM comparison** needs unity volume and the stream's rate equal to the pipe sink's rate (PulseAudio) or the graph rate (PipeWire, 48 000).

* 2026-12-22 — **PulseAudio's pipe sink is not clocked**: it renders as fast as its reader reads, so a streaming client underruns constantly there. Prebuffer the whole clip (target length = clip bytes) for an exact test, and use the null sink for a streaming test. PipeWire's pipe sink is clocked.

* 2026-12-22 — **pipewire-pulse** reports protocol 35 and server version 15.0.0, and gives `underrun_for = 2⁶⁴−1` in a latency reply while not underrunning. Protocol version 13 works on PulseAudio 17.0 and pipewire-pulse 1.4.2.

* 2026-12-22 — **After a flush** the write index equals the read index on both servers, but PulseAudio resets both differently from PipeWire; compare the difference, not the values.

* 2026-12-22 — **Sound-server message numbers.** Observed: 0 error, 2 reply, 3 create playback stream, 4 delete, 8 auth, 9 set client name, 12 drain, 14 latency, 41 cork, 42 flush, 61 request, 63 underflow, 86 started. Numbers 62 (overflow), 64 (killed), 76 (suspended) and 78 (moved) are from memory of the PulseAudio headers and were not observed; task 20.11 confirms them.

* 2026-12-22 — **Reviewed API additions are not on `main`.** `scripts/check-api.sh` here compares with the frozen 0.9 inventory exactly, so every new public name under `LeanGtk` shows as a difference. It is not part of `scripts/gate.sh`. The additions list (`scripts/api-additions.py`, `docs/api-additions.tsv`, a three-line change in `check-api.sh`) exists only on `phase-16-fast-kernels` (commit f5f4758). Task 20.20 takes the script and the `check-api.sh` change from there unchanged and starts the list with the sound names only, since the names listed there belong to phase 16.

* 2026-12-22 — **Two loops, one machine.** The performance stack's loop may be running in `/home/agent/workspace/lean-gtk` at the same time as this branch's. It shares this repository's `.git`, the 8 cores and the 15 GB. Never touch its checkout or its branches (`phase-16-…` to `phase-19-…`, `gtk<n>-…`). A build killed for memory is not a task failure: run it again alone.

* 2026-12-22 — **Build cost on this branch.** A from-scratch `lake build` of a checkout or a fresh worktree takes about 3 minutes (1256 jobs, slowest module 10 s) and the whole `scripts/gate.sh` 6 min 45 s with 23 steps. A change to `Core/Limits.lean` rebuilds everything, which costs the same 3 minutes.

* 2026-12-22 — **Adding a limit.** `Limits` has no field defaults, so a new field goes in eight places of `Core/Limits.lean`: `LimitKind`, `LimitKind.all`, `describe`, the structure, `default`, `get`, `WellFormed`, and both tuples of `wellFormed_iff`. Every caller builds limits as `{ Limits.default with … }`, so no other file changes. The sound limits are `audioRate` 192000, `audioQueue` 262144 frames, `audioWrite` 1048576, `audioReply` 65536, `audioClip` 67108864, `audioStreams` 8, `audioVoices` 64.

* 2026-12-22 — **Audio layer rule.** `scripts/hygiene.py` gives `Audio` rank 1 beside `Graphics`, and `LAYER_ONLY` lets an `Audio/` module import only `Core/` and `Audio/`: an import of `Graphics` fails with "Audio imports only Core and Audio, not Graphics". `Backend/`, `App/` and `Test/` may import `Audio/`. A layer fixture is one directory with `EXPECT` and a planted file; the imported module need not exist.

* 2026-12-22 — **`scripts/with-pulse.sh [--server pulse|pipewire] [--default-sink cap|null] CMD…`** starts a private server and runs CMD. Both servers have the sinks `cap` (pipe, s16le mono; 44100 Hz on PulseAudio, 48000 Hz on PipeWire) and `null` (s16le stereo 48000 Hz). CMD gets `LGTK_PULSE` (`KIND:SOCKET`), `LGTK_PULSE_KIND`, `_SOCKET`, `_COOKIE` (always a 256-byte file), `_FIFO`, `_RATE`, `_PID`, `_DIR`, and `PULSE_SERVER`/`PULSE_COOKIE` pointing at the private server. Exit status: CMD's; 77 when there is no server (1 when `CI` is set); 2 for usage. `LGTK_PULSE_NO_FALLBACK` forbids the extraction fallback; the extracted roots are cached in `${LGTK_PULSE_ROOT:-~/.cache/lean-gtk/sound-root}` (built on this machine, 30 MB). One PulseAudio run takes about 0.6 s, one PipeWire run about 1.7 s.

* 2026-12-22 — **`scripts/pulse-probe.py`** (independent client; `python3 -I`, defaults from the wrapper's variables): `play` (byte-exact check through `cap`), `ctl` (cork, flush, latency, delete, closed stream), `events`, `wait`, `default-sink`, `auth-race`; exit 0, 1 or 2. **`scripts/pulse-peer.py SOCKET --scenario NAME`** (fake server; `--list`, `--self-test` with 34 cases, `--seed`, `--record DIR`): `honest`, `malformed-frame`, `bad-reply`, `oversized-length`, `unknown-tag`, `unknown-command`, `zero-credit`, `huge-credit`, `kill-stream`, `events`, `stray-memblock`, `eof-in-frame`, `hangup`, `dribble`, `auth-denied`, `stall`. It prints one JSON line when ready and one per connection with `received`, `sent`, `streams`, `violations` and `left`.

* 2026-12-22 — **Message numbers 62 (overflow), 64 (killed), 76 (suspended) and 78 (moved) are confirmed** on PulseAudio 17.0 (`pulse-probe.py events`). pipewire-pulse 1.4.2 sent only 62 and 78: no suspended, and no killed after a kill although the stream was gone (error 5), so a client must not wait for "killed". Error codes 1, 7 and 19 and the sample sizes of formats other than s16le are still from memory.

* 2026-12-22 — **PulseAudio timing.** Its null sink takes a new stream's first bytes 1–2 s late (a 3 s clip took 4.8 s; 3.08 s on PipeWire). Its pipe sink writes silence at about 50 MB/s while the FIFO is read, so a capture must discard leading silence. After a re-cork its read index can go backwards. It makes the last-loaded sink the default: name the sink or use `--default-sink`.

* 2026-12-22 — **Extracting the servers.** PulseAudio from `dpkg -x` also needs `libspeexdsp1`. `apt-get download libpulse0` fails because apt picks the installed, unpublished version: ask for `libpulse0=<the version of pulseaudio>`. `PIPEWIRE_CONFIG_DIR` replaces every other lookup: copy the stock files and add drop-ins; `pulse.cmd` creates the sinks without `pactl`, and `wireplumber -p policy` links streams without opening hardware.

* 2026-12-22 — **Processes in scripts.** `timeout` signals its whole process group, and a server started in its own session survives it (hence the watchdog in `with-pulse.sh`). An exited child still answers `kill -0` until it is waited for. A background child of bash ignores INT: forward TERM. Loading a script with `importlib` writes `__pycache__` beside it even under `-I`: set `PYTHONDONTWRITEBYTECODE=1`.

* 2026-12-22 — **Worktree subagents.** The harness creates the worktree under `/home/agent/workspace/lean-gtk/.claude/worktrees/` (excluded from git there) on a branch cut from `origin/main`, not from this branch. Every `wt` brief must start with `git switch -c snd<n>-<task> <tip of phase-20-sound>`.

* 2026-12-22 — **Checks for `new` tasks.** `<scratchpad>/snd-check.sh SHADOW FILE…` compiles the given files in order against the built `.olean`s through a private tree of links, so a stale `.olean` cannot hide an error and nothing is written to `.lake/`. The scratchpad is session-specific; the script is 35 lines and is rewritten when it is gone.

* 2026-12-22 — **Machine load.** Other sessions (nes-lean, the performance stack's benchmarks) can hold the load average above 40 with 2 GB free. A gate then takes far longer than 7 minutes. Do not run a second gate in a scratch worktree while subagents work: it starves them and the other loops.

* 2026-12-22 — **`Audio.Format` (20.2).** `SampleFormat` (`u8`, `s16le`; `.width`), `Channels` (`mono`, `stereo`; `.count`), `Spec` (`rate`, `channels`, `format`; defaults 48000, stereo, s16le), `minRate = 8000`, `Spec.Valid lim s`, the checked constructor `Spec.check lim s : Result Spec` (`check_eq_ok_iff`; above the limit `limitExceeded .audioRate`, below 8000 `Error.unsupported` through `Spec.rateTooLow`), `Spec.frameBytes`, `bytesOfFrames`, `framesOfBytes`, `tailBytes`, `WholeFrames s b` (decidable; `wholeFrames_iff_exists`, `WholeFrames.add`, `framesOfBytes_bytesOfFrames`).

* 2026-12-22 — **`Audio.Time` (20.2).** Durations are plain `Nat` nanoseconds (`LeanGtk.Duration` and `Instant` live in `App/Activation.lean`, which `Audio/` may not import; a `Duration` value passes unchanged). `nsPerSecond`; `framesDue rate rem d` and `framesRem` (the remainder is in billionths of a frame); `FrameClock` with `advance`, `run`, `WellFormed`; `durationDue`, `durationRem`, `durationOfFrames`, `framesOfDuration`, `durationUntil rate rem n` (least wait until `n` frames are due). The generic `carry_div_add` and `carry_mod_add` hold for any divisor, zero included: reuse them for the resampling counts of 20.5.

* 2026-12-22 — **Proof recipes (20.2).** The carried-remainder split law: `by_cases q = 0` then `simp`, otherwise `Nat.mod_add_div`, `Nat.add_mul_div_left` and `omega`; the mod half is `rw [Nat.mod_add_mod, Nat.add_assoc]`. With a constant `def` such as `nsPerSecond`, `omega` works only after `unfold nsPerSecond` and `generalize d * rate = x`. Core names: `Nat.le_div_iff_mul_le`, `Nat.div_le_iff_le_mul_add_pred`, `Nat.lt_div_mul_add`, `Nat.add_mul_div_right`, `Nat.add_mul_mod_self_right`. `Iff.not` does not exist: use `Nat.lt_of_not_le` with `.mp`. `deriving Inhabited` on a structure with field defaults gives the all-zero value, not `{}`: write `instance : Inhabited T := ⟨{}⟩`.

* 2026-12-22 — **`Pulse.Wire.Frame` (20.10a).** `Descriptor` (five `UInt32` words), `Frame.control payload | Frame.audio channel offset seek data`, `Seek`, `Frame.scan lim b start : Result Scan` with `Scan.need endOffset | Scan.done frame next` (absolute offsets), `Frame.decode`, `Frame.encode`, `encodeControl`, `encodeAudio`; constants `descriptorSize = 20`, `controlChannel`, `maxFrame = 16 MiB`, `maxSend = 64 KiB`. The decoder refuses, in this order: a length above `lim.audioReply` (`limitExceeded .audioReply`, from the 20 bytes alone), length 0, a length above 16 MiB, a control packet with nonzero flags, an audio packet whose flags are not exactly 0–3 (so every shared-memory bit). The encoder refuses an empty payload, one above 64 KiB or above `lim.audioReply`, and audio on the control channel. Lemmas `scan_progress`, `decode_ok`, `scan_encode_at`, `decode_encode`. Not proved, only tested: that a "need" becomes "done" once the bytes arrive; the client task (20.12) proves it if its buffer handling needs it.

* 2026-12-22 — **`docs/sound-protocol.md` is the only source for the sound-server codec** (sections: 4 framing, 5 tagged values, 6 requests, 7 server messages, 8 sequences, 9 server differences, 10 unconfirmed, appendices A commands, B errors, C formats). Every fact is marked H (PulseAudio v17.0 header), O (observed), O1 (PulseAudio only) or P (the fake peer's shape only, not to be relied on). Section 10 lists 19 open points; item 13: give each stream its own sync id, because streams of one connection that share a value are believed to be coupled. The protocol note says "six" version-12 flags but lists seven; both servers take seven. Flag bit `0x00800000` lies outside the shared-memory mask `0xFF000000`, so only an exact match on the flags word refuses it.

* 2026-12-22 — **Proof recipes (20.10a).** `cases ok` on `Except.ok (w.bytes ++ payload) = Except.ok b` times out in `whnf`: use `have eq := Except.ok.inj ok; subst eq`. `simp` rewrites `b.size = 0` to `b = ByteArray.empty`: use `by_cases` with `simp only` for size checks. Split and join a `UInt64` with `+` and prove through `toNat` (`UInt64.toNat_shiftLeft`, `toNat_shiftRight`, `Nat.shiftLeft_eq`, `Nat.shiftRight_eq_div_pow`, `omega`); the `|||` route gets stuck. A round trip after a prefix: write the header onto `Writer.mk pre` and rewrite pushes with `ByteArray.append_toByteArray_singleton`.

* 2026-12-22 — **A new property family needs a letter in `scripts/specgraph.lean`.** `citesId` holds the list of family letters (`M` was added in wave S2); without it `check-specs.sh` reports every spec of the family as an error.

* 2026-12-22 — **Tests and the codegen guard.** A test constant of 2³² or more, and a small constant whose products the compiler folds past 2³² (`86400 * ns`), must be `@[noinline]` top-level definitions, or `scripts/check-codegen.sh` fails with "lean_cstr_to_nat outside initializer". A `new` task cannot see this: its single-file check generates no C. Say so in every brief that writes tests.

* 2026-12-22 — **The Lean MCP server builds a new module's imports into `.lake/build`** as soon as a dependent file is opened, and its idle workers stay (about 60 MB each, 340 MB for each `lean --server`). After a wave, stop this checkout's idle `lean --worker` processes by pid before the gate; the gate's `lake build` refreshes any stale `.olean` by content hash.

* 2026-12-22 — **Memory.** A background gate was stopped by the harness for low memory during the environment scan while 39 language-server processes of several sessions held about 5 GB. Run the gate in the foreground (it takes 6 minutes) after freeing this checkout's idle workers.

* 2026-12-22 — **`Audio.Pcm` and `Audio.Convert` (20.3).** A sample is an `Int` in `[−32768, 32767]` (`Sample.InRange`, `Sample.clamp`); encoding saturates first. `u8` byte `b` is `(b − 128)·256`, and encoding takes `⌊clamp x / 256⌋ + 128`. `Pcm` is `(spec, bytes, whole)` with the rate in `spec`; `Pcm.ofBytes lim kind s b`, `frames`, `empty`, `append p q h`, `extract`, `take`, `drop`, `silence`, the reference view `samples`, `sample f c`, `ofSamples`, `ofFn`, `map` (`map_eq_self`). `mixDown l r = (l + r) / 2` (floor); `Pcm.convert ch fmt` quantises once (`convert_self`, `convert_append`). State lemmas whose proof argument is `rfl` only by unfolding with the proof as a variable, or later rewrites fail with "not type-correct".

* 2026-12-22 — **`Audio.Gain` and `Audio.Mix` (20.4).** `applyGain g x` = ⌊x·g/65536⌋ saturated once; `Pcm.gain g p` (`gain_append`, `gain_take`, `gain_drop`, `gain_unity`, `gain_zero`); `Fade {start, target, frames}`, `Fade.gainAt φ i`, `Pcm.fade φ pos p` (`fade_append`: the next position is `pos + p.frames`; `fade_of_le`: a finished fade is the target gain). There is no helper for changing a fade midway: start a new `Fade` from `gainAt (pos − 1)`, or from `start` when `pos = 0`. `MixVoice {pcm, gain}`, `Pcm.mixFrames s n vs h` (exactly n frames), `Pcm.mix s vs h` (longest voice), `dropVoices`. A mix costs frames × channels × voices, ended voices included.

* 2026-12-22 — **`Audio.Resample` (20.5).** `Ratio.check`, `Ratio.ofRates out in`, `Ratio.outputs phase n`, `Ratio.phaseAfter`, `Ratio.inputsFor phase m` (fewest inputs for at least m outputs; going up it can give more, so a caller keeps the surplus), `Pcm.resampleChunk r rate state p` with `Resample.State` (`{}` is the start), `Pcm.resample lim kind rate p` (checks the exact size first). `run` and `resampleChunk` have no limit: ask `outputs` first. Never reuse a state with another ratio (the theorems need `phase < den`). A partial last output is dropped at the end of a stream.

* 2026-12-22 — **`Audio.Wav` (20.6).** `Wav.decode lim b : Result Pcm` and `Wav.encode lim clip` are pure. `Tests/Audio/Wav.lean` has `sound`, `mutate` and `seeds` for the fuzz target of 20.18. To prove a decoder independent of the file position, use `rest r` with `Alike`, `alike_bind` (one `refine` at a time with `(d := …)`) and the `read_le32` lemmas; move them to `Core/Bytes` when a second user appears.

* 2026-12-22 — **`Audio.Queue` (20.7).** `Queue lim s` with `create lim s cap policy`, `write p h`, `take n` (credit devices, never padded), `demand n` (exactly n frames, padded, one underrun when short), `flush`; model `contents : List (List UInt8)` and `framesOf p`; M-8 lemmas `contents_write`, `write_of_fits`, `contents_take`, `take_append_rest`, `toList_bytes_take`, `toList_bytes_demand`. **For 20.8: never call `demand` before start or while paused (it counts an underrun), and bound n, since `demand n` allocates n frames.** `create` checks the cap only; check the spec with `Spec.check`.

* 2026-12-22 — **`Pulse.Wire.Value` (20.10b).** `Value` has 13 constructors; `Value.encode`, `encodeAll`, `decodeAt`, `decodePrefix`, `decodeAll`, all bounded by `lim.audioReply`; typed readers `Fields.u32`, `Fields.string?`, `Fields.props`, … and `Fields.parse lim payload count reader`, which ignores what follows the first `count` values (`Fields.parse_encodeAll`; simp lemmas `Fields.u32_cons` and so on). For dispatch, parse two values for command and tag, then parse again with the full field count. Inside `namespace Tests.Pulse.Value` write `let v : Value := .bytes …`, since `Value.bytes` resolves to the test's helper.

* 2026-12-22 — **Proof recipes (wave S4).** `Pcm.ext_sample rfl` unifies too early: `refine Pcm.ext_sample ?_ ?_ ?_` and close the first goal with `rfl`. `omega` treats `k.succ * d` and `(k + 1) * d` as different atoms, and fails with `min`/`max` beside a division by a variable: rewrite with `Nat.min_eq_left` and `generalize` the quotient. A `vs.map fun v => …` inside a statement with a dependent proof argument can time out in `whnf`: give it a name. `split` rewrites every `if` with the same condition. `if_pos`, `if_neg`, `ite_cond_eq_true` and `List.Sublist.cons₂` are deprecated: use `simp only [h, ↓reduceIte]`, `ite_eq_left_of_eq_true _ _ (eq_true h)` and `cons_cons`. When a spec equality holds only by unfolding, use `refine (lemma …).trans ?_` instead of `rw`.

* 2026-12-22 — **`specs.csv` lists PRIMARY specs only.** `check-specs.sh` counts all of them (515 after wave S4), so the two numbers differ by the SECONDARY ones. `python3 -I scripts/make_specs_csv.py` rewrites the file.

* 2026-12-22 — **Running gate steps side by side.** Each environment scan (`check-specs.sh`, `check-hygiene.sh`) needs about 2 GB. Two of them beside another session's gate left 127 MB free and one scan took 20 minutes instead of about one. After `lake build` and `lake build tests` the other steps can run in lanes: one lane for everything that calls a building `lake build`, one for the environment scans, one after the other and only with 3.5 GB available, one for the test executable, one for `test-hygiene.sh` and the transports. `gate.sh` itself stays serial.

* 2026-12-22 — **`Audio.Stream` (20.8a).** `Stream lim` (format in the field `spec`): `create lim s cfg device`, app side `write b`, `setPaused`, `setGain`, `flush`, `stop drain`, `status`; device events `deviceStarted`, `deviceFailed reason`, `deviceUnderflow`; output `take credit : Pcm × Stream lim` and `demand n : Result (Pcm × Stream lim)` (n at most `lim.audioQueue`); reads `contents`, `deviceSpec`, `latency`, `cap`, `phase`, `isClosed`, `isDrained`, `serving`, `quiescent`. For 20.8b and 20.13: `take_of_quiescent`, `take_of_not_serving`, `size_take_le`, `whole_take`, `framesOf_take`, `handed_take`, `History.faithful`. "Drained" means the queue is empty; the device may still be playing its own buffer. `st.queue.cap` hides `st.spec` as an implicit argument, so `split` and `rfl` fail under an `if`: state facts through `Stream.cap`, and prove one equation for the whole result (`take_cases`).

* 2026-12-22 — **`Pulse.Wire.Request` (20.11a).** `Request`: `auth cookie`, `setClientName name`, `create stream`, `delete ch`, `cork ch paused`, `flush ch`, `drain ch`, `latency ch`; `Request.encode lim tag r` gives the whole frame; `r.command.code`; `Cookie.ofBytes`, `Cookie.zero`; `Request.Stream {spec, name, buffer, syncId, corked}`; `Buffer {target, capacity?, prebuffer?, minRequest?}`. The scripted peer uses `Request.Packet.decode` or `Frame.scan` then `ofFrame`. Left to the client and stream tasks: audio of whole frames (M-7b) and different sync ids. `LeanGtk.Audio.Request` and `LeanGtk.Pulse.Wire.Request` clash when both namespaces are opened.

* 2026-12-22 — **`Pulse.Wire.Message` (20.11b).** `ServerMessage.decode lim payload`, `ServerMessage.ofFrame lim frame : Result (Option ServerMessage)` (audio frames give `none`), `ReplyShape` (`auth`, `clientName`, `created`, `latency`, `ack`) with `decodeReply lim shape payload` on the whole payload, command and tag included; `ServerError.accessDenied`, `.noEntity`; model server `ServerMessage.encode` and `Reply.encode` for scripted sessions. 20.13 adds credits as `Nat` (one message may carry 2³²−1) and compares the returned spec with the one it asked for. The channel of underflow and started is an `Option`: 20.17 confirms it.

* 2026-12-22 — **Buffer sizes of real servers (measured after 20.11b).** The decoder refuses a create reply whose target, prebuffer or minimum request exceeds the cap. With 12 combinations asked, PulseAudio 17.0 always kept that rule; pipewire-pulse 1.4.2 broke it once, when asked for a prebuffer and a minimum request of 65536 with a cap of 8192, which it echoed. **20.13 never asks for a prebuffer or minimum request above the capacity.** Both servers accept a prebuffer of 0 (start at the first byte), which `Request.Buffer.Valid` refuses: change that if 20.13 needs it. Defaults seen: cap 4194304, target 384000 bytes at 48 kHz stereo s16le.

* 2026-12-22 — **`Audio.Fast` (20.22a).** A module that imports `LeanGtk.Audio.Fast.All` compiles the usual names (`Pcm.convert`, `gain`, `fade`, `mixFrames`, `mix`, `resampleChunk`, `resample`) to the fast twins. `csimp` does not reach functions already compiled in the reference's module, so each wrapper needs its own twin. A test of fast against reference needs renamed copies of the reference bodies, tied by `example … := rfl`, or `csimp` makes both sides the same code. `Int64.ofInt` commutes with `+`, `-` and `*`, so ranges are needed only at a comparison, division, shift or store. For `scripts/codegen-hot.txt` only the leaf functions qualify: the loops use small `Nat` indices, which the guard rejects.

* 2026-12-22 — **Proof and code recipes (wave S5).** `x < 4294967296` in compiled code emits `lean_cstr_to_nat` outside an initialiser: write `≤ 4294967295`. A `match r with` in a statement after a named hypothesis about `r` captures it and blocks `rfl`: put the table in a `Spec.Parts` function. `rfl` fails on concrete `ByteArray` appends; `decide +kernel` closes them without an axiom. `lemma ..` also fills arguments hidden behind a definition: write `lemma _ _`. `StateT` bind on `Fields` does not unfold with `show`: prove it once with `cases x vs <;> rfl`.

* 2026-12-22 — **`Audio.Session` (20.8b).** `Session.empty lim output` (`none`: each stream keeps its own format), `handle : Request → Step`, `event : Event → Step`, `step : Input → Step`. `Step` has `session`, `answer : Option Status`, `pcm : Option Pcm`, `actions`, `log : Option Error`. `Action`: `open key id spec latency cap`, `cork key paused`, `flush`, `drain`, `close`, `ready key`. `Event`: `started`, `failed key reason`, `lost reason`, `underflow`, `closed`, `take key credit`, `demand key n`. The device side uses a fresh `StreamKey` for each opened stream, never the app's id. **A device layer answers every `drain` and `close` with `closed` or `failed`, or the place stays taken.** For the poll timeout (20.14): a clocked device ticks only while `needsClock`; a credit device writes for the keys in `waiting`. A demand without an entry gives `pcm = none`: the device fills in its own silence.

* 2026-12-22 — **`Pulse.Address` and `Pulse.Client` (20.12).** `Address.server env`, `Address.cookiePaths env`, `cookieReadLimit = 257`, `chooseCookie`. `Client.start lim name cookie`, `State.receive s bytes` and `State.disconnect s` (both `Step {state, events, send}`), `State.request s key r : Result Sent`, `State.audio s channel data`. Events: `authenticated`, `ready`, `reply entry body`, `error entry code`, `notice message`, `failed reason`. `Failure.reconnect` is true exactly for access denied with the zero cookie; the loop owns the wait and the attempt count. `State.audio` checks neither credit nor lifetime: that is 20.13's part (M-7 b, c). Proof tools: `Client.History` with `run` and `accounted`, `State.receive_append`, `request_ok`, `request_iff`.

* 2026-12-22 — **`Audio.Clip` and `Audio.Voices` (20.21a).** `Clip.ofWav`, `ofPcm`, `ofSamples`, `tabulate lim s n g` (for tones); `Voices.create lim s`, `play c cfg : Result (VoiceId × Voices)`, `render n : Result (Pcm × Voices)`, `stop`, `stopAll`, `setGain`, `setLooping`, `isPlaying`, `count`, `oldest`. `PlayConfig {gain, speed, looping}`; a speed of 2/1 is twice as fast. A handle belongs to the pool that gave it; use in another pool is not detected.

* 2026-12-22 — **Proof recipes (wave S6).** `omega` ignores facts typed with an `abbrev` of `Nat`: use `Nat.lt_of_lt_of_le` and similar. `⟨a, fun _ => nomatch h, b⟩` and `⟨fun h => by cases h, …⟩` swallow the comma: put the `fun` or the `by` block in parentheses. Inside a theorem `X.step`, a bare `step` in `simp only` is the theorem itself. `match r, h with` on a dependent hypothesis leaves unusable side conditions: use a helper and `cases r`. A kernel "deterministic timeout" after the tactics succeed comes from large `show` or `rfl` steps: add small projection lemmas. Private definitions of another module still unfold by `rfl`. Chunk independence with equal states needs a state that depends on the total only: read the fewest inputs (`inputsFor`) and serve what is left.

* 2026-12-22 — **`Audio.Null` and `Test.Audio` (20.9).** `Null.Rig` joins a session with the silent device: `Rig.start lim output limit`, `Rig.takeOver session reason` (the fall-back of 20.14), `Rig.request q : Reply {rig, answer, log}`, `Rig.event`, `Rig.advance d`, `Rig.nextTick : Option Nat` (from the last advance). **The driver advances to the current time before it handles a request**, or a new write is charged for the time before it. `LeanGtk.Test.Audio`: `run requests cfg lim`, `replay style cues output limit lim`, `Outcome.{answers, log, tracks, pcm, toWav, status}`, and the conformance suite `Script.conformance`, `Script.all`, `Script.differences` for 20.17 and 20.19. Goldens are in `Tests/golden/audio/`.

* 2026-12-22 — **Design of the 20.13 machine, for 20.14 and 20.17.** One step holds the session and the client: `State.start`, `State.step : Input → Step`. The prebuffer is one frame, so short sounds play at once and `Request.lean` needs no change; the cost is less cushion against underruns, which 20.23 measures. A flush keeps the old credit and adds none; the protocol notes do not say what servers do, so 20.17 checks it. Cork, flush, latency and drain go out one at a time per stream, and repeated pauses are merged.

* 2026-12-22 — **Proof recipes (wave S7).** `unfold f` on a definition used under binders also rewrites the other occurrences: prove one equation for the single use and `rw` with it. `split <;> simp` fails on an unreduced `if false = true`: add `Bool.false_eq_true` to the `simp only` first.

* 2026-12-22 — **The environment scans can run three at a time.** The 26 scans of `check-hygiene.sh` are independent; a pool of three, each started only with 3.5 GB available, gave the same output in 61 s on a quiet machine instead of 148 s. With the lanes above the 23 gate steps took 125 to 184 s.

* 2026-12-22 — **`Pulse.Playback` (20.13).** `State.start lim config cookie : Result (State × ByteArray)`; `State.step : Input → Step`. `Input`: `request`, `receive`, `disconnect`, `lose`, `expire`, `reconnect`, `silent`, `measure`. `Step`: `state answer pcm silent heard hello packets send positions lost retry log`; `State.holds key`. Everything due is sent in one pass (`Step.settle`) after the input is taken in, so nothing due means nothing sent. What `Step.silent` lists goes to the silent device. The machine assumes nothing about an answer from the server: deadlines are the driver's, through `lose` and `expire`. For proofs: `History.run`, `History.good`, `History.sound`, `State.Due`, `State.step_rest`, `State.settled_step`.

* 2026-12-22 — **A missing `@[csimp]` import gives no warning (20.22b).** The stream path ran the slow reference kernels until `Audio/Stream.lean` imported `Audio.Fast.All`. To see which function runs, read the callees in `.lake/build/ir/…/X.c`, not the imports. The codegen guard cannot list the buffer loops, because they count with small `Nat` indices; it checks the per-sample functions that they inline.

* 2026-12-22 — **Proof recipes (wave S8).** `if_pos` and `if_neg` are deprecated: use `ite_eq_left` and `ite_eq_right`. With `{ s with … }` goals a lemma with `rfl rfl` can unify with the wrong slot: name the slot (`(x := s)`) or use `refine f ?_ g`. `lean -o` on a repository file works only from the repository root.

* 2026-12-22 — **The test program has shards.** `tests --shard I/N` runs every N-th suite from the I-th on; N processes together run each suite once. Three shards took 59 s instead of 162 s with the same 279 results. Suites must not share temporary files (today none do). `lake exe tests` without arguments is unchanged and is what `scripts/gate.sh` and CI run; any other argument is now an error.

* 2026-12-22 — **`Audio.Mac` (20.19a).** `State.start lim output`, `State.step : Input → Step {state, commands, answer, log}`, `State.nextTick`, `run exec st input` over any monad with `exec : Command → m (Option Input)`, `Report.decode`. For 20.19b: one native handle for each key from `open` to `close`; reply `opened k none` or `opened k (some reason)`, `status k bytes` with the raw 64 bytes, `wrote k accepted`, and `failed k reason` for any other error; `pause` and `flush` reply only on failure, `close` never. Call `run (.advance elapsed)` before each request and whenever `nextTick` expires (`some 0` means at once), and serialise all calls with one mutex. Link `-framework AudioToolbox` and update the expected link arguments in `scripts/test-macos-driver.sh`. For the offline render build with `-DLGTK_AUDIO_OFFLINE`; its first 3 × period frames are silence.

* 2026-12-22 — **The macOS shim is not yet compiled against AudioToolbox (20.19a).** Its signatures were read from a public mirror of the macOS 11.3 headers; the `AudioChannelLayout` and `AudioTimeStamp` parts of the offline render are from memory. The CI job of 20.19b is the first real check. On Linux the shim is replayed against a fake with the callback on a second thread, under the address, undefined-behaviour and thread sanitizers; 12 planted bugs are caught.

* 2026-12-22 — **`Pulse.Loop` (20.14), for the driver of 20.16.** First do the one bounded cookie read, then `State.start lim config reads t`. `State.step s t event : Turn` gives `.state` and `.ops`; carry out the operations in order. `State.plan` gives `read`, `write` and `wait` in nanoseconds: round the wait **up** to milliseconds and send `Event.tick` when it ends. `State.offer` gives the buffer and the offset to write; report the count with `Event.wrote n`. `readLimit` is 64 KiB. The app's thread always wakes the worker after it queued a request.

* 2026-12-22 — **Proof recipe (20.14).** In `first | cases h | …`, `cases h` can succeed and leave the goal open: put the closing tactic first.

* 2026-12-22 — **Gate in lanes with shards.** The 23 gate steps took 98 s at load average 5 to 8 with three test shards and three environment scans at a time.

* 2026-12-22 — **Sound fuzzing (20.18).** `lake exe fuzz pulse [cases [seed [start]]]` runs about 10,000 cases per second, `lake exe fuzz wav` about 60,000. One case replays with `1 seed index`. The checkers read the protocol and the format on their own and share no code with the library. To plant bugs in proved modules, put `@[implemented_by buggy]` on the definition in a scratch copy and choose the bug through an `initialize` constant read from the environment: the proofs still compile and one build holds every bug.

* 2026-12-22 — **First runs against real servers (20.16).** A 1 s clip came back byte for byte from PulseAudio 17 and pipewire-pulse 1.4.2, no decoder refused anything, an idle session had 0 context switches in 5 s, and a stopped server delays the exit by 3.0 s. With the prebuffer of one frame PulseAudio underruns on 299 of 300 writes when an app streams at 60 Hz; with half the latency on 7, with all of it on 0. PipeWire had none.

* 2026-12-22 — **Subagents run no bulk deletes.** `rm -rf`, wildcards and paths built from variables ask the human for permission even with prompts turned off. Briefs say: leave scratch files, list them, and never join a delete with a commit or a test in one command.

* 2026-12-22 — **The gate has 25 steps** since wave S9: `fuzz pulse 20000` and `fuzz wav 100000`, about 5 s together.

* 2026-12-22 — **`Driver.Audio` (20.16).** `withSession cfg use`, `withSessionAt env cfg use` (explicit environment, for tests), `Session.handle : Request → IO (Option Status)`, `Config {applicationName, streamName, limits, log}`. `withWorker work stop use` and `pause ear wait peer writable` know nothing of Linux: 20.19b uses them; the module doc says how. An invalid application name throws before the body runs.

* 2026-12-22 — **Headers in `lakefile.lean`.** `Job.add` drops the trace of the added job, so a change of a C header does not rebuild the object. `posixSocket` uses `zipWith` now; `waylandObject` and `fontAssets` still use `.add`.

* 2026-12-22 — **Run the test program through `lake env`**, or it fails with "No directory 'LeanGtk'".

* 2026-12-22 — **`App.Audio` (20.20).** `Audio.Player ε {effect, id, spec, cfg}` with `start`, `write`, `pause`, `resume`, `flush`, `gain`, `volume`, `query`, `stop` as commands; `Audio.reply msg` is an `onEffect`; `Audio.route request? answer sound app` splits the effects between a sound handler and the app's own, in any monad; `Audio.silent` is the handler without sound; `Audio.requests` is for tests. `demo-nes --mute` opens no session; `--measure [SECONDS]` prints the stream counters (for 20.23).

* 2026-12-22 — **After every merge that changes public sound names run `scripts/check-api.sh`** and update `docs/api-additions.tsv` (4077 names, proofs included). The performance stack has its own version of this file: when the two lines of work meet, the union of the lines is right. The check is not a gate step on this branch.

* 2026-12-22 — **`pgrep -f NAME` in a wait loop matches its own shell** and never ends.

* 2026-12-22 — **Sound waits, ticks and gaps (20.16b).** `Stream.dry`: the gap after the last frame was counted. `Session.needsTick`: a device must tick (frames queued, or a gap to count); `needsClock` keeps its meaning (time matters to a stream). `Playback.State.waiting` lists what waits for more sound (`more`) or for the first credit (`credit`); `Loop.holdMargin` 10 ms, `Loop.creditLimit` 5 s, reason `Loop.starved`, input `release`.

* 2026-12-22 — **Real servers, second round (20.16b).** PipeWire plays the first click after a stream starts as silence, before and after the change (7 of 8 heard). PulseAudio's null sink drops frames when streaming starts right after the stream was opened: wait about 2.2 s before measuring. Both servers grant credit again after a flush. `with-pulse.sh` hung once after its 60 s limit; the cause was not found.

* 2026-12-22 — **`scripts/test-audio.sh [NAME...]` (20.17)** runs 14 jobs against private servers in about 30 s on a quiet machine and 50 to 70 s on a busy one; it is step 26 of the gate. A stream's status is `closed` when its last frame is handed over, before the server deletes it: compare a recording of the peer only after its summary. PulseAudio's null-sink monitor loses up to 0.2 s at the start of a stream, for an independent client too: begin a monitored test with silence. WirePlumber 0.4 (Ubuntu 24.04) has no `-p`; `with-pulse.sh` handles both.

* 2026-12-22 — **Effects and paints (20.21b).** The host handles one effect answer per turn, and a frame can paint in between. An app that streams sound waits for the answer to its write before a costly repaint. Headless raw keys carry no repeat flag: set `«repeat»` yourself.

* 2026-12-22 — **`x11-smoke.sh` needs 60 frames/s from `demo-pixels`.** It failed once in the lanes with 48.7 at load 12, while two subagents were building, and passed 3 of 3 alone at load 6 to 7 with 105. Rerun it alone before looking for a defect; the limit stays.

* 2026-12-22 — **No CI run after a push means a merge conflict.** GitHub starts no `pull_request` workflow while the branch conflicts with `main`, and reports no failure (`gh pr view N --json mergeable`). Look for a run of the pushed commit, not only for failing checks. This hid three pushes of wave S10.

* 2026-12-22 — **`Driver.MacAudio` (20.19b).** `withSession` with the `Config` and `Session` of `Driver.Audio`. The root's imports choose the platform, as for the display drivers; the umbrella must not import it. `scripts/macos-lean.sh --sound ROOT.lean OUT` links a root with it. `scripts/macos-sound.sh` is the macOS CI step: offline render, then a session. An `AudioQueueStart` that takes long blocks `Session.handle` for that time.

* 2026-12-22 — **Lean C glue (20.19b).** Lean lowercases the first letter of an IO error message. The thread sanitizer needs the suppression `race:libleanshared`. `sscanf` under `_GNU_SOURCE` does not link with `leanc`.

* 2026-12-22 — **A program that a script starts often must not link the test registry.** `tests` needs 1.3 s of processor time to start (the constants of 322 suites), and three at once took over 5 s on a CI runner. `scripts/test-audio.sh` failed there in 5 of 14 jobs ("no answer to 'load' within 5 s"). Its client is now `tests-sound-client` (0.01 s), and the script takes 17 s instead of 80. A new root under `apps/` must be a default target (hygiene needs it built) and, if it is a test program, stand in the `--exe` case of `check-hygiene.sh`.

* 2026-12-22 — **The macOS shim against the real AudioToolbox (20.19b, CI run 51179871292, macOS 15.8.3, SDK 15.5).** It compiled without a change. The offline render is byte-exact in four formats (16 and 8 bits, mono and stereo, 22,050 to 48,000 Hz) after exactly 1,536 frames of silence. The runner has a virtual sound device: a session's 14,400 frames were taken and it ended in 44 ms. Nobody listened, and real sound cards were not tested. Read a job's log with `gh api --allow-escape-sequences repos/OWNER/REPO/actions/jobs/ID/logs`.

* 2026-12-22 — **Pacing measurements (20.23).** PulseAudio's null sink takes no sound for up to 2 s when it was idle, and Lantern Bay then drops six or seven full queues (66,000 to 76,000 frames); with another silent stream on the sink it drops none. Ending `xvfb-run` leaves its command and Xvfb running: end the command itself. Both null sinks run on the machine's own timers, so they say nothing about the drift of a sound card.

* 2026-12-22 — PR #18 landed on main. The phase 20 branch-only loop scope is removed. Sound is merged, release is 21, S9 must join the controls. Use scripts/with-pulse.sh for private sound servers. All subsequent waves merge updates to origin/main before work.

* 2026-12-22 — The S9 control must emit rows in Tests.Bench.Audio.run under the existing capability rule. The helper returns rows. Older 13-metric trials are readable with an explicit missing-S9 warning.

* 2026-12-23 — PR #20 preserves rectangular damage through equal clips and paired containers. Single-widget hover and broad motion have different costs. Many siblings make the old renderer repeat linear GRegion membership checks. Use the original pre-PR control for joint timing.

* 2026-12-23 — The adopted layer cache lives with Runtime.Cache and Runtime.Rendered. See docs/migration/editor-control.md for constructors and opting into the prepared editor. Transfer.rectBytes and scaleNearestBlocks were confirmed in generated C. Keep PR #20 in subsequent trials.

* 2026-12-23 — Construct a new LayoutSession for each changed measured tree. Snapshot.Incremental.step fixes the context and program, compares the entire model and requires explicit dirty state after outside edits.

* 2026-12-23 — Runtime.Input.stepAccessible requires the previous cache with its exact state. Choose .everySample for custom path-sensitive clients. Root-level keyed moves do not optimize every nested reorder.

* 2026-12-23 — A strict let binding computed the entire Route.batch before motion reduction. Delay full dispatch to fallback, and retain all samples for path-sensitive clients. Two macOS imports now qualify Mac.Transfer explicitly.

* 2026-12-23 — PR #20 merged on main at ae3b618. The sync produced no file changes because 7af41a6 was already included in phase 17. The quiet-host wrapper also works for single-arm final measurements.

* 2026-12-23 — Carry the tree arena across clears in one window lineage. Every replacement invalidates all old handles, even with identical node ids. Checked replacement repacks the keyed result.

* 2026-12-23 — Rope fast splices require certified single-byte graphemes. Use compact to release retained backing arrays. Contextual edits use reference segmentation.

* 2026-12-23 — Band normalization changes partitioning. Compare region membership on signed points. The per-strip scan can take quadratic time.

* 2026-12-23 — Input.stepAccessible retains the model through publication. The native control exposes sharing of both the model and its pixels. Follow-up 18.2c.

* 2026-12-23 — Intern pools retain distinct values. Bound their inputs and use table-specific symbols. Full Counter startup demands all three mandatory faces even with lazy tables.

* 2026-12-23 — Keep priorFocus out of line so accessible updates can release the old state. Inlining the projection retained the model and its pixels.

* 2026-12-23 — The memory probe synchronizes at checked frame boundaries and excludes timing-log storage and in-frame peaks. Each invocation needs a fresh output directory.

* 2026-12-23 — **Hidden copy at a function boundary (18.6a).** A helper that returns `s.bytes` directly makes the compiler borrow `s`, so the first write copies the whole buffer, while `dbgTraceIfShared` at each handoff stays quiet. Return the buffer inside a constructor. Test in-place claims by comparing buffer addresses before and after the call; a handoff trace cannot see a copy inside it.

* 2026-12-23 — **Objects seen by a task (19.1).** `lean_is_exclusive` is false for any object a `Task` has captured, even with one owner left, so its next write copies. Never capture a buffer, `PaintedTree` or arena that is updated in place later; capture the display list.

* 2026-12-23 — **Benchmark inputs (19.1).** A call with constant arguments is lifted to a persistent global or merged with an identical call: false "shared" results and 0 ms timings. Make the input depend on runtime data.

* 2026-12-23 — **Ownership probes (18.6b).** Reading an array inside its container adds an owner and reports it as shared; move the array out first. `isExclusiveUnsafe` and `ptrAddrUnsafe` behind `implemented_by` work inside a test suite without a probe flag; allowed under `Tests/` only. `Array.shrink 0` keeps the storage of an unshared array.

* 2026-12-23 — **The codegen guard rejects loops with `Nat` indices** and also flags a retain that sits only in the branch for a shared accumulator. Do not list such loops in `scripts/codegen-hot.txt`.

* 2026-12-23 — **Running the test binary directly** needs `lake env .lake/build/bin/tests --shard I/N`: the elaboration-time suite looks up `LeanGtk.olean` in the search path. In lanes the gate took 331 s, of which `check-hygiene.sh` was 281 s (one environment scan per executable root, in sequence).

* 2026-12-23 — **Suspended sandbox.** Clock time can run far ahead of `uptime` when the host sleeps. Compare the two before calling a subagent stuck.

* 2026-12-23 — **MIT-SHM facts confirmed on Xvfb (19.2a).** `AttachFd` needs version 1.2. An id outside the client's grant gives `BadIDChoice` before the server looks for the descriptor; a missing descriptor gives `BadMatch`. `Pool.plan`, `write`, queue, `commit` with the serial, `observe` for events; `none` from `plan` means `PutImage`.

* 2026-12-23 — **Wiring 19.2b.** Touches `Sequence.Operation`, `Resources.inspect`, `Ids.Kind`, `Wire/Reply` and the `Client` handshake too. `Socket.fd` is private in `Driver/Posix.lean`. Flush earlier output before `Segment.attach`, send the rest of the packet normally, then make a round trip. `Client.receive` closes on every error, so the pool's own serials need an exception, as `receiveSettings` has. On a resize detach and create a new pool.

* 2026-12-23 — **`lake build LeanGtk:static` contains the C objects;** linking them again gives duplicate symbols.

* 2026-12-23 — **Wayland frames (19.5a).** The live path writes only what a buffer missed. Frames are never dropped or reordered between `enqueue` and `flush`; damage would be lost if they were. `Conformance` keeps the mapping between frames and checks the whole buffer.

* 2026-12-23 — **Specs in a namespace.** `make_specs_csv.py` rejects `namespace LeanGtk.Spec.X`; nest `namespace X` inside `namespace LeanGtk.Spec`. Importing `LeanGtk.App.Frame` into a file that opens `Wire` makes `Frame` mean `LeanGtk.Frame`.

* 2026-12-23 — **The hygiene guard rejects any identifier named `admit`.** Editing a test while guards run makes `check-codegen.sh` stop with "run lake build first".

* 2026-12-23 — **`check-hygiene.sh` runs its environment scans three at a time** (`HYGIENE_JOBS`): 88 s instead of 281 s. A failing or killed scan fails the guard; both were tried. The whole gate takes 132 s in lanes on a quiet machine.
* 2026-12-23 — **A local gate can pass on leftovers that CI lacks.** `scripts/check-codegen.sh` reads the generated C of every module under `Tests/`, but `lake build tests` compiles only registered ones, so CI failed on `Tests/Backend/X11ShmLive.lean` in wave 143. Build with `lake build && lake build tests Tests`; `gate.sh` does.
* 2026-12-23 — **X11 through shared memory (19.2b).** `Multi` outputs `fills`, the host copies and answers `.filled ok`, and only then the put is queued. Two windows can both send attaches before the first refusal arrives. A client that has not read its resize yet draws past the window edge, so a model server must clip, not reject.
* 2026-12-23 — **Proofs about `for` loops.** When two `match` terms print the same but do not unify, state the lemma over an abstract step function.
* 2026-12-23 — **IOSurface reuse (19.5b).** `IOSurfaceIsInUse` may still say "free" just after assignment, so also exclude the surface on the layer. Black-on-white test scenes hide a red/blue swap; use a coloured background.
* 2026-12-23 — **X11 timing tests (19.4).** Park the pointer outside before launching and wait for the first painted frame. Compare with a known neutral image, not with "no change for 80 ms". `check-specs` also requires a property ID in SECONDARY docstrings.
* 2026-12-23 — **Profiling (19.7).** Preload a sampler inside `taskset` and `timeout` (`taskset -c N env LD_PRELOAD=…`), or the wrapper overwrites its output. `lean_byte_array_push` is an out-of-line call per byte; copying once and using `uset` in place was about 7 times faster. `lean_nat_gcd` from `Rat` is on the stack in 49.6 % of S1 and 57.4 % of S6 samples: path flattening is the next large item.
* 2026-12-23 — **Pointer tests on Xvfb (19.8).** Xvfb resets when its last client disconnects and puts the pointer back at the centre: keep a connection open, or a move made before launch is lost. `XSetInputFocus` sends FocusOut to the window under the pointer. A clicked button gains a focus ring, so take hover references after the click.
* 2026-12-23 — **Lean build and proof notes (19.3a).** `lean -o` straight into `.lake/build` leaves out the package name and breaks later links; use `lake build <module>`. `omega` does not see through `Instant` and `Duration`: `simp only [Instant,Duration] at *` first. Use shifts on `UInt64` instead of `2^32 * x`.
* 2026-12-23 — **In-place byte kernels (19.9).** Copy the run in bulk with `copySlice`, then exchange channels with `uset`: no push per byte, and the source is never written. `@[specialize]` on an enum argument did not specialise the loop, but the C compiler moved the test out. State a rewrite lemma about a fold step with an explicit `fun out i => …`.
* 2026-12-23 — **`Rat` and `csimp` (19.12).** `lean_nat_gcd` goes through GMP even for small numbers, so every `Rat` operation is expensive. `@[csimp]` on `Aff.mul` does not reach `m * n`; a second theorem on the instance (`@Aff.instMul = @mulInst`) does. TrueType outlines mix denominators 1 and 2 (implied midpoints). `tests --shard I/<number of suites>` runs a single suite.
* 2026-12-23 — **Closure-free loops (19.10).** `@[specialize]` on a tail-recursive loop with a function argument does remove the closure; let the step return `{t // t.size = b.size}`, which costs nothing and carries the size proof. Two equal pure calls in one test are merged by the compiler, so the buffer is shared and an in-place check fails falsely: use different seeds, and pass the surface through the address probe. `omega` treats `USize.size` and `2 ^ numBits` as different.
* 2026-12-23 — **Frame pacing (19.11).** Passing a computed pace to `Clock.advance` changes the schedule without touching its theorems. Darwin has no `ppoll`; strict `-std=c11` hides `sigaction` in the ABI test. `check-specs` does not accept `R-NES-*` alone as a property ID.
* 2026-12-23 — **Fallback closures (19.14).** A closure-based fallback in an `else` branch can be allocated before the test, on every fast call: put it in a `@[noinline]` function. `omega` does not reduce projections of a structure literal; pass the witnesses explicitly.
* 2026-12-23 — **Tables behind closures (19.13).** "Build a table, then return `fun p => …`" can compile to one function that rebuilds the table on every call (S6 rebuilt a mask for every byte of a layer). Pass the table to a separate sampler as an argument, and check the arity in the generated C. `Int` arithmetic needs no 64-bit budget when a few operations per call are enough.
* 2026-12-23 — **`perf` works in the sandbox (19.15), contrary to Plan.md §8.2:** preload `/lib/aarch64-linux-gnu/libtinfo.so.6`, then `perf record -F 4999 -g -e cpu-clock` gives complete stacks. `rw [f]` can fail on a structural function with nested matches; `rw [f.eq_def]` works. With `LeanGtk` and `Sfnt.Glyf` both open, `Point` is ambiguous.
* 2026-12-23 — **Proof hygiene (19.3b).** A `match` inside a `do` block captures later hypotheses and breaks `generalize`: move it into a named function. `first | … | sorry` builds without a warning if the last branch is never used; only the hygiene scan finds it.
* 2026-12-24 — **Small buffers (19.16).** `ByteArray.copySlice` defaults to `exact := true`; pass `false` when appending to a buffer without reserved room. "Reads past the end give 0" lets one equation state both the written prefix and the cleared rest of a buffer. A wait loop with `pgrep -f` matches its own shell and never ends. Restoring `Tests/Registry.lean` makes the build stale, and `check-hygiene.sh` then fails until a rebuild.
* 2026-12-24 — **Mutants and series (19.4b).** C from plain `lean -c` lacks Lake's `lp_lean_x2dgtk_` symbol prefix, so a planted fault links against the original code and seems to pass. `latency-test.sh --pair` rebuilds every round: do not edit sources during a series.

## Decisions and deviations from the design document

* 2026-12-12 — Plan.md §10 lists the decisions made at planning time (rebuild not bind; Lean wire-protocol clients; sans-IO runtime; no `Float`; single-pass layout; MIT; toolchain v4.36.0; no Lake dependencies; pinned assets). They are part of the design document, not deviations.
* 2026-12-12 — Proved code is ported from safe-pdf starting at commit `c5e694d63eff613103037b9c273ecb072ad8a8ba` (branch `phase-14-signature-verification`). A task that ports from a later commit records it in `docs/ported-code.md`.
* 2026-12-12 — Phase 0's branch `phase-0-infra` is cut from local `main` (178f1d7, the unpushed seed commit) rather than `origin/main`, so PR #1 carries the plan, ledger and CLAUDE.md along with the skeleton; `main` is never pushed by the loop.
* 2026-12-12 — Wave 1 ran the `new` task 0.8 alongside the `solo` task 0.1: 0.8 touches only docs, so it cannot conflict with the skeleton.
* 2026-12-12 — G-4's third clause ("under `Lim`, no fixed-width operation in an optimised path overflows") is not stated yet: no optimised fixed-width path exists. It is to be stated and proved with the first fast path (phase 15/16), not weakened. Recorded in `LeanGtk/Spec/Correctness/Numbers.lean`'s module doc.
* 2026-12-12 — R-6 (b) is stated on the `Nat` channel function (`overChan sc dc sa ≤ overChan sa da sa ≤ 255` given premultiplied inputs), since `Rgba` carries the invariant in its type and a statement about `over₈`'s output alone would be vacuous.
* 2026-12-12 — Rounding for compositing and snapping is round half up (`⌊q+½⌋`); for `over₈` ties cannot occur (denominator 255), so it equals round-half-even there.
* 2026-12-12 — `deriving Storable` lives in `LeanGtk/Dev/StorableDerive.lean` (not `Core/`, as task 1.9's Owns said): the environment scan rejects its `initialize` and elaborator code in the verified tree. Consequence: verified-tree modules cannot use `deriving Storable` (they may not import `Dev/`); they write instances by hand or are derived in app/test code.
* 2026-12-12 — Task 1.3: geometry types are generic over a `Coord` class with `Len` (logical) and `Int` (device pixel) instances, so G-1 is proved once for both. G-1 is read as: `⊆` is point-set inclusion; `∩` commutative and associative as rectangle equalities; `a ∩ a = a.normalize`; "one normal form" = empty rects normalise to `GRect.empty`, operations return normal form, and two normal-form rects with the same points are equal; `∪` of rectangles is the bounding hull.
* 2026-12-12 — Task 1.6: `Surface.get` clamps each colour channel to alpha (always a valid `Rgba`) and `Surface.Premul` is a separate preserved predicate, instead of a proof field the loops would have to carry. R-10's second half is stated under `Premul`: `rectBytes` has size `4·bw·bh` and byte `4*(j*bw+i)+k` is the encoded pixel `(x0+i, y0+j)` of the clipped rectangle.
* 2026-12-12 — Task 2.1: `Raster.Config` keeps safe-pdf's default caps until task 2.1b moves them into `Limits`. Drawing before the first `moveTo` starts at the device origin, as in safe-pdf.
* 2026-12-13 — R-7 (task 2.2): "exact length of the inside set" is read with crossings rounded down to a whole subpixel, as safe-pdf's filler computes them, so task 2.3 can prove `fill = spec` exactly. Additivity is proved for exact per-line lengths and pixel areas; the union's byte is within ±1 of the sum of the two bytes (each is rounded separately). That `polygonEdges` output is always closed is not proved (tested on tilings).
* 2026-12-13 — R-8 (task 2.5): "bilinear weights sum to exactly 256" holds per axis (`256−f`, `f`); the four tap weights sum to 256². Both are proved. Gradients have no matching R-id; their specs are SECONDARY citing R-0 and R-6 (b). No "within 1 of round(rampQ)" bound is claimed (stops closer than 2⁻¹⁶ can make the quantised ramp jump).
* 2026-12-13 — Task 1.8: the fast fixed-Huffman encoder is tested byte-equal to the ported `Deflate.Ref`, not proved equal; CRC-32, Adler-32 and stored deflate fast paths are proved (`@[csimp]`).
* 2026-12-13 — Task 2.4: only the Rat reference stroke geometry is ported; safe-pdf's integer/64-bit stroke paths, GeoTable and streamed strokers are left for the performance phases (16).
* 2026-12-13 — Task 2.1b: raster caps live in `Limits` (`rasterTol`, `vSamples`, `curveSegCap`, `coordLimit`, `arcSegCap`, `maxDashSteps`); `Raster.Config.ofLimits`, `Config.ofLimits_default` (`rfl`).
* 2026-12-13 — Task 1.11 changed `scripts/check-hygiene.sh` (not in its Owns): each executable root is environment-scanned in its own run (two roots both define `main`); coverage unchanged. Accepted.
* 2026-12-13 — R-11 (task 2.7): rounding is round-half-up `(s+r)/(2r+1)` (no ties, odd window); blur radius R = box radii (R+2)/3, (R+1)/3, R/3.
* 2026-12-13 — Task 2.12 split into 2.12a (inflate) and 2.12b (PNG decoder and decode∘encode). Inflate's stored round trips are SECONDARY (no §4 id fits a codec round trip; cites B-2 by analogy). `Limits` has no decompressed-bytes field yet; callers pass the `LimitKind` and limit.

* 2026-12-13 — Task 3.1 pins Unicode 17.0.0 from unicode-org/unicodetools@dab2709cbea876ec702b6cb150921e8e611e4891, unicodetools/data/ucd/17.0.0, Unicode License V3. Individual hashes in assets/unicode/SHA256SUMS (manifest SHA-256 7dac6357f282577ccc79ff904e03569854e2b91ab766a137264f7ebbc35cba8a). Regenerate offline with python3 -I scripts/gen-unicode.py.
* 2026-12-13 — Task 2.10 uses an optional box. Transformed raster payloads may have no known finite box, so pruning is conservative. Opaque membership is exact by monotonicity between transparent and opaque white. Task 2.12b3 accepts padding after the zlib trailer within IDAT, checks exact inflated length and rejects data after IEND.

* 2026-12-13 — Task 2.13 counts clip tests, rows and pixel visits in the clipped hull (including holes), nodes, glyphs and raster fill steps. Geometry preparation, blur and sampling are primitive operations in this cost model.

* 2026-12-13 — The port keeps the safe-pdf cap of 64 cmap encoding records and explicitly rejects excess records. Unsupported cmap formats are skipped. Legacy names outside Unicode and Mac Roman are available as raw bytes.

* 2026-12-13 — Task 2.12b4d follows the stored-encoder scope recorded in 2.12b. The public inverse is proved for PNG-valid dimensions bounded by imageSide and side, and premultiplied surfaces. The fixed-Huffman default is unchanged. Both modes have a framing proof and a multi-IDAT regression. The default-mode theorem still assumes the zlib inverse for fixed Huffman and LZ77. No unconditional proof is claimed for that mode.
* 2026-12-13 — T-3 undo after a successful edit restores the entire buffer with positive history capacity, including at saturation. Undo cannot recover evicted history or discarded redo branches. Redo after undo restores the history when an undo step exists. All successful commands enter history, including movement. Line movement follows hard breaks.

* 2026-12-13 — Task 3.6a pins Inter 4.1 (Regular, Medium, SemiBold, Bold, Italic) and JetBrains Mono 2.304 (Regular) from GitHub releases with the SIL OFL licences. Archive SHA-256 in assets/fonts/ARCHIVE-SHA256SUMS and individual files in assets/fonts/SHA256SUMS (manifest SHA-256 6b759d439d1e3488784dd2cfef4ba9af9d6f5a7011a321af9d133810b7edc575).

* 2026-12-13 — Pair kerning accepts adjacent glyphs. The simple shaper uses horizontal kern v0 format 0 or GPOS PairPos formats 1/2 and extension 9. It does not apply mark filtering, contextual shaping or variation and device deltas.

* 2026-12-13 — Phase 3 gives no numeric time bound for the mutation campaign. scripts/fuzz.sh uses a five-minute process timeout for 100,000 cases after the build. The initial run took 39.814 s. The fuzz executable is a default target for the capability scan.

* 2026-12-14 — Added 4.13 for L-9 support at the container level. An undersized parent cannot satisfy both L-1 and L-9. Target.place returns an explicit error there. Visual paint containment, actual theme/control adoption and scroll animation remain assigned to 5.10, 8.14 and 9.7.

* 2026-12-14 — Split 5.10 into retained layout and paint, added 5.14 to prove the single-snapshot construction in phase 5 before the runtime consumes it in 6.9. The 5.2 macro registration lives under Dev to keep elaborator effects outside the verified tree.

* 2026-12-14 — Adopted the order proposed in question 8 when Event/Focus first needed Tree. The source guard now enforces Core < Graphics < Text < Style < Anim < Layout < Tree < A11y < Event < View < Widgets < App/Backend < Test. This reconciles the phase tasks with the diagram. Added permitted and reverse-edge fixtures for each required dependency.

* 2026-12-14 — 5.10a uses one layout pass with absolute logical coordinates and accumulated clips. `LayoutFonts` selects fallbacks and sizes. Buttons and fields reserve 8 × 4 logical pixels per edge and request a 24 × 24 minimum within parent constraints. ScrollView currently clips vertically.

* 2026-12-14 — 5.5 defers stateful children through `Handlers.onResolve` until the live identity is known. `View (LocalMsg μ)` carries typed local edits or `.app` messages. The decoder checks payloads before updating the store.

* 2026-12-14 — 5.9 emits departures before arrivals in preorder using callbacks from the snapshot that owned the node. Task ownership and delivery are pure. Host cancellation belongs to the driver.

* 2026-12-14 — 6.4 uses 5.10a geometry so fully clipped nodes cannot receive focus. Both landed in dependency order within wave 22. Modal restrictions remain in 10.4.

* 2026-12-14 — Split 6.9 into bounded queues, scheduling, input routing, frame generation, and runtime integration. If a full queue has no coalescible motion, apply backpressure by returning the unaccepted input for retry to preserve critical events (S-7).

* 2026-12-14 — 5.10b paints inward borders, light/dark and increased-contrast defaults pending themes. 6.7 adds `TextBuffer.insert_text` beside the private splice implementation so the IME proof can identify the exact text after a commit.

* 2026-12-14 — The phase 5 example file grows with the public APIs. Tasks 6.11, 7.12, 8.15, 9.10 and 14.10 carry the UI harness, driver, widget, animation and consumer examples respectively.

* 2026-12-14 — 5.12 includes the proof-preserving mask preparation fix in Tree/Paint. An interpreted 176 × 188 counter render took 38,319 ms before and 299 ms after on this machine with identical PNGs. The preview uses packaged fonts and natural layout within a 640 × 480 viewport plus eight pixels around the content.

* 2026-12-14 — 6.9d uploads one clipped bounding rectangle for a nonempty change. An interpreted 176 × 188 counter transferred 132352 bytes for a full frame, 74976 after increment and zero when unchanged. The first PNG matched the earlier counter byte for byte.

* 2026-12-14 — Task 6.9e is split between ordered command processing and the final Runtime.step integration. Phase 7 wire basics precede connection setup.

* 2026-12-14 — Split command execution, host input and final step composition to expose overflow and timer behavior separately. The menu command table in 10.3 will live in App/MenuCommands.lean since App/Commands.lean owns runtime command processing. Split the X11 request codec and reply and event parsers at framing boundaries.

* 2026-12-14 — 7.4 separates sequence matching, resource lifetime tracking and the integrated X11 client. For 7.5 pin `keysymdef.h` from x11proto-dev 2024.1-1+deb13u0+dhi0, SHA-256 `4ba0724695c817a08b4ea3a79c5e8a52e0798cc8d5906281b10f89dc6225208d`. Vendor the input with its copyright and permission notices for reproducible generation without system headers.

* 2026-12-14 — 7.2c uses shared field codecs from 7.2b, built and checked first in wave 28. Typed windows accept a 32-byte event payload for SendEvent. Higher-level event semantics and resource lifetimes belong to translation and the client.

* 2026-12-14 — Split 7.4c into operation-specific resource checks and the client that consumes those checks. This keeps the actual operands, including resource-valued mask fields, in the scope of B-4 and B-5.

* 2026-12-14 — The phase 6 apps replay every step and compare two named PNGs per script. Use the 320 × 198 Counter with background RGB (242, 246, 251) and the same font configuration for the Xvfb check. Resource handling in 7.4c1 rejects reparenting, save sets, bulk subtree destruction, foreign windows and SendEvent except ClientMessage pending dedicated support.

* 2026-12-14 — 8.3 pins Lucide to `lucide-icons/lucide` commit `7961637f99e08acb2077d3c1565582f0aec8cd5e`. Retain the distributed Lucide ISC and Feather MIT notices and verify the archive and selected SVG hashes.

* 2026-12-14 — Wave 31 connects semantic palette lookup and exact type sizes to the existing layout and painter. Increased contrast now uses white on black in the dark scheme. Reviewed and updated only Tests/golden/api/toolbar.png for its intentional change. Standard dark field colors remain covered. Custom drawing receives a snapped device frame, scale and foreground and is clipped at that frame.

* 2026-12-14 — Wave 32 ties paint to the immutable control snapshot and invalidates visual-only changes. The counter replay now checks eight publications and exactly two model updates. Reviewed the three changed focus goldens (form-required, todo-progress, todo-cleared). An explicit foreground on a custom button fill also colors its inner focus ring.

* 2026-12-14 — Phase 7 frame budget: a full-window native nearest opaque image can be its own front buffer. Presentation.direct_eq proves equality to a cleared reference frame. A six-frame native 256×240 generated RGB24 run including snapshot, dirty calculation and BGRX upload packing took 5.85–6.13 ms per frame without X11 transport. One transparent source pixel forces fallback, tested against the reference.

* 2026-12-14 — Wave 33 adds typed adjustments to event routing, message mapping and accessibility. On single-line fields each mandatory break cluster becomes one space. Clipboard hooks return explicit command requests. A cut proposes the edit pending successful writing. The viewport estimates scrollbar space from intrinsic dimensions to preserve one-pass layout. Custom layouts with inaccurate heights may reserve unused space or overlap the track.

* 2026-12-14 — Wave 34 added a 106-line local filesystem socket shim and Lean driver bindings. The ASan/UBSan C socketpair campaign passed with leak checks enabled. Twenty-four private native Xvfb trials passed with leak detection disabled. Full native LeakSanitizer reported 1480 B in 153 GMP and C++ allocations, no shim frames. Isolated native runs with and without X11 reported the same 128 B in 12 Lean initialization allocations. Recheck at release.

* 2026-12-14 — At startup the local X11 driver accepts an explicit display and authority path, with DISPLAY, XAUTHORITY or HOME fallbacks and a local hostname check for FamilyLocal records. Anonymous setup requires an explicit empty authority path. Embedded typefaces need no file reads. The Lean driver now occupies 297 physical lines.

* 2026-12-14 — C-0 couples the host output statements with a strict executable scan for shipped apps and a driver-wide primitive allowlist. The scan checks Lean call edges. Review arguments and native implementations separately as documented in docs/safety.md.

* 2026-12-14 — A zero-duration animation snaps to its target at the start, resolving the overlapping A-2 endpoint clauses consistently with X-7. Positive-duration spring retargeting preserves fractional position and velocity. A fixed 4 ms implicit integrator with 16 guard bits uses a predetermined bounded deadline and snaps exactly there. The endpoint guarantee does not assume numerical convergence.

* 2026-12-14 — Transactions compare model targets by owner and full ancestor lineage. They cover frame, text origin, opacity and resolved foreground and background. For a single coalesced input batch (V-5), the last explicit request wins unless a changed implicit trigger overrides it, nearest node and innermost modifier first. Continue an unchanged live target unless reduce motion settles it.

* 2026-12-14 — ScrollMotion.update takes the prior and post-input routes, validated events and issued requests, then repair runs against the installed session. Apply the terminal write before discarding a finished track. ControlMotion samples are keyed by owner, with static palette endpoints and independent deadlines. Both still need runtime wiring.

* 2026-12-14 — The §5.6 drag modifier reports cumulative displacement in logical window coordinates, including the release sample. The default threshold is three logical pixels and existing host arena slots keep priority.

* 2026-12-14 — The multi-window headless runtime uses one application model and clock, with focus, activation ledgers and task delivery isolated by window birth. Ordered command suffixes survive capacity limits. Only stale application effects and quit may survive retirement without a response channel.

* 2026-12-14 — Plan §5.2 checked verbatim via Lean stdin. The registered PlanExamples counter retains existing colors and filters empty tags for snapshot compatibility. All three §5.6 expressions are exercised via the public interface.

* 2026-12-14 — The 12 fixed-time animation goldens use 320×164 headless surfaces and complete trace replay. They cover motion reversal, instant reduction, insertion, detached removal, press, focus and switch feedback.

* 2026-12-14 — Compose source pinned to mirror/libX11 59917d28a3c41ad22d6fc52e323cafe2cdd596d5 (1.8.12), nls/en_US.UTF-8/Compose.pre SHA-256 cba1921a6b927218a9d4c2888454ec4970ce976842ba7a6a1dc018220bf55ac0 and upstream COPYING. Select the finite printable ASCII pair and dead key subset for deterministic local composition.

* 2026-12-14 — The pinned Compose subset has 961 Multi_key pairs and 632 dead key entries. Eight results contain multiple scalars but are single commits. Reset before focus or keymap changes. The generator and checksums are under scripts/gen-compose.py and assets/compose/.

* 2026-12-14 — A foreign X11 selection requestor is a scoped reply address from a decoded SelectionRequest, never an allocated client resource. Keep ordinary resource checks intact. One active transfer and bounded concurrent refusals are supported. Session must enforce ownership intervals, timeout cancellation and output draining.

* 2026-12-14 — Unicode 17 conformance covers every pinned record without exclusions. BidiTest has 490846 records and 770241 requested directions. BidiCharacterTest has 91707 records. LineBreakTest has 19338 records with scalar and projected-grapheme checks.

* 2026-12-14 — The receive-only XDND subset covers v3–5 Copy and text/uri-list for absolute local file:/, file:/// and file://localhost/ URIs. Percent-decode UTF-8 once and reject separators introduced by decoding, controls, traversal and nonlocal names. A FileDrop.Grant records URI provenance only. The protocol does not authenticate gestures or authorize opening paths.

* 2026-12-14 — Cmd.clipboardWrite rechecks activation at handoff. Explicit Cmd.clipboardRead needs no token. Native commands use CLIPBOARD, with PRIMARY available at wire level. Refusals produce denied receipts without a paste callback, ignored by the native driver. Protocol errors still close the connection.

* 2026-12-14 — Local composition stays within the pinned Compose subset. Each physical key and its composition step share one event so queue pressure or a replaced editor cannot redirect a pending commit. External IME preedit remains independent.

* 2026-12-14 — The bounded GSUB subset supports flagless single, ligature, contextual and chained lookups with direct actions. GPOS mark attachment checks device records without applying hints and declines variation indices and unsupported flags. Shaper integration remains 11.8d.

* 2026-12-14 — Keep App and Tree independent of X11. Use Client.driveXdnd for live wire events with a fresh context from Windows.Machine.fileTargets. Never run a second XdndRoute.Receiver on those same events. Only the completed result enters Machine.fileDrop and the normal message budget.

* 2026-12-14 — One XDND drag per X11 connection. Ignore competing sources and windows until cancellation or completion. Keep one motion during type or coordinate queries. Client.State.driveXdnd_completed requires delivery and a witness of the prior drop and conversion.

* 2026-12-14 — Keep shape as the default. The opt-in shape2 shaper preserves an invisible source slot for each additional ligature component so editing retains original boundaries. It does not perform script-specific or bidirectional reordering. T-6 is checked on the resulting ShapedRun.

* 2026-12-14 — Opt-in mirroring uses BidiLayout.make grapheme levels and same-face glyphs, falling back to reflection except for missing-glyph boxes. Mirroring does not apply contextual substitutions across reordered cells.

* 2026-12-14 — Multiline input tracks the original edit history through matching same-owner model echoes. A changed external text or remount starts a new controller. Physical printable keys only hint at grouping. The text event inserts characters. Compose and IME commits use separate undo points.

* 2026-12-14 — XDND uses its own temporary requestor and property, validates the selection owner before and after conversion, and shares the bounded INCR receiver with clipboard traffic. Direct and incremental transcripts exercise concurrent clipboard requests and late packets. The native event-loop adapter remains 10.7b4.

* 2026-12-14 — The independent live XDND sender uses ctypes and Xlib exclusively in the private Xvfb test. The runtime advertises file handlers on presentation, removes registration on loss, and wakes on stalled conversions. No host path is opened.

* 2026-12-14 — Retain history only for visited multiline owners still in the active tree. Blur clears composition. A temporary replacement and underline paint preedit while the accessibility value remains committed text. If the preview exceeds the paragraph limit, paint the committed layout.

* 2026-12-14 — Notes opens built-in sample files via the toolkit chooser. File drops attach validated paths without reading the filesystem. Whole-note paste checks the document revision before applying asynchronous replies. Native titles expose status and index only.

* 2026-12-14 — Opt-in mixed-direction editor geometry keeps word selection, deletion and callbacks in logical grapheme order. T-3 and H-10 now cover every direction mode. Contextual substitutions across reordered cells remain unsupported.

* 2026-12-14 — D-Bus fixed framing checks version, type, serial, header array and total message limits plus alignment padding before dispatch. Unknown nonzero kinds and flag bits survive framing for dispatch to ignore. Field semantics and required headers remain 12.1d.

* 2026-12-14 — A small original demo font fills the five missing Hebrew shapes needed for the sample, without changing runtime font selection. The demo groups glyphs in clipped runs of twelve and falls back on validation failure. All four captures match the unsplit output.

* 2026-12-14 — Font discovery uses deterministic grant ID ordering, per-file diagnostics and explicit script preferences. Directory enumeration and startup authority are isolated in 12.5b. No runtime font search is enabled by default.

* 2026-12-14 — Honor explicit scale first, then monitor overlap with deterministic ties. Average plausible physical DPI, rounded to quarters with a minimum of 1 and ties upward. Ignore implausible or inconsistent dimensions and use the Xft fallback. Runtime changes and native negotiation remain 12.6b–c.

* 2026-12-14 — 12.5b: Driver.Config.fontDirectory defaults to none. One absolute directory, direct .ttf files only, at most 256 entries and 64 MiB. Requires Linux openat2 and trusted procfs. docs/safety.md records the capability review. Driver now uses 300 Lean lines and the Linux C shim uses 194.

* 2026-12-14 — 12.6b keeps the device extent fixed on scale changes. Cancel active gestures and reproject pointers only when the new frame publishes. RandR negotiation belongs to 12.6c.

* 2026-12-14 — 13.2 uses a worker pthread for the original program and a 128-byte flat event ABI. Readback observes the layer image before compositing. Only portable C and shell checks run on Linux. Native compilation and readback remain for 13.6.

* 2026-12-14 — The live RandR CI test uses libxrandr2 through Python ctypes on private Xvfb only. No application dependency. It may skip missing tools locally, but CI requires them.

* 2026-12-14 — Mac.Event validates aggregate flags and basic text companions without IME inference. Wayland.XkbKeymap supports a single group and conventional evdev modifiers. Includes, custom type behavior, compose and dead keys remain outside the subset.

* 2026-12-14 — 12.2c verified a private dbus-daemon EXTERNAL handshake, Hello and ListNames through a temporary transport with 17-byte reads. Native driver integration remains 12.2d.

* 2026-12-14 — 13.3b exercises the pure backend with AppKit ABI records. Native event delivery and layer presentation require the Mac driver and macOS CI.

* 2026-12-14 — 13.8e targets one v5 Wayland seat with pointer and keyboard. Touch, repeat scheduling and cursor images remain unsupported.

* 2026-12-14 — The local transport capability list separates Posix externs from font assets. Only Posix uses the effective UID primitive for EXTERNAL. scripts/test-bus-transport.sh uses two private dbus-daemon processes.

* 2026-12-15 — Wave 66 corrects earlier usage readings from the Claude status line. The project threshold is 95%. The active Codex session reported one weekly window at 58% at wave start.

* 2026-12-15 — Wayland pools use fixed-size sealed memfd files and bounded pwrite. Nonempty keymap reads require regular tmpfs files including memfd. Test the transport separately under ASan and UBSan in CI.

* 2026-12-15 — Driver.runWithBus multiplexes the private service and X11. An explicit connection failure aborts startup. A later bus failure retires only the service and records Stats.busError. The default Driver.run opens no bus. CI installs dbus-daemon for the private disconnect test.

* 2026-12-15 — The initial OpenURI codec supports HTTP(S), an empty or X11 parent and modern request handles. Notifications support plain text and standard priorities. Codec construction carries no authority to execute a request.

* 2026-12-15 — AT-SPI uses standard Accessible methods and GetAttributes extensions for exact 1/64-pixel geometry, clipped edges and the optional value. Ordinary object paths do not expose raw IdPath keys.

* 2026-12-15 — Appearance.resolve gives the portal priority per key, then XSETTINGS and application defaults. Appearance.install updates only the host bindings. Device and text scale are independent.

* 2026-12-15 — AT-SPI screen origin, numeric ranges, glyph positions and caret details require real host metadata. Missing data does not authorize fabricated operations. The Wayland endpoint accepts an explicit absolute local path only.

* 2026-12-15 — IBus.Adapter filters single-line TextInput fields. Multiline editor input remains local. The portal dispatcher allows one in-flight operation per connection and leaves producer backpressure to the runtime.

* 2026-12-15 — AT-SPI registry mode follows the current registry owner and restricts application ID assignment to it. Private parity mode with reversible IDs is for isolated test buses only.

* 2026-12-15 — 12.3d compares the exact initial Gallery tree on private Xvfb and a private bus using opt-in parity IDs and exact geometry extensions. It reads action metadata without invoking actions. Separate bridge tests cover registry and action behavior.

* 2026-12-15 — The capability grant for random bytes is limited to Driver.Run. The caps-random fixture checks rejection from an unrelated module. The driver's socket and entropy operations are reviewed code outside C-1's pure proofs.

* 2026-12-15 — Native X11 watches XSETTINGS. Transcript startup remains opt-in. The private Xvfb test checks settings changes, lost properties and manager replacement against rendered pixels.

* 2026-12-15 — CI runs scripts/test-bus-run.sh --desktop with separate private daemons and one private X server. It requires each of bus disconnect, Gallery parity and portal delivery to report success.

* 2026-12-15 — Driver.runWithBus app (Driver.settings address) explicitly enables settings on the supplied local connection. An opening error fails startup. A later owner loss or transport failure clears portal overrides and reveals the current XSETTINGS values.

* 2026-12-15 — The test-only XSETTINGS manager is shared by the standalone and portal tests. Both require a script-owned private Xvfb. The desktop suite checks portal override, XSETTINGS fallback and manager loss on rendered pixels.

* 2026-12-15 — Driver.runWithIBus uses an explicit dedicated grant with a 250 ms default key deadline and a 500 ms cap. The X11 host scheduler and bundled font parsing are in the verified tree. Driver is 250 lines. The shared POSIX code and Linux implementation total 200 lines, Darwin 132. Linux tests passed. Darwin compilation awaits macOS CI.

* 2026-12-15 — Private IBus testing exercises serialized preedit, commit, protected focus, stale replies and local fallback. It checks editor effects through a test peer. The AppKit driver uses a shared worker with cleanup, totaling 271 lines across Driver. Portable tests cover corrupted readback and exception cleanup. Actual WindowServer validation is pending.

* 2026-12-15 — The new macOS 15 job runs the full headless suite and checks backend.conformance, POSIX, the portable worker and scripts/macos-smoke.sh on WindowServer. The Linux gate adds scripts/test-wayland-driver.sh. The driver inventory is 298 lines. Weston 14.0.2 was installed from Debian for the headless compositor test.

* 2026-12-15 — scripts/wayland-smoke.sh uses private Weston with a kiosk shell and software rendering. Weston 14.0.2 matched both 640×480 frames exactly. Without weston-screenshooter the script still verifies both uploads and clean shutdown and reports the missing comparison.

* 2026-12-15 — macOS CI run 49592762981 at f9fc194 passed 247 suites including backend.conformance, POSIX and worker checks and verified three native AppKit layer images. The menu and appearance service defaults to off. Task 13.11 tracks minimize, maximize and restore requests plus confirmed Wayland state.

* 2026-12-21 — 19.7 approved by the human as an opt-in build experiment. GPU compositing of cached layers and native SIMD kernels may be built only behind an explicit opt-in (a separate Lake target or configuration option that is off by default); the default build, `lake exe tests` and `scripts/gate.sh` never compile or link them. Their code stays outside the verified tree (`LeanGtk/Spec`, `LeanGtk/Proofs` and the modules they cover) and nothing in the default path depends on it. Each experiment follows the Plan.md §8.2 protocol against the verified fast path and records its verdict in `docs/perf/experiments/`; output is compared to the CPU goldens and any difference is reported, not hidden. Native code meets the same shim rules as `c/` (tested, ASan/UBSan). Adopting either into the default build needs a further Decisions entry.

* 2026-12-21 — Wave 86 split executable capability scans into separate processes following two memory kills. The driver is still scanned as a group and every original root keeps its original scan mode. Phase 14 checks demo and test coverage. The measured 3× overhead misses the R-NES-8 target, assigned in Plan.md to phases 16 and 19.

* 2026-12-21 — Keep every Plan §8.3 target. Ten rounds on c8329cd prioritize image sampling and compositing (S3 2376.77 ms, S4 8450.83 ms p95), full-surface work and damage, then text reuse. Reordered phases 16–19 by priority without changing dependencies. Keep raw observations in docs/perf/baseline.csv. S6, S8, idle and memory meet the baseline targets. No gain is inferred from this single-arm run.

* 2026-12-21 — Keep experimental modules and proofs on explicit imports to preserve the public 0.9 inventory. Lake builds them, dedicated suites exercise them and the environment and spec scanners include them. Production changes require §8.2 measurements.

* 2026-12-21 — Reject default adoption of the first image experiment. S3 fell from 2386.28 to 2.045 ms. S1.4k regressed 3.206% and S3 remains over 2 ms. The temporary substitutions were removed with the experiment worktree. See docs/perf/experiments/image-16.4.md.

* 2026-12-21 — Adopt the combined 16.4h substitutions from 14d0553. All 13 paired metrics passed. S3 1.562 ms, S1 39.607 ms, S1.4k 39.397 ms. Phase 16 still needs S1 ≤21.843 ms. The 25 ms 4K and 1 ms jitter budgets belong to phase 19. The adopted binary exactly matched the measured SHA-256. Keep the 0.9 snapshot intact and check the 51 reviewed additive declarations separately in docs/api-additions.tsv.

* 2026-12-22 — **Sound is added as phase 20 (decided by the human).** This answers the audio question of Plan.md §10 and item 1 under Blocked. Sound is a sibling module (Plan.md §10 decision 12, §4.15, §5.10): PCM output only; requests are values of the closed type `Audio.Request`, carried through `Cmd.app`; a pure, integer-only pipeline in `LeanGtk/Audio/`; on Linux a client for the PulseAudio native protocol (version 13) written in Lean over the Unix socket, with one worker thread in the driver; on macOS an AudioToolbox shim; no recording. Scope: streams, the signal chain, WAV, clips and voices. The system bell and widget sounds are not in this phase. The property family is M. The design, the probes behind it and the rejected alternatives are in `docs/sound-plan.md`. Plan.md was changed with the human's agreement. Release 1.0 becomes phase 21 and its tasks 20.1–20.6 become 21.1–21.6; 21.1 and 21.2 now also need 20.18 and 20.19.

* 2026-12-22 — **Phase 20 has its own branch and pull request (decided by the human).** `phase-20-sound` is cut from `origin/main` at d7a0124, where phases 0–15 are merged, and its pull request targets `main`. It is not stacked on phases 16–19 and its tasks do not enter their waves; the human arranges the merge with the performance stack later. On this branch: `Loop scope: phases 20–20`. The rows and task tables of phases 16–19 and 21 are those of `main` and are not maintained here. The orchestrator of this branch never switches to, merges into or pushes the branches of phases 16–19 or 21, and takes no action on their pull requests (PR #17 belongs to the performance stack's orchestrator). The `Loop scope` line is for this branch only: remove it when the two lines of work are merged.

* 2026-12-22 — **Wave names on this branch.** Waves here are numbered S1, S2, … (commit subject `wave S1: …`), and subagent worktree branches are named `snd<n>-<task>`. The performance stack's orchestrator shares this repository's `.git`, continues the numbering from wave 93 and names its branches `gtk<wave>-<name>`; one numbering for both would collide.

* 2026-12-22 — The sound plan was written against `phase-16-fast-kernels` at 2a40f91 and then checked against `main` at d7a0124: Plan.md and CLAUDE.md are identical on both, and every existing file a task of phase 20 edits is on `main`. One difference was found and is recorded under Gotchas (the reviewed API additions of task 20.20).

* 2026-12-22 — **Wave S1 ran the `wt` task 20.15 beside the `solo` task 20.1, and 20.1 was committed first.** 20.15 writes three new scripts in its own worktree and builds no Lean, so it cannot conflict with the layer and limit changes (the precedent is wave 1). 20.1 passed the gate while 20.15's subagent was still working; it was committed and pushed alone so that the tasks it unblocks could start, and 20.15 is merged when it reports.

* 2026-12-22 — **Task 20.1: the guard enforces "`Audio/` imports only `Core/`", not only the rank.** `docs/sound-plan.md` §4.2 asks for rank 1 next to `Graphics/`; a shared rank alone would let `Audio/` and `Graphics/` import each other. Plan.md §3.1 says `Audio/` imports only `Core/`, so `scripts/hygiene.py` adds `LAYER_ONLY` for that sentence. `Graphics/` importing `Audio/` is still allowed by the rank; nothing does. The layout line of CLAUDE.md already listed `Audio` from the set-up commit, so 20.1 did not change CLAUDE.md.

* 2026-12-22 — **Task 20.10 is split (size check).** It held a document, two codecs and four guarantee files. 20.10a writes `docs/sound-protocol.md` and the descriptor framing with its M-6 statements; 20.10b writes the tagged values from that document, so the codec keeps the provenance `docs/sound-plan.md` §7 asks for. 20.11 now needs 20.10b. The sound-server chain (20.10a → 20.10b → 20.11 → 20.12) still ends one wave before 20.13 can start, which waits for 20.8.

* 2026-12-22 — **Task 20.15: `with-pulse.sh` sets `PULSE_SERVER` and `PULSE_COOKIE` for its command.** They replace the caller's values, so a client that follows the standard lookup (the toolkit's driver, `docs/sound-plan.md` §7) reaches the private server and cannot fall through to the caller's own server. This is the opposite of relying on the user's `$PULSE_SERVER`. The probes `pulse_ctl.py` and `pulse_auth_race.py` became subcommands of `scripts/pulse-probe.py`; `docs/probes/sound/private-server.sh` stays as the record of the plan's probe. `docs/sound-plan.md` §3 still says the scripts are in `docs/probes/sound/` and that 62, 64, 76 and 78 were not observed: it records what was checked for the plan and is left as written; the Gotchas and `docs/sound-protocol.md` carry the current facts.

* 2026-12-22 — **Wave S2 integration changed three files outside the tasks' Owns.** `scripts/specgraph.lean` (task 0.4) now accepts the family letter `M` of Plan.md §4.15. `scripts/pulse-probe.py` (task 20.15) had three display labels on the wrong message numbers (89, 90, 91); by the header they are 94 buffer attributes changed, 91 client event and 92 stream event. `Tests/Audio/Time.lean` and `Tests/Pulse/Frame.lean` each got one `@[noinline]` on a constant for the codegen guard.

* 2026-12-22 — **Task 20.2 states M-1's first and last sentences only** (sizes, the checked format, exact time), in 15 PRIMARY and 4 SECONDARY specs. The sample codec, widening and narrowing, and mono to stereo and back belong to 20.3 with the code they talk about. A rate below 8 000 Hz is refused with the existing `Error.unsupported`; no error constructor was added.

* 2026-12-22 — **Task 20.10a: the frame encoder is bounded by `Lim.audioReply` as well as by 64 KiB**, following the D-Bus codec, so that the round trip holds for every `Limits` value: what we encode, our own decoder accepts. A server frame above `Lim.audioReply` is a protocol error, which the session turns into silence (`docs/sound-plan.md` §4.6). Twelve files of PulseAudio v17.0 were read for facts (their SHA-256 values are in `docs/sound-protocol.md` §1); none was executed or committed, and no code or comment text was copied.

* 2026-12-22 — **The human released the usage gates ("we're working freely"); the loop runs as `/next-wave 100 100`.** From wave S3 on, a task on the critical path may start as soon as the tasks it needs have reported and their modules build in the main checkout, without waiting for the rest of the wave: 20.4 and 20.7 started when 20.3 reported, while 20.10b was still running. The gate still decides `done`: it runs when no subagent is writing in the shared checkout, and a task stays `doing` until then. The scratch-worktree gate of wave S1 is not used for this: the disk has 2.9 GB free and memory is short.

* 2026-12-22 — **The human stopped the loop during wave S3 ("stop all") and asked for the smallest committable state and a hand-off.** 20.3 was gated alone and committed. 20.10b, 20.4 and 20.7 were stopped and are `todo` again: 20.4 and 20.7 left no files; 20.10b's three unfinished files (no tests, never checked) are parked on the local, unpushed branch `snd3-20.10b-wip` for whoever resumes it to reuse or discard. The early-start rule of the entry above was used once and is not a standing rule for the next orchestrator.

* 2026-12-22 — **Sound rounding is floor everywhere (20.4, 20.5).** Gain, mixing with gains and resampling round down once, as `mixDown` does, then saturate once. A quiet negative sample therefore stays at −1 under a small gain (−256 in u8) until the gain is exactly 0. Voice gains are summed exactly and rounded once, which is not the same as mixing buffers gained separately. Frame i of a fade over n frames has taken i + 1 of n steps, so the target falls on frame n − 1; n = 0 is an immediate change.

* 2026-12-22 — **Resampler convention (20.5).** One input frame lasts `num` units and one output frame `den`; an output is due when its last unit has been read. Going up, the frame before the first is the first itself, so 1→2 on [10, 20] gives [10, 10, 15, 20] and a constant stays constant from the first output.

* 2026-12-22 — **WAV strictness (20.6).** Refused: trailing bytes, a RIFF size that disagrees with the file (so the 0 and 0xFFFFFFFF of streaming writers), chunks past the end, duplicate, missing or misordered `fmt ` and `data`, partial frames, a wrong block align or byte rate. Tolerated: a missing or non-zero final pad byte, a longer format chunk, empty data. WAVE_FORMAT_EXTENSIBLE is accepted for PCM whose valid bits equal the container bits. `encode` checks the rate, the limit and the 32-bit fields, so that the round trip needs no hidden hypothesis.

* 2026-12-22 — **Queue policies on a write larger than the cap (20.7).** `dropNewest` keeps the first frames that fit; `dropOldest` and `flush` keep the newest `cap` frames. `accepted` counts every frame handed to `write`, those then dropped included. Small writes are not merged, so one-frame writes can store as many buffers as frames; the bytes held stay below twice the cap (proved).

* 2026-12-22 — **Tagged values (20.10b).** The parked attempt of wave S3 was sound and was kept. The tags `B`, `V` and `f` are refused, because `docs/sound-protocol.md` marks their encodings as unconfirmed. Strings are opaque bytes. `encodeAll` refuses a string or null string directly after a property list. Format codes and the ranges of rate and channels are left to 20.11.

* 2026-12-22 — **Tasks 20.8, 20.11 and 20.22 are split (size check).** 20.8a is the stream machine and 20.8b the session (its own group `Stability/AudioSession`). 20.11a writes requests and 20.11b reads server messages (its own group `Stability/PulseMessage`); neither imports the other, so they run together, and 20.12 maps each request to the reply shape it expects. 20.22a adds the kernels as new files; 20.22b wires them in and measures after 20.21, because scene S9 needs voices.

* 2026-12-22 — **The sound client has eight commands, not nine (20.11a).** `docs/sound-plan.md` §7 lists audio frames beside the requests; they carry no command number. M-9 is stated as: every encoded frame is one of commands 3, 4, 8, 9, 12, 14, 41, 42, or an audio frame of the caller's bytes. Our own bounds: names of at most 256 bytes of UTF-8, rates also capped at 768 000 Hz.

* 2026-12-22 — **Stream behaviour (20.8a).** A latency target or queue cap that rounds to 0 frames, or exceeds the limit, is an error; nothing is clamped. A gain change applies from the next frame with no ramp, so a large step can click; `Fade` exists if a ramp is wanted later. Rendering widens, applies the gain and converts, in that order. A write after `stop` is an error. A pause also holds a drain; a flush ends one. Underruns count only while started, not paused, live, and written to since opening or the last flush. After `deviceFailed` the stream keeps giving its frames to the device that replaces the failed one.

* 2026-12-22 — **Fast kernels (20.22a).** All four groups are kept. Rough times for 5 s of 48 kHz stereo, compiled privately, load average about 3: mix of eight voices 35.2 → 7.6 ms, gain 12.5 → 2.2 ms, resample 44 100 → 48 000 27.5 → 2.5 ms. The mix falls back to the reference when the gains add up to more than 2³¹, the resampler when a ratio part exceeds 2³¹. S9 itself is measured by 20.22b.

* 2026-12-22 — **Task 20.21 is split (size check).** 20.21a is the pure part, as new files. The demo (20.21b) needs the Linux driver to be heard, so it now waits for 20.16.

* 2026-12-22 — **Session behaviour (20.8b).** A refused start answers `failed` with the reason and changes nothing, so a running stream of that id goes on. A refused write is reported once, in the next answer about that id, and goes to the driver's log. An ended stream keeps its final status until its id is started again or a start needs the place, oldest first; later queries read as closed with counters 0. Streams that have not ended plus those the device still plays are at most `Lim.audioStreams`. A paused, empty stream stopped with a drain is closed, because a corked device would never finish draining.

* 2026-12-22 — **Client strictness (20.12).** An answer whose tag matches no outstanding request is a protocol error; `docs/sound-protocol.md` §7 said it is dropped and is corrected. At most eight requests for each allowed stream may be outstanding (64 by default). The handshake uses tags 1 and 2. A refused `PULSE_SERVER` never falls back to the default server; an empty variable counts as unset.

* 2026-12-22 — **Voice pool (20.21a).** A full pool refuses a new voice with `limitExceeded .audioVoices`; nothing is stolen, and an app may stop `oldest` first. The ratio of output to input frames lies in 1/64 to 64 and a voice's gain is at most 256 times unity, so work per render is bounded and the fast mixer always applies. Speed is fixed when a voice starts. Voices are mixed as s16le and rounded once to the pool's format. Eight looping voices took 7 to 16 ms per second of sound at load average 8.7; 20.22b measures it.

* 2026-12-22 — **Task 20.9 runs as `new`, not `wt`, and gets a guarantee group.** It creates only new files (the golden WAV files included), and the disk has under 1 GB free, so no worktree build fits. Its clocked device carries statements of its own, in `Correctness/AudioDevices`.

* 2026-12-22 — **Silent device (20.9).** It has no paused or draining state: only the clocks of streams that want time run, and a drain is answered at once because nothing is buffered. One advance asks each stream for at most `Lim.audioQueue` frames, so a long pause of the process counts as one underrun; the frames played do not depend on how time is cut. A truncated recording is a counted prefix, and `pcm` and `toWav` return an error for it. Recordings hold no silence for the time before the first write, pauses, or after a flush.

* 2026-12-22 — **The human paused the loop during wave S7 for a cleanup.** Both subagents were asked to stop at a safe point: 20.9 was complete and is gated and committed; 20.13 is `todo` again with its work on `snd7-20.13-wip`. The loop resumes only when the human starts it.

* 2026-12-22 — **Task 20.19 split.** It named eight files. 20.19a is everything that can be checked on Linux (the shim, its pure side, the ABI replay); 20.19b is the driver entry, linking and the CI job, which only a macOS runner can check.

* 2026-12-22 — **The human restarted the loop after the cleanup.** 95 GB of disk are free, so `wt` tasks run in worktrees again.

* 2026-12-22 — **Playback design (20.13).** The prebuffer is one frame, so a short sound plays at once; 20.23 measures the cost in underruns. A flush keeps the credit granted before it and adds none; 20.17 checks this against real servers. After the loss of the device received bytes are ignored: a late authentication reply used to make the client send its name (found by the proof of `pulse_stream_total`). `pulse_stream_ends_are_answered` says that the machine always waits on an outstanding request, not that a server answers it.

* 2026-12-22 — **S9 target confirmed (20.22b).** Eight looping voices at 44.1 kHz mono into 48 kHz stereo take 0.73 % of one core (1.11 % at most on a loaded machine) against the provisional 2 % of Plan.md §8.3; the references would take 6.5 %. Record: `docs/perf/experiments/audio.md`. `scripts/bench.py` and `scripts/perf-gate.sh` do not know S9 yet; they belong to the performance stack's branches.

* 2026-12-22 — **macOS sound needs a waiting thread after all.** `docs/sound-plan.md` §4.4 says "There is no Lean worker" on macOS. A clip longer than the ring must be refilled while the app does nothing, so something must wait on `State.nextTick`. 20.19b therefore runs the worker of 20.16 over the native commands, and 20.19b now needs 20.16.

* 2026-12-22 — **macOS device behaviour (20.19a).** A stream whose native calls fail moves to the silent device alone; the others go on. Half of the latency target is in the ring and half in three device buffers of at least 128 frames. A callback that races with a flush can lose, or still play, one buffer. A drain without progress is given up after 64 looks. Several underruns between two looks count as one.

* 2026-12-22 — **The loss of the sound server is final for a session (20.14).** There is no reconnect in the middle of a session: the streams go on on the silent device with the reason in their status, and an app that wants the server again opens a new session. The only second connection follows access denied with the zero cookie, once, after 200 ms and a new cookie read. Frames already sent to a server that then dies count as delivered.

* 2026-12-22 — **Deadlines of the session loop (20.14).** Connect and handshake 5 s; any answer except a drain 5 s; a drain 10 s plus the latency of the stream; a server that takes no bytes 5 s; the whole shutdown 3 s. A shutdown drains the streams that play, stops paused ones at once and refuses requests from then on. At most about 16.8 MB wait to be written.

* 2026-12-22 — **The driver goes over the line budget of Plan.md §3.4 (20.16).** The Lean driver has 501 lines, 181 of them the sound session (102 of code, against 150 planned in `docs/sound-plan.md` §4.5); without sound it has 320 against 300, because `Posix.lean` gained the wake-up pair and the sound-server connection. The capability scan checks names and not arguments: that the cookie file is opened for reading only was reviewed by hand.

* 2026-12-22 — **The human approved committing and merging 20.16** after its subagent's combined cleanup and commit command was declined. Its worktree and scratch files stay in place.

* 2026-12-22 — **Lantern Bay's sound (20.20).** The demo's mock beep is now a tune synthesised with integers. A frame has 733 or 734 samples (44,100 Hz against 60.0988 Hz). The overflow policy is `flush`: one gap and then low delay again, where the other two would stay 250 ms behind the picture. On PulseAudio's null sink six full queues were dropped in 20 s; the likely cause, not confirmed, is that sink's late start. 20.23 measures it. `scripts/x11-nes.sh` passes `--mute`, so the gate never plays on the user's sound server. The reasons of the API additions are a table in `docs/api-0.9.md`, because the unchanged script accepts names only.

* 2026-12-22 — **Sound is held back until there is enough (20.16b).** While the server has nothing of a stream (at the start, after a flush, after an underrun) its sound goes out once the latency target (80 ms by default) is queued or the stream drains, and otherwise after its own length and 10 ms. A 20 ms click is therefore heard about 30 ms later than before; sound longer than the target waits 0 ms. PulseAudio went from 299 underruns in 300 writes at 60 Hz to 0. This replaces the design note of 20.13 (prebuffer of one frame alone).

* 2026-12-22 — **A stream without credit is given up (20.16b)** after 5 s and its latency target, and goes on silently with the reason, when nothing was sent since it was created or flushed. Paused streams, a suspended sink and a full server buffer do not count. A server that took sound once and then never grants again is not caught, because it looks like a sink that nobody reads.

* 2026-12-22 — **M-5, reading of "one underrun" (20.16b).** Plan.md says an underrun is counted when a device asks for more than is queued. The code now counts one for each gap in the sound, as sound servers do, and not one for each demand during the gap. Statements changed for this and for the held-back sound: `audio_stream_demand_is_exact`, `audio_null_device_rests`, `pulse_stream_sends_what_it_can`, `pulse_stream_quiescent` (narrower: only while no sound is held back), `pulse_loop_quiescent`. New statements say what happens instead and for how long.

* 2026-12-22 — **Zero cookie on a busy PulseAudio (20.17): no change for now.** A session with the cookie file always got in. Without one, and with two clients hammering the server, about 1 session in 10 was refused at first and about 1 in 100 again at the retry; those stay silent and say why. `docs/sound-plan.md` §7 names the remedy, sending the credentials explicitly (about 20 lines of C). It stays undone because a normal desktop has the cookie file; the test allows 3 refusals in 14.

* 2026-12-22 — **PipeWire 1.6.2 plays a click after a u8 stream (20.17):** 2048 samples of −32768. Versions 1.0.5 and 1.4.2 do not, and the peer receives exact bytes, so it is attributed to the server. Apps should prefer signed 16-bit; `docs/sound.md` will say so.

* 2026-12-22 — **Sound board: known gaps (20.21b).** Any visible change repaints the whole window (0.15 s, up to 0.7 s on a busy machine), because damage only compares top-level siblings of the display list. The board therefore keeps 0.3 to 0.6 s of sound queued. Clicking pads with the mouse while something plays can still leave gaps: 7 underruns in 13 s on both servers at load 11 to 13; with keys 1 to 2. The remedy, damage below the top level, is outside phase 20. `idle_sleeps` (M-10) is proved beside the code, without a Spec entry.

* 2026-12-22 — **Platform of a sound root (20.19b).** `demo-nes` and `demo-sound` stay Linux roots (X11 and `Driver.Audio`). A macOS root imports `Driver.Mac` and `Driver.MacAudio`; the code after the imports is the same.

* 2026-12-22 — **Sound defaults confirmed (20.23): `latency` 80 ms, `maxQueue` 250 ms.** At these settings 14 of 16 runs of 60 s or more had no underrun on PulseAudio and 14 of 14 on PipeWire, never one in the first second. The two others (5 and 11 underruns) ran beside other work on the machine, with pauses of 48 to 139 ms in the sound. 40 ms leaves PulseAudio 5 to 8 ms; 120 ms adds delay and little cushion. Record: `docs/perf/audio-pacing.md`.

* 2026-12-23 — **Task 19.1 ran in wave 142 on the phase 18 branch** to fill the wave, as the selection rule allows. Partitions are full-width horizontal bands, not two-dimensional tiles; P-4 is proved for every partition into bands.

* 2026-12-23 — **Scratch storage and parallel bands stay opt-in (18.6a, 18.6b, 19.1).** No deployed path calls them. Adoption needs wiring and a paired evaluation (Plan.md §8.1, §8.2). Raster: `Spans.shape`/`run` and their callers must take and return the scratch. Layout: `MeasuredTree.place` and `placeMiss` must carry the pool. Parallel: `Spans.renderPremul t` becomes `Parallel.renderPremul workers t.displayList`, justified by `parallel_spans`; every band repeats flattening and edge sorting. Retention bounds count bytes or slots used, not allocator capacity.

* 2026-12-23 — **Tasks 19.2 and 19.5 are split (size check).** 19.2a is the protocol, the C shim and the segment pool; 19.2b wires them into the X11 loops with the fallback. 19.5a is Wayland, testable here; 19.5b is macOS, which only the CI job can check. Of the phase's targets S1 at 3840×2160 (14.2 ms) and S6 (427 frames per second) already hold in docs/perf/phase17.md; S3 jitter (2.06 ms against 1 ms) is open and depends on 19.2b and 19.3.

* 2026-12-23 — **A phase's pull request is opened after the branch has a commit of its own.** Two branches on one commit share their checks, and `cancel-in-progress` on one shows as a cancelled check on the other (seen on #17 and #19).

* 2026-12-23 — **Capability grant for `Driver.Shm` (19.2a).** The guard now allows this module its own three foreign functions: reserve a memfd segment, copy bytes into it, send its descriptor over a socket the caller holds. The C file was read in full: bounds-checked writes, sealed size, no name, freed by the kernel after a crash. No file or network authority is added. A sealed memfd was chosen over System V segments, which have a global id and can outlive the process.

* 2026-12-23 — **The Wayland buffer reuse is adopted without a paired trial (19.5a).** No paired scene covers Wayland and no other platform is affected. `wayland_pool_reference` ties it to the full copy. It assumes that the compositor does not write into the shared mapping; a full copy repaired that, a partial one does not. The `Session` glue is tested, not proved.

* 2026-12-23 — **Scheduled canvas (19.6) is a new, optional variant.** `TiledCanvas.State` is unchanged. While the viewport never rests, no single tile has a bound; `canvas_tasks_moving` says what holds instead. Its proofs name two private definitions of `TiledCanvas` and `TileCache` through local macros; small public lemmas there would be cleaner.
* 2026-12-23 — **X11 windows draw through MIT-SHM by default (19.2b).** `Driver.Config.sharedMemory := false` turns it off, macOS never uses it, and any refusal or failed copy means `PutImage` for the rest of the connection. Tested, not proved: `Multi.step` emits no put before `.filled`, the session changes `Share` only through its own functions, and `sharing` never turns back on.
* 2026-12-23 — **`multi_display_footprint` (C-0) now lists three more fields of `Multi.Output`** (19.2b): blocks to attach, bytes to copy into a block, blocks to close. The statement still enumerates every field, and says that blocks are named by display identifiers, never by a path or a descriptor. This widens what the display driver may be asked to do; reviewed by the orchestrator.
* 2026-12-23 — **Capability grant for `Driver.Mac` (19.5b).** The guard now allows five more foreign functions: `surfacesInUse`, `createSurface`, `writeSurface`, `showSurface`, `clearSurfaces`. The Objective-C was read in full by the orchestrator: slots and row ranges are bounds-checked, at most three surfaces exist, no name or path is involved, all are released with the window. It was not compiled here; the macOS CI job is the first compile and run. `Mac.Loop.Config.layerSurfaces := false` turns the path off.
* 2026-12-23 — **Coalescing limits stay as they are (19.4).** The delay under a flood comes from giving every waiting sample its own frame, not from the batch size: 200 samples that each change the picture delay the next key or hover by 1.1 to 1.5 s, and by 16 to 32 ms with latching (load 19 to 25, indicative). Latching is opt-in until 19.4b wires and evaluates it. It skips nothing while a button is held or in windows with hover handlers, gestures or secure targets.
* 2026-12-23 — **Task 19.3 is split (size check).** 19.3a is the protocol, the pure clock and the measurement; 19.3b wires them into the loops after 19.8, which edits the same files.
* 2026-12-23 — **Native SIMD kernels are rejected (19.7).** Blending is 18 % of S1, and its cost is closure calls: a closure-free Lean loop (no index proofs yet) is 21 to 47 times faster, after which native code could save at most 0.6 % of the frame. Reopen only if a scene misses its target in the window's pixel format with such loops adopted and one kernel still takes 10 % of its frame. See `docs/perf/experiments/simd-19.7.md`.
* 2026-12-23 — **GPU compositing is rejected for 1.0 (19.7).** At most 6.3 % of S6 and 18.9 % of S1 could move to a GPU, which bounds the gain at 1.07× and 1.23×. It would end the proof that the screen shows the rendered bytes (R-0, R-6, R-10, B-8). S4 is nearly all compositing but meets its target. A paper study: nothing was timed on a GPU. See `docs/perf/experiments/gpu-19.7.md`.
* 2026-12-23 — **The benchmark understates X11 frame times (found by 19.7).** S1 to S7 present in `.rgba`, but a depth-24 X11 window takes `.bgrx`, and that conversion was never timed. Paired, under load: S3 0.81 → 4.56 ms, S1 28.4 → 35.7 ms, S4 15.8 → 28.9 ms. Every recorded result, including the phase 16 and 17 exits, holds for `.rgba` only; whether X11 meets R-NES-8 (2 ms) and S4 (8 ms) is open. 19.9 fixes the conversion and adds `.bgrx` scenes; the phase 19 exit is judged on both formats.
* 2026-12-23 — **19.8 was not the bug that was reported.** Clicks under a resting pointer were never lost: the press was tested on the unmodified code in one and two windows. The real fault: a focus change closes the pointer stream (H-3), the X server sends no new EnterNotify, and motion and wheel input were dropped until the pointer left. The translator now sends the enter before the next real pointer input, as the Wayland seat does. A focus change alone starts no dwell, so protected targets are as strong as before.
* 2026-12-23 — **Vsync cannot meet the S3 jitter target (19.3a).** S3 is headless, with its own wait loop; no X11 code runs in it. Its jitter comes from sleep overshoot, waiting for a processor and gaps of the virtual machine. 19.3b therefore wires the vsync clock off by default and is judged by missed and doubled frames. The S3 criterion stays unticked; see the question below. The breakdown was made at load 12 to 29 and must be repeated on a quiet machine.
* 2026-12-23 — **The `.bgrx` conversion runs in place (19.9), adopted by theorem** (`transfer_fast`: same bytes for every format, rectangle and size). Paired at load 14 to 17: S3.bgrx 3.06 → 0.98 ms, S4.bgrx 20.21 → 12.27 ms, S1.bgrx 23.98 → 19.03 ms, S1.4k.bgrx 62.09 → 29.34 ms. A target counts as met on X11 only if the `.bgrx` scene meets it. A repeat over all scenes (load 14 to 17) confirmed the gains except for S1.bgrx, and found no slowdown elsewhere, but its noise of ±10 % cannot establish the 2 % rule: the final phase 19 run must.
* 2026-12-23 — **Paths are converted to subpixels in 64-bit integers (19.12), adopted by theorem** (`ofPath_exact`, `flattenPath_exact`, `ofRoundedRect_exact`, for all inputs; anything that could overflow takes the `Rat` reference). `Graphics/Stroke.lean` imports the fast module, so that every later module compiles against it. Paired at load 22 to 30: process CPU time −33 % in S1 and −60 % in S6; S1 45.4 → 25.0 ms, S6 90.5 → 220 fps. No path cache: conversion is now about 3 % of those frames. A quiet repeat is part of the final phase 19 run.
* 2026-12-23 — **Solid paint and nearest images run closure-free rows (19.10), adopted by theorem** (`solid_rows`, `image_rows`, for all inputs, also bytes that are not premultiplied; `span_render` still holds). Paired at load 17 to 27: S4 14.35 → 1.62 ms, S4.bgrx 17.87 → 3.26 ms; process CPU time of S1 −15 %, S1.4k −11 %. Gradients, bilinear images, reflected images and clips of several rectangles keep the closure path.
* 2026-12-23 — **Frame deadlines lie on a grid, and X11 waits in nanoseconds (19.11), on by default.** `Sub.frames` now publishes the grid point, not the wake-up time; tests that set the clock by hand see it rounded down. Animation tracks keep host time. Three interleaved pairs of 40 s at load 20 to 29, indicative: Lantern Bay 54.0/56.5/57.0 → 59.6/59.9/59.9 frames per second of 60.1 asked; doubled gaps rose (77/53/52 → 112/79/93), and the spread of single gaps did not clearly improve. The Wayland and AppKit loops still round waits up to 1 ms. **Capability grant:** the orchestrator read `lgtk_wait` in both C files and added `Driver.Posix.waitFine` to the `transport` list of `scripts/envscan.lean`. It waits on descriptors the driver already holds and has a range check. The macOS file is first compiled by CI.
* 2026-12-23 — **Cached layers are composited by closure-free rows (19.14), adopted by theorem** (`layer_rows`, `layer_composite_any`, for every clip and destination; `layers_composite` unchanged). It is on the default path. Paired under load: process CPU time of S6 −12 %, S1, S2 and S4 unchanged within 2 %. The parallel and scratch renderers use the same rows and stay opt-in. Left on closures: `Parallel.composite` and the image case of `Parallel.run`; no task was opened, since nothing uses them by default.
* 2026-12-23 — **Snapped edges and length rounding run in integers (19.13), adopted by theorem** (`edge_exact`, `ofRat_exact`, `roundHalf_exact`, all inputs, no fallback). Paired at load 26 to 35: process CPU time of S6 −11 %, S1, S5, S7 unchanged. The orchestrator also applied the agent's patch to `Graphics/Fast/Layers.lean`: the first capture of a cached layer builds its mask once instead of once per byte (7,200 → 50 path conversions; the first S6 frame 0.077 → 0.033 s of process CPU time, three runs each). `source_eq` was proved again with the same statement.
* 2026-12-23 — **Glyph contours are built from integer midpoints (19.15), adopted by theorem** (`contourSegs_exact`, every contour; the decoder and its bounds are unchanged). The code sits beside the reference, because the only caller is in the same module. Paired at load about 5: S1 6.21 → 5.85 ms, S1.bgrx 7.18 → 6.80 ms, S1.4k 7.38 → 7.01 ms. The 6 ms of S1 are not claimed yet; phase 21 judges them.
* 2026-12-23 — **Vsync pacing on X11 is wired in and off by default (19.3b, `Driver.Config.vsync`).** Every fallback leads back to the grid timer (`vsync_loop_*`, 6 statements). On Xvfb, whose refresh is a software timer, it is worse than the timer: four rounds of 40 s gave 54.3 to 58.5 frames per second against 60.0 to 60.1, and 65 to 263 missed refreshes against 0 to 30. It needs a run on a real display before anyone turns it on. **Statement changed:** `vsync_rate` no longer says that a frame without an answer comes a whole interval after the one before. On the grid of 19.11 that is false, since a late frame is followed by a nearer grid point. It now counts frames with and without an answer separately and bounds each. **Not proved:** `vsync_loop_off` proves that every hook does nothing while the switch is off; that the `pacing` flag of `MultiSession` never sets itself is only tested (four scripted sessions give the same digests as before the change).
* 2026-12-24 — **The path filler treats small arrays separately (19.16), adopted by theorem** (`small_sort`, `small_sort_filler`, `dense_rows`, `sparse_rows`, all inputs). Masks up to 192 columns use one reused accumulator, arrays up to 64 entries are sorted by stable insertion, long constant runs are copied. Both thresholds come from measurements and never show in a result. Paired frame ratios over 16 rounds: S1 0.50, S1.bgrx 0.58, S1.4k 0.58, S2 0.57, S7 0.52, S5 0.95; S3 and S4 unchanged. The host slept around that trial, so only the ratios count.
* 2026-12-24 — **Late pointer latching is wired into the X11 loop and off by default (19.4b, `Driver.Config.latching`; `latency_loop_*`, 7 statements).** Twelve paired rounds at load 1 to 2.3: after a burst of 200 motions the next hover shows 116 ms sooner and the next key 123 ms sooner; every other case, including motion at 1 kHz, is within the noise. Skipping positions needs the application's consent, and ordinary use gains nothing measurable, so the default stays off. The 2 % rule of Plan.md §8.1 is not shown (the interval of the sweep is about −13 to +11 %). Tested but not proved: a faulty packet read ahead lets the waiting input run first. No test combines latching with an input method.

## Blocked / questions for the human

None of these stops the loop; the default applies until answered.

1. **Resolved 2026-12-22.** **Audio.** A sibling sound module is added as phase 20; see Decisions.
2. **Fonts and icons.** Default: bundle Inter, JetBrains Mono (SIL OFL) and a Lucide subset (ISC). Say so if another set is wanted before tasks 3.6 and 8.3 run.
3. **Wayland test compositor.** Default: task 13.9 installs `weston` from the Debian mirror and runs it headless; if that fails it records a Blocked entry and the phase's criterion allows it.
4. **macOS runner.** Default: assume a GitHub-hosted macOS runner is available to this private repository for task 13.6.
5. **Resolved 2026-12-21.** **GPU and native SIMD experiments (19.7).** Approved as an opt-in build experiment; see Decisions.
6. **Loop scope.** Default: all phases. Add `Loop scope: phases 0–7` to the header to stop for review after the first window appears.
7. **Lean MCP approval.** A human must approve the `lean-lsp` server once per machine (start `claude` in the repository root and accept) after task 0.1 adds `.mcp.json`; until then agents fall back to `lake env lean`.
8. **Resolved 2026-12-14.** **Layer order of Plan.md §3.1 contradicts the plan's own tasks** (found by task 0.2). The diagram puts Widgets below View ("written with View/"), Event below Layout and Tree (6.2 hit test over the laid-out tree; 6.4 focus needs 5.3), A11y below Tree (derived accessibility tree). `scripts/hygiene.py` (`LAYER_RANK`) enforces the diagram as written. Proposed order: Core < Graphics < Text < Style < Anim < Layout < Tree < A11y < Event < View < Widgets < App/Backend < Test. Default: keep the diagram until the first affected module lands (phase 4–6); at that point adopt the proposed order with a Decisions entry unless the human says otherwise.
9. **(Resolved 2026-12-12: moved to `LeanGtk/Dev/StorableDerive.lean`.)** `deriving Storable` registers its handler with `initialize`, an `IO Unit` constant inside the verified tree (`LeanGtk/Core/StorableDerive.lean`). The source scan passes (no `IO` token); the environment scan (0.3) may flag it. Default: if it does, move the handler to `LeanGtk/Dev/` (a task row), keeping `Value`/`Storable` in Core.
10. **CI elan pin.** `.github/workflows/ci.yml` pins `elan-init.sh` to the commit safe-pdf uses (v4.4.0) rather than `master`. Default: keep the pin.

* 2026-12-22 — **Please confirm the reading of M-5** (one underrun for each gap, not for each demand; see Decisions). If you agree, the row of Plan.md §4.15 gets the words "once for each gap".

* 2026-12-22 — **Finer damage for repaints?** Repainting one pad instead of the window would remove the sound board's gaps under mouse clicks and let it answer in about 60 ms. It changes the paint pipeline (another phase); no task was added for it.

* 2026-12-22 — **Clock drift of real sound cards.** Nothing corrects it. By arithmetic at 100 ppm, a game that makes sound by the computer's clock has a gap of up to 80 ms every 1.3 to 9 minutes on a fast card, or skips 250 ms after 45 minutes on a slow one. Proposal for a later phase: report the server's queue in `Status`, and trim a queue that stays above the target, which also removes the delay left after a stall. Not measured: no sound card was available.

* 2026-12-22 — **Listen once.** No person has heard this sound, on Linux or macOS. `lake exe demo-sound` and `lake exe demo-nes` on a real desktop would settle it.
* 2026-12-23 — (not blocking) Look at an app once on a real Mac after 19.5b passes CI: on-screen colour, orientation and tearing are invisible to the readback test.
* 2026-12-23 — (not blocking) On a real Mac: rest the pointer in a window, switch to another app with the keyboard and back, then scroll without leaving the window. If nothing scrolls, macOS has the fault that 19.8 fixed on X11 (`windowDidResignKey` resets the stream; recovery depends on AppKit sending `mouseEntered`).
* 2026-12-23 — **Phase 19 exit: S3 jitter.** The exit asks for a p95 of at most 1 ms (last quiet value 2.06 ms). The benchmark's wait loop and the machine cause it, not the toolkit's step or the display code, and even a loop that never sleeps gave 1.6 to 2.6 ms here under load. Choices: (a) judge the pacing of presented frames instead (`scripts/pacing-test.sh`), recommended; (b) let the benchmark wait without sleeping, which changes the workload; (c) keep the limit and measure on a quiet real machine. Update of 2026-12-24 (docs/perf/phase19.md, load 2 to 5): the median of ten rounds is 2.15 ms, but single rounds of the same program range from 0.19 to 2.47 ms. All other targets are met. Until you decide, the limit and the metric stay as they are, and PR #22 stays a draft. **It is the only thing left in phase 19.**
* 2026-12-23 — **Not blocking:** run `scripts/pacing-test.sh` on a real X11 display with `Driver.Config.vsync := true` and compare missed frames; Xvfb cannot answer whether vsync pacing helps.

## Log (append-only; one line per integrated wave)

* 2026-12-12 — plan, ledger and project instructions written; DSL probe verified on Lean 4.36.0. No wave has run.
* 2026-12-12 — wave 1 (phase 0, PR #1): 0.1, 0.8 done; none returned; commit "wave 1: 0.1, 0.8 — Lake skeleton, test runner, docs"
* 2026-12-12 — wave 2 (phase 0, PR #1): 0.2, 0.4, 0.5, 0.7, 1.1, 1.10 done (1.1 and 1.10 pulled forward from phase 1); none returned; commit "wave 2: 0.2, 0.4, 0.5, 0.7, 1.1, 1.10 — guards, gate, test kit, Limits/Error, Lawful/Fold"
* 2026-12-12 — wave 3 (phase 0, PR #1): 0.6, 1.2, 1.5, 1.7, 1.9 done (phase-1 tasks pulled forward); 0.3 still running past the 04:10Z deadline, to be merged when it reports; commit "wave 3: 0.6, 1.2, 1.5, 1.7, 1.9 — CI, Len/Scale (G-3, G-4), compositing (R-6 a–c), byte reader/writer, storable values"
* 2026-12-12 — wave 3 (cont., phase 0, PR #1): 0.3 merged; envscan flagged `StorableDerive` (IO) and the derived `Repr Value` (partial): handler moved to `Dev/`, `Repr Value` written structurally; commit "wave 3: 0.3 — environment and capability scan; StorableDerive to Dev"
* 2026-12-12 — phase 0 milestone: exit criterion verified locally; PR #1 awaiting CI on the final commit
* 2026-12-12 — phase 0 milestone: PR #1 marked ready for review (CI green on 565026a)
* 2026-12-12 — wave 4 (phase 1, PR #2): 1.3, 1.4 done; none returned; commit "wave 4: 1.3, 1.4 — geometry and regions (G-1), affine maps (G-2)"
* 2026-12-12 — wave 5 (phase 1, PR #2): 1.6, 2.1 done (2.1 pulled forward from phase 2; follow-up row 2.1b added); none returned; commit "wave 5: 1.6, 2.1 — surfaces and pixel formats (R-10, S-7), paths and flattening (G-5)"
* 2026-12-13 — wave 6 (phase 1, PR #2): 1.8, 2.1b, 2.2, 2.4, 2.5 done (2.x pulled forward from phase 2); none returned; integrated a day late (the loop's 2026-12-12T16:00Z deadline passed while 2.2 ran); commit "wave 6: 1.8, 2.1b, 2.2, 2.4, 2.5 — PNG encoder, raster caps, coverage spec (R-7), stroker, sampling (R-8)"
* 2026-12-13 — wave 7 (phase 1, PR #2): 1.11, 2.3, 2.6, 2.7, 2.12a done (2.x pulled forward from phase 2); none returned; commit "wave 7: 1.11, 2.3, 2.6, 2.7, 2.12a — lgtk-snap test card, filler = coverage spec (R-7), clips, blur (R-11), inflate"
* 2026-12-13 — phase 1 milestone: exit criterion verified (lgtk-snap test card byte-equal to golden, png-check match)
* 2026-12-13 — phase 1 milestone: PR #2 marked ready for review after GitHub Actions passed on cf67f93.
* 2026-12-13 — wave 8 (phase 2, PR #3): recovered 2.8, 2.12b1, 2.12b2 and 3.2 (pulled forward), including the colour lemma for 2.12b4. None returned. Gate passed with 23 suites, 64 planted checks and 75 specs. Commit "wave 8: 2.8, 2.12b1–2, 3.2 — display-list semantics, PNG chunks and pixels, UTF-8"
* 2026-12-13 — wave 9 (phase 2, PR #3): Proved R-0, R-1, R-2, R-3 and R-5. Tested the bounded PNG decoder with 16 independent fixtures. Verified the Unicode 17 tables and proved SFNT directory bounds. None returned. Local gate passed with 28 suites, 64 hygiene fixtures and 85 specifications. Commit "wave 9: 2.9, 2.10, 2.12b3, 3.1, 3.4a — renderer, culling, PNG decoding and text foundations"
* 2026-12-13 — wave 10 (phase 2, PR #3): Proved damage soundness, the frame equation, rendering work bound and PNG chunk and pixel lemmas. All 34 reference images matched. Cairo 1.18.4 measured mean absolute error 0.529045/255 over 1,000 paths (1,024,000 pixels). None returned. Local gate passed with 30 suites, 64 hygiene fixtures and 88 specifications. Commit "wave 10: 2.11, 2.12b4a–b, 2.13–15 — damage, PNG lemmas, counted rendering, gallery and Cairo"
* 2026-12-13 — wave 11 (phase 2, PR #3): Proved framing recovery across arbitrary IDAT runs for both compression modes. Checked 766/766 Unicode grapheme cases and font table bounds. The 34 scene goldens matched. Wave 10 Cairo error was 0.529045/255 over 1,000 paths. None returned. Local gate passed with 33 suites, 64 hygiene fixtures and 95 specifications. Commit "wave 11: 2.12b4c, 3.3, 3.4b–c — multi-IDAT parsing, graphemes and font tables"
* 2026-12-13 — wave 12 (phase 2, PR #3): Verified G-5, R-0 through R-5, R-7, R-8, R-11 and png_stored_round_trip on 2026-12-13. All 34 scene goldens matched. scripts/cairo-diff.sh measured 0.529045/255 over 1,000 paths with Cairo 1.18.4. GraphemeBreakTest passed 766/766. None returned. Local gate passed with 37 suites, 64 hygiene fixtures and 107 specifications. Commit "wave 12: 2.12b4d, 3.4d, 3.8, 3.11 — stored PNG identity, font tables, line breaks and editing"
* 2026-12-13 — phase 2 milestone: PR #3 marked ready for review after CI passed on 0d92db4.
* 2026-12-13 — wave 13 (phase 3, PR #4): Verified all 16,392 glyph records in six pinned faces, their A/V pair adjustments, 766/766 grapheme cases and layout constraint tests. None returned. Local gate passed with 40 suites, 64 hygiene fixtures and 113 specifications. Commit "wave 13: 3.5a, 3.5c, 3.6a, 4.1 — glyph records, kerning, pinned fonts and constraints"
* 2026-12-13 — wave 14 (phase 3, PR #4): Expanded 16,392 outlines across all six bundled fonts. Verified native font bytes from an empty directory, layout call counts, scroll geometry and 766/766 grapheme cases. None returned. Local gate passed with 44 suites, 64 hygiene fixtures and 124 specifications. Commit "wave 14: 3.5b, 3.6c, 4.2, 4.7 — outline expansion, linked fonts, layout protocol and scrolling"
* 2026-12-13 — wave 15 (phase 3, PR #4): All six bundled fonts passed Face tests. Verified 766/766 grapheme cases, deterministic allocation, insets, snapped frame containment and debug labels. None returned. Local gate passed with 50 suites, 64 hygiene fixtures and 134 specifications. Commit "wave 15: 3.6b, 4.3a, 4.4, 4.6, 4.9, 4.11 — validated faces, frame layout, distribution and snapping"
* 2026-12-13 — wave 16 (phase 3, PR #4): Proved grapheme and character preservation with one glyph record per character and stack placement laws. All 766 grapheme cases passed. In the task worktree 100,000 font mutations returned 32,433 parse errors, 10,405 outline errors and 57,162 valid outlines in 39.814 seconds. None returned. Local gate passed with 52 suites, 64 hygiene fixtures and 139 specifications. Commit "wave 16: 3.7, 3.12, 4.3b — simple shaping, font mutation checks and stacks"
* 2026-12-13 — wave 17 (phase 3, PR #4): Verified paragraph advances, partitioning, wrapping, alignment and baseline placement, plus 1,024 grid pressure cases. Unicode segmentation passed 766/766. None returned. Local gate passed with 54 suites, 64 hygiene fixtures and 146 specifications. Commit "wave 17: 3.9a, 4.5 — paragraph layout and grid placement"
* 2026-12-14 — wave 18 (phase 3, PR #4): Proved caret round trips, ellipsis fitting, measurement and ink containment, mask renderer equality and structural mirroring. All 766 Unicode break cases passed. Added scene groups for text and layout goldens. None returned. Local gate passed with 59 suites, 64 hygiene fixtures and 159 specifications. Commit "wave 18: 3.9b–c, 3.10a, 4.8, 4.10 — caret, truncation, text rendering, reflection and text layout"
* 2026-12-14 — wave 19 (phase 3, PR #4): Verified T-1 through T-7 and T-9, 766/766 grapheme cases, all six fonts and 16,392 outlines. All 94 goldens matched, including 20 paragraphs and 40 layouts. The 10,000-tree checks passed. scripts/fuzz.sh font 100000 20261213 0 returned 32,433 parse errors, 10,405 outline errors and 57,162 valid outlines in 34.504 s under the 300 s timeout. None returned. Local gate passed with 60 suites, 64 hygiene fixtures and 159 specifications. Commit "wave 19: 3.10b, 4.12a–b — 20 paragraph goldens, 40 layout goldens and 10,000 tree checks"
* 2026-12-14 — phase 3 milestone: PR #4 marked ready for review after CI passed on d825ffc.
* 2026-12-14 — wave 20 (phase 4, PR #5): Verified layout specifications including 24×24 target checks, all 40 registered layout goldens, and 10,000 generated trees. View builder and binding tests passed. None returned. Local gate passed with 63 suites, 64 hygiene fixtures and 167 specifications. Commit "wave 20: 4.13, 5.1, 5.6 — minimum targets, view builder and lawful bindings"
* 2026-12-14 — phase 4 milestone: PR #5 marked ready for review after CI passed on a2bb62a.
* 2026-12-14 — wave 21 (phase 5, PR #6): Verified the DSL, nested bindings, retained shape, positional state, inherited values and message mapping. Proved input stream repair and activation checks over command histories. None returned. Local gate passed with 69 suites, 64 hygiene fixtures and 182 specifications. Commit "wave 21: 5.2, 5.3, 5.7, 5.8, 6.1, 6.8 — views, reconciliation, events and app commands"
* 2026-12-14 — wave 22 (phase 5, PR #6): Verified keyed moves and duplicate diagnostics, typed local state, lifecycle alternation and permanent callback revocation, measured layout preserving identities, memo equivalence and cyclic focus traversal. Updated the layer guard with eight direction checks. None returned. Local gate passed with 75 suites, 72 hygiene fixtures and 194 specifications. Commit "wave 22: 5.4, 5.5, 5.9, 5.10a, 5.11, 6.4 — keyed state, lifetimes, layout, memo and focus"
* 2026-12-14 — wave 23 (phase 5, PR #6): Proved raster containment and agreement with reference rendering, gesture timing and displacement, shortcut priority and exclusivity, and exact composition commit and cancellation. Tested scaled clipping, images, control layers, threshold crossings and preserved edit history. None returned. Local gate passed with 80 suites, 72 hygiene fixtures and 207 specifications. Commit "wave 23: 5.10b, 6.5a, 6.5b, 6.6, 6.7 — paint containment, gestures, shortcuts and text input"
* 2026-12-14 — wave 24 (phase 5, PR #6): Checked 20 V-1 through V-8 theorem references including snapshot_frame and snapshot_local. `lake env lean Tests/Api/PlanExamples.lean` compiled with a 7016-byte preview. All five API goldens matched. Extracted the 115 × 76 counter PNG from the Lean widget and verified it with `scripts/png-check.py`. Tested topmost hit order, exclusive gestures and bounded queues. None returned. Local gate passed with 86 suites, 72 hygiene fixtures and 218 specifications. Commit "wave 24: 5.12–5.14, 6.2, 6.5c, 6.9a — previews, API examples, snapshots, hit testing, gesture arbitration and queues"
* 2026-12-14 — wave 25 (phase 6, PR #7): Proved capture and bubble routing, pointer lifetime pairing, scheduler pacing and idle behavior, frame equivalence and bounded X11 wire reads. A 176 × 188 counter uploaded 132352 bytes initially, 74976 after increment and zero unchanged. X11 tests use synthetic data. None returned. Local gate passed with 90 suites, 72 hygiene fixtures and 237 specifications. Commit "wave 25: 6.3, 6.9b, 6.9d, 7.1a — dispatch, frame scheduling, presentation and X11 wire basics"
* 2026-12-14 — phase 5 milestone: PR #6 marked ready for review after CI passed on d120510.
* 2026-12-14 — wave 26 (phase 6, PR #7): Verified routing against current presentation and lifetimes, command order and activation checks, secure press timing and bounded X11 connection setup. Tested interrupted visibility and the exact secure delay through real input routing. None returned. Local gate passed with 94 suites, 72 hygiene fixtures and 250 specifications. Commit "wave 26: 6.9c, 6.9e1, 6.12, 7.1b — native routing, ordered command execution, secure actions and X11 setup"
* 2026-12-14 — wave 27 (phase 6, PR #7): Verified secure input routing, activation history, timer slots, FIFO retry and completion lifetimes. Proved standard and extended request round trips, payload recovery and incremental packet bounds with typed reply and error decoding. None returned. Local gate passed with 97 suites, 72 hygiene fixtures and 262 specifications. Commit "wave 27: 6.9e2, 7.2a, 7.3a — host inputs, bounded retry and X11 packet framing"
* 2026-12-14 — wave 28 (phase 6, PR #7): Verified seven Runtime.step laws, including ordered effects, budget, quiescence and single publication. A real counter click plus text commit produced count 1 and Ada, then no idle frame or wake. Tested 35 window and 25 graphics operations plus all core event codes. None returned. Local gate passed with 101 suites, 72 hygiene fixtures and 277 specifications. Commit "wave 28: 6.9e3, 7.2b, 7.2c, 7.3b — runtime step, window and graphics requests and X11 events"
* 2026-12-14 — wave 29 (phase 6, PR #7): Verified scripted actions, exact replay, keyboard generation, request matching, resource lifetime and image transfers. `lake exe fuzz events` seed 20261213 passed 100000 streams in 21134 ms, 1702063 inputs with 106455 downs = 20475 ups + 85980 cancels. None returned. Local gate passed with 106 suites, 72 hygiene fixtures and 287 specifications. Commit "wave 29: 6.10, 6.13, 7.4a–b, 7.5, 7.6 — headless scripts, event campaign and X11 client primitives"
* 2026-12-14 — wave 30 (phase 6, PR #7): Checked 53 distinct proof references across H-1 through H-8, H-10, V-9, V-10, A-5, C-1 and C-2. Counter, Form, Todo and the §5.9 example passed scripted tests and replay. Six application goldens matched and passed `scripts/png-check.py`. `lake exe fuzz events` seed 20261213 passed 100000 streams in 21532 ms (1702063 inputs, 106455 downs = 20475 ups + 85980 cancels). None returned. Local gate passed with 110 suites, 72 hygiene fixtures and 289 specifications. Commit "wave 30: 6.11, 7.4c1 — scripted apps, frame replay and X11 resource validation"
* 2026-12-14 — phase 6 milestone: PR #7 marked ready for review after CI passed on 1c8ca63.
* 2026-12-14 — wave 31 (phase 7, PR #8): Verified client framing, resource lifetimes, atom caching and barrier retry with synthetic streams. Shared document order for focus and accessibility, reviewed the high-contrast toolbar update and 75 Lucide icons, and checked clipped canvas and RGB24/RGBA nearest sampling. The prepared renderer now proves equivalence for native nearest images, fills and strokes. None returned. Local gate passed with 115 suites, 72 hygiene fixtures and 297 specifications. Commit "wave 31: 7.4c2, 8.1, 8.3, 8.12, 8.13 — X11 client, themes, icons, accessibility and canvas"
* 2026-12-14 — wave 32 (phase 7, PR #8): Tested X11 keyboard, pointer, WM, cursor and icon operations over synthetic wire frames. Verified 256 sRGB brackets and all 188 palette pairs. Added real hover, focus and press repaint tests, reviewed three focus goldens and proved direct opaque frame reuse against the reference. Six generated native 256×240 frames took 5.85–6.13 ms each including BGRX packing before transport. None returned. Local gate passed with 121 suites, 72 hygiene fixtures and 302 specifications. Commit "wave 32: 7.7a–b, 7.11, 8.2, 8.4–5 — X11 events and WM, contrast and interactive controls"
* 2026-12-14 — wave 33 (phase 7, PR #8): Verified synthetic X11 startup, DPI, keymap changes, barrier retry and shutdown. Exercised adjustment routing, clipboard hooks, caret geometry, wheel, keyboard, scrollbar capture, resize and picker selection. Reviewed the focused Counter golden with its caret. The other five app goldens stayed byte-identical. None returned. Local gate passed with 127 suites, 72 hygiene fixtures and 302 specifications. Commit "wave 33: 7.8a, 8.6–7, 8.8a, 8.9, 8.11 — wire session, field editing, scrolling and value controls"
* 2026-12-14 — wave 34 (phase 7, PR #8): Verified bounded X11 runtime turns, live socket setup, partial writes and disconnects. A temporary Counter harness reproduced a missing first keystroke during keymap refresh. Queuing events through refresh fixed it and three private Xvfb screenshots matched counter-ada exactly. Verified X-6 on actual field rendering, accessibility, debug and clipboard commands, and tested editor protection changes, collections and outline identity. None returned. Local gate passed with 131 suites, 72 hygiene fixtures and 305 specifications. Commit "wave 34: 7.8b, 7.9a, 8.8b, 8.10 — bridge runtime and POSIX sockets, protect secrets and add collections"
* 2026-12-14 — wave 35 (phase 7, PR #8): App.run drove Counter on private Xvfb with zero pixels differing from counter-ada after click and typing. The 297-line driver passed timed shutdown and task, effect, timer and quit checks. A temporary 256×240 RGB24 harness submitted 346 frames over 2.000099 s (172.49 fps). Verified X-2 and X-8 on accepted routes and L-8 and L-9 on label geometry and feasible targets, including 1728 widget configurations with unchanged goldens. None returned. Local gate passed with 134 suites, 72 hygiene fixtures and 313 specifications. Commit "wave 35: 7.9b, 8.14a–b — run X11 apps, prove control actions and audit label geometry"
* 2026-12-14 — wave 36 (phase 7, PR #8): Checked 44 proof references for B-1 through B-6, B-8 and C-0. Driver and three strict demo scans passed. Native Counter matched counter-ada on private Xvfb, and demo-pixels submitted 557 frames in 5.005 s (111.07 fps). lake exe fuzz x11 passed 100000 streams from 35 checkpoints (seed 20261213). Max packet and buffer 8192 B, pending 8, translated batch 2. Peak process RSS 8768 KiB on repeat. Seven keyboard script groups passed. None returned. Local gate passed with 135 suites, 74 hygiene fixtures and 316 specifications. Commit "wave 36: 7.10, 7.12, 7.13a, 8.14c — ship native demos, audit capabilities and exercise X11 and keyboard input"
* 2026-12-14 — wave 37 (phase 7, PR #8): Lean checked 44 proof references for B-1 through B-6, B-8 and C-0, including x11_client_lifetime, x11_present_damage and host_footprint. Five driver modules and three strict demos passed capability checks. `scripts/x11-smoke.sh` matched counter-start and counter-ada RGBA exactly at 320×198 on private Xvfb. The 256×240 RGB24 demo submitted 558 frames over 5.001 seconds (111.37 fps). `lake exe fuzz x11 100000 20261213 0` passed at 35 checkpoints with 12508 oversized inputs rejected, packet and receive buffer peaks 8192 bytes, batch 2, pending 8. Live driver checks passed. Reviewed all 12 gallery goldens with 3 themes, 2 scales and 2 directions. None returned. Local gate passed with 136 suites, 74 hygiene fixtures and 316 specifications. Commit "wave 37: 7.13b, 8.15a — gate private X11 demos and add the widget gallery"
* 2026-12-14 — wave 38 (phase 8, PR #9): Verified 23 phase 8 proof references, the keyboard inventory and 12 gallery goldens. Native light, dark, 125%, RTL and contrast switches matched five goldens on private Xvfb with deliberate pauses. Public Chip and Label replaced placeholders in two reviewed API snapshots. Verified A-1 signed interpolation bounds, exact endpoints and 16-step cubic inversion. None returned. Local gate passed with 137 suites, 74 hygiene fixtures and 319 specifications. Commit "wave 38: 8.15b, 9.1 — run the gallery, compile public chips and prove Bézier bounds"
* 2026-12-14 — phase 7 milestone: PR #8 marked ready for review after CI passed on ff06bf6.
* 2026-12-14 — wave 39 (phase 8, PR #9): Checked 23 Lean proof references for X-1 through X-6, X-8, L-8 and L-9 including control_names, control_activation, control_natural, secret_fields and theme_contrast. All 1728 widget configurations, seven keyboard script groups and 12 gallery goldens passed. Fast X11 theme, scale and direction changes matched five live frames after separating tap timing from repaint latency. dispatch_tap_bounds verifies duration and movement limits. Spring deadlines, retargeting and interpolation suites passed. None returned. Local gate passed with 139 suites, 74 hygiene fixtures and 324 specifications. Commit "wave 39: 8.x1, 9.2–3 — preserve X11 tap durations and verify springs and interpolation"
* 2026-12-14 — phase 8 milestone: PR #9 marked ready for review after CI passed on 8e545d9.
* 2026-12-14 — wave 40 (phase 9, PR #10): Verified timeline_endpoints, timeline_retarget and timeline_spring_axes. Both §5.2 and §5.6 spring forms elaborate. Six suites passed for timeline samples, stable scene keys, popover placement, bounded clipboard state, completed internal drops and file chooser grants. Phase 8 CI passed and PR #9 is ready. None returned. Local gate passed with 145 suites, 74 hygiene fixtures and 338 specifications. Commit "wave 40: 9.4a, 10.1a, 10.2, 10.6a–7a, 10.8 — verify timelines and model windows, layers and transfers"
* 2026-12-14 — wave 41 (phase 9, PR #10): Verified explicit and implicit animation metadata, capped clock traces, frame demand and reduced motion. Checked menu command arbitration, modal focus, default alert dwell and typed settings commands. The host always adds default alert buttons to the application protection policy. All six new suites passed. None returned. Local gate passed with 151 suites, 74 hygiene fixtures and 350 specifications. Commit "wave 41: 9.4b, 9.5b, 9.9a, 10.3–4, 10.10 — retain animation requests and enforce secure dialog defaults"
* 2026-12-14 — wave 42 (phase 9, PR #10): Lean verified A-6 matching by node and ancestor lifetimes, nested implicit precedence, reduced motion and exact changed channels. Pointer, keyboard and assistive animation requests stay paired through queue retries. Headless scripts exercised stack navigation, split views, tabs and measured toolbar overflow in both directions. None returned. Local gate passed with 153 suites, 74 hygiene fixtures and 354 specifications. Commit "wave 42: 9.4c, 9.5c, 10.5 — match changed attributes, preserve routed transactions and add navigation"
* 2026-12-14 — wave 43 (phase 9, PR #10): Verified sparse sampling, retargeting, deadlines and pruning. A-7 covers sampled layout, paint bounds, hit order and scroll geometry. Transition descriptors now cover combined move, opacity, scale and slide. Both scoped and ordinary combined syntax passed. A fresh gate passed after an initial missing generated module. None returned. Local gate passed with 156 suites, 74 hygiene fixtures and 363 specifications. Commit "wave 43: 9.5a1–2, 9.6a — sample tracks and project animated geometry, clips and styles"
* 2026-12-14 — wave 44 (phase 9, PR #10): Three new suites passed including actual projected pixels, target separation, removed-layer hit and focus isolation, re-entry and expiry, resizing, inertia and retargeting. Verified window_animation, transition_isolation, transition_deadline, physics_offset and physics_thumb. None returned. Local gate passed with 159 suites, 74 hygiene fixtures and 374 specifications. Commit "wave 44: 9.5d1, 9.6b1, 9.7a — verify window samples, detached removal visuals and scroll physics"
* 2026-12-14 — wave 45 (phase 9, PR #10): Proved scheduling, pending transactions, tracks and presentation consistency. A moving button test checks midpoint pixels, hit testing, focus, accessibility with custom host policy and redirection during motion. Both X11 Counter images matched exactly. None returned. Local gate passed with 160 suites, 74 hygiene fixtures and 378 specifications. Commit "wave 45: 9.5d2 — publish animation samples through Runtime.step"
* 2026-12-14 — wave 46 (phase 9, PR #10): Proved that retiring layers cannot affect installed hit testing, focus, lifetime or accessibility, and checked composite pixels and deadlines. Interrupted entry preserved the frame byte for byte. Exercised wheel and scrollbar routing, owner replacement, reduced motion and control retargeting. Both X11 Counter images matched exactly. None returned. Local gate passed with 163 suites, 74 hygiene fixtures and 381 specifications. Commit "wave 46: 9.6b2, 9.7b1, 9.8a — integrate transitions and stage scroll and control motion"
* 2026-12-14 — wave 47 (phase 9, PR #10): Verified installed scroll bounds and ordered requests under backpressure. Tests cover replacement during scrolling, drag callbacks across re-render and release, and stale window requests after reopening. Both X11 Counter images matched exactly. None returned. Local gate passed with 165 suites, 74 hygiene fixtures and 382 specifications. Commit "wave 47: 9.7b2, 9.10a, 10.1b1 — animate scrolling, route drag gestures and reconcile window identities"
* 2026-12-14 — wave 48 (phase 9, PR #10): Verified static control paint after retirement, drag and animated return inside a viewport, and two windows sharing one model with independent lifetime, focus and activation. Checked ordered retries and startup close. Both X11 Counter screenshots matched exactly. None returned. Local gate passed with 167 suites, 74 hygiene fixtures and 382 specifications. Commit "wave 48: 9.8b1, 9.10b, 10.1b2 — paint control motion, offset views and drive headless windows"
* 2026-12-14 — wave 49 (phase 9, PR #10): Proved sampled control paint and demand for active channels. Verified hover, press, focus and switches, including reduction, reversal and retirement. Checked §5.2 and §5.6 and exercised dragging and shuffling through the headless host. Both native X11 Counter frames matched exactly. None returned. Local gate passed with 168 suites, 74 hygiene fixtures and 382 specifications. Commit "wave 49: 9.8b2, 9.10c, 10.1c1 — schedule control motion, exercise plan examples and encode X11 window hints"
* 2026-12-14 — wave 50 (phase 9, PR #10): Checked 43 distinct Lean theorem references covering A-1 through A-8 and X-7, including spring_retarget, animation_runtime_frame and transition_runtime_isolation. The anim.demos suite replayed all samples and matched 12 visually reviewed fixed-time PNGs across route, files and audio. scripts/idle-test.sh on private Xvfb reported zero Counter uploads in five idle seconds (6000973503 ns observed after exact initial pixels, one second startup allowance). A delayed click triggered the expected failure. Both X11 Counter RGBA comparisons matched. Verified two-window protocol transcripts, protected strip geometry and tooltip timing. None returned. Local gate passed with 171 suites, 74 hygiene fixtures and 382 specifications. Commit "wave 50: 9.9b, 9.10d, 10.1c2, 10.9 — verify animation milestone and share X11 sessions"
* 2026-12-14 — phase 9 milestone: PR #10 marked ready for review after CI passed on 8da796e.
* 2026-12-14 — wave 51 (phase 10, PR #11): Checked six synthetic multi-window scenarios and guarded text drops including exactly-once retry delivery. Verified 1593 pinned Compose sequences, bidi through X10, multiline caret and selection layout, attributed text and inline Markdown. Both single-window X11 Counter images matched exactly. None returned. Local gate passed with 177 suites, 74 hygiene fixtures and 382 specifications. Commit "wave 51: 10.1c3, 10.7c, 11.1, 11.4, 11.6a, 11.7 — integrate window sessions and internal drops, verify editor layout"
* 2026-12-14 — wave 52 (phase 10, PR #11): Verified two live Xvfb panes, exact pixels, independent resize, title updates, task reply, protected full-screen strip and ignored strip click, close, reopen and last-window exit. Counter idle remained zero uploads over five seconds. Added multi_display_footprint and x11_selection_write. Driver totals 298 lines. Checked selection gestures, bidi reordering and search soundness. None returned. Local gate passed with 181 suites, 74 hygiene fixtures and 384 specifications. Commit "wave 52: 10.1c4, 10.6b1, 10.9b, 11.2, 11.6b, 11.9 — drive native windows, guard full screen and select text"
* 2026-12-14 — wave 53 (phase 10, PR #11): Checked ordinary and incremental clipboard transcripts, including a split UTF-8 scalar. Unicode 17 passed 19338 line-break cases, 770241 bidi directions and 91707 character cases without exclusions. Proved editor history and bidi permutation bounds and checked layout tables on six fonts. Both X11 smoke tests passed. None returned. Local gate passed with 187 suites, 74 hygiene fixtures and 388 specifications. Commit "wave 53: 10.6b2, 11.3, 11.5, 11.6c, 11.6d, 11.8a — handle X11 selections and verify Unicode layout"
* 2026-12-14 — wave 54 (phase 10, PR #11): Two Lean clients on Xvfb exchanged UTF-8 and a 262123-byte INCR transfer and reversed ownership. Checked timeout, retry and retired windows. Proved xdnd_completed, xdnd_stale and xdnd_files, checked single Compose commits and tested GSUB and GPOS on six fonts. None returned. Local gate passed with 190 suites, 74 hygiene fixtures and 391 specifications. Commit "wave 54: 10.6b3, 10.7b1, 11.4b, 11.8b, 11.8c — exchange clipboard text, verify file drops and compose input, parse font lookups"
* 2026-12-14 — wave 55 (phase 10, PR #11): Verified scoped peer operations, literal v5 Status and Finished bytes, cancellation races, accepted release and live-target delivery. Checked T-6 on opt-in LTR shaping with ligatures, attached marks and caret round trips across six fonts. Private Xvfb tests passed. None returned. Local gate passed with 193 suites, 74 hygiene fixtures and 393 specifications. Commit "wave 55: 10.7b2a, 10.7b3, 11.8d — validate XDND peers, route file drops and shape OpenType runs"
* 2026-12-14 — wave 56 (phase 10, PR #11): Verified direct and incremental XDND session transcripts with concurrent clipboard reads, ownership checks and late packet handling. Proved multiline input history, commit and cancellation properties. Tested 428 bidi mirror pairs and 126 reflection-only entries, real glyph placement and scrolled hits. None returned. Local gate passed with 196 suites, 74 hygiene fixtures and 396 specifications. Commit "wave 56: 10.7b2b, 11.3b1, 11.10a — receive XDND selections, verify editor input and mirror bidi glyphs"
* 2026-12-14 — wave 57 (phase 10, PR #11): A separate XDND v5 source on private Xvfb delivered direct and incremental file lists and exercised refusal, lost ownership, malformed data, cancellation, timeout and disabled handlers. Verified focus traversal, pointer capture, remounts, undo, resize and IME preview pixels on the retained editor. None returned. Local gate passed with 197 suites, 74 hygiene fixtures and 396 specifications. Commit "wave 57: 10.7b4, 11.3b2 — receive live X11 drops and retain multiline editor state"
* 2026-12-14 — wave 58 (phase 10, PR #11): The headless Notes script exercised both windows, menus, shortcuts, modal rename, sample chooser, guarded copy, delayed paste and validated file attachment. Reviewed six published surfaces. Verified mixed-direction visual navigation, mirrored glyphs, disjoint selection and the T-3 and H-10 properties in every mode. None returned. Local gate passed with 198 suites, 74 hygiene fixtures and 396 specifications. Commit "wave 58: 10.11a, 11.10b1 — script two-window Field Notes and edit mixed-direction text"
* 2026-12-14 — wave 59 (phase 10, PR #11): Lean checked 20 proof references for H-5, H-7, B-7, C-3 and C-4, including modal_focus, shortcut_consumer, selection_receive, chooser_grant and xdnd_completed. The Notes script passed headlessly and scripts/x11-notes.sh verified two windows, menus, keyboard shortcuts, a blocking rename sheet, file chooser, paste and two external file grants over INCR on private Xvfb. A separate Lean client matched all 165 copied bytes. Strict DemoNotes scan found zero violations across 12915 reachable constants. None returned. Local gate passed with 198 suites, 74 hygiene fixtures and 396 specifications. Commit "wave 59: 10.11b — verify native Notes and independent clipboard readback"
* 2026-12-14 — wave 60 (phase 10, PR #11): Reproduced the CI timeout after 5.74 s under throttling. All six renders stayed byte-identical. Verified 20 Lean references covering H-5, H-7, B-7, C-3 and C-4 plus shortRuns_eq for pixel preservation. Both windows, menus, shortcuts, blocking sheet, chooser, paste and INCR file grants passed headlessly or via scripts/x11-notes.sh as applicable. The second Lean client matched all 165 bytes under private Xvfb even at roughly one-third CPU speed. DemoNotes passed strict capability checks on 12940 reachable constants. None returned. Local gate passed with 198 suites, 74 hygiene fixtures and 396 specifications. Commit "wave 60: 10.c1 — keep clipboard ownership responsive during Notes redraws"
* 2026-12-14 — wave 60 (phase 11, PR #12): Lean checked 11 distinct references covering T-3, T-8 and H-10, including editor_input_history, bidi_reordering and editor_input_commit. Unicode 17 passed all 19338 line-break cases, 770241 bidi directions and 91707 character cases without exclusions. Letterpress replayed search, visual selection, editing and undo. All four reviewed 744×552 frames matched on Xvfb. The final gate also verified Notes clipboard readback, bounded D-Bus signatures and framing, font discovery and RandR codecs. None returned. Local gate passed with 203 suites, 74 hygiene fixtures and 401 specifications. Commit "wave 60: 11.10b2, 12.1a, 12.1c, 12.5a, 12.6a — verify the editor demo and prepare Linux integration"
* 2026-12-14 — phase 10 milestone: PR #11 marked ready for review after CI passed on 5953aa9.
* 2026-12-14 — phase 11 milestone: PR #12 marked ready for review after CI passed on a7a3880.
* 2026-12-14 — wave 61 (phase 12, PR #13): Verified D-Bus values and Wayland frames with B-1 and B-2 proofs, bounded opt-in font discovery, single and multi-window scale changes and rollback. The B-9 scripted replay matched headless frames and messages against decoded X11 PutImage packets. None returned. Local gate passed with 208 suites, 75 hygiene fixtures and 405 specifications. Commit "wave 61: 12.1b, 12.5b, 12.6b, 13.1, 13.7a — check D-Bus values, load granted fonts and rescale retained windows"
* 2026-12-14 — wave 62 (phase 12, PR #13): Lean checked 36 B-1 and B-2 references, including message and argument round trips. Tested required D-Bus fields, descriptor indices, Wayland partial streams, RandR subscription and snapshot refresh. The portable AppKit ABI test and bash syntax check passed. None returned. Local gate passed with 211 suites, 75 hygiene fixtures and 409 specifications. Commit "wave 62: 12.1d, 12.6c1, 13.2, 13.7b — validate messages, negotiate RandR and add the AppKit shim"
* 2026-12-14 — wave 63 (phase 12, PR #13): Verified D-Bus EXTERNAL and tracked calls, AppKit records, Wayland IDs and US and German compiled XKB maps. Lean checked 55 references across B-1 to B-4 and B-6. Private Xvfb passed live RandR refresh, 1x and 2x moves, pointer mapping and monitor removal. None returned. Local gate passed with 216 suites, 75 hygiene fixtures and 414 specifications. Commit "wave 63: 12.2a, 12.2b, 12.6c2, 13.3a, 13.8a, 13.8d — match bus replies and apply live per-window scale"
* 2026-12-14 — wave 64 (phase 12, PR #13): Tested exported objects and signal filters. A private dbus-daemon registered the Lean session as :1.0 and replied to ListNames at serial 2 over 17-byte reads. AppKit ABI replay matched headless frames. Wayland configure, ping, buffer exhaustion and out-of-order releases passed. None returned. Local gate passed with 219 suites, 75 hygiene fixtures and 414 specifications. Commit "wave 64: 12.2c, 13.3b, 13.8b, 13.8c — route D-Bus messages and stage native frames"
* 2026-12-14 — wave 65 (phase 12, PR #13): scripts/test-bus-transport.sh registered with two private daemons over filesystem and abstract Unix sockets and tested reverse polling order and cleanup. Checked partial bus writes, Wayland keyboard and pointer traces, the portable AppKit wrapper and a generated Lean caller. Driver size is 281 Lean and 195 POSIX C lines. None returned. Local gate passed with 222 suites, 77 hygiene fixtures and 414 specifications. Commit "wave 65: 12.2d1, 12.2d2, 13.3c1, 13.8e — poll local buses, stage desktop work and validate seat input"
* 2026-12-15 — wave 66 (phase 12, PR #13): Driver.runWithBus handled 32 replies and a private daemon disconnect while X11 remained responsive. Checked stale owner rejection and timer delivery. Tested fractional scaling, frame callbacks, sealed pools, short transfers and descriptor cleanup. Wayland transport passed ASan and UBSan. None returned. Local gate passed with 224 suites, 77 hygiene fixtures and 414 specifications. Commit "wave 66: 12.2d3, 13.8f1, 13.8g1 — multiplex the desktop bus and pace Wayland frames"
* 2026-12-15 — wave 67 (phase 12, PR #13): Checked AT-SPI Accessible methods and properties, XSETTINGS, settings portal messages, IBus text and keys, and OpenURI and notification payloads. The Wayland replay matched all five headless frames and messages, including a click and timer. None returned. Local gate passed with 229 suites, 77 hygiene fixtures and 414 specifications. Commit "wave 67: 12.3a, 12.4a, 12.4b, 12.7a, 12.8a, 13.8f2 — expose accessible objects and replay Wayland frames"
* 2026-12-15 — wave 68 (phase 12, PR #13): Scripted rendering verified colour, contrast, text scale and motion changes across installed and reopened windows. Checked nine C-1 references including portal_creation and portal_source. Exercised AT-SPI interface methods, IBus focus and fallback, plus a compiled Lean caller exchanging a shared-memory descriptor on Linux. None returned. Local gate passed with 233 suites, 77 hygiene fixtures and 416 specifications. Commit "wave 68: 12.3b, 12.4c, 12.7b1, 12.8b1, 13.8g2a — reflow desktop appearance and prove portal authorization"
* 2026-12-15 — wave 69 (phase 12, PR #13): Verified AT-SPI registry lifecycle with a simulated peer and live headless action delivery, settings owner changes, IBus adapter fallback and portal checks. Lean verified 11 C-1 references. Replaced the missing memfd_create linker symbol with SYS_memfd_create and passed native, sanitizer and Lean-linked tests. None returned. Local gate passed with 237 suites, 77 hygiene fixtures and 418 specifications. Commit "wave 69: 12.3c, 12.4d1, 12.7b2a, 12.8b2a, 12.c1 — export accessibility events and check portal dispatch"
* 2026-12-15 — wave 70 (phase 12, PR #13): scripts/test-atspi-gallery.sh reconstructed 95 nodes, 94 ordered edges and 76 actions in 806 AT-SPI calls. The independent Lean client matched the complete in-process Gallery tree on private Xvfb and D-Bus. Checked XSETTINGS pressure handling and authorized initial portal writes. None returned. Local gate passed with 240 suites, 78 hygiene fixtures and 418 specifications. Commit "wave 70: 12.3d, 12.4d2a, 12.8b2b1 — verify Gallery parity and authorize live portal writes"
* 2026-12-15 — wave 71 (phase 12, PR #13): Tested XSETTINGS manager replacement, property loss and DPI changes against live pixels, checked IBus key filtering and timeout fallback, and synchronized Gallery reads with publication after CI run 49560647106. The private desktop run passed 32 replies and disconnect, Gallery parity across 95 nodes and 806 calls, two URI handles, three expired requests and recovery. None returned. Local gate passed with 242 suites, 78 hygiene fixtures and 418 specifications. Commit "wave 71: 12.4d2b, 12.7b2b1, 12.8b2b2, 12.c2 — watch XSETTINGS and verify portal delivery"
* 2026-12-15 — wave 72 (phase 12, PR #13): Verified portal precedence and XSETTINGS fallback pixels on bus loss, deferred X11 key capture and local translation preservation, and six AppKit scheduler transcript checks. The private desktop run passed including 806 Gallery calls and portal expiration checks. None returned. Local gate passed with 243 suites, 78 hygiene fixtures and 418 specifications. Commit "wave 72: 12.4d3a, 12.7b2b2a, 13.3c2a — merge desktop preferences and retain key batches"
* 2026-12-15 — wave 73 (phase 12, PR #13): The private desktop run passed all four checks including 12 live settings updates and exact fallback pixels. Multi tests covered IBus focus loss, late replies and timeout fallback. Wayland transcripts covered blocked writes, descriptor ownership, task cancellation and cleanup. None returned. Local gate passed with 245 suites, 78 hygiene fixtures and 418 specifications. Commit "wave 73: 12.4d3b, 12.7b2b2b1, 13.8g2b1 — test live appearance fallback and schedule input"
* 2026-12-15 — wave 74 (phase 12, PR #13): All five private desktop checks passed, including IBus filtering, stalled keys, unavailable endpoints and one-shot startup. The driver totals 250 lines. The native clock and socket ABI passed on Linux. None returned. Local gate passed with 245 suites, 78 hygiene fixtures and 418 specifications. Commit "wave 74: 12.7b2b2b2, 13.3c2b1 — connect the IBus host and share POSIX transport checks"
* 2026-12-15 — wave 75 (phase 12, PR #13): Verified preedit, commit, secure focus, stale replies and native fallback with an independent IBus peer. Both new capability fixtures and the portable AppKit worker passed. None returned. Local gate passed with 245 suites, 80 hygiene fixtures and 418 specifications. Commit "wave 75: 12.7b2b2c, 13.3c2b2 — verify IBus composition and finish the Linux milestone"
* 2026-12-15 — wave 76 (phase 13, PR #14): Portable AppKit checks, backend conformance, menu action revisions and the Wayland private socket peer passed. The Wayland peer verified frame memory, a keyboard descriptor, activation, error cleanup and reconnect. The driver uses 298 of 300 lines. None returned. Local gate passed with 246 suites, 81 hygiene fixtures and 418 specifications. Commit "wave 76: 13.6, 13.8g2b2, 13.4a — add macOS CI and the Linux Wayland driver"
* 2026-12-15 — wave 77 (phase 13, PR #14): CI=true scripts/wayland-smoke.sh matched the initial and updated 640x480 frames against headless output and confirmed clean shutdown on Weston 14.0.2. The macOS runner passed all 246 wave 76 suites and backend conformance before failing to link AppKit. The link fix passed portable regression tests. Accessibility snapshots cover 11 action types. None returned. Local gate passed with 247 suites, 81 hygiene fixtures and 418 specifications. Commit "wave 77: 13.c1, 13.9, 13.5a — exercise Weston and supply Apple SDK linker paths"
* 2026-12-15 — phase 12 milestone: PR #13 marked ready for review after CI passed on cc59d3b.
* 2026-12-21 — wave 78 (phase 13, PR #14): Recovered 13.4b, 13.4c1 and 13.10. Checked pasteboard authorization, panel grant origin and cancellation, menu and appearance transcripts, and client-side window controls. No tasks returned. scripts/gate.sh passed with 249 suites and 418 specifications. Commit "wave 78 (recovered): integrate Mac services and client-side window controls"
* 2026-12-21 — wave 79 (phase 13, PR #14): 13.4c2, 13.11 and 14.2 completed. No tasks returned. 250 suites and 418 specifications passed, including app.gameLoop and the checked Clock.bounded cap. Verified Wayland maximize confirmation and Weston frame parity. Native AppKit smoke awaits macOS CI. Commit "wave 79: 13.4c2, 13.11, 14.2 — connect desktop controls and add fixed-step input"
* 2026-12-21 — wave 80 (phase 13, PR #14): All 19 available checks passed with 251 suites and 420 specifications. Tested activation expiry, panel cancellation, palette decoding and integer scaling. Lean checked tile_cache_bounds and tile_cache_stale. None returned. Commit "wave 80: 13.4d1, 14.1, 14.4a — schedule Mac transfers and bound retained pixel storage"
* 2026-12-21 — wave 81 (phase 13, PR #14): All 19 available checks passed with 253 suites and 420 specifications. Tested private transfer bindings portably, six compiled model updates, two continuations, clipped tile seams and stale requests. None returned. Commit "wave 81: 13.4d2, 14.3, 14.4b — bind Mac transfers, detach runtime models and render visible tiles"
* 2026-12-21 — wave 82 (phase 13, PR #14): All 19 available checks passed with 255 suites and 423 specifications. Verified lazy_pixels (V-11), content_screen_content and screen_content_screen. Tested focus, stale actions, 128-byte edits and teardown. None returned. Commit "wave 82: 13.5b1, 14.5, 14.6 — validate accessibility actions and prove lazy rendering and coordinate transforms"
* 2026-12-21 — wave 83 (phase 13, PR #14): All 19 available checks passed with 257 suites, 81 hygiene fixtures and 425 specifications. Backend conformance passed, Weston matched both frames and shut down cleanly. Portable driver tests verified accessibility publication and cleanup. Checked embedded_footprint and embedded_effects and replayed the indexed demo. None returned. Commit "wave 83: 13.5b2, 14.8a, 14.9 — publish AppKit accessibility and embed the runtime"
* 2026-12-21 — wave 84 (phase 14, PR #15): 20 checks passed with 258 suites and 425 specifications. The mock PDF shell replay passed. demo-nes ran headless and on private X11 with 111 uploads in 1.994 s, chooser, two INCR grants and clean quit. The optional paired regression checker passed its self-test. None returned. Commit "wave 84: 14.7a, 14.8b, 15.5 — render mock pages and measure the X11 console demo"
* 2026-12-21 — wave 85 (phase 14, PR #15): All 21 available checks passed with 258 suites and 425 specifications. Both demos ran headlessly and on private X11. Both §5.8 examples compiled. Ten changed 3× frames had a 2362878376 ns median excluding core and comparisons, with exact reference pixels. None returned. Commit "wave 85: 14.7b, 14.10a, 14.10b — run the viewer and measure changed-frame overhead"
* 2026-12-21 — phase 13 milestone: PR #14 marked ready for review after both jobs passed on 0d54dbb.
* 2026-12-21 — wave 86 (phase 14, PR #15): 21 checks passed with 258 suites and 425 specifications. Both demos passed scripts/x11-pdf.sh and scripts/x11-nes.sh including headless and X11 runs. All 20 requirement rows cite tests or demos. scripts/check-api.sh matched 13039 names in 626 modules and 3 aliases. None returned. Commit "wave 86: 14.10c, 14.10d — document migration evidence and freeze the public 0.9 names"
* 2026-12-21 — wave 87 (phase 15, PR #16): All 21 checks passed. Compiled scenes verified cold settings at two sizes, deep scroll, both resize directions, indexed pixels, four scrolling pages, 10k-line editing and 50 animated layers. None returned. Commit "wave 87: 15.1a, 15.1b, 15.1c — add checked benchmark workloads S1–S7"
* 2026-12-21 — wave 88 (phase 15, PR #16): All 21 checks passed with 258 suites and 425 specifications. Bench passed a strict scan of 15631 reachable constants. scripts/bench.sh --smoke ran S1 through S8 and produced 13 metrics. Paired fixtures exercised resumption and the regression checker. None returned. Commit "wave 88: 15.1d, 15.1e — collect benchmark samples and observe native Counter"
* 2026-12-21 — phase 14 milestone: PR #15 marked ready for review after both jobs in its own workflow run 50815805253 passed on ac4bfc4. The cancelled run 50815882787 belonged to the next stacked PR.
* 2026-12-21 — wave 89 (phase 15, PR #16): All 22 existing checks passed. GDB sampled three threads per stop on S6 and S8. Differential fuzzing passed 64 scenes and 462 frames with a negative control. The larger run passed 512 scenes and 3666 frames. 15.3 split after 64 existing findings. Local branch gtk89-codegen retained for 15.3e. Commit "wave 89: 15.2, 15.4 — profile all threads and compare retained frames against cold rendering"
* 2026-12-21 — wave 90 (phase 15, PR #16): 22 checks passed with 258 suites. The staged scanner found zero violations in 926 generated modules and 10 hot functions, down from 64 sites. The frozen API matched. None returned. Commit "wave 90: 15.3a–d — initialize large natural constants once across 20 modules"
* 2026-12-21 — wave 91 (phase 15, PR #16): All 23 checks passed with nothing skipped. The codegen guard passed eight self-tests and checked 926 modules and ten hot functions without violations. Differential fuzzing compared 462 frames and detected the negative control. None returned. Commit "wave 91: 15.3e — enforce the generated C guard in the project checks"
* 2026-12-21 — wave 92 (phase 15, PR #16): scripts/bench.sh ran ten rotated rounds, 1250 observations and 13 metrics. scripts/profile.sh collected separate GDB profiles of all scenes. See docs/perf/baseline.md and baseline.csv. All 23 checks passed including generated C and differential frames. Targets confirmed. None returned. Commit "wave 92: 15.6 — record ten benchmark rounds and all-thread profiles"
* 2026-12-21 — phase 15 milestone: PR #16 marked ready for review after both CI jobs passed on 8466d38.
* 2026-12-21 — wave 93 (phase 16, PR #17): 23 checks passed with 261 suites, 438 specifications, 938 generated modules and an unchanged public API. Verified seven arithmetic results, four shape-cache properties and two layout-cache properties. None returned. Commit "wave 93: 16.1, 16.8a, 17.6a — bound fixed-width arithmetic and prove cache coherence"
* 2026-12-21 — wave 94 (phase 16, PR #17): 23 checks passed with 264 suites, 441 specifications and 950 generated modules. Checked Image.Fast.scaleNearest_eq, PixelBuffer.Fast.decode_eq and FastNearest.sampleImageFast_eq. Seeded tests cover clamping, alpha, reflections and translated 3× output. None returned. Commit "wave 94: 16.4a–c — prove integer row replication, packed conversion and exact nearest sampling"
* 2026-12-21 — wave 95 (phase 16, PR #17): 23 checks passed with 267 suites, 448 specs and 13 scanned hot functions. Verified Presentation.present_eq_fastPresent on all inputs and tested it on S3 fresh and changed frames. Checked packed blend and bilinear channels across 65536 input pairs. None returned. Commit "wave 95: 16.4d, 16.4e, 16.3a — verify full-frame blits, fixed-point sampling and packed blending"
* 2026-12-21 — wave 96 (phase 16, PR #17): All 23 checks passed. Both arms passed 267 suites. Ten paired rounds at 731e880 cut S3 CPU time to 2.045 ms. A 3.206% regression in S1.4k prevented adoption. None returned. Commit "wave 96: 16.4f — record the paired image experiment and reject default adoption"
* 2026-12-21 — wave 97 (phase 16, PR #17): 23 checks, 270 suites and 453 specs passed. 974 generated modules passed the codegen guard. Verified fast_image_triple, fast_solid_row, fast_solid_image, fast_solid_fill and fast_blend_rows. None returned. Commit "wave 97: 16.4g, 16.2b, 16.3b — verify triple expansion, bulk solid fills and in-place blend rows"
* 2026-12-21 — wave 98 (phase 16, PR #17): 23 checks passed with 273 suites, 463 specifications and 986 generated modules. Verified sparse_fill_mask, fast_surface_present, paragraph_cache_get and seven further results. S1 and S7 tests hit the clipped path. None returned. Commit "wave 98: 16.2a, 16.2c, 16.8b — prove sparse mask equivalence, clipped rendering and paragraph reuse"
* 2026-12-21 — wave 99 (phase 16, PR #17): All 23 checks passed, including 273 suites, 463 specs and 15 codegen functions. Paired S3 reached 1.562 ms versus 2363.46 ms. S1 reached 39.607 ms versus 214.585 ms. The maximum regression was 1.407%. See docs/perf/experiments/image-16.4h.md. None returned. Commit "wave 99: 16.4h — adopt certified clipped presentation and 3× image expansion"
* 2026-12-22 — wave 100 (phase 16, PR #17): All 23 checks passed with 276 suites, 468 specifications and 998 scanned modules. Spans.renderGrid_eq combines the span and grid proofs. The editor cache passed the 10k-line workload. API inventory matches. None returned. Commit "wave 100: 16.2d1, 16.4i, 16.8c1 — verify span rendering, prepared image grids and cached layout"
* 2026-12-22 — wave 101 (phase 16, PR #17): Ten paired rounds at 7b55ad2 and all-thread profiles recorded in docs/perf/experiments/spans-16.2d2.md. Cold S1 improved to 21.57 ms and S4 p95 to 584 ms. Rejected on S3 jitter (+16.99%). Both arms passed 276 suites and differential fuzzing. Production passed all 23 checks. None returned. Commit "wave 101: 16.2d2 — record the rejected span, blend and grid trial"
* 2026-12-22 — wave 102 (phase 16, PR #17): All 23 checks passed with 279 suites, 475 specs, 1009 scanned modules and a matching API inventory. Fresh spans matched all 4096000 S1 bytes. Gradient tests enumerated 65537 table keys. Glyph cache hits match recomputation. None returned. Commit "wave 102: 16.3d, 16.5a, 16.6a — verify fresh spans, gradient tables and glyph reuse"
* 2026-12-22 — wave 103 (phase 16, PR #17): Ten paired rounds at 2a40f91 improved S1 to 13.76 ms but regressed S3 time and jitter by 6.42% and 8.01%. Rejected and recorded in docs/perf/experiments/fresh-16.3c.md. All 23 checks passed with 279 suites and 19 guarded functions. None returned. Commit "wave 103: 16.3c — retain the fresh canvas verdict and guard packed blend arithmetic"
* 2026-12-22 — wave 104 (phase 16, PR #17): Synchronized origin/main after PRs #1–#16 merged. All 23 checks passed with 282 suites, 480 specs and 1019 generated modules. Five additive API names reviewed. Proved exact palette decoding, blit opacity, atlas containment and disjointness. None returned. Commit "wave 104: 16.4j, 16.4k, 16.6b — verify indexed decoding, opacity checks and atlas packing"
* 2026-12-22 — wave 105 (phase 16, PR #17): All 23 checks passed. Both arms passed 282 suites, 462 differential frames and the generated C guard. Collection stopped at the last Counter pair. No adoption or valid performance verdict. 16.4l returned to todo after S8 collection failed under host contention. Commit "wave 105: 16.4l — record interrupted collection and retain production dispatch"
* 2026-12-22 — wave 106 (phase 16, PR #17): All 23 checks passed with 285 suites, 487 specifications and 1031 scanned modules. API review found only the additive Pixels.unfilter reference. Verified reads after atlas insertion, rounded coverage and exact filtering on every tag. None returned. Commit "wave 106: 16.6c1, 16.5b, 16.9b — verify atlas reads, rounded coverage and PNG filters"
* 2026-12-22 — wave 107 (phase 16, PR #17): All 23 checks passed with 288 suites, 494 specs and 1043 generated modules. The atlas renderer preserves reference output from any coherent page. Border spans and the cubic countdown preserve exact mask and path results. API unchanged. None returned. Commit "wave 107: 16.5c, 16.6c2, 16.7a — verify border spans, atlas rendering and cubic stepping"
* 2026-12-22 — wave 108 (phase 16, PR #17): Ten paired rounds passed all 13 metrics after repeating two interrupted rounds. S1 12.675 ms vs 218.43 ms baseline (17.23×), S3 2.110 ms, S4 p95 640.8 ms. All 23 checks passed with 288 suites, 494 specs and 21 guarded functions. API matched after review of 89 additive declarations. Adopted binary matches the trial. See docs/perf/experiments/cursor-16.4l.md. None returned. Commit "wave 108: 16.4l — enable verified fresh spans, prepared grids and machine-word indexed blits"
* 2026-12-22 — wave 109 (phase 16, PR #17): All 23 checks passed with 291 suites, 499 specs and 1055 scanned modules. API unchanged. Added full row, stroke and Huffman function equalities and tests for malformed inputs and fallback. None returned. Commit "wave 109: 16.4m, 16.7b, 16.9a — verify triple row indexing, cubic strokes and Huffman lookup"
* 2026-12-22 — wave 110 (phase 16, PR #17): S3 improved 3.09% to 2.689 ms but Counter startup regressed 2.38%. No default switch. Ten paired rounds and GDB profiles recorded in docs/perf/experiments/triple-16.4n.md. All 23 checks passed, 291 suites and 499 specs. None returned. Commit "wave 110: 16.4n — reject the triple cursor on Counter startup"
* 2026-12-22 — wave 111 (phase 16, PR #17): All 23 checks passed with 294 suites, 504 specs and 1066 scanned modules. Four additive blit declarations reviewed. Previous front recognition does not expand an image. The retained display list cache checks node identity, clip, opacity, local paint and ordered children. None returned. Commit "wave 111: 16.4o1–2, 17.1a — verify row reuse, front recognition and retained paint entries"
* 2026-12-22 — wave 112 (phase 16, PR #17): All 23 checks passed with 297 suites, 512 specs and 1078 generated modules. Reviewed four additive exports. Proved previous-front presentation and retained frame equality, H-9 event order and pointer position. None returned. Commit "wave 112: 16.4o3, 17.1b, 17.9a — verify previous-front presentation, retained frames and motion batching"
* 2026-12-22 — wave 113 (phase 16, PR #17): Ten paired rounds at 46fb86d passed all 13 metrics with S3 at 1.513 ms and S1 at 15.573 ms (14.03× baseline speed). Production matched the measured executable. All 23 checks, 297 suites, 512 specs and the reviewed API passed. See docs/perf/experiments/reuse-16.4p.md. None returned. Commit "wave 113: 16.4p — reuse certified 3× source rows and meet the console frame budget"
* 2026-12-22 — wave 114 (phase 16, PR #17): S5 p95 rose 4.48% and S8 regressed 5.82%. No adoption. Ten paired rounds and profiles in docs/perf/experiments/editor-16.8c2.md. All 23 checks passed with 297 suites and 512 specs. None returned. Commit "wave 114: 16.8c2 — retain whole-paragraph editor cache rejection"
* 2026-12-22 — wave 115 (phase 16, PR #17): The corrected trial prepared paint outside the callback but S1 regressed 27.32%, losing every pair. No default switch. Ten paired rounds and profiles recorded in docs/perf/experiments/paint-16.5d.md. All 23 checks and 297 suites passed. None returned. Commit "wave 115: 16.5d — reject slower analytic paint dispatch"
* 2026-12-22 — wave 116 (phase 16, PR #17): Per-run atlas regressed S1 by 8.21% initially and 8.24% after replacing six rounds. No adoption. All 23 checks, 297 suites and 512 specs passed. Results and load limitations recorded in docs/perf/experiments/atlas-16.6d.md. None returned. Commit "wave 116: 16.6d — record negative glyph atlas results"
* 2026-12-22 — wave 117 (phase 16, PR #17): Ten paired rounds at 1962843, including replacements for load-affected rounds 8–10, showed S1 improved 1.97% but S6 and S8 regressed 2.32% and 4.94%. No adoption. See docs/perf/experiments/paths-16.7c.md. All 23 checks passed with 297 suites, 512 specs, 1078 generated modules and matching API inventory. None returned. Commit "wave 117: 16.7c — record curve trial and retain the existing renderer"
* 2026-12-22 — wave 118 (phase 16, PR #17): scripts/gate.sh passed 23 checks with 297 suites including CPU goldens, 512 specifications, 462 differential frames and 22 guarded functions. The 0.9 API and reviewed additions match. Proved FastInflate.decodeSym_eq_fast and Png.FastFilters.unfilter_eq. Direct byte-checked PNG decoding fell from 17.223 to 16.304 ms. All 13 controls passed. scripts/bench.sh and scripts/profile.sh results in docs/perf/experiments/png-16.9c.md and reuse-16.4p.md show S1 at 12.983 ms vs 218.429 ms baseline and S3 at 0.881 ms (R-NES-8). The deployed binary matches the trial. None returned. Commit "wave 118: 16.9c — adopt verified PNG tables and verify phase 16 exit"
* 2026-12-22 — wave 119 (phase 17, PR #19): scripts/gate.sh passed 23 checks, 300 suites, 517 specs and 22 guarded functions across 1090 modules. scripts/check-api.sh matched 13207 declarations including LineBreak.packAux and Paragraph.place. incrementalRaster_eq, relayout_full and TextRelayout.layout_eq prove reference equality. The S5 suffix edit reused 9999 completed lines. None returned. Commit "wave 119: 17.2a, 17.6b1, 17.10a — certified damage repaint, child relayout and hard-line checkpoints"
* 2026-12-22 — wave 120 (phase 17, PR #19): scripts/gate.sh passed 23 checks, 303 suites and 523 specifications, with 1101 generated modules and 22 guarded functions. scripts/check-api.sh matched 13211 declarations. partial_present_live covers published offsets, scroll_frame proves translated overlap replay and incremental_shape_get preserves exact errors. The S5 edit reused 19997 clusters. None returned. Commit "wave 120: 17.2b, 17.3b, 17.10b — verify live X11 uploads, scroll rows and reuse shaped prefixes"
* 2026-12-22 — wave 121 (phase 17, PR #19): scripts/gate.sh passed all 23 checks, 306 suites and 530 specifications. Code generation verified 1113 modules and 22 hot functions. scripts/check-api.sh matched 13211 declarations. Proved tiles_coherent, tiles_bounded, page_shift_frame and incremental_reconcile_memo for positional and keyed reconciliation. None returned. Commit "wave 121: 17.3a, 17.3c, 17.7a — bounded tiles, page translation and memo reconciliation"
* 2026-12-22 — phase 16 milestone: PR #17 marked ready for review. Linux gate and macOS passed on 827cbe7 in CI run 51144925410, attempt 2.
* 2026-12-22 — wave 122 (phase 17, PR #19): All 23 checks passed with 309 suites, 540 specifications, 1125 generated modules and 22 guarded functions. scripts/check-api.sh matched 13211 declarations. Proved scroll_frame_present, incremental_editor_make and incrementalA11y_update. Frame comparisons through focus and two native edits reused 19997 clusters and 9999 rows on each edit. None returned. Commit "wave 122: 17.3d, 17.10c, 17.9b — compose scrolling, editor checkpoints and accessibility updates"
* 2026-12-22 — wave 123 (phase 17, PR #19): scripts/gate.sh passed 23 checks, 309 suites and 540 specifications. scripts/check-api.sh matched 13211 declarations. Both binaries passed 462 differential frames. Candidate X11 readback was exact. Ten pairs in docs/perf/experiments/damage-17.2c.md reduced S2 p95 from 41.96 to 4.26 ms, but S6 throughput regressed 9.51%, S1 2.10% and S3 jitter 5.08%. Kept the reference. None returned. Commit "wave 123: 17.2c — record damage repaint timing and X11 readback, reject regressions"
* 2026-12-22 — wave 124 (phase 17, PR #19): Merged origin/main (PR #17 landed). All 23 checks passed with 309 suites, 540 specifications and unchanged API. In docs/perf/experiments/scroll-17.2d.md ten paired rounds reduced S2 p95 from 43.69 to 4.61 ms and S4 from 660.52 to 7.88 ms. S3 jitter and S6 throughput regressed 11.63% and 2.83%. Left runtime unchanged. None returned. Commit "wave 124: 17.2d, 17.3e — reject combined damage and scroll dispatch after control regressions"
* 2026-12-22 — wave 125 (phase 17, PR #19): scripts/gate.sh passed all 23 checks including 312 suites, 549 specifications and 1137 modules. scripts/check-api.sh matched 13211 declarations. layers_paint covers 20 tested S6 frames with 50 hits each and 7200 cached pixel bytes. keyed_moves_minimal passed a 4225-pair exhaustive oracle. lazyWork_bound limits S2 to 15 or 16 painted rows. None returned. Commit "wave 125: 17.4, 17.7b, 17.8 — retained layers, minimal keyed moves and visible list work"
* 2026-12-22 — wave 126 (phase 17, PR #19): All 23 checks passed, 315 suites and 556 specifications. Code generation verified 1150 modules and 22 hot functions. scripts/check-api.sh matched 13211 declarations. layer_frame_bound limits cached pixel storage to one canvas. occlusion_render and editor_reflow_prepared preserve their reference results. None returned. Commit "wave 126: 17.4b, 17.5a, 17.10e — certify layer presentation, occlusion and editor reflow"
* 2026-12-22 — wave 127 (phase 17, PR #19): All 23 checks passed with 315 suites, 556 specifications and unchanged API. Ten pairs in docs/perf/experiments/dispatch-17.2e.md measured S2 at 4.24 ms and S4 at 7.61 ms. S6 rose from 115 to 424 fps. S1.4k regressed 2.48%, so the default remains unchanged. None returned. Commit "wave 127: 17.2e — reject integrated presentation after 4K cold start regression"
* 2026-12-22 — wave 128 (phase 17, PR #19): scripts/gate.sh passed all 23 checks with 315 suites, 556 specifications, and the API check passed. In docs/perf/experiments/repaint-17.2f.md ten pairs yielded 4.21 ms S2, 7.63 ms S4 and 424 fps S6, but S1 and jitter regressed 2.014% and 3.31%. No change to runtime. None returned. Commit "wave 128: 17.2f — preserve the cold path, record remaining jitter and S1 regressions"
* 2026-12-22 — wave 129 (phase 17, PR #19): scripts/gate.sh passed all 23 checks with 318 suites, 568 specifications and 1162 modules. scripts/check-api.sh matched 13225 declarations. Grapheme.clusters_eq_fast passed 766 Unicode records and 16384 ASCII pairs. appendEdit_apply and prepared_control_view preserve the edit result and complete widget. None returned. Commit "wave 129: 17.10f–h — prove fast segmentation, append editing and prepared editor controls"
* 2026-12-22 — wave 130 (phase 17, PR #19): scripts/gate.sh passed all 23 checks with 318 suites, 568 specifications and unchanged API. In docs/perf/experiments/editor-17.10d.md ten paired rounds reduced editor p95 from 80.80 to 8.22 ms. Startup increased 5.50%, so no change to the default. None returned. Commit "wave 130: 17.10d — retain editor experiment results and reject startup regression"
* 2026-12-22 — wave 131 (phase 17, PR #19): All 23 checks passed with 321 suites, 573 specifications and 1173 generated modules. scripts/check-api.sh matched 13227 declarations. fast_boundaries and fastSegments_eq preserve Unicode context. Compiled range lookup counts on startup dropped from 895 to zero. None returned. Commit "wave 131: 17.10i–k — fuse line segmentation and defer property table initialization"
* 2026-12-22 — phase 20 set-up (PR #18, draft): sound plan agreed by the human (`docs/sound-plan.md`, with its probes under `docs/probes/`); Plan.md, CLAUDE.md and this ledger updated; branch `phase-20-sound` cut from `origin/main` d7a0124. No task has run.
* 2026-12-22 — wave S1 (phase 20, PR #18): 20.1 done. `Limits` has the seven sound limits with their kinds and `default_wellFormed` still holds; `Audio` is a layer in the source guard, with seven planted cases. Local gate passed from a clean checkout: 23 steps, 258 suites, 88 hygiene fixtures, 425 specifications. 20.15 is still running in its worktree and stays under Current wave. None returned. Commit "wave S1: 20.1 — Audio layer in the source guard and the seven sound limits"
* 2026-12-22 — wave S1 (cont., phase 20, PR #18): 20.15 merged (576e0aa). On the merge commit: `pulse-peer.py --self-test` 34 of 34; byte-exact playback and the control checks through `with-pulse.sh` on PulseAudio 17.0 and pipewire-pulse 1.4.2 from the extracted packages; exit codes 7, 77 and 1 as documented; no server process left. The gate was not run again for this merge: it changes seven files, none of which a gate step reads, and a gate started in a scratch worktree was stopped at load average 45; the gate of wave S2 covers it. None returned. Commit "Merge 20.15: private sound server wrapper, adversarial peer, probe client"
* 2026-12-22 — wave S2 (phase 20, PR #18): 20.2, 20.10a done. Proved 19 M-1 statements (15 primary) on formats, the checked stream format and exact time, including `audio_clock_no_drift` and `audio_time_split_exact`, and the two M-6 statements for framing, `pulse_frame_progress` and `pulse_frame_roundtrip`. `docs/sound-protocol.md` is written, with 62, 64, 76 and 78 confirmed from the v17.0 header and by observation. The first gate run was stopped by the harness for low memory; the second failed at `check-codegen.sh` on four large test constants, fixed with two `@[noinline]`. Local gate then passed with 23 steps, 261 suites, 88 hygiene fixtures and 446 specifications. None returned. Commit "wave S2: 20.2, 20.10a — exact sound formats and time (M-1), protocol notes and frame codec (M-6)"
* 2026-12-22 — wave S3 (phase 20, PR #18): 20.3 done; 20.10b, 20.4 and 20.7 returned to todo because the human stopped the loop. Proved 19 M-1 statements (17 primary) on the sample codec, buffers and conversions, including `pcm_widen_then_narrow_is_identity` and `pcm_mono_stereo_mono_is_identity`. Local gate passed with 23 steps, 263 suites, 88 hygiene fixtures and 465 specifications. Commit "wave S3: 20.3 — PCM buffers, sample codec and conversions (M-1)"
* 2026-12-22 — wave S4 (phase 20, PR #18): 20.4, 20.5, 20.6, 20.7, 20.10b done. Proved 50 statements (43 primary) for M-2 to M-5 and the value half of M-6. Local gate passed with 23 steps, 269 suites, 515 specifications. None returned. The local branch `snd3-20.10b-wip` is superseded and left in place. Commit "wave S4: 20.4–20.7, 20.10b — gain and mix, resampler, WAV, frame queue, tagged values (M-2…M-6)"
* 2026-12-22 — wave S5 (phase 20, PR #18): 20.8a, 20.11a, 20.11b, 20.22a done; 20.8, 20.11 and 20.22 split. Proved 32 statements (29 primary): M-8 for the pure path, M-6 for requests and server messages, M-9 for the closed request type, P-1 for the sound kernels. All 23 gate steps passed, run in lanes (184 s), with 273 suites and 547 specifications. None returned. Commit "wave S5: 20.8a, 20.11a, 20.11b, 20.22a — stream machine (M-8), request and message codecs (M-6, M-9), fast kernels (P-1)"
* 2026-12-22 — wave S6 (phase 20, PR #18): 20.8b, 20.12, 20.21a done; 20.21 split. Proved 42 statements (36 primary): M-10 and M-5 for the session, M-7 (a) and (d) and the address and cookie part of M-9 for the client, and the voice pool on M-2 and M-3. All 23 gate steps passed in lanes (172 s), with 277 suites and 589 specifications. None returned. Commit "wave S6: 20.8b, 20.12, 20.21a — sound session (M-10), server client (M-7a, d), clips and voices"
* 2026-12-22 — wave S7 (phase 20, PR #18): 20.9 done; 20.13 returned to todo because the human paused the loop (work saved on the local branch `snd7-20.13-wip`). Proved 8 statements for the silent and capture devices, including `audio_null_device_does_not_drift` and `audio_capture_keeps_what_was_sent`. All 23 gate steps passed in lanes (125 s), with 278 suites and 597 specifications. Commit "wave S7: 20.9 — silent and capture devices, test entry, golden WAV files"
* 2026-12-22 — wave S8, first part (phase 20, PR #18): 20.13 and 20.22b done; 20.19 split; 20.19a still running, 20.14 started. Proved 12 statements for playback: M-7 (b), (c), (d), M-8 and M-10 against any server. All 23 gate steps passed in lanes (170 s at load average 16), with 279 suites and 609 specifications. None returned. Commit "wave S8: 20.13, 20.22b — playback through the sound server (M-7, M-8), fast kernels in the stream path"
* 2026-12-22 — wave S8, second part (phase 20, PR #18): 20.19a and 20.14 done. Proved 17 statements: 11 for the session loop (M-10: it sleeps when nothing plays, never spins, ends within 3 s) and 6 for the macOS device machine. All 23 gate steps passed in lanes (98 s), with 281 suites and 626 specifications. The test program has shards. None returned. Commit "wave S8: 20.14, 20.19a — session loop (M-10), macOS shim and its pure side"
* 2026-12-22 — wave S9, first part (phase 20, PR #18): 20.18 done: 1.8 million sound-client cases and 12 million WAV files on three seeds without a failure, 41 of 41 planted bugs caught. 20.16 is written and waits for the human. All 25 gate steps passed in lanes (89 s), with 281 suites and 626 specifications. Commit "wave S9: 20.18 — fuzz targets for the sound client and WAV files"
* 2026-12-22 — wave S9, second part (phase 20, PR #18): 20.16 done: the first sound from Lean through PulseAudio and PipeWire, byte-exact on both. 20.16b added for three findings. All 25 gate steps passed in lanes (89 s), with 282 suites and 626 specifications; the C shim also passed under the address and undefined-behaviour sanitizers. Commit "wave S9: 20.16 — Linux sound driver"
* 2026-12-22 — wave S10, first part (phase 20, PR #18): 20.20 done: app helpers, Lantern Bay with sound, `--mute`, migration note, API additions. All 25 gate steps passed in lanes (138 s with two other builds), with 282 suites and 626 specifications. 20.16b and 20.17 still run. Commit "wave S10: 20.20 — Lantern Bay plays; sound helpers for apps"
* 2026-12-22 — wave S10, second part (phase 20, PR #18): 20.16b done: 0 underruns on both servers at 60 Hz, no wake-ups for unfed streams, a rule for servers without credit. 5 new statements. All 25 gate steps passed in lanes (133 s with two other builds), with 282 suites and 631 specifications. 20.17 and 20.21b still run. Commit "wave S10: 20.16b — no underruns when streaming, one underrun per gap, no-credit rule"
* 2026-12-22 — wave S10, third part (phase 20, PR #18): 20.17 done: byte-exact delivery through both real servers, hung and killed servers, cookies, hostile peer, 0 wake-ups in 5 s, M-11 through the real driver. All 26 gate steps passed in lanes (161 s), with 282 suites and 631 specifications. 20.19b and 20.23 started; 20.21b still runs. Commit "wave S10: 20.17 — end-to-end sound tests in the gate and CI"
* 2026-12-22 — wave S10, fourth part (phase 20, PR #18): 20.21b done: `demo-sound`, eight pads computed in Lean, 5 goldens. Gate: 25 of 26 steps passed in lanes (200 s); `x11-smoke` failed there on its frame rate (48.7 of 60 at load 12) and passed 3 of 3 when run again alone (105). 283 suites; the specifications are unchanged. 20.19b and 20.23 still run. Commit "wave S10: 20.21b — sound-board demo"
* 2026-12-22 — phase 20: PR #17 (phase 16) was merged to `main` at 20:21 UTC; `origin/main` merged into `phase-20-sound`. Conflicts only in lists and this ledger, both sides kept, `specs.csv` and `docs/api-additions.tsv` regenerated. All 26 gate steps passed in lanes (134 s), with 322 suites and 718 specifications.
* 2026-12-22 — wave S10, fifth part (phase 20, PR #18): 20.19b merged: the macOS sound driver, tested on Linux against a fake AudioToolbox with sanitizers. All 26 gate steps passed in lanes (146 s), with 322 suites and 718 specifications. Not yet run on macOS: the CI job of this push is the first check.
* 2026-12-22 — phase 20, CI of 9223ee6: macOS passed, the Linux gate failed in `test-audio.sh` (start of the client, see Gotchas). Fixed with a small client program: 14 of 14 jobs, also on two cores; all 26 gate steps passed in lanes (100 s).
* 2026-12-22 — wave S10, sixth part (phase 20, PR #18): 20.19b done: the macOS job passed with the sound driver on the real AudioToolbox. 20.23 still runs.
* 2026-12-22 — wave S10 and S11 (phase 20, PR #18): 20.23 done (defaults confirmed) and 20.24 done (`docs/sound.md`, sound in `docs/safety.md`). CI green on b983a88, both jobs. All 26 gate steps passed in lanes (122 s), with 322 suites and 718 specifications. Exit criterion checked. Commit "wave S11: 20.23, 20.24 — pacing measured, sound guide, phase 20 exit verified"
* 2026-12-22 — phase 20 milestone: PR #18 marked ready for review after both CI jobs passed on 557e8d0. The sound demos are Linux roots; a macOS root for them is not in the repository.
* 2026-12-22 — wave 132 (phase 17, PR #19): Merged origin/main 1c74823 (PR #18). The expanded gate passed 26 checks, 346 suites, 779 specs, 34 hot functions, 20000 Pulse cases, 100000 WAV cases and 14/14 audio jobs. scripts/check-api.sh matched 17514 declarations. Before the merge, 20 paired rounds in docs/perf/experiments/combined-17.2g.md met S2, S4, S5 and S7 but S3 time and S8 regressed 7.08% and 2.12%. No adoption. None returned. Commit "wave 132: 17.2g — record combined trial and integrate sound from main"
* 2026-12-22 — wave 133 (phase 17, PR #19): All 26 checks passed with 348 suites, 782 specifications, 1288 generated modules, 34 guarded functions and 14/14 private audio jobs. scripts/check-api.sh matched 17514 names. S9-control CRC 433844864 matches the original. Three collector tests, four profile tests and the gate self-test passed. Proved packed_transfer and rowBlocks_reuse. None returned. Commit "wave 133: 17.2h, 17.2i, 17.12 — include S9, packed native transfers and direct 3× block reuse"
* 2026-12-23 — wave 134 (phase 17, PR #19): Included 7af41a6 on phase 17. All 26 checks passed including X11, Wayland, 14 audio jobs, 348 suites and 782 specs. API matched 17514 names. Ten paired rounds in docs/perf/experiments/nested-17.13.md showed S2 42.19 to 122.88 ms, S4 603.87 to 772.09 ms and S6 117 to 69.54 fps on the prior renderer. None returned. Commit "wave 134: 17.13 — include PR #20 nested damage, verify backends and record its nine-workload comparison"
* 2026-12-23 — wave 135 (phase 17, PR #19): Includes #20 at 7af41a6. All 14 metrics passed against the pre-PR control over 20 pairs (docs/perf/experiments/native-17.2j.md). S2 4.27 ms, S4 7.39 ms, S5 7.21 ms, S7 12.42 ms, S6 426 fps, S9 0.734% of one core. Idle counters zero. Deployed and measured binaries match. All 26 checks passed with 348 suites and 782 specs. API matched 17677 names. Generated code passed 35 guarded functions. None returned. Commit "wave 135: 17.2j — adopt combined runtime after 20 pairs against pre-PR control"
* 2026-12-23 — wave 136 (phase 17, PR #19): All 26 checks passed with 351 suites, 792 specifications and 1303 generated modules. API matched 17677 names. Certified layoutSession_resize, update_session_snapshot and incremental_accessibility. The bench SHA-256 remains identical to the passing 20-pair integrated trial. None returned. Commit "wave 136: 17.6c, 17.7d, 17.9d — integrate opt-in resize, update and accessibility sessions"
* 2026-12-23 — wave 137 (phase 17, PR #19): All 26 checks passed with 351 suites and 792 specs. API matched 17677 names. In docs/perf/experiments/sessions.md twenty native pairs reduced fixed-tree placement time 99.86%, mixed snapshot time 79.67% and motion batch time 94.04%. The S1–S9 executable still matches the deployed wave 135 SHA-256. None returned. Commit "wave 137: 17.14 — measure placement, update and motion sessions"
* 2026-12-23 — wave 138 (phase 17, PR #19): scripts/gate.sh passed 26 checks with 351 suites, 792 specs, 35 guarded functions and 14 audio jobs. scripts/check-api.sh matched 17677 names. The compiled fuzz diff 15000 20261223 0 run checked 104468 frames and uploads against cold denotation with a passing negative control. docs/perf/phase17.md lists cache proofs and ten final rounds, S2 4.27 ms, S4 7.31 ms, S5 7.24 ms, S7 12.44 ms and zero idle work. The hash matches the 20 pairs in docs/perf/experiments/native-17.2j.md. Resolution of nested clips, scroll_frame_present, layer_frame_present, incremental_editor_make, layoutSession_resize and update_session_snapshot were checked. None returned. Commit "wave 138: 17.11 — verify incremental pipeline and record phase 17 exit"
* 2026-12-23 — wave 139 (phase 18, PR #21): 18.1 arena_tree, arena_checked, arena_handles (P-2/P-5), 18.3 rope_simulation and rope_history, 18.5 fastRegion_ops and fastRegion_queries (P-2). scripts/gate.sh passed 26 checks, 354 suites, 802 specs and 35 hot functions. scripts/check-api.sh passed. None returned. Commit "wave 139: 18.1, 18.3, 18.5 — prove tree arena, piece table and banded region refinements"
* 2026-12-23 — phase 17 milestone: PR #19 marked ready for review.
* 2026-12-23 — wave 140 (phase 18, PR #21): 18.2a generated C and native sharing probes in docs/perf/sharing.md, 18.4 intern_equality, intern_step and intern_pack, 18.7 lazy_face_slots, lazy_face_file, lazy_face_fonts and lazy_face_icons. scripts/gate.sh passed 26 checks, 357 suites and 809 specs. scripts/check-api.sh passed. None returned. Commit "wave 140: 18.2a, 18.4, 18.7 — audit ownership, intern values and defer resource work"
* 2026-12-23 — Handoff. Paused by request after wave 141. Resume on phase-18-data-structures at wave 142. Fetch origin/main and check #19 and #21 before starting. The sound and nested clip changes from #18 and #20 are already included. Remaining phase 18 tasks are 18.6a and 18.6b (raster and layout scratch storage with P-1). Keep candidates opt-in until paired evaluation. For phase exit recheck P-2, P-5 and the phase 16 atlas P-6 proofs, run scripts/gate.sh and scripts/check-api.sh, then rerun scripts/mem-test.sh --out .lake/memory-18-exit on a quiet integrated build using a fresh output directory. Record results before checking off the exit. Phase 19 and release phase 21 remain. Phase 20 is merged.
* 2026-12-23 — wave 141 (phase 18, PR #21): 18.2b columns_roundtrip, columns_reads, columns_handles and columns_checked. 18.2c native ownership probes passed on both input paths. 18.6c scripts/mem-test.sh on 088ced5 recorded S3/S6 RSS spreads of 0/16384 bytes across 10000 frame boundaries each, S8 median 29.939500 ms, 24.421875 MiB, zero idle activity (docs/perf/phase18-memory.md). Integrated scripts/gate.sh passed 26 checks with 358 suites. scripts/check-api.sh passed. None returned. Commit "wave 141: 18.2b, 18.2c, 18.6c — certify column storage, release shared state and measure RSS"
* 2026-12-23 — wave 142 (phase 18, PR #21): 18.6a raster_scratch_* (6 statements, P-1), 18.6b layoutScratch_* (6 statements, P-1), 19.1 parallel_sequential, parallel_spans, parallel_painter and parallel_bounded (P-4). All opt-in, no timing claims. All 26 gate steps and scripts/check-api.sh passed in lanes, with 361 suites and 829 specs; one test shard was first started without `lake env`, failed for that reason and passed when repeated. None returned. Commit "wave 142: 18.6a, 18.6b, 19.1 — reuse raster and layout scratch storage, prove parallel bands"
* 2026-12-23 — phase 18 exit criterion verified on 29ab036: scripts/mem-test.sh passed for S3, S6 and S8, and the P-2, P-5 and P-6 theorems are in the passing spec and axiom checks. The S8 median moved from 29.9 to 36.9 ms with an identical bench binary, so the difference is the machine. PR #21 waits for CI.
* 2026-12-23 — phase 18 milestone: PR #21 marked ready for review after both CI jobs passed on 4dcc386.
* 2026-12-23 — wave 143 (phase 19, PR #22): 19.2a x11_shm_* (8 statements, B-1, B-2, B-6, B-8, R-10), 19.5a wayland_pool_* (6 statements, B-8, B-9, R-4, P-1), adopted, 19.6 tasks_* and canvas_tasks_* (13 statements, V-9, V-10, S-7). scripts/test-shm.sh is a new gate step. All 27 gate steps and scripts/check-api.sh passed in lanes (132 s), with 364 suites and 856 specs; scripts/wayland-smoke.sh passed on Weston. None returned. Commit "wave 143: 19.2a, 19.5a, 19.6 — shared-memory blocks for X11, Wayland damage reuse, scheduled canvas tiles"
* 2026-12-23 — wave 144, first part (phase 19, PR #22): 19.2b x11_shm_loop_* (6 statements, B-3, B-8, R-10). A demo-pixels frame puts 40 bytes on the socket instead of 245,784. CI of wave 143 failed in check-codegen because CI never built one test module; the gate now builds the whole `Tests` library. All 28 steps passed in lanes (219 s), with 365 suites and 862 specs. 19.4 and 19.5b are not in this commit. Commit "wave 144: 19.2b — X11 windows draw through shared memory; the gate builds every test module"
* 2026-12-23 — wave 144, second part (phase 19, PR #22): 19.5b mac_present_* (5 statements, B-8, R-4, R-10) merged; all 28 steps passed in lanes (250 s), with 366 suites and 867 specs. The task stays `doing` until the macOS CI job passes. Commit "wave 144: 19.5b — macOS frames go through reused layer surfaces"
* 2026-12-23 — wave 144, last part (phase 19, PR #22): 19.4 latency_* (8 statements, H-3, H-8, H-9, S-7), opt-in. 19.5b is done: the macOS CI job passed on e77bb26 with exact readback (16 of 16 frames, 14 reused surfaces; 39 reuses and 3 image fallbacks in the shim test). New tasks 19.4b (wire latching) and 19.8 (clicks ignored under a resting pointer). All 28 steps passed in lanes (185 s), with 367 suites and 875 specs. None returned. Commit "wave 144: 19.4 — late pointer latching and an input latency measurement"
* 2026-12-23 — wave 145 (phase 19, PR #22): 19.3a vsync_* and x11_present_ext_* (11 statements, A-4, A-5, V-9, B-6), opt-in; 19.7 verdicts, SIMD and GPU rejected; 19.8 resting_pointer_* (3 statements, H-3), hover and wheel survive a focus change on X11; 19.9 transfer_fast* (2 statements, P-1, R-10), adopted, with `.bgrx` benchmark scenes. New tasks 19.10 and 19.11. scripts/pacing-test.sh --live is a new gate step. All 29 steps and scripts/check-api.sh passed in lanes (305 s), with 371 suites and 891 specs. None returned. Commit "wave 145: 19.3a, 19.7, 19.8, 19.9 — vsync clock, experiment verdicts, hover after a focus change, fast X11 pixels"
* 2026-12-23 — wave 146 (phase 19, PR #22): 19.10 solid_rows, image_rows, plain_image_rows (P-1, R-6, R-7, R-8), adopted; 19.11 cadence_* (V-9, A-4, A-5), live on X11; 19.12 path conversion in integers (5 statements, P-1, G-5, G-2), adopted. New tasks 19.13 and 19.14. All 29 steps passed in lanes (290 s), with 374 suites and 909 specs; scripts/check-api.sh and scripts/idle-test.sh passed. None returned. Commit "wave 146: 19.10, 19.11, 19.12 — faster rows and paths, frames on a grid"
* 2026-12-23 — all scenes before and after wave 146, 16 paired rounds at load 9 to 20 (docs/perf/experiments/wave-146.md): S1 25.2 → 7.3 ms, S1.4k 28.1 → 10.8 ms, S1.4k.bgrx 37.2 → 20.5 ms (p95 22.6, limit 25), S4 14.2 → 1.5 ms, S6 4.6 → 2.0 ms, S7 26.3 → 8.3 ms; S3 unchanged. No scene slower.
* 2026-12-23 — wave 147, first part (phase 19, PR #22): 19.3b vsync_loop_* (6 statements, V-9, A-4, A-5, B-6), off by default; 19.13 edge_exact and three more (P-1, G-3, G-4) and a layer's mask built once; 19.14 cover_*, layer_* (5 statements, P-1, P-4, R-6, R-7); 19.15 contourSegs_exact and two more (P-1, T-5). All steps passed in lanes, with scripts/check-api.sh and scripts/idle-test.sh; 378 suites and 927 specs. Still running: 19.4b, 19.16.
* 2026-12-24 — wave 147, second part (phase 19, PR #22): 19.4b latency_loop_* (7 statements, S-7, H-3, H-8, H-9), off by default; 19.16 small_sort, small_sort_filler, dense_rows, sparse_rows (P-1, R-7). All 20 tasks of phase 19 are done. All 29 steps passed in lanes (wall 132s), with 380 suites and 938 specs; scripts/check-api.sh and scripts/idle-test.sh passed. All scenes before and after the wave at load 2 to 5 (docs/perf/experiments/wave-147.md): S1 3.35 → 1.58 ms, S1.4k.bgrx 10.98 → 9.04 ms, S6 0.93 → 0.67 ms, S7 4.05 → 2.15 ms; no scene slower. The exit criterion waits for the S3 jitter decision. Commit "wave 147, second part: 19.4b, 19.16 — pointer latching, small arrays in the filler"
