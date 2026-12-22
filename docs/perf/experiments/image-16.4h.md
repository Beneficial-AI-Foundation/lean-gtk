# Clipped presentation with triple expansion

## Prediction before collection

On 2026-12-21 OpenAI Codex predicted at least a 4× gain in S1.4k by narrowing the raster to the visual bounds and copying solid rows, avoiding most of the 8.3 million per-pixel calls. The second primary endpoint is a median below 2 ms for S3. The trial unrolls the three writes per source pixel horizontally. It retains the checked palette decoder and opaque image path from the [first trial](image-16.4.md).

Use the default ten interleaved rounds and [rejection rules](../protocol.md). Rotate scenes, alternate arms and keep all 13 metrics. Take 20 samples for S2 through S5, 40 for S6, two for S7, one for the cold scenes. S3 and S4 each discard a changed warm-up. Stop on correctness or collection failure. Measure no other workloads during timing. The machine is the eight-core aarch64 Linux sandbox, about 15 GiB RAM, with software rendering and private Xvfb. Host power policy is unavailable.

## Reproduction

Build both arms from `14d0553e2cf63a2f7e594ace27e437f709372af4` using the pinned toolchain and assets. In the trial checkout only, run the following generator before `lake build && lake build tests && lake exe tests`. It places the checked decoder before the private constructor and selects three proved functions at their call sites. The reference uses an unmodified build. Generated C confirmed calls to PixelBuffer_Fast_decode, Image_Fast_scaleNearestTriple and Presentation_surfacePresent.

```python
from pathlib import Path
store=Path('LeanGtk/Tree/PixelStore.lean')
fast=Path('LeanGtk/Tree/Fast/PixelBuffer.lean')
# Place the already proved decoder before its only production caller.
body=fast.read_text().split('\n',1)[1]
pos='/-- Validate and convert directly'
assert store.read_text().count(pos)==1
store.write_text(store.read_text().replace(pos,'''end LeanGtk
'''+body+'''
namespace LeanGtk
@[local csimp] private theorem packed_decode_equiv :
    @PixelBuffer.decode = @PixelBuffer.Fast.decode := by
  funext buffer lim
  exact (PixelBuffer.Fast.decode_eq buffer lim).symm

'''+pos))
fast.write_text('import LeanGtk.Tree.PixelStore\n\n/-! # Candidate definitions compiled in PixelStore for the experiment (P-1). -/\n')
runtime = Path("LeanGtk/App/Runtime.lean")
runtime.write_text("import LeanGtk.App.Fast.Surface\n" + runtime.read_text().replace(
    "namespace LeanGtk\n", "namespace LeanGtk\nattribute [local csimp] Presentation.present_eq_surfacePresent\n", 1))

blit=Path('LeanGtk/App/Fast/Blit.lean')
blit.write_text(blit.read_text().replace('namespace LeanGtk.Presentation\n', 'namespace LeanGtk.Presentation\nattribute [local csimp] LeanGtk.Image.Fast.scaleNearest_eq_triple\n', 1))
```

```sh
scripts/bench.sh --reference .lake/build/bin/bench --candidate /tmp/gtk99-image/.lake/build/bin/bench --out .lake/image99
scripts/perf-gate.sh --pairs .lake/image99/pairs.csv
scripts/profile.sh --reference .lake/build/bin/bench --candidate /tmp/gtk99-image/.lake/build/bin/bench --out .lake/profile99.md
```

## Verdict

**Adopt.** Median S3 time fell from 2363.46 ms to 1.562 ms. The 4K cold frame fell from 1406.77 ms to 39.397 ms. The largest regression was 1.407% in S2 p95. All 13 [paired metrics](image-16.4h.csv) passed the 2% rule. The 1280×800 frame at 39.607 ms still misses the phase 16 threshold of 21.843 ms. The final 4K target of 25 ms and the 1 ms pacing target remain open.

The proofs are `fast_image_triple`, `fast_pixel_buffer`, `fast_surface_raster` and `fast_surface_present`. Both arms passed 273 suites including the CPU goldens. The trial passed 462 differential frames, the negative control and the codegen guard. The adopted benchmark executable matched the trial SHA-256. The [profiles](image-16.4h-profiles.md) are separate from the timings. The candidate had only one stop in each cold settings process, too few for attributing the gain to individual callees.

- Reference `.lake/build/bin/bench`, SHA-256 `7b6f493b6fdd0280dd3fe9843aa0cf2c9690a541b8a5bde3580571460e8a69a6`
- Candidate `../../../../tmp/gtk99-image/.lake/build/bin/bench`, SHA-256 `117bc530cdeaf2d72773d2ef3a165bfed0ed8eb6495f0fc509e6f11119f515b3`

```text
10 pairs | median [95% interval] | positive change means slower or worse
metric | reference | candidate | regression | result
S1.ms | 214.585 [209.908, 220.681] | 39.6074 [36.7776, 51.8783] | -81.5423% | ok
S1.4k.ms | 1406.77 [1391.63, 1474.84] | 39.3969 [37.9249, 42.8595] | -97.1995% | ok
S2.p95.ms | 127.799 [123.357, 137.599] | 129.598 [125.881, 140.683] | +1.40719% | ok
S3.ms | 2363.46 [2347.97, 2407.4] | 1.56228 [1.14733, 1.71717] | -99.9339% | ok
S3.jitter.p95.ms | 2372.92 [2340.34, 2415.11] | 1.89152 [1.5764, 1.99152] | -99.9203% | ok
S4.p95.ms | 8296.97 [8220.54, 8412] | 8337.25 [8280.38, 8467.11] | +0.485371% | ok
S5.p95.ms | 89.9599 [86.2523, 92.7651] | 91.1832 [88.5237, 94.8395] | +1.35982% | ok
S6.fps | 115.209 [112.146, 116.528] | 114.616 [112.335, 116.516] | +0.514227% | ok
S7.ms | 292.33 [290.133, 301.204] | 37.7195 [37.115, 38.6885] | -87.0969% | ok
S8.ms | 26.8014 [25.124, 28.9775] | 20.6529 [19.1728, 22.3523] | -22.9412% | ok
idle.frames | 0 [0, 0] | 0 [0, 0] | 0% | ok
idle.wakes | 0 [0, 0] | 0 [0, 0] | 0% | ok
memory.MiB | 22.0156 [22.0156, 22.0156] | 22.125 [22.125, 22.1406] | +0.496806% | ok
```
