# Integer image presentation and packed conversion

## Prediction before measurement

On 2026-12-21, OpenAI Codex predicted at least a 20× reduction in S3 CPU time. The reference spent 137 of 145 sampled stops in surface mapping. For an opaque integer-scaled image covering the target, prepare complete rows and copy them instead of evaluating inverse affine transforms for every target pixel. Expand source indices in a single checked pass. These changes may still miss 2 ms because of the source reads, alpha scan and buffer allocation.

Use ten rotating rounds, alternating arm order, on the eight-core aarch64 Linux sandbox. Use the defaults in the [protocol](../protocol.md) and scripts/bench.py, including 20 samples for each of S2–S5, 40 for S6 and two resize directions. Run through all rounds unless correctness or collection fails. Use all 13 metrics and reject any regression above 2%. Profile both binaries separately after timing. Keep the normal software renderer, bundled assets and private Xvfb for Counter. Host power policy is unavailable. No competing project builds during collection.

## Arm selection

Both arms use the source of phase 16 wave 95. Build the ordinary bench and demo-nes targets in a clean checkout. In a second checkout of the same commit, run the generator below before building the same targets and tests. This places the proved conversion just before the private store constructor and enables local compiler substitutions only in the two callers. No new kernel code is generated. The checked-in reference implementation and candidate implementation both come from that commit. The experimental build includes no changes to generic bilinear drawing or packed blending.

Source revision `731e8805fbd2676626039494a19014ed322d3abc`.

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
runtime.write_text("import LeanGtk.App.Fast.Blit\n" + runtime.read_text().replace(
    "namespace LeanGtk\n", "namespace LeanGtk\nattribute [local csimp] Presentation.present_eq_fastPresent\n", 1))
```

In generated C, Runtime calls Presentation_fastPresent instead of Presentation_present. PixelStore calls PixelBuffer_Fast_decode. The reference arm calls the original functions. The proofs include fast_blit_present, fast_image_scale_nearest and fast_pixel_buffer.

## Verdict

**Rejected for default use.** Median S3 CPU time fell from 2386.28 ms to 2.045 ms, about 1167× faster. The 4K settings frame regressed 3.206%, beyond the 2% ceiling. S3 also missed the 2 ms CPU and 1 ms jitter targets. The short separate demo probe (1.365 ms median) does not supersede the paired benchmark. The candidate changes no settings raster code directly. The samples establish a regression under the adoption rule without identifying its cause.

Both binaries passed 267 suites including the goldens. The candidate passed the 462-frame differential test, negative control and generated C checks. Keep the equivalence proofs and isolated helpers. Leave the compiler substitutions out of the standard build.

The [paired observations](image-16.4.csv) and [separate stack profiles](image-16.4-profiles.md) cover both arms. Only five stops landed in the candidate S3 process. Avoid interpreting that sample as a reliable breakdown of kernel costs.

```sh
scripts/bench.sh --reference .lake/build/bin/bench --candidate /tmp/gtk96-image/.lake/build/bin/bench --out .lake/image96
scripts/perf-gate.sh --pairs .lake/image96/pairs.csv
scripts/profile.sh --reference .lake/build/bin/bench --candidate /tmp/gtk96-image/.lake/build/bin/bench --out .lake/profile96.md
```

- Reference `.lake/build/bin/bench`, SHA-256 `7b6f493b6fdd0280dd3fe9843aa0cf2c9690a541b8a5bde3580571460e8a69a6`
- Candidate `../../../../tmp/gtk96-image/.lake/build/bin/bench`, SHA-256 `4b34aad858d877a447ce3541a09bdd2193b72e5b786bdf9aaf692cd8884b2dc4`

```text
10 pairs | median [95% interval] | positive change means slower or worse
metric | reference | candidate | regression | result
S1.ms | 213.584 [208.142, 220.151] | 212.998 [211.226, 225.638] | -0.273947% | ok
S1.4k.ms | 1427.14 [1411.71, 1456.99] | 1472.89 [1459.15, 1516.74] | +3.20559% | REGRESSION
S2.p95.ms | 131.993 [128.877, 134.565] | 130.523 [127.828, 132.938] | -1.11374% | ok
S3.ms | 2386.28 [2358.42, 2444.88] | 2.04521 [1.82175, 2.4186] | -99.9143% | ok
S3.jitter.p95.ms | 2387.07 [2354.07, 2450.74] | 1.667 [1.41448, 2.21257] | -99.9302% | ok
S4.p95.ms | 8396.81 [8253.8, 8576.69] | 8429.9 [8386.05, 8475.88] | +0.394082% | ok
S5.p95.ms | 91.1584 [88.0523, 92.7883] | 91.9103 [86.9445, 94.8261] | +0.824778% | ok
S6.fps | 113.934 [112.551, 116.472] | 114.247 [112.929, 117.238] | -0.275067% | ok
S7.ms | 297.597 [291.791, 304.131] | 303.269 [301.689, 306.378] | +1.9062% | ok
S8.ms | 27.685 [26.0109, 30.0624] | 27.872 [25.3968, 29.4844] | +0.675229% | ok
idle.frames | 0 [0, 0] | 0 [0, 0] | 0% | ok
idle.wakes | 0 [0, 0] | 0 [0, 0] | 0% | ok
memory.MiB | 22.0234 [22, 22.0312] | 22.1562 [22.1406, 22.1719] | +0.603051% | ok
```
