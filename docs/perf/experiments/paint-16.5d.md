# Analytic rounded coverage, border intervals and prepared paint

## Prediction before collection

Recorded on 2026-12-22 by OpenAI Codex. Expect at least 5% faster S1 through direct interval overlap at rounded corners and borders. General fills and glyph outlines retain sparse filling. Gradient tables move ramp setup outside repeated pixel sampling, but the settings scene can only establish the combined path cost. The proofs are FastPaint.sample_eq, FastRounded.fill_eq and FastBorder.fill_eq.

Use the [paired protocol](../protocol.md) on the eight-core Apple aarch64 sandbox with 15 GiB RAM, Linux 7.0.14-sailor.8-arm64-16k, Lean 4.36.0, software rendering, scale 1 and private Xvfb. Host power policy is unavailable. Run ten rotating rounds with alternating arms. Keep one cold frame per settings size, 20 frames each for S2, S4 and S5, 240 for S3 and S6, two for S7. Discard one changed warm-up for S3 and S4. Collect all 13 metrics. Stop for correctness or collection failure. Reject regressions exceeding 2%.

## Reproduction

Build both arms from `84cd5c437a597f35a84140e0cf4526d60b30ae9f`. Apply this generator only in the candidate checkout.

The first generated C put preparation inside the pixel callback. Before timing, pass the prepared sampler explicitly to the callback.

```python
from pathlib import Path
p = Path("LeanGtk/Tree/Fast/Spans.lean")
s = "import LeanGtk.Graphics.Fast.Paint\nimport LeanGtk.Graphics.Fast.Border\n" + p.read_text()
s = s.replace("private def stamp ", """private def prepared (m : Mask) (op : FastPaint.Sampler) : Px → Rgba :=
  fun p =>
    let k := m.get p.1 p.2
    if k == 0 then .transparent else
    let c := op.sample p
    if k == 255 then c else c.modulate k

private theorem source_prepared (m : Mask) (paint : Paint) :
    prepared m (FastPaint.prepare Aff.id paint) = source m paint := by
  funext p
  simp only [source, prepared, FastPaint.sample_eq]

private def stamp """, 1)
s = s.replace("private def run ", """private def analytic (clip : IRegion) (paint : Paint) (es : Array Raster.Edge)
    (rule : FillRule) (s : Surface) : Surface :=
  let box := clip.bounds ∩ s.bounds
  let mask := match rule with
    | .nonzero => FastRounded.fill es .nonzero box
    | .evenOdd => FastBorder.fill es box
  stamp clip mask paint s

private theorem analytic_eq : analytic = shape := by
  funext clip paint es rule s
  cases rule <;> simp only [analytic, shape, FastRounded.fill_eq, FastBorder.fill_eq,
    Raster.Sparse.fill_eq]

private def run """, 1)
for path in ["Path.ofRoundedRect", "borderPath"]:
    anchor = "shape clip paint (edges {} Aff.id (" + path
    assert s.count(anchor) == 1
    s = s.replace(anchor, "analytic" + anchor[5:])
proof = "      exact shape_eq s outer clip f sub _ _ _"
assert s.count(proof) == 2
s = s.replace(proof, "      rw [analytic_eq]\n" + proof)
s = s.replace('Blend.rows s active (source m paint)', 'Blend.rows s active (prepared m (FastPaint.prepare Aff.id paint))')
s = s.replace('  unfold stamp\n', '  unfold stamp\n  simp only [source_prepared]\n')
s = s.replace("simp only [source_prepared]\n  dsimp only", "simp only [source_prepared]")
p.write_text(s)
```

```sh
lake build && lake build tests && lake exe tests && lake exe fuzz diff && scripts/check-codegen.sh
scripts/bench.sh --reference .lake/build/bin/bench --candidate /tmp/gtk115-arm/.lake/build/bin/bench --frames S3=240 --frames S6=240 --out .lake/paint-16.5d115
scripts/perf-gate.sh --pairs .lake/paint-16.5d115/pairs.csv
scripts/profile.sh --reference .lake/build/bin/bench --candidate /tmp/gtk115-arm/.lake/build/bin/bench --frames S3=120 --interval-ms 10 --out .lake/profile115.md
```

## Verdict

Rejected. S1 was slower in every pair with median time rising 27.32% from 12.79 to 16.28 ms. S2, S7 and other metrics also crossed the regression threshold. The generated C prepared a sampler before creating the pixel callback and called the analytic rounded and border fillers. Only two GDB stops were available per S1 arm. This measures the combined substitution and cannot isolate gradient effects. The reference retains sparse filling.

See the [paired observations](paint-16.5d.csv) and [separate profiles with executable hashes](paint-16.5d-profiles.md). The maximum one-minute load sampled every 30 seconds was 4.52. Both arms passed 297 suites including CPU goldens and 462 differential frames with a negative control.

```text
10 pairs | median [95% interval] | positive change means slower or worse
metric | reference | candidate | regression | result
S1.ms | 12.7897 [12.5638, 13.0113] | 16.2836 [15.9273, 16.568] | +27.3179% | REGRESSION
S1.4k.ms | 15.1399 [14.6597, 15.722] | 18.2206 [17.4496, 19.1573] | +20.3478% | REGRESSION
S2.p95.ms | 43.4304 [40.7397, 45.367] | 49.2163 [48.0639, 51.6248] | +13.3224% | REGRESSION
S3.ms | 0.429239 [0.419083, 0.46825] | 0.441146 [0.420979, 0.481812] | +2.7738% | REGRESSION
S3.jitter.p95.ms | 1.97494 [1.36448, 2.2609] | 1.55556 [0.722225, 2.28468] | -21.235% | ok
S4.p95.ms | 618.118 [607.501, 641.978] | 625.669 [614.848, 640.926] | +1.22164% | ok
S5.p95.ms | 87.1048 [84.0522, 92.2053] | 88.6098 [83.0113, 95.9695] | +1.72776% | ok
S6.fps | 113.775 [108.201, 116.629] | 112.966 [112.376, 115.137] | +0.71089% | ok
S7.ms | 13.2235 [12.5807, 13.6861] | 16.4106 [16.0384, 17.4849] | +24.1019% | REGRESSION
S8.ms | 14.0478 [13.4977, 15.7533] | 14.6147 [13.8501, 16.3057] | +4.03578% | REGRESSION
idle.frames | 0 [0, 0] | 0 [0, 0] | 0% | ok
idle.wakes | 0 [0, 0] | 0 [0, 0] | 0% | ok
memory.MiB | 22.4766 [22.1875, 22.5] | 22.2344 [22.2188, 22.2969] | -1.07751% | ok
```
