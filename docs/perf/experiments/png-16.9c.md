# PNG filter and Huffman table substitutions

## Prediction before collection

Recorded on 2026-12-22 by OpenAI Codex. Expect at least 5% lower median decode time on a deterministic filtered RGBA fixture through one predictor dispatch per scanline and direct nine-bit Huffman lookup. Measure ten alternating pairs of fresh processes on the same fixture. Check the decoded bytes against their original source. The eight standard scenes act as regression controls. The selectors use FastInflate.decodeSym_eq_fast and Png.FastFilters.unfilter_eq.

Use the [paired protocol](../protocol.md) on the eight-core Apple aarch64 sandbox with 15 GiB RAM, Linux 7.0.14-sailor.8-arm64-16k, Lean 4.36.0, software rendering, scale 1 and private Xvfb. Host power policy is unavailable. Run ten rotating rounds with alternating arms. Keep one cold frame per settings size, 20 frames each for S2, S4 and S5, 240 for S3 and S6, two for S7. Discard one changed warm-up for S3 and S4. Collect all 13 metrics. Stop for correctness or collection failure. Reject regressions exceeding 2%.

## Reproduction

Build both arms from `943151047a7d3875171fcdba2f377dba92e9bbb3`. Apply this generator only in the candidate checkout.

```python
from pathlib import Path
# Place each candidate after its reference and before its first production call.
for name,file,anchor,close,reopen in [
 ('Inflate','Inflate','/-- Which kind of code is being built',
  'end Inflate\nend LeanGtk',
  'namespace LeanGtk\nnamespace Inflate\nopen Deflate (lenBase lenExtra distBase distExtra)\nattribute [local csimp] FastInflate.decodeSym_eq_fast'),
 ('Filters','Png/Pixels','private def sample (row : ByteArray)',
  'end LeanGtk.Png.Pixels',
  'namespace LeanGtk.Png.Pixels\n@[local csimp] private theorem fastRows : unfilter = LeanGtk.Png.FastFilters.unfilter := LeanGtk.Png.FastFilters.unfilter_eq.symm')]:
    fast = Path('LeanGtk/Graphics/Fast/'+name+'.lean')
    target = Path('LeanGtk/Graphics/'+file+'.lean')
    header,body = fast.read_text().split('\n',1)
    s = target.read_text()
    assert s.count(anchor)==1
    target.write_text(s.replace(anchor,close+'\n'+body+'\n'+reopen+'\n\n'+anchor))
    fast.write_text(header+'\n')
```

```sh
lake build && lake build tests && lake exe tests && lake exe fuzz diff && scripts/check-codegen.sh
scripts/bench.sh --reference .lake/build/bin/bench --candidate /tmp/gtk118-arm/.lake/build/bin/bench --frames S3=240 --frames S6=240 --out .lake/png-16.9c118
scripts/perf-gate.sh --pairs .lake/png-16.9c118/pairs.csv
scripts/profile.sh --reference .lake/build/bin/bench --candidate /tmp/gtk118-arm/.lake/build/bin/bench --frames S3=120 --interval-ms 10 --out .lake/profile118.md
```

## Direct measurement

The standard scenes do not isolate PNG decoding. For each arm build `lake build LeanGtk:static` after the builds above. Save the following as `.lake/PngTrial.lean` in the reference checkout. Use the same generated caller with each archive. Timing starts after reading both files and ends before the byte comparison.

```lean
import LeanGtk.Graphics.Png.Decode
def main : IO Unit := do
  let input ← IO.FS.readBinFile ".lake/trial.png"
  let expected ← IO.FS.readBinFile ".lake/trial.rgba"
  let start ← IO.monoNanosNow
  let .ok s := LeanGtk.Png.decode .default input | throw (IO.userError "decode failed")
  let stop ← IO.monoNanosNow
  unless s.bytes == expected do throw (IO.userError "pixel mismatch")
  IO.println (stop-start)
```

```sh
lake env lean -c .lake/PngTrial.c .lake/PngTrial.lean
lake env leanc -O3 -o .lake/png-ref .lake/PngTrial.c .lake/build/lib/liblean_x2dgtk_LeanGtk.a
lake env leanc -O3 -o .lake/png-test .lake/PngTrial.c /tmp/gtk118-arm/.lake/build/lib/liblean_x2dgtk_LeanGtk.a
python3 -I .lake/pngtrial.py
```

Save this fixture generator and runner as `.lake/pngtrial.py`. It rotates all five filter modes and uses opaque pixels so the pre-compression bytes are also the expected premultiplied result.

```python
import struct, zlib, subprocess, statistics
from pathlib import Path
def chunk(name,data):
    return struct.pack('>I',len(data))+name+data+struct.pack('>I',zlib.crc32(name+data))
w,h=512,320
b=bytearray()
raw=bytearray()
prev=bytes(w*4)
for y in range(h):
    row=bytes(c for x in range(w) for c in (x%256,y%256,(x^y)%256,255))
    raw.extend(row)
    mode=y%5
    b.append(mode)
    for i,v in enumerate(row):
        a=row[i-4] if i>=4 else 0
        u=prev[i]
        d=prev[i-4] if i>=4 else 0
        paeth=min((a,u,d),key=lambda q:abs(a+u-d-q))
        b.append((v-(0,a,u,(a+u)//2,paeth)[mode])%256)
    prev=row
Path('.lake/trial.rgba').write_bytes(raw)
Path('.lake/trial.png').write_bytes(b'\x89PNG\r\n\x1a\n'+chunk(b'IHDR',struct.pack('>IIBBBBB',w,h,8,6,0,0,0))+chunk(b'IDAT',zlib.compress(b,6))+chunk(b'IEND',b''))
times={'ref':[],'test':[]}
print('round,reference_ms,candidate_ms')
for i in range(10):
    for arm in (list(times) if i%2==0 else reversed(times)):
        times[arm].append(int(subprocess.check_output(['.lake/png-'+arm]))/1e6)
    print(i+1,*[a[-1] for a in times.values()],sep=',')
for a in times.values():
    print(statistics.median(a),sorted(a)[1],sorted(a)[-2])
```

The first attempt overlapped parallel builds and was abandoned during the first control round. Restarting at a load of 2.04 produced the following ten byte-identical pairs. Median time in ms with the same central sign interval as the controls fell from 17.223 [16.712, 17.656] to 16.304 [16.187, 16.475], a 5.34% reduction. Generated C showed UInt16 index arithmetic inside the decoder and FastFilters.unfilter calls at reconstruction.

```csv
round,reference_ms,candidate_ms
1,17.204291,16.309917
2,16.623833,16.474542
3,16.75175,16.311376
4,17.366417,16.185167
5,17.656459,16.271125
6,17.817417,16.481625
7,17.242209,16.467625
8,17.2775,16.298
9,16.712,16.187167
10,16.949042,16.247583
```

## Control collection

Load rose to 19.58 during the [first full control run](png-16.9c-initial.csv). Discard all of those pairs. For the replacement run use the same arguments with a fresh output directory, replacing `scripts/bench.sh` by `python3 -I /tmp/gtk-quiet.py` with the wrapper below. It waits for load at most 2.5 before each pair and repeats both arms if load exceeds 4 at the end.

```python
from pathlib import Path
import os, time, runpy, sys, subprocess
bench=runpy.run_path('scripts/bench.py')
collect=bench['collect']
def quiet(args, arms, number, scene):
    checkpoint = args.out / f'round-{number:03}-{scene}.json'
    if checkpoint.exists():
        return collect(args, arms, number, scene)
    while True:
        while os.getloadavg()[0] > 2.5:
            time.sleep(20)
        a=os.getloadavg()[0]
        try:
            rows=collect(args,arms,number,scene)
        except subprocess.CalledProcessError:
            if scene != 'S8' or os.getloadavg()[0] < 4:
                raise
            continue
        b=os.getloadavg()[0]
        print(f'{number},{scene},{a:.2f},{b:.2f}',flush=True)
        if b<=4:
            return rows
        checkpoint.rename(checkpoint.with_suffix(f'.interrupted-{time.time_ns()}'))
bench['main'].__globals__['collect']=quiet
bench['main']()
```

## Verdict

**Adopt.** The filter and Huffman substitutions reduced median direct decode time by 5.34%. Every [replacement pair](png-16.9c.csv) passed the regression rule across all 13 metrics. The largest increase was 0.84% in Counter RSS. Both arms passed 297 suites including CPU goldens, 462 differential frames and the negative control.

The [control profiles](png-16.9c-profiles.md) show the same executable hash on both arms. The scene executable does not exercise this decoder, so control differences measure run-to-run noise. The [direct profiles](png-16.9c-direct-profile.md) use distinct binaries and recorded 16 and 14 stops respectively. The profiler supplied its S1 argument to the standalone single-image executable, which ignores arguments and decodes only the fixture. The profiler command follows.

```sh
scripts/profile.sh --reference .lake/png-ref --candidate .lake/png-test --scene S1 --interval-ms 1 --out .lake/png-direct-profile.md
```

The adopted direct executable matched the candidate SHA-256, `3af2e01bcd1c56167aabfa7019d0e5691054a06f140842a0fcdb76663737a386`. The codegen guard checks the fixed-width nine-bit index. The filter tables still use Nat indices.

```text
10 pairs | median [95% interval] | positive change means slower or worse
metric | reference | candidate | regression | result
S1.ms | 13.7602 [12.4355, 20.0635] | 12.9827 [12.431, 19.74] | -5.65078% | ok
S1.4k.ms | 15.4008 [14.147, 16.6422] | 14.736 [14.2233, 17.3103] | -4.31714% | ok
S2.p95.ms | 40.9329 [40.4112, 41.8839] | 40.4878 [39.7441, 42.0533] | -1.0874% | ok
S3.ms | 0.893917 [0.398292, 0.990146] | 0.88076 [0.398104, 1.04044] | -1.47175% | ok
S3.jitter.p95.ms | 2.06154 [1.82711, 2.45543] | 1.97079 [1.86939, 2.32261] | -4.40222% | ok
S4.p95.ms | 595.547 [587.297, 606.538] | 596.816 [589.612, 606.082] | +0.212994% | ok
S5.p95.ms | 82.1367 [80.2095, 83.8161] | 82.5361 [80.5569, 83.937] | +0.486334% | ok
S6.fps | 117.197 [116.604, 119.561] | 118.282 [117.047, 119.474] | -0.925979% | ok
S7.ms | 12.7637 [12.4282, 12.9529] | 12.6275 [12.1961, 12.9414] | -1.06699% | ok
S8.ms | 13.5275 [13.1492, 14.763] | 13.4915 [13.1647, 14.9887] | -0.266427% | ok
idle.frames | 0 [0, 0] | 0 [0, 0] | 0% | ok
idle.wakes | 0 [0, 0] | 0 [0, 0] | 0% | ok
memory.MiB | 22.3125 [22.2969, 22.3281] | 22.5 [22.5, 22.5156] | +0.840336% | ok
```
