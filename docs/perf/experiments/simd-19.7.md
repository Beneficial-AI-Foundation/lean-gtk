# Experiment 19.7 (SIMD): native kernels for blending, scaling and format conversion

**Verdict: reject.** The Lean blender is slow because it calls closures for every pixel, not because it
lacks SIMD. A plain Lean loop without closures already removes 95 to 98 % of its time, and after that even
an infinitely fast native kernel would save at most 0.6 % of a cold settings frame.

Nothing here is wired in: no code, build file or script of the repository changed. The experiment code lives outside the repository; its essential parts are quoted
at the end. Data: [kernel timings](simd-19.7.csv), [frames by pixel format](simd-19.7-format.csv),
[frame profiles](gpu-19.7.csv).

## Prediction before measurement

The task brief expected span fill and source-over blending to dominate. No size of gain was predicted. The profiles
confirmed blending only for S1. Fill is already a `memcpy` and takes 0.9 % of S1.

## Setup

* Commit 4dd2816, Lean 4.36.0, Linux 7.0.14 aarch64 sandbox (Apple CPU, 8 cores), gcc 14.2.0, clang 19.1.7.
* The machine was shared. The one-minute load was 20 to 25 for the kernels and 17 to 19 for the paired
  frames. Runs were pinned to one core with `taskset`; kernels are timed in thread CPU time, frames in
  elapsed time.
* **Absolute times are about 2.3 times those of a quiet machine** (S1 took 28.4 ms here and 12.5 ms in
  [phase 17](../phase17.md)). Use the ratios and the shares, not the milliseconds.
* Kernels: three sessions of 25 rounds (60 for scaling and decoding) with rotating arm order. Tables give
  medians; the CSV has 95 % intervals from order statistics.

## Where the frame time goes

The phase 17 profiles cannot answer this: S1 has five stops, most of them in start-up. A new sampler
(`SIGPROF` on CPU time, walking frame pointers) took 366 to 2703 samples inside the timed frame.

| Scene | Share of the frame |
|---|---|
| S1 | blend rows **18.0 %** (188 of 1045 samples, ± 2.3), solid fill 0.9 %, coverage fill 18.2 %, path flattening 52.8 % |
| S3 | indexed decode **52.5 %**, 3× scaling 28.1 % (of which row expansion 14.8 %), opacity scan 4.9 % |
| S4 | per-pixel `mapRegion` over the exposed strip 92.0 % |
| S6 | blend rows 6.2 %, path flattening 52.8 % |

Not a SIMD matter, but the largest item: `lean_nat_gcd`, from `Rat` arithmetic, is on the stack in 49.6 %
of the S1 samples and 57.4 % of the S6 samples.

**The benchmark misses one kernel.** S1 to S7 present in `.rgba`. A depth-24 X11 window uses `.bgrx`, so every
damaged pixel also goes through `Transfer.rectBytes`. The same scenes with only the target format changed, twelve paired
rounds, median [96 % interval] in ms:

| Scene | `.rgba` | `.bgrx` | Difference | Conversion, share of the `.bgrx` frame |
|---|---|---|---|---|
| S1 | 28.4 [27.0, 30.3] | 35.7 [33.1, 39.2] | 7.3 [5.4, 10.1] | 20.6 % |
| S3 | 0.81 [0.80, 0.82] | 4.56 [4.48, 4.62] | 3.75 [3.68, 3.80] | 79.8 % |
| S4 | 15.8 [15.6, 16.3] | 28.9 [27.9, 30.9] | 12.7 [12.3, 14.8] | 46.0 % |

S3 has a 2 ms target. Scaled by the load factor its `.bgrx` frame would take about 2 ms on a quiet machine.
That is an estimate; whether X11 meets the target is open.

## Same bytes

Checked before timing, all passed:

* source-over: every (source, alpha, destination), 8,421,376 pixels, against `overChan` on `Nat`;
* coverage: every (channel, coverage), 65,536 pairs, against `div255` on `Nat`;
* 20,000 random spans of 0 to 299 pixels (seed 197) with random offsets, against `Blend.rowsRef`,
  `Triple.row` and `Surface.rectBytes`, half of them on bytes that are not premultiplied. The closure-free Lean
  blender skips clear pixels, so it was checked on premultiplied destinations only;
* indexed decoding: one 256×240 frame, and one index outside the palette;
* scalar against NEON under ASan and UBSan, 40,000 spans at odd addresses.

No arm was wired into the renderer, so there was no golden image to compare.

## Compiler output

What each compiler reports for the plain C kernels (`-fopt-info-vec`, `-Rpass=loop-vectorize`):

| Kernel | gcc -O2 (the project's flags for `c/`) | gcc -O3 | clang -O2, -O3 | clang -O2 for x86-64 |
|---|---|---|---|---|
| blend row | **scalar** | vectorised | vectorised, width 16 | vectorised, width 16 |
| 3× row | loop scalar, 4-byte blocks | vectorised | scalar (cost model) | not reported |
| indexed decode | scalar | vectorised | interleaved, not vectorised | not reported |
| RGBA to BGRX | scalar | vectorised | not reported | not reported |

gcc reports `-fvect-cost-model=very-cheap` at -O2 and `dynamic` at -O3. The online manuals of gcc and LLVM
were blocked by the firewall (HTTP 403), so all of this rests on the compilers' own output. There is no x86
machine here: SSE2 was compiled, never run.

## Kernel timings

Nanoseconds per call. "Lean now" is the deployed code. "Lean loop" is the same work without closures or clip
tests. "mixed" coverage is 50 % clear, 30 % full and 20 % partial.

| Blend a masked colour, span | Lean now | Lean loop | C, gcc -O2 | C, clang -O3 | NEON |
|---|---:|---:|---:|---:|---:|
| 1 px | 311 | 15 | 16 | 13 | 17 |
| 4 px | 796 | 27 | 35 | 21 | 35 |
| 16 px | 2,541 | 89 | 103 | 34 | 18 |
| 64 px | 9,774 | 230 | 319 | 105 | 47 |
| 1280 px | 191,726 | 4,197 | 7,087 | 1,924 | 785 |
| 1280 px, all partial | 201,414 | 7,699 | 7,096 | 1,931 | 786 |

* The call across the FFI costs 5 ns. It matters below about 4 pixels only.
* Without closures Lean is 21 times faster at 1 pixel, 30 times at 4 and 47 times at 1280.
* C with the project's own flags is about as fast as the Lean loop: slower on mixed coverage, up to 10 % faster on
  the partial spans of 16 and 1280 pixels.
* The harness reproduces the deployed cost: in S1 and in the harness, 34 to 37 % of blend samples have
  `lean_apply_1` as the leaf and 46 to 49 % are inside `source`.

| Other kernels | Lean now | Lean loop | C, gcc -O2 | C, clang -O3 | NEON |
|---|---:|---:|---:|---:|---:|
| 3× row, 256 px | 5,081 | 4,798 (`TripleCursor`) | 1,744 | 688 | 108 |
| Indexed decode, 256×240 | 410,959 | not written | 44,031 | 32,240 | not written |
| RGBA to BGRX, 768×720 | 3,668,625 | 510,417 | 513,875 | 506,000 | 80,667 |
| RGBA to BGRX, 1280×800 | 6,841,250 | 959,875 | 1,027,250 | 984,792 | 148,958 |

The slow Lean kernels here append with `lean_byte_array_push`, an out-of-line call per byte. The fast loop copies
the buffer once and stores in place.

## Effect on a frame

`new frame = old frame × (1 − share + share / speed-up)`. These are estimates from the measured shares and
ratios.

**S1**, 12.49 ms quiet, blending 18.0 %:

* Lean loop at 30×: 12.49 × (0.820 + 0.180/30) = **10.32 ms**, 17.4 % less.
* An infinitely fast kernel: 12.49 × 0.820 = 10.24 ms. Native code can add at most 0.075 ms, **0.6 %**, which
  is below the noise of any S1 measurement so far.

**S3** as benchmarked, 0.378 ms quiet, already far below its 2 ms target:

* clang -O3 decoding (13.5×) and NEON row expansion (47×): 0.378 × (0.327 + 0.525/13.5 + 0.148/47) = 0.14 ms.
  That saves 0.24 ms, 1.4 % of the 16.64 ms period.

**S3 in `.bgrx`**, 4.56 ms under load, conversion 79.8 %:

* Lean loop (7.3×): 4.56 × (0.202 + 0.798/7.3) = **1.42 ms**.
* NEON (45×): 1.00 ms. The extra 0.42 ms is 2.5 % of the period.

**S1 in `.bgrx`**, 35.7 ms under load, conversion 20.6 %: Lean loop 29.4 ms, NEON 28.5 ms. The extra step is
2.4 % of today's frame.

So NEON does have a real lead of about 6× in the conversion. It is worth 2 to 3 % once the Lean loop is in, and a
surface kept in the window's own format would remove the conversion altogether.

## Limits

* The Lean loops leave out their index proofs (`lcProof`). They passed the same tests, but an adopted
  version needs the proofs and a theorem `fast = ref`; the bounds checks could cost something.
* The frame effects are computed, not measured. Admission under Plan.md §8.1 needs a paired run.
* The load was too high for claims of a few percent. The verdict rests on factors of 20 and more, and on an
  upper bound.

## Verdict

**Reject.** The cost is closure calls and per-byte appends, which verified Lean can remove while keeping its
theorem. What native code could add on top is at most 0.6 % of S1 and an estimated 2 to 3 % in the conversion, at the
price of unproved C in the pixel path.

Reopen if a scene misses its target on a quiet machine, in the window's own pixel format, with closure-free
Lean loops adopted, and a single kernel still takes 10 % or more of its frame.

Proposed text for the ledger's Decisions:

> * 2026-12-23 — **Native SIMD kernels are rejected (19.7).** Blending is 18 % of S1, and its cost is closure
>   calls: a closure-free Lean loop is 21 to 47 times faster, after which native code could save at most 0.6 % of the frame.
>   Reopen only if a scene misses its target in the window's pixel format with such loops adopted and one kernel
>   still takes 10 % of its frame. See `docs/perf/experiments/simd-19.7.md`.

Follow-ups the data points to, each through the ordinary route of Plan.md §8.1:

1. A closure-free masked row for solid paint in `Spans.stamp`, and an in-place `.bgrx` conversion in `Transfer`.
2. A `.bgrx` variant of S1, S3 and S4 in the benchmark.
3. Less `Rat` normalisation in path flattening. Its ceiling in S1 is 1 / (1 − 0.496) = 1.98×.

## To repeat it

A scratch Lake package requires this repository by path and links the C objects. Compile `kernels.h` once with
`gcc -std=c11 -fPIC -O2` and once with `clang -std=c11 -fPIC -O3`, using a different `K(n)` for each; compile the NEON file
and the entry points with `gcc -O2`. The entry points check ranges, take the destination as an owned
`ByteArray`, call `lean_sarray_ensure_exclusive`, and pass the mask as borrowed. Each timed span starts at `(17·i) mod (1281 − n)` in a
1280-pixel row; the colour is (30, 90, 200, 255). For the frames, copy `Tests/Bench/{Layout,Images}.lean`, set `format` in `target`,
and drop the check `op.bytes == surface.bytes`, which holds only for `.rgba`.

Plain C:

```c
static inline uint32_t d255(uint32_t x) { x += 128; return (x + (x >> 8)) >> 8; }
static inline uint8_t mn(uint8_t a, uint8_t b) { return a < b ? a : b; }

/* dst <- over(colour * mask / 255, canonical dst) */
void K(over_mask)(uint8_t *restrict d, const uint8_t *restrict m, size_t n,
                  uint32_t r, uint32_t g, uint32_t b, uint32_t a) {
    for (size_t i = 0; i < n; i++) {
        uint32_t k = m[i], sa = d255(a * k), q = 255 - sa;
        uint8_t da = d[4*i+3], dr = mn(d[4*i], da), dg = mn(d[4*i+1], da), db = mn(d[4*i+2], da);
        d[4*i]   = (uint8_t)(d255(r * k) + d255(dr * q));
        d[4*i+1] = (uint8_t)(d255(g * k) + d255(dg * q));
        d[4*i+2] = (uint8_t)(d255(b * k) + d255(db * q));
        d[4*i+3] = (uint8_t)(sa + d255(da * q));
    }
}
/* one source row -> one row three times as wide, channels clamped to alpha */
void K(triple)(uint8_t *restrict o, const uint8_t *restrict s, size_t n) {
    for (size_t i = 0; i < n; i++) {
        uint8_t a = s[4*i+3], p[4] = { mn(s[4*i], a), mn(s[4*i+1], a), mn(s[4*i+2], a), a };
        for (int j = 0; j < 12; j++) o[12*i+j] = p[j & 3];
    }
}
/* indices -> RGBA through a 256-entry table of packed little-endian pixels; 0 = index outside */
int K(indexed)(uint8_t *restrict o, const uint8_t *restrict s, size_t n, const uint32_t *restrict pal, uint32_t count) {
    uint32_t bad = 0;
    for (size_t i = 0; i < n; i++) {
        uint32_t x = s[i]; bad |= x >= count;
        uint32_t p = pal[x]; __builtin_memcpy(o + 4*i, &p, 4);
    }
    return !bad;
}
/* RGBA -> BGRX, the format of a depth-24 X11 window */
void K(bgrx)(uint8_t *restrict o, const uint8_t *restrict s, size_t n) {
    for (size_t i = 0; i < n; i++) {
        o[4*i] = s[4*i+2]; o[4*i+1] = s[4*i+1]; o[4*i+2] = s[4*i]; o[4*i+3] = 255;
    }
}
```

NEON:

```c
#include <arm_neon.h>
static inline uint8x8_t q255(uint16x8_t x) { return vraddhn_u16(x, vrshrq_n_u16(x, 8)); }
static inline uint8x16_t m255(uint8x16_t x, uint8x16_t y) {
    uint8x8_t lo = q255(vmull_u8(vget_low_u8(x), vget_low_u8(y)));
    return vcombine_u8(lo, q255(vmull_high_u8(x, y)));
}
void over_mask_neon(uint8_t *restrict d, const uint8_t *restrict m, size_t n,
                    uint32_t r, uint32_t g, uint32_t b, uint32_t a) {
    uint8x16_t c[4] = { vdupq_n_u8((uint8_t)r), vdupq_n_u8((uint8_t)g), vdupq_n_u8((uint8_t)b), vdupq_n_u8((uint8_t)a) };
    size_t i = 0;
    for (; i + 16 <= n; i += 16) {
        uint8x16_t k = vld1q_u8(m + i), sa = m255(c[3], k), q = vmvnq_u8(sa);
        uint8x16x4_t p = vld4q_u8(d + 4*i);
        for (int j = 0; j < 3; j++)
            p.val[j] = vaddq_u8(m255(c[j], k), m255(vminq_u8(p.val[j], p.val[3]), q));
        p.val[3] = vaddq_u8(sa, m255(p.val[3], q));
        vst4q_u8(d + 4*i, p);
    }
    over_mask_scalar(d + 4*i, m + i, n - i, r, g, b, a);
}
void triple_neon(uint8_t *restrict o, const uint8_t *restrict s, size_t n) {
    static const uint8_t t[3][16] = {
        {0,1,2,3,0,1,2,3,0,1,2,3,4,5,6,7}, {4,5,6,7,4,5,6,7,8,9,10,11,8,9,10,11},
        {8,9,10,11,12,13,14,15,12,13,14,15,12,13,14,15} };
    static const uint8_t al[16] = {3,3,3,3,7,7,7,7,11,11,11,11,15,15,15,15};
    uint8x16_t t0 = vld1q_u8(t[0]), t1 = vld1q_u8(t[1]), t2 = vld1q_u8(t[2]), ta = vld1q_u8(al);
    size_t i = 0;
    for (; i + 4 <= n; i += 4) {
        uint8x16_t p = vld1q_u8(s + 4*i); p = vminq_u8(p, vqtbl1q_u8(p, ta));
        vst1q_u8(o + 12*i, vqtbl1q_u8(p, t0)); vst1q_u8(o + 12*i + 16, vqtbl1q_u8(p, t1));
        vst1q_u8(o + 12*i + 32, vqtbl1q_u8(p, t2));
    }
    triple_scalar(o + 12*i, s + 4*i, n - i);
}
void bgrx_neon(uint8_t *restrict o, const uint8_t *restrict s, size_t n) {
    size_t i = 0;
    for (; i + 16 <= n; i += 16) {
        uint8x16x4_t p = vld4q_u8(s + 4*i);
        uint8x16x4_t r = {{ p.val[2], p.val[1], p.val[0], vdupq_n_u8(255) }};
        vst4q_u8(o + 4*i, r);
    }
    bgrx_scalar(o + 4*i, s + 4*i, n - i);
}
```

Closure-free Lean loops (`q` is `div255Fast`; `rdU` and `wrU` are `uget` and `uset` through `UInt32`):

```lean
unsafe def monoGo (m : ByteArray) (r g b a : UInt32) (stop o i : USize) (d : ByteArray) : ByteArray :=
  if i < stop then
    let k := rdU m i
    if k == 0 then monoGo m r g b a stop (o+4) (i+1) d else
    let sa := q (a*k); let t := 255 - sa
    let da := rdU d (o+3)
    let dr := min (rdU d o) da; let dg := min (rdU d (o+1)) da; let db := min (rdU d (o+2)) da
    let d := wrU d o (q (r*k) + q (dr*t))
    let d := wrU d (o+1) (q (g*k) + q (dg*t))
    let d := wrU d (o+2) (q (b*k) + q (db*t))
    let d := wrU d (o+3) (sa + q (da*t))
    monoGo m r g b a stop (o+4) (i+1) d
  else d

unsafe def swapGo (stop o : USize) (d : ByteArray) : ByteArray :=
  if o < stop then
    let r := d.uget o lcProof; let b := d.uget (o+2) lcProof
    swapGo stop (o+4) (((d.uset o b lcProof).uset (o+2) r lcProof).uset (o+3) 255 lcProof)
  else d
```

The deployed arm calls `Blend.rows` with a copy of the private `Spans.source`. The sampler is a preloaded library:

```c
static void tick(int s, siginfo_t *i, void *u) {        /* setitimer(ITIMER_PROF, 1 ms), SA_RESTART */
  int n = count++; ucontext_t *c = u; uint64_t *o = buf[n]; int d = 0;
  o[d++] = c->uc_mcontext.pc; o[d++] = c->uc_mcontext.regs[30];
  uint64_t fp = c->uc_mcontext.regs[29], sp = c->uc_mcontext.sp;
  while (d < DEPTH && fp >= sp && fp < sp + (6u << 20) && !(fp & 7)) {
    uint64_t nx = ((uint64_t *)fp)[0]; o[d++] = ((uint64_t *)fp)[1]; if (nx <= fp) break; fp = nx; }
}
```

Addresses are resolved with `nm`. A sample counts as part of the frame if `Runtime.step` or `Runtime.start` is on its
stack; for S4 it must be `scrollPresent`, which leaves out the first full frame. Frames per profile: S1 150, S1.4k 100, S2 300,
S3 1500, S4 150, S6 1500; in `.bgrx` S1 100, S3 600, S4 60.
