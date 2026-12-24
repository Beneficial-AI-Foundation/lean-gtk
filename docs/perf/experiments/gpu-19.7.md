# Experiment 19.7 (GPU): compositing cached layers

**Verdict: reject for release 1.0.** The one scene built from animated layers, S6, spends 6.3 % of its frame on work a
GPU could take, so the gain there is at most 1.07×. S4 is the only scene that is nearly all compositing. It already meets its target, and most
of its cost is overhead that verified Lean can remove.

This is a paper study. No GPU code was written or run. The sandbox has no GPU (`/dev/dri` does not exist). Mesa's GL and EGL
libraries happen to be installed in the image, but no software renderer was timed: it would measure this CPU. Data:
[shares by scene](gpu-19.7.csv).

## Upper bound (measured shares, computed bound)

"GPU share" counts blend rows, solid fills, per-pixel image drawing, 3× scaling, the opacity scan, byte copies and format conversion. It
is generous: it treats the GPU, its uploads and its synchronisation as free. The bound is `1 / (1 − share)`. Shares come from the
sampler in [the SIMD record](simd-19.7.md), taken under load; frame times are the quiet medians of [phase 17](../phase17.md).

| Scene | Frame | GPU share (samples) | Bound | At most saved | Target |
|---|---|---|---|---|---|
| S1 | 12.49 ms | 18.9 % (198 of 1045) | 1.23× | 2.36 ms | 6 ms, missed; 10.1 ms would still miss it |
| S1.4k | 14.17 ms | 23.9 % (178 of 745) | 1.31× | 3.39 ms | 25 ms, met |
| S3 | 0.378 ms | 33.1 % (121 of 366) | 1.49× | 0.13 ms | 2 ms, met |
| S4 | 7.31 ms (p95) | 99.2 % (633 of 638) | no useful bound | 7.25 ms | 8 ms, met |
| S6 | 2.34 ms | 6.3 % (169 of 2703) | 1.07× | 0.15 ms | 60 fps, met at 427 |

* If palette lookup moved to the GPU too, the S3 share would be 85.5 % and the bound 6.9×. That saves at most 0.32 ms of a 16.64 ms period.
* **S6 is the use case of this task, and it does not need a GPU.** Path flattening is 52.8 % of it, in the damage bounds and
  layer validation. That stays on the CPU. Its canvas is only 120×50 pixels, so a scene with large
  layers would have a larger GPU share; no benchmark covers one.

## Presentation after shared memory

The scenes above present in `.rgba` and leave out the conversion a depth-24 X11 window needs. Measured with the window's format:

| Scene | GPU share, `.bgrx` | Of which conversion | Bound |
|---|---|---|---|
| S1 | 35.6 % | 20.6 % | 1.55× |
| S3 | 87.7 % | 79.8 % | 8.1× |
| S4 | 99.1 % | 46.0 % | no useful bound |

Since task 19.2b the pixels no longer cross the socket. Two copies remain: ours into the shared segment, and the server's out of it.

| Full frame, CPU time under load | 768×720 | 1280×800 | 1920×1080 |
|---|---:|---:|---:|
| Conversion, Lean now | 3.67 ms | 6.84 ms | 13.75 ms |
| Conversion, closure-free Lean loop | 0.51 ms | 0.96 ms | 1.95 ms |
| Our copy (`pwrite` to a memfd) | 0.16 ms | 0.31 ms | 0.64 ms |

The copy takes 4 to 5 % of the time of the current conversion. The upload problem is the conversion, and that has a CPU remedy. The server's own copy was not measured.

## What the CPU can still take back (estimates)

* **S1.** With a closure-free blend row (30×), blending falls from 18.0 % to 0.6 % of today's frame. Little is left for a GPU.
* **S4.** The exposed strip has 24 × 1920 = 46,080 pixels, and 92.0 % of 7.31 ms is 6.7 ms, or about 146 ns a pixel. The Lean blender costs the same
  150 to 160 ns for the same reason, a closure per pixel, although those figures were taken under load. The closure-free blend loop takes 3 to 6 ns. A row loop for
  images was not written, so the gain for S4 is an expectation.

## Cost

**Proofs.** The pixels on screen would come from a driver and no longer from a Lean function. These properties would stop covering them:

| Property | Today | With GPU compositing |
|---|---|---|
| R-0, R-6 | every pixel equals the denotation; blending is the correctly rounded result | proved up to the layer textures; the blend is trusted |
| R-8 | nearest and bilinear sampling are exact | sampling is trusted |
| R-4, R-5 | damage and occlusion are proved against the renderer | they still hold for the model, not for the GPU's target |
| R-10, B-8 | the bytes sent are exactly the rendered rows | they would cover textures and draw lists, not the frame |
| B-9, P-7 | backends agree; goldens match byte for byte | tested per driver, probably with a tolerance |
| P-1, P-3 | `layers_paint` and `layers_composite`: a cached layer gives the fresh frame's bytes | the cache lookup stays proved, compositing does not |

*Exact readback* is the main loss. Tests compare the window with the Lean surface byte for byte, which would then hold only if every driver
rounds as `div255` does. My understanding is that OpenGL does not require one rounding for 8-bit blending; I could not check, because the
specification site was blocked by the firewall (HTTP 403). Plan.md §1.5 states that rendering is bit-identical on every platform, so this would be
a change of that promise.

A compute shader with integer arithmetic could keep the rounding exact in principle. It would still be unproved and depend on the driver's compiler.

**Trusted code** (sizes of new code are estimates). The C in `c/` for Linux is 769 lines without the font table, and Plan.md §3.4 allows no policy in C. A GPU path adds context
creation, textures, shaders, synchronisation and recovery from a lost device: roughly 500 to 1500 lines per API, plus the driver itself inside our process.

**Platforms.** X11 and Wayland would need EGL or Vulkan with buffer sharing, macOS would need Metal. The CPU path must stay for machines without a
usable GPU, for remote displays and for the goldens, so every effect would exist twice.

**Dependencies.** The project has none beyond libc and the system frameworks on macOS. This adds the first, and Plan.md §1.3 puts GL and Vulkan renderers as the default path out of scope and GPU compositing
after 1.0.

## Measured, computed, estimated

* **Measured:** shares, conversion, copy and phase 17 frame times.
* **Computed from them:** the bounds.
* **Estimated or from general knowledge:** size of the new C code, driver behaviour, platform needs, the remaining CPU gain for S4.
* **Not measured:** any GPU time, upload to a GPU, latency, power use, the server's copy.

## Verdict

**Reject for 1.0.** The layer scene could gain at most 1.07×, S1 would still miss its target, and the scenes with a large GPU share meet theirs
as benchmarked. The price is exact, proved pixels on screen and the first driver dependency.

Reopen after 1.0 if a scene of large animated or scaled layers misses its target on a real machine with a GPU, with closure-free Lean rows adopted,
and compositing plus upload take more than half of its frame.

Proposed text for the ledger's Decisions:

> * 2026-12-23 — **GPU compositing is rejected for 1.0 (19.7).** At most 6.3 % of S6 and 18.9 % of S1 could move to a GPU, which bounds the gain at
>   1.07× and 1.23×; S4 is nearly all compositing but meets its target, and its per-pixel closures can go first. Compositing on a GPU would end the proof that the
>   screen shows the rendered bytes (R-0, R-6, R-10, B-8). Reopen after 1.0 if a scene of large layers misses its target on real hardware and spends more than half
>   its frame there. See `docs/perf/experiments/gpu-19.7.md`.
