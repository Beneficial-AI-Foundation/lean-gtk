# Performance baseline

Commit `c8329cd26b0a250a75de281a4e0b67914a6d7f92` on Linux-7.0.14-sailor.8-arm64-16k-aarch64-with-glibc2.41.
Toolchain `leanprover/lean4:v4.36.0`. Logical CPUs 8.
Collection started at 2026-12-21T14:44:51.462746+00:00.

## What to optimize first

1. **Image sampling and compositing** have the largest absolute costs. The four-page scroll took 8,451 ms at p95 against 8 ms. Indexed 3× frames took 2,377 ms against 2 ms. In the separate debugger run, 494 of 503 S4 stops and 137 of 145 S3 stops included `Surface.mapRegion`. Stacks show allocation and rational arithmetic, including GCD and inverse transforms. Start with the integer image path and avoid recomputing transforms per pixel.
2. **Full-surface work** grows with resolution. Cold settings took 218 ms at 1280×800 and 1,458 ms at 3840×2160 against 6 and 25 ms. Resize took 301 ms against 16 ms. Investigate row construction, fills and blending. The five S1 stops are too few to rank individual callees reliably.
3. **Visible rows and editing** took 132 and 92 ms at p95 against 8 ms each. Samples include paint preparation and Unicode table lookups. Measure damage clipping and paragraph reuse separately before adopting either.

S3 pacing error includes inter-frame checks and scheduling. Its p95 of 2,389 ms misses 1 ms. Measure live pacing separately after improving throughput. S6 sustained 114 CPU frames/s against 60. Counter reached its first complete socket upload in 26 ms against 100 ms and used 22 MiB against 40 MiB. The main thread had no voluntary context switches over any of the ten five-second idle windows, and no idle uploads occurred. This wake-up proxy covers the process leader only.

The targets in Plan §8.3 remain unchanged. These measurements establish the reference cost. Any adoption still needs the [paired experiment protocol](protocol.md).

## Collection

Command `scripts/bench.sh --out .lake/baseline92`.

Measured 10 rounds. Each round rotates the first scene by one.
Frame counts per round S1 × 1, S1.4k × 1, S2 × 20, S3 × 20, S4 × 20, S5 × 20, S6 × 40, S7 × 2. Counter runs once per arm and round under private Xvfb.

[Raw observations in execution order](baseline.csv) include 1,250 records. The run used the eight-core aarch64 sandbox with approximately 15 GiB RAM, software rendering and private Xvfb for Counter. No other project builds ran during measurement. Host power policy was unavailable. The only uncommitted change was the active ledger entry.

After timing, run `scripts/profile.sh --out .lake/profiles92.md` and `scripts/bench.sh --out .lake/baseline92 --resume --profiles .lake/profiles92.md` to combine the measurements. The ranked analysis above is a manual review of the generated report.

- Reference `.lake/build/bin/bench`, SHA-256 `7b6f493b6fdd0280dd3fe9843aa0cf2c9690a541b8a5bde3580571460e8a69a6`

## Measurements

S2, S3 jitter, S4 and S5 use nearest-rank p95 per round. S6 divides frames by total measured seconds. Other multi-frame times use the within-round median. S3 and S4 each discard one changed frame after setup. S1 uses cold frames. S1–S7 time CPU presentation preparation. S8 observes Counter on X11.

Each cell gives the median across rounds and a central 95% interval using binomial order statistics. See [the protocol](protocol.md).

| Metric | reference |
|---|---:|
| S1.ms | 218.428562 [208.496333, 225.110125] |
| S1.4k.ms | 1458.194938 [1404.892250, 1477.795376] |
| S2.p95.ms | 132.100125 [130.070542, 135.990958] |
| S3.ms | 2376.770334 [2360.400606, 2400.049772] |
| S3.jitter.p95.ms | 2388.618255 [2366.409358, 2411.321817] |
| S4.p95.ms | 8450.826234 [8393.953712, 8508.462171] |
| S5.p95.ms | 92.125938 [89.864333, 97.593625] |
| S6.fps | 114.342525 [112.305553, 115.211812] |
| S7.ms | 301.099688 [295.021666, 305.895354] |
| S8.ms | 26.270750 [25.631208, 26.896666] |
| idle.frames | 0.000000 [0.000000, 0.000000] |
| idle.wakes | 0.000000 [0.000000, 0.000000] |
| memory.MiB | 22.015625 [22.015625, 22.031250] |

Maximum idle activity for reference over a five-second sample was 0 frames and 0 wake-ups.

## Profiles

### All-thread stack sampling

Collected 2026-12-21T15:26:47.614502+00:00 at `c8329cd26b0a250a75de281a4e0b67914a6d7f92` on `Linux-7.0.14-sailor.8-arm64-16k-aarch64-with-glibc2.41` with `GNU gdb (Debian 16.3-1) 16.3`.

`scripts/profile.sh --out .lake/profiles92.md`

GDB pauses every thread after 50 ms of requested run time per stop. The depth limit is 24. The top 8 entries per ranking are shown. Sampling spans process startup, setup, warm-up and measured work through exit. Debugger pauses invalidate frame timings.

One observation is one thread at one stop. Wait stacks contain a recognized futex, condition, join, sleep, poll or select symbol. This heuristic cannot measure CPU use. Inclusive counts credit each distinct function once per other stack. Stack rankings group the first five frames starting at the leaf.

### Reference arm

`.lake/build/bin/bench` SHA-256 `7b6f493b6fdd0280dd3fe9843aa0cf2c9690a541b8a5bde3580571460e8a69a6`

#### S1

`gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args .lake/build/bin/bench S1 1`

5 stops, 15 thread observations, 10 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 5 | 5 | 0 | `__syscall_cancel_arch` (5) |
| 2 | 5 | 5 | 0 | `__syscall_cancel_arch` (5) |
| 3 | 5 | 0 | 5 | `lean_byte_array_push` (1) |

| Inclusive hits outside waits | Function |
|---:|---|
| 5 | `lean::lthread::imp::_main(void*)` |
| 5 | `lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| 5 | `lp_lean_x2dgtk_LeanGtk_Presentation_present___redArg` |
| 5 | `lp_lean_x2dgtk_LeanGtk_Runtime_publish___redArg` |
| 5 | `lp_lean_x2dgtk_LeanGtk_Runtime_render___redArg` |
| 5 | `lp_lean_x2dgtk_LeanGtk_Runtime_stepWith___redArg` |
| 5 | `lp_lean_x2dgtk___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Tests_Bench_Layout_0__Tests_Bench_Layout_cold_spec__0___redArg` |
| 5 | `lp_lean_x2dgtk___private_Tests_Bench_Layout_0__Tests_Bench_Layout_cold` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 1 | `lean_byte_array_push ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__1___boxed ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Image_ofFn` |
| Other | 1 | `lp_lean_x2dgtk_LeanGtk_Surface_off ← lp_lean_x2dgtk_LeanGtk_Surface_chanAt ← lp_lean_x2dgtk_LeanGtk_Surface_get ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Other | 1 | `lp_lean_x2dgtk_LeanGtk_Surface_instDecidableInB ← lp_lean_x2dgtk_LeanGtk_Surface_chanAt ← lp_lean_x2dgtk_LeanGtk_Surface_get ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Other | 1 | `lean_apply_1 ← lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk___private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_clipped___lam__0 ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Other | 1 | `lp_lean_x2dgtk_LeanGtk_Surface_rectBytes___lam__0___boxed ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__0 ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__1___boxed ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Wait | 5 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |
| Wait | 5 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |

#### S1.4k

`gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args .lake/build/bin/bench S1.4k 1`

28 stops, 84 thread observations, 56 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 28 | 28 | 0 | `__syscall_cancel_arch` (28) |
| 2 | 28 | 28 | 0 | `__syscall_cancel_arch` (28) |
| 3 | 28 | 0 | 28 | `lean_apply_2` (8) |

| Inclusive hits outside waits | Function |
|---:|---|
| 28 | `lean::lthread::imp::_main(void*)` |
| 28 | `lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| 28 | `lp_lean_x2dgtk_LeanGtk_Presentation_present___redArg` |
| 28 | `lp_lean_x2dgtk_LeanGtk_Runtime_publish___redArg` |
| 28 | `lp_lean_x2dgtk_LeanGtk_Runtime_render___redArg` |
| 28 | `lp_lean_x2dgtk_LeanGtk_Runtime_stepWith___redArg` |
| 28 | `lp_lean_x2dgtk___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Tests_Bench_Layout_0__Tests_Bench_Layout_cold_spec__0___redArg` |
| 28 | `lp_lean_x2dgtk___private_Tests_Bench_Layout_0__Tests_Bench_Layout_cold` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 3 | `lp_lean_x2dgtk_LeanGtk_Surface_rectBytes___lam__0 ← lp_lean_x2dgtk_LeanGtk_Surface_rectBytes___lam__0___boxed ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__0 ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__1___boxed` |
| Other | 2 | `lp_lean_x2dgtk_LeanGtk_Image_genByte ← lp_lean_x2dgtk_LeanGtk_Image_genByte___boxed ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__0 ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__1___boxed` |
| Other | 2 | `lp_lean_x2dgtk_LeanGtk_Rgba_chan ← lp_lean_x2dgtk_LeanGtk_Image_genByte ← lp_lean_x2dgtk_LeanGtk_Image_genByte___boxed ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__0 ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Other | 2 | `lean_apply_2 ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Surface_mapRegion___lam__1___boxed ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Other | 2 | `lean_apply_2 ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__1___boxed ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Surface_rectBytes` |
| Other | 1 | `lean_apply_2 ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__1___boxed ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Image_ofFn` |
| Other | 1 | `lean_byte_array_push ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__1___boxed ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Image_ofFn` |
| Other | 1 | `lean_apply_2 ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Surface_mapRegion___lam__1___boxed ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Surface_mapRegion` |
| Wait | 28 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |
| Wait | 28 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |

#### S2

`gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args .lake/build/bin/bench S2 20`

53 stops, 159 thread observations, 106 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 53 | 53 | 0 | `__syscall_cancel_arch` (53) |
| 2 | 53 | 53 | 0 | `__syscall_cancel_arch` (53) |
| 3 | 53 | 0 | 53 | `lean_apply_1` (15) |

| Inclusive hits outside waits | Function |
|---:|---|
| 53 | `lp_lean_x2dgtk_LeanGtk_Presentation_present___redArg` |
| 52 | `lp_lean_x2dgtk_LeanGtk_Runtime_render___redArg` |
| 50 | `lean::lthread::imp::_main(void*)` |
| 50 | `lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| 50 | `lp_lean_x2dgtk_LeanGtk_Runtime_publish___redArg` |
| 50 | `lp_lean_x2dgtk_LeanGtk_Runtime_stepWith___redArg` |
| 50 | `lp_lean_x2dgtk___private_Tests_Bench_Layout_0__Tests_Bench_Layout_scroll` |
| 50 | `start_thread` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 9 | `lean_apply_1 ← lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk___private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_clipped___lam__0 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1` |
| Other | 3 | `l_id___boxed ← lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk___private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_clipped___lam__0 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1` |
| Other | 3 | `lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk___private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_clipped___lam__0 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1 ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel` |
| Other | 3 | `lean_apply_2 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1 ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Other | 2 | `lean_apply_1 ← lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk_LeanGtk_Mask_get ← lp_lean_x2dgtk___private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_blend ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1` |
| Other | 2 | `lp_lean_x2dgtk_LeanGtk_Mask_get ← lp_lean_x2dgtk___private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_blend ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1` |
| Other | 2 | `l_Int_toNat ← lp_lean_x2dgtk_LeanGtk_Surface_chanAt ← lp_lean_x2dgtk_LeanGtk_Surface_get ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Other | 2 | `lean_apply_1 ← lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk___private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_clipped___lam__0 ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Wait | 53 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |
| Wait | 53 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |

#### S3

`gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args .lake/build/bin/bench S3 1`

145 stops, 435 thread observations, 290 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 145 | 145 | 0 | `__syscall_cancel_arch` (145) |
| 2 | 145 | 145 | 0 | `__syscall_cancel_arch` (145) |
| 3 | 145 | 0 | 145 | `__GI___libc_free` (16) |

| Inclusive hits outside waits | Function |
|---:|---|
| 145 | `lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| 142 | `lp_lean_x2dgtk___private_Tests_Bench_Images_0__Tests_Bench_Images_indexed` |
| 141 | `lp_lean_x2dgtk_LeanGtk_Presentation_present___redArg` |
| 141 | `lp_lean_x2dgtk_LeanGtk_Runtime_publish___redArg` |
| 141 | `lp_lean_x2dgtk_LeanGtk_Runtime_render___redArg` |
| 141 | `lp_lean_x2dgtk_LeanGtk_Runtime_stepWith___redArg` |
| 137 | `lp_lean_x2dgtk_LeanGtk_Surface_mapPixel` |
| 137 | `lp_lean_x2dgtk_LeanGtk_Surface_mapRegion` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 6 | `__GI___libc_realloc ← __gmp_default_reallocate ← __gmpz_realloc ← __gmpz_add ← lean::mpz::mpz(unsigned long)` |
| Other | 4 | `__gmpz_clear ← lean::mpz::~mpz() ← lean_nat_gcd ← l_Rat_mul ← lp_lean_x2dgtk_LeanGtk_Aff_inv` |
| Other | 4 | `__GI___libc_malloc ← __gmp_default_allocate ← __gmpz_init_set_ui ← lean::mpz::mpz(unsigned long) ← lean_nat_gcd` |
| Other | 4 | `__gmpz_realloc ← __gmpz_add ← lean::mpz::mpz(unsigned long) ← lean_nat_gcd ← l_Rat_add` |
| Other | 4 | `tcache_get_n ← tcache_get ← tcache_try_malloc ← __GI___libc_malloc ← __gmp_default_allocate` |
| Other | 3 | `lp_lean_x2dgtk_LeanGtk_Surface_off ← lp_lean_x2dgtk_LeanGtk_Surface_chanAt ← lp_lean_x2dgtk_LeanGtk_Surface_get ← lp_lean_x2dgtk_LeanGtk_Image_scaleNearest___lam__0 ← lp_lean_x2dgtk_LeanGtk_Image_scaleNearest___lam__0___boxed` |
| Other | 3 | `__GI___libc_free ← lean::mpz::~mpz() ← lean_nat_gcd ← l_Rat_mul ← lp_lean_x2dgtk_LeanGtk_Aff_mul` |
| Other | 3 | `__GI___libc_free ← lean::mpz::~mpz() ← lean::mpz::mpz(unsigned long) ← lean_nat_gcd ← l_Rat_mul` |
| Wait | 145 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |
| Wait | 145 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |

#### S4

`gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args .lake/build/bin/bench S4 1`

503 stops, 1509 thread observations, 1006 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 503 | 503 | 0 | `__syscall_cancel_arch` (503) |
| 2 | 503 | 503 | 0 | `__syscall_cancel_arch` (503) |
| 3 | 503 | 0 | 503 | `__GI___libc_free` (61) |

| Inclusive hits outside waits | Function |
|---:|---|
| 502 | `lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| 500 | `lp_lean_x2dgtk_LeanGtk_Presentation_present___redArg` |
| 500 | `lp_lean_x2dgtk_LeanGtk_Runtime_publish___redArg` |
| 500 | `lp_lean_x2dgtk_LeanGtk_Runtime_render___redArg` |
| 500 | `lp_lean_x2dgtk_LeanGtk_Runtime_stepWith___redArg` |
| 496 | `lp_lean_x2dgtk___private_Tests_Bench_Images_0__Tests_Bench_Images_scrolling` |
| 494 | `lp_lean_x2dgtk_LeanGtk_Surface_mapRegion` |
| 494 | `lp_lean_x2dgtk_LeanGtk_Surface_mapRegion___lam__1___boxed` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 26 | `__GI___libc_malloc ← __gmp_default_allocate ← __gmpz_init_set_ui ← lean::mpz::mpz(unsigned long) ← lean_nat_gcd` |
| Other | 21 | `__GI___libc_free ← lean::mpz::~mpz() ← lean::mpz::mpz(unsigned long) ← lean_nat_gcd ← l_Rat_mul` |
| Other | 20 | `__gmpn_gcd_11 ← __gmpn_gcd_1 ← __gmpz_gcd ← lean_nat_gcd ← l_Rat_mul` |
| Other | 19 | `__GI___libc_realloc ← __gmp_default_reallocate ← __gmpz_realloc ← __gmpz_add ← lean::mpz::mpz(unsigned long)` |
| Other | 16 | `tcache_free ← _int_free ← __GI___libc_free ← lean::mpz::~mpz() ← lean_nat_gcd` |
| Other | 11 | `__gmpz_init_set_ui ← lean::mpz::mpz(unsigned long) ← lean_nat_gcd ← l_Rat_mul ← lp_lean_x2dgtk_LeanGtk_Aff_inv` |
| Other | 10 | `tcache_get_n ← tcache_get ← tcache_try_malloc ← __GI___libc_malloc ← __gmp_default_allocate` |
| Other | 9 | `tcache_free ← _int_free ← __GI___libc_free ← lean::mpz::~mpz() ← lean::mpz::mpz(unsigned long)` |
| Wait | 503 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |
| Wait | 503 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |

#### S5

`gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args .lake/build/bin/bench S5 20`

41 stops, 123 thread observations, 82 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 41 | 41 | 0 | `__syscall_cancel_arch` (41) |
| 2 | 41 | 41 | 0 | `__syscall_cancel_arch` (41) |
| 3 | 41 | 0 | 41 | `lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_octet` (11) |

| Inclusive hits outside waits | Function |
|---:|---|
| 41 | `lp_lean_x2dgtk_LeanGtk_Runtime_stepWith___redArg` |
| 40 | `_lean_main` |
| 40 | `lp_lean_x2dgtk___private_Tests_Bench_Motion_0__Tests_Bench_Motion_typing` |
| 39 | `std::__1::__function::__func<lean_run_main::$_0, void ()>::operator()[abi:nqe230101]()` |
| 38 | `lp_lean_x2dgtk___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Tests_Bench_Motion_0__Tests_Bench_Motion_typing_spec__0___redArg` |
| 36 | `lean::lthread::imp::_main(void*)` |
| 31 | `start_thread` |
| 26 | `thread_start` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 5 | `lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_octet ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_start ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_upperBound ← lp_lean_x2dgtk_LeanGtk_Unicode_RangeTable_lookup ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Grapheme_0__LeanGtk_Grapheme_step` |
| Other | 3 | `lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_octet ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_start ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_upperBound ← lp_lean_x2dgtk_LeanGtk_Unicode_RangeTable_lookup ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_LineBreak_0__LeanGtk_Unicode_LineBreak_classOf` |
| Other | 3 | `lp_lean_x2dgtk_LeanGtk_Sfnt_group12Find ← lp_lean_x2dgtk___private_LeanGtk_Text_Font_Cmap_0__LeanGtk_Sfnt_CmapRecord_lookup ← lp_lean_x2dgtk_LeanGtk_Sfnt_Cmap_lookupIn ← lp_lean_x2dgtk_LeanGtk_Sfnt_Cmap_glyphOfUnicode ← lp_lean_x2dgtk_LeanGtk_Fallback_lookup` |
| Other | 2 | `lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_octet ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_start ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_upperBound ← lp_lean_x2dgtk_LeanGtk_Unicode_RangeTable_lookup ← lp_lean_x2dgtk_LeanGtk_LineBreak_mandatory___redArg` |
| Other | 2 | `lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_upperBound ← lp_lean_x2dgtk_LeanGtk_Unicode_RangeTable_lookup ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_LineBreak_0__LeanGtk_Unicode_LineBreak_classOf ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_LineBreak_0__LeanGtk_Unicode_LineBreak_step ← lp_lean_x2dgtk_WellFounded_opaqueFix_u2083___at___00LeanGtk_Unicode_LineBreak_boundaries_spec__0___redArg` |
| Other | 2 | `lean_alloc_small_object_core ← lp_lean_x2dgtk_LeanGtk_Sfnt_u32At ← lp_lean_x2dgtk_LeanGtk_Sfnt_group12Find ← lp_lean_x2dgtk___private_LeanGtk_Text_Font_Cmap_0__LeanGtk_Sfnt_CmapRecord_lookup ← lp_lean_x2dgtk_LeanGtk_Sfnt_Cmap_lookupIn` |
| Other | 2 | `l_List_reverseAux___redArg ← lp_lean_x2dgtk_LeanGtk_ShapedCluster_text___boxed ← lp_lean_x2dgtk_List_mapTR_loop___at___00LeanGtk_LineBreak_marked_spec__0___redArg ← lp_lean_x2dgtk_LeanGtk_LineBreak_marked___redArg ← lp_lean_x2dgtk_LeanGtk_LineBreak_segmentsBy___redArg` |
| Other | 1 | `lean_free_object ← lp_lean_x2dgtk_LeanGtk_Sfnt_group12Find ← lp_lean_x2dgtk___private_LeanGtk_Text_Font_Cmap_0__LeanGtk_Sfnt_CmapRecord_lookup ← lp_lean_x2dgtk_LeanGtk_Sfnt_Cmap_lookupIn ← lp_lean_x2dgtk_LeanGtk_Sfnt_Cmap_glyphOfUnicode` |
| Wait | 41 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |
| Wait | 41 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |

#### S6

`gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args .lake/build/bin/bench S6 200`

36 stops, 108 thread observations, 72 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 36 | 36 | 0 | `__syscall_cancel_arch` (36) |
| 2 | 36 | 36 | 0 | `__syscall_cancel_arch` (36) |
| 3 | 36 | 0 | 36 | `lean_apply_2` (6) |

| Inclusive hits outside waits | Function |
|---:|---|
| 35 | `lp_lean_x2dgtk_LeanGtk_Runtime_publish___redArg` |
| 35 | `lp_lean_x2dgtk_LeanGtk_Runtime_render___redArg` |
| 33 | `lp_lean_x2dgtk_LeanGtk_Runtime_stepWith___redArg` |
| 32 | `lp_lean_x2dgtk_LeanGtk_Presentation_present___redArg` |
| 32 | `lp_lean_x2dgtk___private_Tests_Bench_Motion_0__Tests_Bench_Motion_animate` |
| 32 | `lp_lean_x2dgtk___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Tests_Bench_Motion_0__Tests_Bench_Motion_animate_spec__0___redArg` |
| 31 | `_lean_main` |
| 30 | `std::__1::__function::__func<lean_run_main::$_0, void ()>::operator()[abi:nqe230101]()` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 6 | `lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk___private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_clipped___lam__0 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1 ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Other | 5 | `lean_apply_2 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1 ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Surface_mapRegion___lam__1___boxed` |
| Other | 4 | `lean_apply_1 ← lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk___private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_clipped___lam__0 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1 ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel` |
| Other | 2 | `l_Int_toNat ← lp_lean_x2dgtk_LeanGtk_Surface_chanAt ← lp_lean_x2dgtk_LeanGtk_Surface_get ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Other | 1 | `__GI___libc_malloc ← __gmp_default_allocate ← __gmpz_realloc ← __gmpz_gcd ← lean_nat_gcd` |
| Other | 1 | `__GI___libc_free ← lean::mpz::~mpz() ← lean::mpz::mpz(unsigned long) ← lean_nat_gcd ← l_Rat_add` |
| Other | 1 | `realloc@plt ← __gmp_default_reallocate ← __gmpz_realloc ← __gmpz_add ← lean::mpz::mpz(unsigned long)` |
| Other | 1 | `mi_free ← lean_dec_ref_cold ← lp_lean_x2dgtk_LeanGtk_WindowAnimation_State_samples___redArg ← lp_lean_x2dgtk___private_LeanGtk_Tree_Presentation_0__LeanGtk_LaidOut_localSample___redArg ← lp_lean_x2dgtk___private_LeanGtk_Tree_Presentation_0__LeanGtk_LaidOut_project___redArg` |
| Wait | 36 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |
| Wait | 36 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |

#### S7

`gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args .lake/build/bin/bench S7 2`

16 stops, 48 thread observations, 32 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 16 | 16 | 0 | `__syscall_cancel_arch` (16) |
| 2 | 16 | 16 | 0 | `__syscall_cancel_arch` (16) |
| 3 | 16 | 0 | 16 | `lean_apply_2` (5) |

| Inclusive hits outside waits | Function |
|---:|---|
| 16 | `lp_lean_x2dgtk_LeanGtk_Runtime_publish___redArg` |
| 16 | `lp_lean_x2dgtk_LeanGtk_Runtime_render___redArg` |
| 16 | `lp_lean_x2dgtk_LeanGtk_Runtime_stepWith___redArg` |
| 15 | `lean::lthread::imp::_main(void*)` |
| 15 | `lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| 15 | `lp_lean_x2dgtk_LeanGtk_Presentation_present___redArg` |
| 15 | `lp_lean_x2dgtk___private_Tests_Bench_Layout_0__Tests_Bench_Layout_resize` |
| 15 | `start_thread` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 2 | `lean_apply_2 ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Surface_mapRegion___lam__1___boxed ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Other | 2 | `lp_lean_x2dgtk_LeanGtk_Surface_rectBytes___lam__0 ← lp_lean_x2dgtk_LeanGtk_Surface_rectBytes___lam__0___boxed ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__0 ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__1___boxed` |
| Other | 1 | `lp_lean_x2dgtk_LeanGtk_Image_genByte___boxed ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__0 ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__1___boxed ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Other | 1 | `lean_apply_1 ← lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk___private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_clipped___lam__0 ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Other | 1 | `l_Int_toNat ← lp_lean_x2dgtk_LeanGtk_Surface_set ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Surface_mapRegion___lam__1___boxed` |
| Other | 1 | `lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk_LeanGtk_GRegion_instDecidableContains___redArg___lam__0___boxed ← l_List_decidableBEx___redArg ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Other | 1 | `__gmpz_init_set_ui ← lean::mpz::mpz(unsigned long) ← lean_nat_gcd ← l_Rat_mul ← lp_lean_x2dgtk_LeanGtk_ShapedGlyph_placement___redArg` |
| Other | 1 | `lean_apply_2 ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__0 ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__1___boxed ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Wait | 16 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |
| Wait | 16 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |

#### S8

`scripts/with-xvfb.sh gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args .lake/build/bin/bench S8`

157 stops, 471 thread observations, 469 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 157 | 157 | 0 | `__syscall_cancel_arch` (157) |
| 2 | 157 | 157 | 0 | `__syscall_cancel_arch` (157) |
| 3 | 157 | 155 | 2 | `__syscall_cancel_arch` (155) |

| Inclusive hits outside waits | Function |
|---:|---|
| 2 | `lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| 2 | `lp_lean_x2dgtk_LeanGtk_Presentation_present___redArg` |
| 2 | `lp_lean_x2dgtk_LeanGtk_Runtime_publishWindow___redArg` |
| 2 | `lp_lean_x2dgtk_LeanGtk_Runtime_publish___redArg` |
| 2 | `lp_lean_x2dgtk_LeanGtk_Runtime_render___redArg` |
| 2 | `lp_lean_x2dgtk_LeanGtk_Surface_mapPixel` |
| 2 | `lp_lean_x2dgtk_LeanGtk_Surface_mapRegion` |
| 2 | `lp_lean_x2dgtk_LeanGtk_Surface_mapRegion___lam__1___boxed` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 1 | `lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk_LeanGtk_Mask_get ← lp_lean_x2dgtk___private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_blend ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__3 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1` |
| Other | 1 | `lp_lean_x2dgtk_LeanGtk_Surface_instDecidableInB ← lp_lean_x2dgtk_LeanGtk_Surface_chanAt ← lp_lean_x2dgtk_LeanGtk_Surface_get ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Wait | 157 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |
| Wait | 157 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |
| Wait | 155 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI___poll ← lgtk_poll` |
