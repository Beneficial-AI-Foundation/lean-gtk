### All-thread stack sampling

Collected 2026-12-21T18:12:32.184287+00:00 at `731e8805fbd2676626039494a19014ed322d3abc` on `Linux-7.0.14-sailor.8-arm64-16k-aarch64-with-glibc2.41` with `GNU gdb (Debian 16.3-1) 16.3`.

`scripts/profile.sh --reference .lake/build/bin/bench --candidate /tmp/gtk96-image/.lake/build/bin/bench --out .lake/profile96.md`

GDB pauses every thread after 50 ms of requested run time per stop. The depth limit is 24. The top 8 entries per ranking are shown. Sampling spans process startup, setup, warm-up and measured work through exit. Debugger pauses invalidate frame timings.

One observation is one thread at one stop. Wait stacks contain a recognized futex, condition, join, sleep, poll or select symbol. This heuristic cannot measure CPU use. Inclusive counts credit each distinct function once per other stack. Stack rankings group the first five frames starting at the leaf.

### Reference arm

`.lake/build/bin/bench` SHA-256 `7b6f493b6fdd0280dd3fe9843aa0cf2c9690a541b8a5bde3580571460e8a69a6`

#### S1

`gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args .lake/build/bin/bench S1 1`

4 stops, 12 thread observations, 8 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 4 | 4 | 0 | `__syscall_cancel_arch` (4) |
| 2 | 4 | 4 | 0 | `__syscall_cancel_arch` (4) |
| 3 | 4 | 0 | 4 | `lean_apply_2` (1) |

| Inclusive hits outside waits | Function |
|---:|---|
| 4 | `lean::lthread::imp::_main(void*)` |
| 4 | `lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| 4 | `lp_lean_x2dgtk_LeanGtk_Presentation_present___redArg` |
| 4 | `lp_lean_x2dgtk_LeanGtk_Runtime_publish___redArg` |
| 4 | `lp_lean_x2dgtk_LeanGtk_Runtime_render___redArg` |
| 4 | `lp_lean_x2dgtk_LeanGtk_Runtime_stepWith___redArg` |
| 4 | `lp_lean_x2dgtk___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Tests_Bench_Layout_0__Tests_Bench_Layout_cold_spec__0___redArg` |
| 4 | `lp_lean_x2dgtk___private_Tests_Bench_Layout_0__Tests_Bench_Layout_cold` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 1 | `lean_apply_2 ← lp_lean_x2dgtk_LeanGtk_Image_genByte ← lp_lean_x2dgtk_LeanGtk_Image_genByte___boxed ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__0 ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Other | 1 | `lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk___private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_clipped___lam__0 ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Surface_mapRegion___lam__1___boxed` |
| Other | 1 | `lean_apply_1 ← lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk_LeanGtk_GRegion_instDecidableContains___redArg___lam__0___boxed ← l_List_decidableBEx___redArg ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel` |
| Other | 1 | `lp_lean_x2dgtk_LeanGtk_PixelFormat_src ← lp_lean_x2dgtk_LeanGtk_Surface_rectBytes___lam__0 ← lp_lean_x2dgtk_LeanGtk_Surface_rectBytes___lam__0___boxed ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__0 ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Wait | 4 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |
| Wait | 4 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |

#### S1.4k

`gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args .lake/build/bin/bench S1.4k 1`

28 stops, 84 thread observations, 56 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 28 | 28 | 0 | `__syscall_cancel_arch` (28) |
| 2 | 28 | 28 | 0 | `__syscall_cancel_arch` (28) |
| 3 | 28 | 0 | 28 | `lean_apply_2` (7) |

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
| Other | 3 | `lean_apply_2 ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__0 ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__1___boxed ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Other | 3 | `lean_apply_1 ← lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk_LeanGtk_GRegion_instDecidableContains___redArg___lam__0___boxed ← l_List_decidableBEx___redArg ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel` |
| Other | 3 | `lp_lean_x2dgtk___private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_clipped___lam__0 ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Surface_mapRegion___lam__1___boxed ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Other | 3 | `lean_apply_2 ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__1___boxed ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Surface_rectBytes` |
| Other | 2 | `lp_lean_x2dgtk_LeanGtk_Presentation_fresh___lam__0___boxed ← lp_lean_x2dgtk_LeanGtk_Image_genByte ← lp_lean_x2dgtk_LeanGtk_Image_genByte___boxed ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__0 ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Other | 2 | `lp_lean_x2dgtk_LeanGtk_Surface_instDecidableInB ← lp_lean_x2dgtk_LeanGtk_Surface_set ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Surface_mapRegion___lam__1___boxed` |
| Other | 2 | `lp_lean_x2dgtk_LeanGtk_Surface_chanAt ← lp_lean_x2dgtk_LeanGtk_Surface_get ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Surface_mapRegion___lam__1___boxed` |
| Other | 1 | `lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__1___boxed ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Image_ofFn ← lp_lean_x2dgtk___private_LeanGtk_App_Frame_0__LeanGtk_Presentation_fullRaster` |
| Wait | 28 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |
| Wait | 28 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |

#### S2

`gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args .lake/build/bin/bench S2 20`

51 stops, 153 thread observations, 102 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 51 | 51 | 0 | `__syscall_cancel_arch` (51) |
| 2 | 51 | 51 | 0 | `__syscall_cancel_arch` (51) |
| 3 | 51 | 0 | 51 | `lean_apply_1` (20) |

| Inclusive hits outside waits | Function |
|---:|---|
| 51 | `lp_lean_x2dgtk_LeanGtk_Presentation_present___redArg` |
| 51 | `lp_lean_x2dgtk_LeanGtk_Runtime_render___redArg` |
| 50 | `lp_lean_x2dgtk_LeanGtk_Runtime_publish___redArg` |
| 49 | `lean::lthread::imp::_main(void*)` |
| 49 | `lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| 49 | `lp_lean_x2dgtk_LeanGtk_Runtime_stepWith___redArg` |
| 49 | `lp_lean_x2dgtk___private_Tests_Bench_Layout_0__Tests_Bench_Layout_scroll` |
| 49 | `start_thread` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 14 | `lean_apply_1 ← lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk___private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_clipped___lam__0 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1` |
| Other | 6 | `lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk___private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_clipped___lam__0 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1 ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel` |
| Other | 2 | `lean_dec_ref_cold ← lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk___private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_clipped___lam__0 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1` |
| Other | 2 | `lean_apply_1 ← l_List_decidableBEx___redArg ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Surface_mapRegion___lam__1___boxed` |
| Other | 2 | `lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1 ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Surface_mapRegion___lam__1___boxed` |
| Other | 2 | `l_id___boxed ← lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk___private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_clipped___lam__0 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1 ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel` |
| Other | 2 | `lean_apply_1 ← lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk___private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_clipped___lam__0 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1 ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel` |
| Other | 1 | `lp_lean_x2dgtk_LeanGtk_Surface_instDecidableInB ← lp_lean_x2dgtk_LeanGtk_Surface_set ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Surface_mapRegion___lam__1___boxed` |
| Wait | 51 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |
| Wait | 51 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |

#### S3

`gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args .lake/build/bin/bench S3 1`

140 stops, 420 thread observations, 280 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 140 | 140 | 0 | `__syscall_cancel_arch` (140) |
| 2 | 140 | 140 | 0 | `__syscall_cancel_arch` (140) |
| 3 | 140 | 0 | 140 | `__GI___libc_free` (19) |

| Inclusive hits outside waits | Function |
|---:|---|
| 140 | `lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| 139 | `lp_lean_x2dgtk___private_Tests_Bench_Images_0__Tests_Bench_Images_indexed` |
| 136 | `lp_lean_x2dgtk_LeanGtk_Presentation_present___redArg` |
| 136 | `lp_lean_x2dgtk_LeanGtk_Runtime_publish___redArg` |
| 136 | `lp_lean_x2dgtk_LeanGtk_Runtime_render___redArg` |
| 136 | `lp_lean_x2dgtk_LeanGtk_Runtime_stepWith___redArg` |
| 136 | `lp_lean_x2dgtk_LeanGtk_Surface_mapRegion` |
| 136 | `lp_lean_x2dgtk_LeanGtk_Surface_mapRegion___lam__1___boxed` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 12 | `__GI___libc_malloc ← __gmp_default_allocate ← __gmpz_init_set_ui ← lean::mpz::mpz(unsigned long) ← lean_nat_gcd` |
| Other | 7 | `tcache_free ← _int_free ← __GI___libc_free ← lean::mpz::~mpz() ← lean_nat_gcd` |
| Other | 6 | `tcache_get_n ← tcache_get ← tcache_try_malloc ← __GI___libc_malloc ← __gmp_default_allocate` |
| Other | 5 | `__gmpz_realloc ← __gmpz_add ← lean::mpz::mpz(unsigned long) ← lean_nat_gcd ← l_Rat_mul` |
| Other | 5 | `__GI___libc_free ← lean::mpz::~mpz() ← lean::mpz::mpz(unsigned long) ← lean_nat_gcd ← l_Rat_mul` |
| Other | 4 | `__gmpn_gcd_11 ← __gmpn_gcd_1 ← __gmpz_gcd ← lean_nat_gcd ← l_Rat_mul` |
| Other | 4 | `tcache_free ← _int_free ← __GI___libc_free ← lean::mpz::~mpz() ← lean::mpz::mpz(unsigned long)` |
| Other | 4 | `__gmp_default_allocate ← __gmpz_init_set_ui ← lean::mpz::mpz(unsigned long) ← lean_nat_gcd ← l_Rat_mul` |
| Wait | 140 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |
| Wait | 140 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |

#### S4

`gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args .lake/build/bin/bench S4 1`

482 stops, 1446 thread observations, 964 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 482 | 482 | 0 | `__syscall_cancel_arch` (482) |
| 2 | 482 | 482 | 0 | `__syscall_cancel_arch` (482) |
| 3 | 482 | 0 | 482 | `__GI___libc_free` (70) |

| Inclusive hits outside waits | Function |
|---:|---|
| 482 | `lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| 480 | `lp_lean_x2dgtk_LeanGtk_Presentation_present___redArg` |
| 480 | `lp_lean_x2dgtk_LeanGtk_Runtime_publish___redArg` |
| 480 | `lp_lean_x2dgtk_LeanGtk_Runtime_render___redArg` |
| 479 | `lp_lean_x2dgtk_LeanGtk_Runtime_stepWith___redArg` |
| 473 | `lp_lean_x2dgtk_LeanGtk_Surface_mapPixel` |
| 473 | `lp_lean_x2dgtk_LeanGtk_Surface_mapRegion` |
| 473 | `lp_lean_x2dgtk_LeanGtk_Surface_mapRegion___lam__1___boxed` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 24 | `__GI___libc_free ← lean::mpz::~mpz() ← lean::mpz::mpz(unsigned long) ← lean_nat_gcd ← l_Rat_mul` |
| Other | 23 | `__gmpn_gcd_11 ← __gmpn_gcd_1 ← __gmpz_gcd ← lean_nat_gcd ← l_Rat_mul` |
| Other | 19 | `__GI___libc_realloc ← __gmp_default_reallocate ← __gmpz_realloc ← __gmpz_add ← lean::mpz::mpz(unsigned long)` |
| Other | 18 | `__GI___libc_malloc ← __gmp_default_allocate ← __gmpz_init_set_ui ← lean::mpz::mpz(unsigned long) ← lean_nat_gcd` |
| Other | 14 | `tcache_free ← _int_free ← __GI___libc_free ← lean::mpz::~mpz() ← lean::mpz::mpz(unsigned long)` |
| Other | 13 | `__gmpz_init_set_ui ← lean::mpz::mpz(unsigned long) ← lean_nat_gcd ← l_Rat_mul ← lp_lean_x2dgtk_LeanGtk_Aff_inv` |
| Other | 13 | `tcache_get_n ← tcache_get ← tcache_try_malloc ← __GI___libc_malloc ← __gmp_default_allocate` |
| Other | 12 | `tcache_free ← _int_free ← __GI___libc_free ← lean::mpz::~mpz() ← lean_nat_gcd` |
| Wait | 482 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |
| Wait | 482 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |

#### S5

`gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args .lake/build/bin/bench S5 20`

37 stops, 111 thread observations, 74 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 37 | 37 | 0 | `__syscall_cancel_arch` (37) |
| 2 | 37 | 37 | 0 | `__syscall_cancel_arch` (37) |
| 3 | 37 | 0 | 37 | `lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_octet` (9) |

| Inclusive hits outside waits | Function |
|---:|---|
| 37 | `lp_lean_x2dgtk_LeanGtk_Runtime_stepWith___redArg` |
| 37 | `lp_lean_x2dgtk___private_Tests_Bench_Motion_0__Tests_Bench_Motion_typing` |
| 36 | `_lean_main` |
| 36 | `std::__1::__function::__func<lean_run_main::$_0, void ()>::operator()[abi:nqe230101]()` |
| 35 | `lp_lean_x2dgtk___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Tests_Bench_Motion_0__Tests_Bench_Motion_typing_spec__0___redArg` |
| 33 | `lean::lthread::imp::_main(void*)` |
| 30 | `start_thread` |
| 27 | `thread_start` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 3 | `lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_octet ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_start ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_upperBound ← lp_lean_x2dgtk_LeanGtk_Unicode_RangeTable_lookup ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_LineBreak_0__LeanGtk_Unicode_LineBreak_classOf` |
| Other | 2 | `lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_octet ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_start ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_upperBound ← lp_lean_x2dgtk_LeanGtk_Unicode_RangeTable_lookup ← lp_lean_x2dgtk_LeanGtk_LineBreak_mandatory___redArg` |
| Other | 2 | `lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_start ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_upperBound ← lp_lean_x2dgtk_LeanGtk_Unicode_RangeTable_lookup ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Grapheme_0__LeanGtk_Grapheme_step ← lp_lean_x2dgtk_WellFounded_opaqueFix_u2083___at___00LeanGtk_Grapheme_clusters_spec__0___redArg` |
| Other | 2 | `lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_octet ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_start ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_upperBound ← lp_lean_x2dgtk_LeanGtk_Unicode_RangeTable_lookup ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Grapheme_0__LeanGtk_Grapheme_step` |
| Other | 1 | `lp_lean_x2dgtk_LeanGtk_Sfnt_group12Find ← lp_lean_x2dgtk___private_LeanGtk_Text_Font_Cmap_0__LeanGtk_Sfnt_CmapRecord_lookup ← lp_lean_x2dgtk_LeanGtk_Sfnt_Cmap_lookupIn ← lp_lean_x2dgtk_LeanGtk_Sfnt_Cmap_glyphOfUnicode ← lp_lean_x2dgtk_LeanGtk_Fallback_lookup` |
| Other | 1 | `lp_lean_x2dgtk_LeanGtk_Sfnt_u32At ← lp_lean_x2dgtk_LeanGtk_Sfnt_group12Find ← lp_lean_x2dgtk___private_LeanGtk_Text_Font_Cmap_0__LeanGtk_Sfnt_CmapRecord_lookup ← lp_lean_x2dgtk_LeanGtk_Sfnt_Cmap_lookupIn ← lp_lean_x2dgtk_LeanGtk_Sfnt_Cmap_glyphOfUnicode` |
| Other | 1 | `l_List_foldl___at___00Array_appendList_spec__0___redArg ← lp_lean_x2dgtk___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00__private_LeanGtk_Text_Paragraph_0__LeanGtk_Paragraph_wrap_spec__0 ← lp_lean_x2dgtk_List_mapTR_loop___at___00__private_LeanGtk_Text_Paragraph_0__LeanGtk_Paragraph_wrap_spec__1 ← lp_lean_x2dgtk___private_LeanGtk_Text_Paragraph_0__LeanGtk_Paragraph_wrap ← lp_lean_x2dgtk_LeanGtk_Paragraph_layout` |
| Other | 1 | `__gmpz_add ← lean::mpz::mpz(unsigned long) ← lean_nat_gcd ← l_Rat_add ← lp_lean_x2dgtk_LeanGtk_elevate` |
| Wait | 37 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |
| Wait | 37 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |

#### S6

`gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args .lake/build/bin/bench S6 200`

34 stops, 102 thread observations, 68 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 34 | 34 | 0 | `__syscall_cancel_arch` (34) |
| 2 | 34 | 34 | 0 | `__syscall_cancel_arch` (34) |
| 3 | 34 | 0 | 34 | `lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg` (5) |

| Inclusive hits outside waits | Function |
|---:|---|
| 34 | `lp_lean_x2dgtk_LeanGtk_Runtime_publish___redArg` |
| 34 | `lp_lean_x2dgtk_LeanGtk_Runtime_render___redArg` |
| 34 | `lp_lean_x2dgtk_LeanGtk_Runtime_stepWith___redArg` |
| 33 | `lp_lean_x2dgtk___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Tests_Bench_Motion_0__Tests_Bench_Motion_animate_spec__0___redArg` |
| 31 | `lp_lean_x2dgtk___private_Tests_Bench_Motion_0__Tests_Bench_Motion_animate` |
| 29 | `lp_lean_x2dgtk_LeanGtk_Presentation_present___redArg` |
| 28 | `_lean_main` |
| 28 | `std::__1::__function::__func<lean_run_main::$_0, void ()>::operator()[abi:nqe230101]()` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 4 | `lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk___private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_clipped___lam__0 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1 ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Other | 4 | `lean_apply_2 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1 ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Surface_mapRegion___lam__1___boxed` |
| Other | 3 | `lean_apply_1 ← lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk___private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_clipped___lam__0 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1 ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel` |
| Other | 1 | `lean::lean_del_core_other(lean_object*, unsigned char, lean_object*) ← lean_dec_ref_cold ← l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Subarray_mergeSort_spec__0___redArg ← l_Subarray_mergeSort___redArg ← lp_lean_x2dgtk_LeanGtk_Raster_sampleLoop` |
| Other | 1 | `lean_array_to_list_impl ← lp_lean_x2dgtk___private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_compile ← lp_lean_x2dgtk_LeanGtk_Runtime_Prepared_frame___redArg ← lp_lean_x2dgtk_LeanGtk_Runtime_render___redArg ← lp_lean_x2dgtk_LeanGtk_Runtime_publish___redArg` |
| Other | 1 | `__GI___libc_free ← lean::mpz::~mpz() ← lean_nat_gcd ← l_Rat_mul ← lp_lean_x2dgtk_LeanGtk_Aff_apply` |
| Other | 1 | `lp_lean_x2dgtk_LeanGtk_Surface_chanAt ← lp_lean_x2dgtk_LeanGtk_Surface_get ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Surface_mapRegion___lam__1___boxed` |
| Other | 1 | `l_Int_toNat ← lp_lean_x2dgtk_LeanGtk_Surface_chanAt ← lp_lean_x2dgtk_LeanGtk_Surface_get ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Wait | 34 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |
| Wait | 34 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |

#### S7

`gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args .lake/build/bin/bench S7 2`

16 stops, 48 thread observations, 32 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 16 | 16 | 0 | `__syscall_cancel_arch` (16) |
| 2 | 16 | 16 | 0 | `__syscall_cancel_arch` (16) |
| 3 | 16 | 0 | 16 | `lean_apply_2` (2) |

| Inclusive hits outside waits | Function |
|---:|---|
| 16 | `lp_lean_x2dgtk_LeanGtk_Presentation_present___redArg` |
| 16 | `lp_lean_x2dgtk_LeanGtk_Runtime_publish___redArg` |
| 16 | `lp_lean_x2dgtk_LeanGtk_Runtime_render___redArg` |
| 16 | `lp_lean_x2dgtk_LeanGtk_Runtime_stepWith___redArg` |
| 16 | `lp_lean_x2dgtk___private_Tests_Bench_Layout_0__Tests_Bench_Layout_resize` |
| 16 | `std::__1::__function::__func<lean_run_main::$_0, void ()>::operator()[abi:nqe230101]()` |
| 15 | `lean::lthread::imp::_main(void*)` |
| 15 | `lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 2 | `lp_lean_x2dgtk_LeanGtk_Surface_rectBytes___lam__0 ← lp_lean_x2dgtk_LeanGtk_Surface_rectBytes___lam__0___boxed ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__0 ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__1___boxed` |
| Other | 1 | `lean_apply_2 ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__1___boxed ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Image_ofFn` |
| Other | 1 | `lean_alloc_small_object_core ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Surface_mapRegion___lam__1___boxed ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Other | 1 | `lean_apply_1 ← lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk_LeanGtk_Mask_get ← lp_lean_x2dgtk___private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_blend ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1` |
| Other | 1 | `lean_apply_2 ← lp_lean_x2dgtk_LeanGtk_Image_genByte ← lp_lean_x2dgtk_LeanGtk_Image_genByte___boxed ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__0 ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Other | 1 | `lp_lean_x2dgtk_LeanGtk_Image_genByte ← lp_lean_x2dgtk_LeanGtk_Image_genByte___boxed ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__0 ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__1___boxed` |
| Other | 1 | `lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Surface_mapRegion___lam__1___boxed ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Surface_mapRegion ← lp_lean_x2dgtk_LeanGtk_Presentation_present___redArg` |
| Other | 1 | `lean_apply_1 ← lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk_LeanGtk_GRegion_instDecidableContains___redArg___lam__0___boxed ← l_List_decidableBEx___redArg ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel` |
| Wait | 16 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |
| Wait | 16 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |

#### S8

`scripts/with-xvfb.sh gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args .lake/build/bin/bench S8`

155 stops, 465 thread observations, 464 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 155 | 155 | 0 | `__syscall_cancel_arch` (155) |
| 2 | 155 | 155 | 0 | `__syscall_cancel_arch` (155) |
| 3 | 155 | 154 | 1 | `__syscall_cancel_arch` (154) |

| Inclusive hits outside waits | Function |
|---:|---|
| 1 | `lean_apply_2` |
| 1 | `lp_lean_x2dgtk_LeanGtk_Driver_Posix_withSocket___redArg` |
| 1 | `lp_lean_x2dgtk_LeanGtk_Driver_drive___redArg` |
| 1 | `lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| 1 | `lp_lean_x2dgtk_LeanGtk_Presentation_present___redArg` |
| 1 | `lp_lean_x2dgtk_LeanGtk_Runtime_publishWindow___redArg` |
| 1 | `lp_lean_x2dgtk_LeanGtk_Runtime_publish___redArg` |
| 1 | `lp_lean_x2dgtk_LeanGtk_Runtime_render___redArg` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 1 | `lean_apply_2 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1 ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel` |
| Wait | 155 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |
| Wait | 155 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |
| Wait | 154 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI___poll ← lgtk_poll` |

### Candidate arm

`/tmp/gtk96-image/.lake/build/bin/bench` SHA-256 `4b34aad858d877a447ce3541a09bdd2193b72e5b786bdf9aaf692cd8884b2dc4`

#### S1

`gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args /tmp/gtk96-image/.lake/build/bin/bench S1 1`

4 stops, 12 thread observations, 8 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 4 | 4 | 0 | `__syscall_cancel_arch` (4) |
| 2 | 4 | 4 | 0 | `__syscall_cancel_arch` (4) |
| 3 | 4 | 0 | 4 | `lean_apply_2` (2) |

| Inclusive hits outside waits | Function |
|---:|---|
| 4 | `lean::lthread::imp::_main(void*)` |
| 4 | `lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| 4 | `lp_lean_x2dgtk_LeanGtk_Presentation_present___redArg` |
| 4 | `lp_lean_x2dgtk_LeanGtk_Runtime_publish___redArg` |
| 4 | `lp_lean_x2dgtk_LeanGtk_Runtime_render___redArg` |
| 4 | `lp_lean_x2dgtk_LeanGtk_Runtime_stepWith___redArg` |
| 4 | `lp_lean_x2dgtk___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Tests_Bench_Layout_0__Tests_Bench_Layout_cold_spec__0___redArg` |
| 4 | `lp_lean_x2dgtk___private_Tests_Bench_Layout_0__Tests_Bench_Layout_cold` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 2 | `lean_apply_2 ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__0 ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__1___boxed ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Other | 1 | `mi_free ← lean_dec_ref_cold ← lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk___private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_clipped___lam__0 ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel` |
| Other | 1 | `lean_apply_1 ← l_List_decidableBEx___redArg ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Surface_mapRegion___lam__1___boxed` |
| Wait | 4 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |
| Wait | 4 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |

#### S1.4k

`gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args /tmp/gtk96-image/.lake/build/bin/bench S1.4k 1`

28 stops, 84 thread observations, 56 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 28 | 28 | 0 | `__syscall_cancel_arch` (28) |
| 2 | 28 | 28 | 0 | `__syscall_cancel_arch` (28) |
| 3 | 28 | 0 | 28 | `lean_apply_1` (5) |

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
| Other | 3 | `lean_apply_1 ← lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk_LeanGtk_GRegion_instDecidableContains___redArg___lam__0___boxed ← l_List_decidableBEx___redArg ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel` |
| Other | 3 | `lean_apply_2 ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__1___boxed ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Surface_rectBytes` |
| Other | 3 | `lp_lean_x2dgtk_LeanGtk_Surface_rectBytes___lam__0 ← lp_lean_x2dgtk_LeanGtk_Surface_rectBytes___lam__0___boxed ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__0 ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__1___boxed` |
| Other | 2 | `lp_lean_x2dgtk_LeanGtk_Surface_instDecidableInB ← lp_lean_x2dgtk_LeanGtk_Surface_chanAt ← lp_lean_x2dgtk_LeanGtk_Surface_get ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Other | 1 | `lean_apply_2 ← lp_lean_x2dgtk_LeanGtk_Image_genByte ← lp_lean_x2dgtk_LeanGtk_Image_genByte___boxed ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__0 ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Other | 1 | `lp_lean_x2dgtk_LeanGtk_Rgba_chan ← lp_lean_x2dgtk_LeanGtk_Image_genByte ← lp_lean_x2dgtk_LeanGtk_Image_genByte___boxed ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__0 ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Other | 1 | `lp_lean_x2dgtk_LeanGtk_Image_genByte___boxed ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__0 ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__1___boxed ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Other | 1 | `lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__1___boxed ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Image_ofFn ← lp_lean_x2dgtk___private_LeanGtk_App_Frame_0__LeanGtk_Presentation_fullRaster` |
| Wait | 28 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |
| Wait | 28 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |

#### S2

`gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args /tmp/gtk96-image/.lake/build/bin/bench S2 20`

52 stops, 156 thread observations, 104 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 52 | 52 | 0 | `__syscall_cancel_arch` (52) |
| 2 | 52 | 52 | 0 | `__syscall_cancel_arch` (52) |
| 3 | 52 | 0 | 52 | `lean_apply_1` (17) |

| Inclusive hits outside waits | Function |
|---:|---|
| 51 | `lean::lthread::imp::_main(void*)` |
| 51 | `lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| 51 | `lp_lean_x2dgtk_LeanGtk_Presentation_present___redArg` |
| 51 | `lp_lean_x2dgtk_LeanGtk_Runtime_publish___redArg` |
| 51 | `lp_lean_x2dgtk_LeanGtk_Runtime_render___redArg` |
| 51 | `lp_lean_x2dgtk_LeanGtk_Runtime_stepWith___redArg` |
| 51 | `lp_lean_x2dgtk___private_Tests_Bench_Layout_0__Tests_Bench_Layout_scroll` |
| 51 | `start_thread` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 11 | `lean_apply_1 ← lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk___private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_clipped___lam__0 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1` |
| Other | 4 | `lean_apply_2 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1 ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Other | 3 | `lean_dec_ref_cold ← lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk___private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_clipped___lam__0 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1` |
| Other | 2 | `lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1 ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Surface_mapRegion___lam__1___boxed` |
| Other | 2 | `lean_apply_1 ← lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk_LeanGtk_GRegion_instDecidableContains___redArg___lam__0___boxed ← l_List_decidableBEx___redArg ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel` |
| Other | 2 | `lean_apply_1 ← lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk_LeanGtk_Mask_get ← lp_lean_x2dgtk___private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_blend ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1` |
| Other | 2 | `lp_lean_x2dgtk_LeanGtk_Surface_chanAt ← lp_lean_x2dgtk_LeanGtk_Surface_get ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Surface_mapRegion___lam__1___boxed` |
| Other | 2 | `lean_dec_ref_cold ← lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk___private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_clipped___lam__0 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1 ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel` |
| Wait | 52 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |
| Wait | 52 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |

#### S3

`gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args /tmp/gtk96-image/.lake/build/bin/bench S3 1`

5 stops, 15 thread observations, 10 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 5 | 5 | 0 | `__syscall_cancel_arch` (5) |
| 2 | 5 | 5 | 0 | `__syscall_cancel_arch` (5) |
| 3 | 5 | 0 | 5 | `lp_lean_x2dgtk_LeanGtk_Surface_chanAt` (3) |

| Inclusive hits outside waits | Function |
|---:|---|
| 5 | `_lean_main` |
| 5 | `lean::lthread::imp::_main(void*)` |
| 5 | `lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| 5 | `lp_lean_x2dgtk___private_Tests_Bench_Images_0__Tests_Bench_Images_indexed` |
| 5 | `start_thread` |
| 5 | `std::__1::__function::__func<lean_run_main::$_0, void ()>::operator()[abi:nqe230101]()` |
| 5 | `thread_start` |
| 4 | `lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__0` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 3 | `lp_lean_x2dgtk_LeanGtk_Surface_chanAt ← lp_lean_x2dgtk_LeanGtk_Surface_get ← lp_lean_x2dgtk_LeanGtk_Image_scaleNearest___lam__0 ← lp_lean_x2dgtk_LeanGtk_Image_scaleNearest___lam__0___boxed ← lp_lean_x2dgtk_LeanGtk_Image_genByte` |
| Other | 1 | `l_Int_toNat ← lp_lean_x2dgtk_LeanGtk_Surface_chanAt ← lp_lean_x2dgtk_LeanGtk_Surface_get ← lp_lean_x2dgtk_LeanGtk_Image_scaleNearest___lam__0 ← lp_lean_x2dgtk_LeanGtk_Image_scaleNearest___lam__0___boxed` |
| Other | 1 | `lp_lean_x2dgtk_LeanGtk_Surface_off ← lp_lean_x2dgtk___private_LeanGtk_Graphics_Fast_Image_0__LeanGtk_Image_Fast_row___lam__0 ← lp_lean_x2dgtk___private_LeanGtk_Graphics_Fast_Image_0__LeanGtk_Image_Fast_row___lam__0___boxed ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk___private_LeanGtk_Graphics_Fast_Image_0__LeanGtk_Image_Fast_row` |
| Wait | 5 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |
| Wait | 5 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |

#### S4

`gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args /tmp/gtk96-image/.lake/build/bin/bench S4 1`

476 stops, 1428 thread observations, 952 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 476 | 476 | 0 | `__syscall_cancel_arch` (476) |
| 2 | 476 | 476 | 0 | `__syscall_cancel_arch` (476) |
| 3 | 476 | 0 | 476 | `__GI___libc_free` (49) |

| Inclusive hits outside waits | Function |
|---:|---|
| 475 | `lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| 473 | `lp_lean_x2dgtk_LeanGtk_Presentation_present___redArg` |
| 473 | `lp_lean_x2dgtk_LeanGtk_Runtime_publish___redArg` |
| 473 | `lp_lean_x2dgtk_LeanGtk_Runtime_render___redArg` |
| 472 | `lp_lean_x2dgtk_LeanGtk_Runtime_stepWith___redArg` |
| 467 | `lp_lean_x2dgtk___private_Tests_Bench_Images_0__Tests_Bench_Images_scrolling` |
| 466 | `lp_lean_x2dgtk_LeanGtk_Surface_mapRegion` |
| 466 | `lp_lean_x2dgtk_LeanGtk_Surface_mapRegion___lam__1___boxed` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 23 | `__gmpn_gcd_11 ← __gmpn_gcd_1 ← __gmpz_gcd ← lean_nat_gcd ← l_Rat_mul` |
| Other | 19 | `tcache_get_n ← tcache_get ← tcache_try_malloc ← __GI___libc_malloc ← __gmp_default_allocate` |
| Other | 17 | `__GI___libc_free ← lean::mpz::~mpz() ← lean::mpz::mpz(unsigned long) ← lean_nat_gcd ← l_Rat_mul` |
| Other | 16 | `__GI___libc_malloc ← __gmp_default_allocate ← __gmpz_init_set_ui ← lean::mpz::mpz(unsigned long) ← lean_nat_gcd` |
| Other | 15 | `__GI___libc_realloc ← __gmp_default_reallocate ← __gmpz_realloc ← __gmpz_add ← lean::mpz::mpz(unsigned long)` |
| Other | 13 | `tcache_free ← _int_free ← __GI___libc_free ← lean::mpz::~mpz() ← lean::mpz::mpz(unsigned long)` |
| Other | 13 | `tcache_free ← _int_free ← __GI___libc_free ← lean::mpz::~mpz() ← lean_nat_gcd` |
| Other | 11 | `__gmpz_add ← lean::mpz::mpz(unsigned long) ← lean_nat_gcd ← l_Rat_mul ← lp_lean_x2dgtk_LeanGtk_Aff_inv` |
| Wait | 476 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |
| Wait | 476 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |

#### S5

`gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args /tmp/gtk96-image/.lake/build/bin/bench S5 20`

39 stops, 117 thread observations, 78 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 39 | 39 | 0 | `__syscall_cancel_arch` (39) |
| 2 | 39 | 39 | 0 | `__syscall_cancel_arch` (39) |
| 3 | 39 | 0 | 39 | `lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_octet` (9) |

| Inclusive hits outside waits | Function |
|---:|---|
| 39 | `lp_lean_x2dgtk_LeanGtk_Runtime_stepWith___redArg` |
| 38 | `_lean_main` |
| 38 | `lp_lean_x2dgtk___private_Tests_Bench_Motion_0__Tests_Bench_Motion_typing` |
| 38 | `std::__1::__function::__func<lean_run_main::$_0, void ()>::operator()[abi:nqe230101]()` |
| 36 | `lean::lthread::imp::_main(void*)` |
| 36 | `lp_lean_x2dgtk___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Tests_Bench_Motion_0__Tests_Bench_Motion_typing_spec__0___redArg` |
| 33 | `start_thread` |
| 28 | `thread_start` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 4 | `lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_octet ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_start ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_upperBound ← lp_lean_x2dgtk_LeanGtk_Unicode_RangeTable_lookup ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Grapheme_0__LeanGtk_Grapheme_step` |
| Other | 4 | `lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_octet ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_start ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_upperBound ← lp_lean_x2dgtk_LeanGtk_Unicode_RangeTable_lookup ← lp_lean_x2dgtk_LeanGtk_Unicode_extendedPictographic` |
| Other | 3 | `lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_upperBound ← lp_lean_x2dgtk_LeanGtk_Unicode_RangeTable_lookup ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_LineBreak_0__LeanGtk_Unicode_LineBreak_classOf ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_LineBreak_0__LeanGtk_Unicode_LineBreak_step ← lp_lean_x2dgtk_WellFounded_opaqueFix_u2083___at___00LeanGtk_Unicode_LineBreak_boundaries_spec__0___redArg` |
| Other | 2 | `lp_lean_x2dgtk_LeanGtk_Sfnt_group12Find ← lp_lean_x2dgtk___private_LeanGtk_Text_Font_Cmap_0__LeanGtk_Sfnt_CmapRecord_lookup ← lp_lean_x2dgtk_LeanGtk_Sfnt_Cmap_lookupIn ← lp_lean_x2dgtk_LeanGtk_Sfnt_Cmap_glyphOfUnicode ← lp_lean_x2dgtk_LeanGtk_Fallback_lookup` |
| Other | 2 | `mi_free ← lean_dec_ref_cold ← lp_lean_x2dgtk_LeanGtk_Paragraph_caretAt ← lp_lean_x2dgtk___private_LeanGtk_Text_EditorLayout_0__LeanGtk_EditorLayout_flow ← lp_lean_x2dgtk___private_LeanGtk_App_Route_0__LeanGtk_Route_multilineInput___redArg` |
| Other | 2 | `lp_lean_x2dgtk_LeanGtk_Mask_bounds ← lp_lean_x2dgtk_LeanGtk_Mask_get ← lp_lean_x2dgtk___private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_blend ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__3 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1` |
| Other | 1 | `lp_lean_x2dgtk_LeanGtk_Sfnt_u32At ← lp_lean_x2dgtk_LeanGtk_Sfnt_group12Find ← lp_lean_x2dgtk___private_LeanGtk_Text_Font_Cmap_0__LeanGtk_Sfnt_CmapRecord_lookup ← lp_lean_x2dgtk_LeanGtk_Sfnt_Cmap_lookupIn ← lp_lean_x2dgtk_LeanGtk_Sfnt_Cmap_glyphOfUnicode` |
| Other | 1 | `lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_octet ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_start ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_upperBound ← lp_lean_x2dgtk_LeanGtk_Unicode_RangeTable_lookup ← lp_lean_x2dgtk_LeanGtk_LineBreak_mandatory___redArg` |
| Wait | 39 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |
| Wait | 39 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |

#### S6

`gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args /tmp/gtk96-image/.lake/build/bin/bench S6 200`

35 stops, 105 thread observations, 70 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 35 | 35 | 0 | `__syscall_cancel_arch` (35) |
| 2 | 35 | 35 | 0 | `__syscall_cancel_arch` (35) |
| 3 | 35 | 0 | 35 | `lean_apply_1` (9) |

| Inclusive hits outside waits | Function |
|---:|---|
| 34 | `lp_lean_x2dgtk_LeanGtk_Runtime_publish___redArg` |
| 34 | `lp_lean_x2dgtk_LeanGtk_Runtime_render___redArg` |
| 34 | `lp_lean_x2dgtk_LeanGtk_Runtime_stepWith___redArg` |
| 34 | `lp_lean_x2dgtk___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Tests_Bench_Motion_0__Tests_Bench_Motion_animate_spec__0___redArg` |
| 34 | `lp_lean_x2dgtk___private_Tests_Bench_Motion_0__Tests_Bench_Motion_animate` |
| 32 | `_lean_main` |
| 31 | `lp_lean_x2dgtk_LeanGtk_Presentation_present___redArg` |
| 30 | `std::__1::__function::__func<lean_run_main::$_0, void ()>::operator()[abi:nqe230101]()` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 9 | `lean_apply_1 ← lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk___private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_clipped___lam__0 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1 ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel` |
| Other | 8 | `lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk___private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_clipped___lam__0 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1 ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Other | 2 | `mi_free ← lean_dec_ref_cold ← lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk___private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_clipped___lam__0 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1` |
| Other | 1 | `__gmpz_init_set_ui ← lean::mpz::mpz(unsigned long) ← lean_nat_gcd ← l_Rat_mul ← lp_lean_x2dgtk_LeanGtk_Aff_apply` |
| Other | 1 | `__gmpn_gcd_1 ← __gmpz_gcd ← lean_nat_gcd ← l_Rat_add ← lp_lean_x2dgtk_LeanGtk_Aff_apply` |
| Other | 1 | `lp_lean_x2dgtk_LeanGtk_Raster_addSpan ← lp_lean_x2dgtk_LeanGtk_Raster_sweepStep ← lp_lean_x2dgtk___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00LeanGtk_Raster_sweep_spec__0 ← lp_lean_x2dgtk_LeanGtk_Raster_sweep ← lp_lean_x2dgtk_LeanGtk_Raster_sampleLoop` |
| Other | 1 | `__gmpz_init_set_ui ← lean::mpz::mpz(unsigned long) ← lean_nat_gcd ← l_Rat_mul ← lp_lean_x2dgtk_LeanGtk_Scale_edge` |
| Other | 1 | `lp_lean_x2dgtk___private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_clipped___lam__0 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1 ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Surface_mapRegion___lam__1___boxed` |
| Wait | 35 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |
| Wait | 35 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |

#### S7

`gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args /tmp/gtk96-image/.lake/build/bin/bench S7 2`

16 stops, 48 thread observations, 32 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 16 | 16 | 0 | `__syscall_cancel_arch` (16) |
| 2 | 16 | 16 | 0 | `__syscall_cancel_arch` (16) |
| 3 | 16 | 0 | 16 | `lean_apply_2` (4) |

| Inclusive hits outside waits | Function |
|---:|---|
| 15 | `lean::lthread::imp::_main(void*)` |
| 15 | `lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| 15 | `lp_lean_x2dgtk_LeanGtk_Presentation_present___redArg` |
| 15 | `lp_lean_x2dgtk_LeanGtk_Runtime_publish___redArg` |
| 15 | `lp_lean_x2dgtk_LeanGtk_Runtime_render___redArg` |
| 15 | `lp_lean_x2dgtk_LeanGtk_Runtime_stepWith___redArg` |
| 15 | `lp_lean_x2dgtk___private_Tests_Bench_Layout_0__Tests_Bench_Layout_resize` |
| 15 | `start_thread` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 1 | `lean_apply_2 ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__0 ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__1___boxed ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Other | 1 | `lean_alloc_small_object_core ← lp_lean_x2dgtk_LeanGtk_Surface_get ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Surface_mapRegion___lam__1___boxed` |
| Other | 1 | `lp_lean_x2dgtk_LeanGtk_GRegion_instDecidableContains___redArg___lam__0___boxed ← l_List_decidableBEx___redArg ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Surface_mapRegion___lam__1___boxed` |
| Other | 1 | `l_Int_toNat ← lp_lean_x2dgtk_LeanGtk_Surface_chanAt ← lp_lean_x2dgtk_LeanGtk_Surface_get ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Other | 1 | `__GI___libc_realloc ← __gmp_default_reallocate ← __gmpz_realloc ← __gmpz_add ← lean::mpz::mpz(unsigned long)` |
| Other | 1 | `lean_apply_2 ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__1___boxed ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Image_ofFn` |
| Other | 1 | `l_List_decidableBEx___redArg ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Surface_mapRegion___lam__1___boxed ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Other | 1 | `lean_apply_1 ← lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk___private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_clipped___lam__0 ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Wait | 16 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |
| Wait | 16 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |

#### S8

`scripts/with-xvfb.sh gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args /tmp/gtk96-image/.lake/build/bin/bench S8`

154 stops, 462 thread observations, 461 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 154 | 154 | 0 | `__syscall_cancel_arch` (154) |
| 2 | 154 | 154 | 0 | `__syscall_cancel_arch` (154) |
| 3 | 154 | 153 | 1 | `__syscall_cancel_arch` (153) |

| Inclusive hits outside waits | Function |
|---:|---|
| 1 | `l_List_decidableBEx___redArg` |
| 1 | `lean::lean_del_core_other(lean_object*, unsigned char, lean_object*)` |
| 1 | `lean_apply_2` |
| 1 | `lean_dec_ref_cold` |
| 1 | `lp_lean_x2dgtk_LeanGtk_Driver_Posix_withSocket___redArg` |
| 1 | `lp_lean_x2dgtk_LeanGtk_Driver_drive___redArg` |
| 1 | `lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| 1 | `lp_lean_x2dgtk_LeanGtk_Presentation_present___redArg` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 1 | `lean::lean_del_core_other(lean_object*, unsigned char, lean_object*) ← lean_dec_ref_cold ← l_List_decidableBEx___redArg ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Wait | 154 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |
| Wait | 154 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |
| Wait | 153 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI___poll ← lgtk_poll` |
