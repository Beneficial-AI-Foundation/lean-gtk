### All-thread stack sampling

Collected 2026-12-21T19:59:59.736676+00:00 at `14d0553e2cf63a2f7e594ace27e437f709372af4` on `Linux-7.0.14-sailor.8-arm64-16k-aarch64-with-glibc2.41` with `GNU gdb (Debian 16.3-1) 16.3`.

`scripts/profile.sh --reference .lake/build/bin/bench --candidate /tmp/gtk99-image/.lake/build/bin/bench --out .lake/profile99.md`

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
| 3 | 5 | 0 | 5 | `lean_apply_1` (2) |

| Inclusive hits outside waits | Function |
|---:|---|
| 5 | `lp_lean_x2dgtk_LeanGtk_Runtime_publish___redArg` |
| 5 | `lp_lean_x2dgtk_LeanGtk_Runtime_render___redArg` |
| 5 | `lp_lean_x2dgtk_LeanGtk_Runtime_stepWith___redArg` |
| 5 | `lp_lean_x2dgtk___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Tests_Bench_Layout_0__Tests_Bench_Layout_cold_spec__0___redArg` |
| 4 | `lean::lthread::imp::_main(void*)` |
| 4 | `lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| 4 | `lp_lean_x2dgtk_LeanGtk_Presentation_present___redArg` |
| 4 | `lp_lean_x2dgtk___private_Tests_Bench_Layout_0__Tests_Bench_Layout_cold` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 1 | `l_Rat_mul ← lp_lean_x2dgtk_LeanGtk_elevate ← lp_lean_x2dgtk_LeanGtk_Raster_PState_step ← lp_lean_x2dgtk_LeanGtk_Raster_DPath_ofPath ← lp_lean_x2dgtk_LeanGtk_Raster_flattenPath` |
| Other | 1 | `l_List_decidableBEx___redArg ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Surface_mapRegion___lam__1___boxed ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Other | 1 | `lean_apply_1 ← lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk___private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_clipped___lam__0 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1` |
| Other | 1 | `lean_apply_1 ← l_List_decidableBEx___redArg ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Surface_mapRegion___lam__1___boxed` |
| Other | 1 | `lp_lean_x2dgtk_LeanGtk_Surface_rectBytes___lam__0___boxed ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__0 ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__1___boxed ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Wait | 5 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |
| Wait | 5 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |

#### S1.4k

`gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args .lake/build/bin/bench S1.4k 1`

29 stops, 87 thread observations, 58 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 29 | 29 | 0 | `__syscall_cancel_arch` (29) |
| 2 | 29 | 29 | 0 | `__syscall_cancel_arch` (29) |
| 3 | 29 | 0 | 29 | `lean_apply_2` (8) |

| Inclusive hits outside waits | Function |
|---:|---|
| 29 | `lean::lthread::imp::_main(void*)` |
| 29 | `lp_lean_x2dgtk___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Tests_Bench_Layout_0__Tests_Bench_Layout_cold_spec__0___redArg` |
| 29 | `lp_lean_x2dgtk___private_Tests_Bench_Layout_0__Tests_Bench_Layout_cold` |
| 29 | `start_thread` |
| 29 | `std::__1::__function::__func<lean_run_main::$_0, void ()>::operator()[abi:nqe230101]()` |
| 28 | `lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| 28 | `lp_lean_x2dgtk_LeanGtk_Presentation_present___redArg` |
| 28 | `lp_lean_x2dgtk_LeanGtk_Runtime_publish___redArg` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 3 | `lean_apply_2 ← lp_lean_x2dgtk_LeanGtk_Image_genByte ← lp_lean_x2dgtk_LeanGtk_Image_genByte___boxed ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__0 ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Other | 3 | `lean_apply_2 ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__1___boxed ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Surface_rectBytes` |
| Other | 2 | `lean_apply_1 ← lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk___private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_clipped___lam__0 ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Other | 2 | `lp_lean_x2dgtk_LeanGtk_Surface_set ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Surface_mapRegion___lam__1___boxed ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Other | 2 | `lean::lean_del_core_other(lean_object*, unsigned char, lean_object*) ← lean_dec_ref_cold ← l_List_decidableBEx___redArg ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Other | 2 | `lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk_LeanGtk_GRegion_instDecidableContains___redArg___lam__0___boxed ← l_List_decidableBEx___redArg ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Other | 2 | `lp_lean_x2dgtk_LeanGtk_Surface_rectBytes___lam__0 ← lp_lean_x2dgtk_LeanGtk_Surface_rectBytes___lam__0___boxed ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__0 ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__1___boxed` |
| Other | 1 | `lp_lean_x2dgtk_LeanGtk_Rgba_chan ← lp_lean_x2dgtk_LeanGtk_Image_genByte ← lp_lean_x2dgtk_LeanGtk_Image_genByte___boxed ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__0 ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Wait | 29 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |
| Wait | 29 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |

#### S2

`gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args .lake/build/bin/bench S2 20`

52 stops, 156 thread observations, 104 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 52 | 52 | 0 | `__syscall_cancel_arch` (52) |
| 2 | 52 | 52 | 0 | `__syscall_cancel_arch` (52) |
| 3 | 52 | 0 | 52 | `lean_apply_1` (11) |

| Inclusive hits outside waits | Function |
|---:|---|
| 52 | `lp_lean_x2dgtk_LeanGtk_Presentation_present___redArg` |
| 52 | `lp_lean_x2dgtk_LeanGtk_Runtime_render___redArg` |
| 51 | `lp_lean_x2dgtk_LeanGtk_Runtime_publish___redArg` |
| 51 | `lp_lean_x2dgtk_LeanGtk_Runtime_stepWith___redArg` |
| 50 | `lean::lthread::imp::_main(void*)` |
| 50 | `lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| 50 | `lp_lean_x2dgtk___private_Tests_Bench_Layout_0__Tests_Bench_Layout_scroll` |
| 50 | `start_thread` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 7 | `lean_apply_1 ← lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk___private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_clipped___lam__0 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1` |
| Other | 5 | `lean_apply_2 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1 ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Other | 3 | `lean_dec_ref_cold ← lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk___private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_clipped___lam__0 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1` |
| Other | 3 | `lean_apply_1 ← lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk___private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_clipped___lam__0 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1 ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel` |
| Other | 3 | `lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk___private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_clipped___lam__0 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1 ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel` |
| Other | 2 | `lp_lean_x2dgtk_LeanGtk_div255 ← lp_lean_x2dgtk_LeanGtk_Rgba_premulChan ← lp_lean_x2dgtk_LeanGtk_Rgba_modulate ← lp_lean_x2dgtk___private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_blend ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1` |
| Other | 2 | `lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk_LeanGtk_Mask_get ← lp_lean_x2dgtk___private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_blend ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1` |
| Other | 2 | `mi_free ← lean_dec_ref_cold ← lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk___private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_clipped___lam__0 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1` |
| Wait | 52 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |
| Wait | 52 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |

#### S3

`gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args .lake/build/bin/bench S3 1`

142 stops, 426 thread observations, 284 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 142 | 142 | 0 | `__syscall_cancel_arch` (142) |
| 2 | 142 | 142 | 0 | `__syscall_cancel_arch` (142) |
| 3 | 142 | 0 | 142 | `__GI___libc_free` (16) |

| Inclusive hits outside waits | Function |
|---:|---|
| 142 | `lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| 140 | `lp_lean_x2dgtk___private_Tests_Bench_Images_0__Tests_Bench_Images_indexed` |
| 138 | `lp_lean_x2dgtk_LeanGtk_Presentation_present___redArg` |
| 138 | `lp_lean_x2dgtk_LeanGtk_Runtime_publish___redArg` |
| 138 | `lp_lean_x2dgtk_LeanGtk_Runtime_render___redArg` |
| 138 | `lp_lean_x2dgtk_LeanGtk_Runtime_stepWith___redArg` |
| 137 | `lp_lean_x2dgtk_LeanGtk_Surface_mapPixel` |
| 137 | `lp_lean_x2dgtk_LeanGtk_Surface_mapRegion` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 7 | `__GI___libc_realloc ← __gmp_default_reallocate ← __gmpz_realloc ← __gmpz_add ← lean::mpz::mpz(unsigned long)` |
| Other | 6 | `__GI___libc_malloc ← __gmp_default_allocate ← __gmpz_init_set_ui ← lean::mpz::mpz(unsigned long) ← lean_nat_gcd` |
| Other | 5 | `__gmp_default_allocate ← __gmpz_init_set_ui ← lean::mpz::mpz(unsigned long) ← lean_nat_gcd ← l_Rat_mul` |
| Other | 4 | `tcache_free ← _int_free ← __GI___libc_free ← lean::mpz::~mpz() ← lean_nat_gcd` |
| Other | 4 | `l_Rat_mul ← lp_lean_x2dgtk_LeanGtk_Aff_inv ← lp_lean_x2dgtk_LeanGtk_DisplayList_localPoint ← lp_lean_x2dgtk_LeanGtk_DisplayList_sampleImage ← lp_lean_x2dgtk_LeanGtk_DisplayList_eval` |
| Other | 3 | `l_Int_toNat ← lp_lean_x2dgtk_LeanGtk_Surface_chanAt ← lp_lean_x2dgtk_LeanGtk_Surface_get ← lp_lean_x2dgtk_LeanGtk_Image_scaleNearest___lam__0 ← lp_lean_x2dgtk_LeanGtk_Image_scaleNearest___lam__0___boxed` |
| Other | 3 | `__gmpz_add ← lean::mpz::mpz(unsigned long) ← lean_nat_gcd ← l_Rat_mul ← lp_lean_x2dgtk_LeanGtk_Aff_mul` |
| Other | 3 | `_int_free_check ← _int_free ← __GI___libc_free ← lean::mpz::~mpz() ← lean::mpz::mpz(unsigned long)` |
| Wait | 142 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |
| Wait | 142 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |

#### S4

`gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args .lake/build/bin/bench S4 1`

479 stops, 1437 thread observations, 958 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 479 | 479 | 0 | `__syscall_cancel_arch` (479) |
| 2 | 479 | 479 | 0 | `__syscall_cancel_arch` (479) |
| 3 | 479 | 0 | 479 | `__GI___libc_free` (55) |

| Inclusive hits outside waits | Function |
|---:|---|
| 478 | `lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| 476 | `lp_lean_x2dgtk_LeanGtk_Presentation_present___redArg` |
| 476 | `lp_lean_x2dgtk_LeanGtk_Runtime_publish___redArg` |
| 476 | `lp_lean_x2dgtk_LeanGtk_Runtime_render___redArg` |
| 475 | `lp_lean_x2dgtk_LeanGtk_Runtime_stepWith___redArg` |
| 469 | `lp_lean_x2dgtk_LeanGtk_Surface_mapRegion` |
| 469 | `lp_lean_x2dgtk_LeanGtk_Surface_mapRegion___lam__1___boxed` |
| 468 | `lp_lean_x2dgtk_LeanGtk_Surface_mapPixel` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 20 | `__GI___libc_realloc ← __gmp_default_reallocate ← __gmpz_realloc ← __gmpz_add ← lean::mpz::mpz(unsigned long)` |
| Other | 20 | `__gmpn_gcd_11 ← __gmpn_gcd_1 ← __gmpz_gcd ← lean_nat_gcd ← l_Rat_mul` |
| Other | 17 | `__GI___libc_free ← lean::mpz::~mpz() ← lean::mpz::mpz(unsigned long) ← lean_nat_gcd ← l_Rat_mul` |
| Other | 17 | `__GI___libc_malloc ← __gmp_default_allocate ← __gmpz_init_set_ui ← lean::mpz::mpz(unsigned long) ← lean_nat_gcd` |
| Other | 15 | `tcache_get_n ← tcache_get ← tcache_try_malloc ← __GI___libc_malloc ← __gmp_default_allocate` |
| Other | 14 | `tcache_free ← _int_free ← __GI___libc_free ← lean::mpz::~mpz() ← lean_nat_gcd` |
| Other | 12 | `tcache_try_malloc ← __GI___libc_malloc ← __gmp_default_allocate ← __gmpz_init_set_ui ← lean::mpz::mpz(unsigned long)` |
| Other | 11 | `__gmpz_add ← lean::mpz::mpz(unsigned long) ← lean_nat_gcd ← l_Rat_mul ← lp_lean_x2dgtk_LeanGtk_Aff_mul` |
| Wait | 479 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |
| Wait | 479 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |

#### S5

`gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args .lake/build/bin/bench S5 20`

39 stops, 117 thread observations, 78 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 39 | 39 | 0 | `__syscall_cancel_arch` (39) |
| 2 | 39 | 39 | 0 | `__syscall_cancel_arch` (39) |
| 3 | 39 | 0 | 39 | `lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_octet` (18) |

| Inclusive hits outside waits | Function |
|---:|---|
| 39 | `_lean_main` |
| 39 | `lp_lean_x2dgtk_LeanGtk_Runtime_stepWith___redArg` |
| 39 | `lp_lean_x2dgtk___private_Tests_Bench_Motion_0__Tests_Bench_Motion_typing` |
| 37 | `std::__1::__function::__func<lean_run_main::$_0, void ()>::operator()[abi:nqe230101]()` |
| 37 | `lp_lean_x2dgtk___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Tests_Bench_Motion_0__Tests_Bench_Motion_typing_spec__0___redArg` |
| 31 | `lean::lthread::imp::_main(void*)` |
| 27 | `start_thread` |
| 26 | `thread_start` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 7 | `lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_octet ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_start ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_upperBound ← lp_lean_x2dgtk_LeanGtk_Unicode_RangeTable_lookup ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_LineBreak_0__LeanGtk_Unicode_LineBreak_classOf` |
| Other | 5 | `lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_octet ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_start ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_upperBound ← lp_lean_x2dgtk_LeanGtk_Unicode_RangeTable_lookup ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Grapheme_0__LeanGtk_Grapheme_step` |
| Other | 4 | `lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_octet ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_start ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_upperBound ← lp_lean_x2dgtk_LeanGtk_Unicode_RangeTable_lookup ← lp_lean_x2dgtk_LeanGtk_Unicode_extendedPictographic` |
| Other | 1 | `lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_start ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_upperBound ← lp_lean_x2dgtk_LeanGtk_Unicode_RangeTable_lookup ← lp_lean_x2dgtk___private_LeanGtk_Text_Shape_0__LeanGtk_Shape_hidden ← lp_lean_x2dgtk___private_LeanGtk_Text_Shape_0__LeanGtk_Shape_glyph` |
| Other | 1 | `l_List_reverseAux___redArg ← lp_lean_x2dgtk_LeanGtk_LineBreak_marked___redArg ← lp_lean_x2dgtk_LeanGtk_LineBreak_segmentsBy___redArg ← lp_lean_x2dgtk___private_LeanGtk_Text_Paragraph_0__LeanGtk_Paragraph_wrap ← lp_lean_x2dgtk_LeanGtk_Paragraph_layout` |
| Other | 1 | `lean_dec_ref_cold ← lp_lean_x2dgtk_LeanGtk_instDecidableEqGPoint_decEq___redArg ← lp_lean_x2dgtk_List_countP_go___at___00LeanGtk_Paragraph_caretAt_spec__0 ← lp_lean_x2dgtk_LeanGtk_Paragraph_caretAt ← lp_lean_x2dgtk___private_LeanGtk_Text_EditorLayout_0__LeanGtk_EditorLayout_flow` |
| Other | 1 | `lean_apply_1 ← lp_lean_x2dgtk___private_LeanGtk_Text_Break_0__LeanGtk_LineBreak_markAux___redArg ← lp_lean_x2dgtk_LeanGtk_LineBreak_marked___redArg ← lp_lean_x2dgtk_LeanGtk_LineBreak_segmentsBy___redArg ← lp_lean_x2dgtk___private_LeanGtk_Text_Paragraph_0__LeanGtk_Paragraph_wrap` |
| Other | 1 | `lp_lean_x2dgtk_LeanGtk_Sfnt_group12Find ← lp_lean_x2dgtk___private_LeanGtk_Text_Font_Cmap_0__LeanGtk_Sfnt_CmapRecord_lookup ← lp_lean_x2dgtk_LeanGtk_Sfnt_Cmap_lookupIn ← lp_lean_x2dgtk_LeanGtk_Sfnt_Cmap_glyphOfUnicode ← lp_lean_x2dgtk_LeanGtk_Fallback_lookup` |
| Wait | 39 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |
| Wait | 39 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |

#### S6

`gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args .lake/build/bin/bench S6 200`

35 stops, 105 thread observations, 70 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 35 | 35 | 0 | `__syscall_cancel_arch` (35) |
| 2 | 35 | 35 | 0 | `__syscall_cancel_arch` (35) |
| 3 | 35 | 0 | 35 | `lean_apply_1` (8) |

| Inclusive hits outside waits | Function |
|---:|---|
| 35 | `lp_lean_x2dgtk_LeanGtk_Runtime_publish___redArg` |
| 35 | `lp_lean_x2dgtk_LeanGtk_Runtime_render___redArg` |
| 35 | `lp_lean_x2dgtk_LeanGtk_Runtime_stepWith___redArg` |
| 34 | `lp_lean_x2dgtk_LeanGtk_Presentation_present___redArg` |
| 34 | `lp_lean_x2dgtk___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Tests_Bench_Motion_0__Tests_Bench_Motion_animate_spec__0___redArg` |
| 34 | `lp_lean_x2dgtk___private_Tests_Bench_Motion_0__Tests_Bench_Motion_animate` |
| 32 | `_lean_main` |
| 29 | `lean::lthread::imp::_main(void*)` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 7 | `lean_apply_1 ← lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk___private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_clipped___lam__0 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1 ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel` |
| Other | 5 | `lean_apply_2 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1 ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Surface_mapRegion___lam__1___boxed` |
| Other | 3 | `lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk___private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_clipped___lam__0 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1 ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Other | 3 | `lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1 ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Surface_mapRegion___lam__1___boxed ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Other | 1 | `checked_request2size ← tcache_try_malloc ← __GI___libc_malloc ← __gmp_default_allocate ← __gmpz_init_set_ui` |
| Other | 1 | `lean_apply_1 ← lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk_LeanGtk_GRegion_instDecidableContains___redArg___lam__0___boxed ← l_List_decidableBEx___redArg ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel` |
| Other | 1 | `arena_for_chunk ← arena_for_chunk ← __GI___libc_free ← lean::mpz::~mpz() ← lean_nat_gcd` |
| Other | 1 | `lean_alloc_small_object_core ← lp_lean_x2dgtk___private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_clipped___lam__0 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1 ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Wait | 35 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |
| Wait | 35 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |

#### S7

`gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args .lake/build/bin/bench S7 2`

16 stops, 48 thread observations, 32 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 16 | 16 | 0 | `__syscall_cancel_arch` (16) |
| 2 | 16 | 16 | 0 | `__syscall_cancel_arch` (16) |
| 3 | 16 | 0 | 16 | `lean_byte_array_push` (3) |

| Inclusive hits outside waits | Function |
|---:|---|
| 16 | `lean::lthread::imp::_main(void*)` |
| 16 | `lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| 16 | `lp_lean_x2dgtk_LeanGtk_Presentation_present___redArg` |
| 16 | `lp_lean_x2dgtk_LeanGtk_Runtime_publish___redArg` |
| 16 | `lp_lean_x2dgtk_LeanGtk_Runtime_render___redArg` |
| 16 | `lp_lean_x2dgtk_LeanGtk_Runtime_stepWith___redArg` |
| 16 | `lp_lean_x2dgtk___private_Tests_Bench_Layout_0__Tests_Bench_Layout_resize` |
| 16 | `start_thread` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 2 | `lean_byte_array_push ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__1___boxed ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Image_ofFn` |
| Other | 2 | `lp_lean_x2dgtk_LeanGtk_Surface_chanAt ← lp_lean_x2dgtk_LeanGtk_Surface_get ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Surface_mapRegion___lam__1___boxed` |
| Other | 2 | `lp_lean_x2dgtk_LeanGtk_Surface_rectBytes___lam__0 ← lp_lean_x2dgtk_LeanGtk_Surface_rectBytes___lam__0___boxed ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__0 ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__1___boxed` |
| Other | 1 | `lean_apply_1 ← l_List_decidableBEx___redArg ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Surface_mapRegion___lam__1___boxed` |
| Other | 1 | `lp_lean_x2dgtk_LeanGtk_Surface_instDecidableInB ← lp_lean_x2dgtk_LeanGtk_Surface_chanAt ← lp_lean_x2dgtk_LeanGtk_Surface_get ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Other | 1 | `lp_lean_x2dgtk_LeanGtk_PixelFormat_src ← lp_lean_x2dgtk_LeanGtk_Surface_rectBytes___lam__0 ← lp_lean_x2dgtk_LeanGtk_Surface_rectBytes___lam__0___boxed ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__0 ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Other | 1 | `lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__1___boxed ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Image_ofFn ← lp_lean_x2dgtk___private_LeanGtk_App_Frame_0__LeanGtk_Presentation_fullRaster` |
| Other | 1 | `lean_dec_ref_cold ← l_List_decidableBEx___redArg ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Surface_mapRegion___lam__1___boxed` |
| Wait | 16 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |
| Wait | 16 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |

#### S8

`scripts/with-xvfb.sh gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args .lake/build/bin/bench S8`

156 stops, 468 thread observations, 467 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 156 | 156 | 0 | `__syscall_cancel_arch` (156) |
| 2 | 156 | 156 | 0 | `__syscall_cancel_arch` (156) |
| 3 | 156 | 155 | 1 | `__syscall_cancel_arch` (155) |

| Inclusive hits outside waits | Function |
|---:|---|
| 1 | `lean_apply_2` |
| 1 | `lean_dec_ref_cold` |
| 1 | `lp_lean_x2dgtk_LeanGtk_Driver_Posix_withSocket___redArg` |
| 1 | `lp_lean_x2dgtk_LeanGtk_Driver_drive___redArg` |
| 1 | `lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| 1 | `lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg` |
| 1 | `lp_lean_x2dgtk_LeanGtk_Presentation_present___redArg` |
| 1 | `lp_lean_x2dgtk_LeanGtk_Runtime_publishWindow___redArg` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 1 | `lean_dec_ref_cold ← lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk___private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_clipped___lam__0 ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Wait | 156 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |
| Wait | 156 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |
| Wait | 155 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI___poll ← lgtk_poll` |

### Candidate arm

`/tmp/gtk99-image/.lake/build/bin/bench` SHA-256 `117bc530cdeaf2d72773d2ef3a165bfed0ed8eb6495f0fc509e6f11119f515b3`

#### S1

`gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args /tmp/gtk99-image/.lake/build/bin/bench S1 1`

1 stops, 3 thread observations, 2 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 1 | 1 | 0 | `__syscall_cancel_arch` (1) |
| 2 | 1 | 1 | 0 | `__syscall_cancel_arch` (1) |
| 3 | 1 | 0 | 1 | `lp_lean_x2dgtk_LeanGtk_over_u2088Fast` (1) |

| Inclusive hits outside waits | Function |
|---:|---|
| 1 | `lean::lthread::imp::_main(void*)` |
| 1 | `lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| 1 | `lp_lean_x2dgtk_LeanGtk_Presentation_surfaceChoice___redArg` |
| 1 | `lp_lean_x2dgtk_LeanGtk_Presentation_surfacePresent___redArg` |
| 1 | `lp_lean_x2dgtk_LeanGtk_Runtime_publish___redArg` |
| 1 | `lp_lean_x2dgtk_LeanGtk_Runtime_render___redArg` |
| 1 | `lp_lean_x2dgtk_LeanGtk_Runtime_stepWith___redArg` |
| 1 | `lp_lean_x2dgtk_LeanGtk_Surface_mapPixel` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 1 | `lp_lean_x2dgtk_LeanGtk_over_u2088Fast ← lp_lean_x2dgtk___private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_blend ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__3 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1` |
| Wait | 1 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |
| Wait | 1 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |

#### S1.4k

`gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args /tmp/gtk99-image/.lake/build/bin/bench S1.4k 1`

1 stops, 3 thread observations, 2 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 1 | 1 | 0 | `__syscall_cancel_arch` (1) |
| 2 | 1 | 1 | 0 | `__syscall_cancel_arch` (1) |
| 3 | 1 | 0 | 1 | `l_Rat_mul` (1) |

| Inclusive hits outside waits | Function |
|---:|---|
| 1 | `l_Rat_mul` |
| 1 | `lp_lean_x2dgtk_LeanGtk_DisplayList_edges` |
| 1 | `lp_lean_x2dgtk_LeanGtk_Raster_DPath_ofPath` |
| 1 | `lp_lean_x2dgtk_LeanGtk_Raster_PState_step` |
| 1 | `lp_lean_x2dgtk_LeanGtk_Raster_flattenPath` |
| 1 | `lp_lean_x2dgtk_LeanGtk_TextPaint_glyphMask` |
| 1 | `lp_lean_x2dgtk_LeanGtk_elevate` |
| 1 | `lp_lean_x2dgtk_List_mapTR_loop___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__0` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 1 | `l_Rat_mul ← lp_lean_x2dgtk_LeanGtk_elevate ← lp_lean_x2dgtk_LeanGtk_Raster_PState_step ← lp_lean_x2dgtk_LeanGtk_Raster_DPath_ofPath ← lp_lean_x2dgtk_LeanGtk_Raster_flattenPath` |
| Wait | 1 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |
| Wait | 1 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |

#### S2

`gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args /tmp/gtk99-image/.lake/build/bin/bench S2 20`

51 stops, 153 thread observations, 102 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 51 | 51 | 0 | `__syscall_cancel_arch` (51) |
| 2 | 51 | 51 | 0 | `__syscall_cancel_arch` (51) |
| 3 | 51 | 0 | 51 | `lean_apply_1` (17) |

| Inclusive hits outside waits | Function |
|---:|---|
| 51 | `lean::lthread::imp::_main(void*)` |
| 51 | `lp_lean_x2dgtk_LeanGtk_Runtime_publish___redArg` |
| 51 | `lp_lean_x2dgtk_LeanGtk_Runtime_render___redArg` |
| 51 | `lp_lean_x2dgtk_LeanGtk_Runtime_stepWith___redArg` |
| 51 | `lp_lean_x2dgtk___private_Tests_Bench_Layout_0__Tests_Bench_Layout_scroll` |
| 51 | `start_thread` |
| 51 | `std::__1::__function::__func<lean_run_main::$_0, void ()>::operator()[abi:nqe230101]()` |
| 50 | `lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 10 | `lean_apply_1 ← lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk___private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_clipped___lam__0 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1` |
| Other | 4 | `l_id___boxed ← lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk___private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_clipped___lam__0 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1` |
| Other | 4 | `lean_apply_2 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1 ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Other | 3 | `lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk___private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_clipped___lam__0 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1 ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel` |
| Other | 3 | `lean_apply_1 ← lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk___private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_clipped___lam__0 ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Other | 2 | `lean_apply_1 ← lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk_LeanGtk_Mask_get ← lp_lean_x2dgtk___private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_blend ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1` |
| Other | 2 | `l_id___boxed ← lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk___private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_clipped___lam__0 ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Other | 2 | `lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk_LeanGtk_GRegion_instDecidableContains___redArg___lam__0___boxed ← l_List_decidableBEx___redArg ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Wait | 51 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |
| Wait | 51 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |

#### S3

`gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args /tmp/gtk99-image/.lake/build/bin/bench S3 1`

5 stops, 15 thread observations, 11 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 5 | 5 | 0 | `__syscall_cancel_arch` (5) |
| 2 | 5 | 5 | 0 | `__syscall_cancel_arch` (5) |
| 3 | 5 | 1 | 4 | `l_Int_toNat` (2) |

| Inclusive hits outside waits | Function |
|---:|---|
| 4 | `_lean_main` |
| 4 | `lean::lthread::imp::_main(void*)` |
| 4 | `lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__0` |
| 4 | `lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__1___boxed` |
| 4 | `lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| 4 | `lp_lean_x2dgtk_LeanGtk_Image_genByte` |
| 4 | `lp_lean_x2dgtk_LeanGtk_Image_genByte___boxed` |
| 4 | `lp_lean_x2dgtk_LeanGtk_Image_generate` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 2 | `l_Int_toNat ← lp_lean_x2dgtk_LeanGtk_Surface_chanAt ← lp_lean_x2dgtk_LeanGtk_Surface_get ← lp_lean_x2dgtk_LeanGtk_Image_scaleNearest___lam__0 ← lp_lean_x2dgtk_LeanGtk_Image_scaleNearest___lam__0___boxed` |
| Other | 1 | `lp_lean_x2dgtk_LeanGtk_Surface_instDecidableInB ← lp_lean_x2dgtk_LeanGtk_Surface_chanAt ← lp_lean_x2dgtk_LeanGtk_Surface_get ← lp_lean_x2dgtk_LeanGtk_Image_scaleNearest___lam__0 ← lp_lean_x2dgtk_LeanGtk_Image_scaleNearest___lam__0___boxed` |
| Other | 1 | `lp_lean_x2dgtk_LeanGtk_Surface_off ← lp_lean_x2dgtk_LeanGtk_Surface_chanAt ← lp_lean_x2dgtk_LeanGtk_Surface_get ← lp_lean_x2dgtk_LeanGtk_Image_scaleNearest___lam__0 ← lp_lean_x2dgtk_LeanGtk_Image_scaleNearest___lam__0___boxed` |
| Wait | 5 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |
| Wait | 5 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |
| Wait | 1 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __GI___clock_nanosleep ← __GI___nanosleep ← std::__1::this_thread::sleep_for(std::__1::chrono::duration<long long, std::__1::ratio<1l, 1000000000l> > const&)` |

#### S4

`gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args /tmp/gtk99-image/.lake/build/bin/bench S4 1`

477 stops, 1431 thread observations, 954 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 477 | 477 | 0 | `__syscall_cancel_arch` (477) |
| 2 | 477 | 477 | 0 | `__syscall_cancel_arch` (477) |
| 3 | 477 | 0 | 477 | `__GI___libc_free` (43) |

| Inclusive hits outside waits | Function |
|---:|---|
| 477 | `lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| 475 | `lp_lean_x2dgtk_LeanGtk_Runtime_render___redArg` |
| 474 | `lp_lean_x2dgtk_LeanGtk_Runtime_publish___redArg` |
| 473 | `lp_lean_x2dgtk_LeanGtk_Runtime_stepWith___redArg` |
| 472 | `lp_lean_x2dgtk_LeanGtk_Surface_mapRegion` |
| 472 | `lp_lean_x2dgtk_LeanGtk_Surface_mapRegion___lam__1___boxed` |
| 470 | `lp_lean_x2dgtk_LeanGtk_Surface_mapPixel` |
| 455 | `lp_lean_x2dgtk___private_Tests_Bench_Images_0__Tests_Bench_Images_scrolling` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 23 | `__GI___libc_malloc ← __gmp_default_allocate ← __gmpz_init_set_ui ← lean::mpz::mpz(unsigned long) ← lean_nat_gcd` |
| Other | 22 | `__gmpn_gcd_11 ← __gmpn_gcd_1 ← __gmpz_gcd ← lean_nat_gcd ← l_Rat_mul` |
| Other | 17 | `tcache_free ← _int_free ← __GI___libc_free ← lean::mpz::~mpz() ← lean_nat_gcd` |
| Other | 17 | `__GI___libc_realloc ← __gmp_default_reallocate ← __gmpz_realloc ← __gmpz_add ← lean::mpz::mpz(unsigned long)` |
| Other | 15 | `__GI___libc_free ← lean::mpz::~mpz() ← lean::mpz::mpz(unsigned long) ← lean_nat_gcd ← l_Rat_mul` |
| Other | 14 | `tcache_free ← _int_free ← __GI___libc_free ← lean::mpz::~mpz() ← lean::mpz::mpz(unsigned long)` |
| Other | 14 | `tcache_get_n ← tcache_get ← tcache_try_malloc ← __GI___libc_malloc ← __gmp_default_allocate` |
| Other | 14 | `tcache_try_malloc ← __GI___libc_malloc ← __gmp_default_allocate ← __gmpz_init_set_ui ← lean::mpz::mpz(unsigned long)` |
| Wait | 477 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |
| Wait | 477 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |

#### S5

`gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args /tmp/gtk99-image/.lake/build/bin/bench S5 20`

39 stops, 117 thread observations, 78 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 39 | 39 | 0 | `__syscall_cancel_arch` (39) |
| 2 | 39 | 39 | 0 | `__syscall_cancel_arch` (39) |
| 3 | 39 | 0 | 39 | `lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_octet` (5) |

| Inclusive hits outside waits | Function |
|---:|---|
| 39 | `_lean_main` |
| 39 | `lp_lean_x2dgtk___private_Tests_Bench_Motion_0__Tests_Bench_Motion_typing` |
| 38 | `lp_lean_x2dgtk_LeanGtk_Runtime_stepWith___redArg` |
| 37 | `lp_lean_x2dgtk___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Tests_Bench_Motion_0__Tests_Bench_Motion_typing_spec__0___redArg` |
| 36 | `lean::lthread::imp::_main(void*)` |
| 36 | `std::__1::__function::__func<lean_run_main::$_0, void ()>::operator()[abi:nqe230101]()` |
| 32 | `start_thread` |
| 30 | `thread_start` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 3 | `lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_octet ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_start ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_upperBound ← lp_lean_x2dgtk_LeanGtk_Unicode_RangeTable_lookup ← lp_lean_x2dgtk_LeanGtk_Unicode_extendedPictographic` |
| Other | 2 | `l_List_reverseAux___redArg ← lp_lean_x2dgtk_LeanGtk_LineBreak_marked___redArg ← lp_lean_x2dgtk_LeanGtk_LineBreak_segmentsBy___redArg ← lp_lean_x2dgtk___private_LeanGtk_Text_Paragraph_0__LeanGtk_Paragraph_wrap ← lp_lean_x2dgtk_LeanGtk_Paragraph_layout` |
| Other | 2 | `lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_start ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_upperBound ← lp_lean_x2dgtk_LeanGtk_Unicode_RangeTable_lookup ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Grapheme_0__LeanGtk_Grapheme_step ← lp_lean_x2dgtk_WellFounded_opaqueFix_u2083___at___00LeanGtk_Grapheme_clusters_spec__0___redArg` |
| Other | 2 | `lean_alloc_small_object_core ← lean_array_to_list_impl ← lp_lean_x2dgtk_LeanGtk_Paragraph_caretPoints ← lp_lean_x2dgtk_LeanGtk_Paragraph_caretAt ← lp_lean_x2dgtk___private_LeanGtk_Text_EditorLayout_0__LeanGtk_EditorLayout_flow` |
| Other | 2 | `lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_upperBound ← lp_lean_x2dgtk_LeanGtk_Unicode_RangeTable_lookup ← lp_lean_x2dgtk_LeanGtk_Unicode_extendedPictographic ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Grapheme_0__LeanGtk_Grapheme_step ← lp_lean_x2dgtk_WellFounded_opaqueFix_u2083___at___00LeanGtk_Grapheme_clusters_spec__0___redArg` |
| Other | 1 | `lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_octet ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_start ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_upperBound ← lp_lean_x2dgtk_LeanGtk_Unicode_RangeTable_lookup ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Grapheme_0__LeanGtk_Grapheme_step` |
| Other | 1 | `mi_page_free_list_extend(mi_page_s*, unsigned long, unsigned long) ← mi_page_extend_free(mi_theap_s*, mi_page_s*) ← mi_page_queue_find_free_ex(mi_theap_s*, mi_page_queue_s*, bool) ← _mi_malloc_generic(mi_theap_s*, unsigned long, unsigned long, mi_page_s**) ← lean_alloc_small_object_core` |
| Other | 1 | `l_List_reverseAux___redArg ← lp_lean_x2dgtk___private_LeanGtk_Text_Break_0__LeanGtk_LineBreak_packAux___redArg ← lp_lean_x2dgtk___private_LeanGtk_Text_Paragraph_0__LeanGtk_Paragraph_wrap ← lp_lean_x2dgtk_LeanGtk_Paragraph_layout ← lp_lean_x2dgtk___private_LeanGtk_Text_EditorLayout_0__LeanGtk_EditorLayout_flow` |
| Wait | 39 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |
| Wait | 39 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |

#### S6

`gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args /tmp/gtk99-image/.lake/build/bin/bench S6 200`

35 stops, 105 thread observations, 70 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 35 | 35 | 0 | `__syscall_cancel_arch` (35) |
| 2 | 35 | 35 | 0 | `__syscall_cancel_arch` (35) |
| 3 | 35 | 0 | 35 | `lean_apply_1` (6) |

| Inclusive hits outside waits | Function |
|---:|---|
| 35 | `lp_lean_x2dgtk_LeanGtk_Runtime_publish___redArg` |
| 35 | `lp_lean_x2dgtk_LeanGtk_Runtime_render___redArg` |
| 35 | `lp_lean_x2dgtk_LeanGtk_Runtime_stepWith___redArg` |
| 35 | `lp_lean_x2dgtk___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Tests_Bench_Motion_0__Tests_Bench_Motion_animate_spec__0___redArg` |
| 34 | `lp_lean_x2dgtk_LeanGtk_Presentation_present___redArg` |
| 34 | `lp_lean_x2dgtk___private_Tests_Bench_Motion_0__Tests_Bench_Motion_animate` |
| 31 | `_lean_main` |
| 31 | `std::__1::__function::__func<lean_run_main::$_0, void ()>::operator()[abi:nqe230101]()` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 5 | `lean_apply_1 ← lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk___private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_clipped___lam__0 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1 ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel` |
| Other | 2 | `lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk_LeanGtk_GRegion_instDecidableContains___redArg___lam__0___boxed ← l_List_decidableBEx___redArg ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Other | 2 | `lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk___private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_clipped___lam__0 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1 ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Other | 2 | `lp_lean_x2dgtk___private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_clipped___lam__0 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1 ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Surface_mapRegion___lam__1___boxed` |
| Other | 2 | `l_id___boxed ← lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk___private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_clipped___lam__0 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1 ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel` |
| Other | 2 | `lean_apply_2 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1 ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Surface_mapRegion___lam__1___boxed` |
| Other | 2 | `lean_dec_ref_cold ← lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk___private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_clipped___lam__0 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1 ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel` |
| Other | 1 | `lean::mpz::~mpz() ← lean::mpz::mpz(unsigned long) ← lean_nat_gcd ← l_Rat_mul ← lp_lean_x2dgtk_LeanGtk_Aff_apply` |
| Wait | 35 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |
| Wait | 35 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |

#### S7

`gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args /tmp/gtk99-image/.lake/build/bin/bench S7 2`

3 stops, 9 thread observations, 6 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 3 | 3 | 0 | `__syscall_cancel_arch` (3) |
| 2 | 3 | 3 | 0 | `__syscall_cancel_arch` (3) |
| 3 | 3 | 0 | 3 | `lean_apply_1` (2) |

| Inclusive hits outside waits | Function |
|---:|---|
| 3 | `lean::lthread::imp::_main(void*)` |
| 3 | `lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| 3 | `lp_lean_x2dgtk_LeanGtk_Presentation_surfaceChoice___redArg` |
| 3 | `lp_lean_x2dgtk_LeanGtk_Presentation_surfacePresent___redArg` |
| 3 | `lp_lean_x2dgtk_LeanGtk_Runtime_publish___redArg` |
| 3 | `lp_lean_x2dgtk_LeanGtk_Runtime_render___redArg` |
| 3 | `lp_lean_x2dgtk_LeanGtk_Runtime_stepWith___redArg` |
| 3 | `lp_lean_x2dgtk_LeanGtk_Surface_mapPixel` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 1 | `lp_lean_x2dgtk_LeanGtk_Surface_instDecidableInB ← lp_lean_x2dgtk_LeanGtk_Surface_chanAt ← lp_lean_x2dgtk_LeanGtk_Surface_get ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Other | 1 | `lean_apply_1 ← lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk_LeanGtk_Mask_get ← lp_lean_x2dgtk___private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_blend ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1` |
| Other | 1 | `lean_apply_1 ← lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk_LeanGtk_GRegion_instDecidableContains___redArg___lam__0___boxed ← l_List_decidableBEx___redArg ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel` |
| Wait | 3 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |
| Wait | 3 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |

#### S8

`scripts/with-xvfb.sh gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args /tmp/gtk99-image/.lake/build/bin/bench S8`

156 stops, 468 thread observations, 467 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 156 | 156 | 0 | `__syscall_cancel_arch` (156) |
| 2 | 156 | 156 | 0 | `__syscall_cancel_arch` (156) |
| 3 | 156 | 155 | 1 | `__syscall_cancel_arch` (155) |

| Inclusive hits outside waits | Function |
|---:|---|
| 1 | `l_List_decidableBEx___redArg` |
| 1 | `lean_apply_1` |
| 1 | `lean_apply_2` |
| 1 | `lp_lean_x2dgtk_LeanGtk_Driver_Posix_withSocket___redArg` |
| 1 | `lp_lean_x2dgtk_LeanGtk_Driver_drive___redArg` |
| 1 | `lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| 1 | `lp_lean_x2dgtk_LeanGtk_Presentation_surfaceChoice___redArg` |
| 1 | `lp_lean_x2dgtk_LeanGtk_Presentation_surfacePresent___redArg` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 1 | `lean_apply_1 ← l_List_decidableBEx___redArg ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Surface_mapRegion___lam__1___boxed` |
| Wait | 156 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |
| Wait | 156 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |
| Wait | 155 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI___poll ← lgtk_poll` |
