### All-thread stack sampling

Collected 2026-12-22T11:47:10.392662+00:00 at `2a40f91df0ffdb2d7968214d963c73defd829f50` on `Linux-7.0.14-sailor.8-arm64-16k-aarch64-with-glibc2.41` with `GNU gdb (Debian 16.3-1) 16.3`.

`scripts/profile.sh --reference .lake/build/bin/bench --candidate /tmp/gtk103-arm/.lake/build/bin/bench --interval-ms 10 --out .lake/profile103.md`

GDB pauses every thread after 10 ms of requested run time per stop. The depth limit is 24. The top 8 entries per ranking are shown. Sampling spans process startup, setup, warm-up and measured work through exit. Debugger pauses invalidate frame timings.

One observation is one thread at one stop. Wait stacks contain a recognized futex, condition, join, sleep, poll or select symbol. This heuristic cannot measure CPU use. Inclusive counts credit each distinct function once per other stack. Stack rankings group the first five frames starting at the leaf.

### Reference arm

`.lake/build/bin/bench` SHA-256 `117bc530cdeaf2d72773d2ef3a165bfed0ed8eb6495f0fc509e6f11119f515b3`

#### S1

`gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args .lake/build/bin/bench S1 1`

4 stops, 10 thread observations, 6 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 4 | 3 | 1 | `__syscall_cancel_arch` (3) |
| 2 | 3 | 3 | 0 | `__syscall_cancel_arch` (3) |
| 3 | 3 | 0 | 3 | `l_Int_toNat` (1) |

| Inclusive hits outside waits | Function |
|---:|---|
| 2 | `lean::lthread::imp::_main(void*)` |
| 2 | `lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| 2 | `lp_lean_x2dgtk_LeanGtk_Presentation_surfaceChoice___redArg` |
| 2 | `lp_lean_x2dgtk_LeanGtk_Presentation_surfacePresent___redArg` |
| 2 | `lp_lean_x2dgtk_LeanGtk_Runtime_publish___redArg` |
| 2 | `lp_lean_x2dgtk_LeanGtk_Runtime_render___redArg` |
| 2 | `lp_lean_x2dgtk_LeanGtk_Runtime_stepWith___redArg` |
| 2 | `lp_lean_x2dgtk_LeanGtk_Surface_mapPixel` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 1 | `__GI__dl_debug_state ← dl_main ← _dl_sysdep_start ← _dl_start_final ← _dl_start` |
| Other | 1 | `l_Int_toNat ← lp_lean_x2dgtk_LeanGtk_Raster_covByte ← lp_lean_x2dgtk_LeanGtk_Raster_pushRow ← lp_lean_x2dgtk_LeanGtk_Raster_rowStep ← lp_lean_x2dgtk_LeanGtk_Raster_rowLoop` |
| Other | 1 | `lean_apply_2 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1 ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel` |
| Other | 1 | `lp_lean_x2dgtk_LeanGtk_Mask_get ← lp_lean_x2dgtk___private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_blend ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1 ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel` |
| Wait | 3 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |
| Wait | 3 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |

#### S1.4k

`gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args .lake/build/bin/bench S1.4k 1`

4 stops, 10 thread observations, 6 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 4 | 3 | 1 | `__syscall_cancel_arch` (3) |
| 2 | 3 | 3 | 0 | `__syscall_cancel_arch` (3) |
| 3 | 3 | 0 | 3 | `lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg` (2) |

| Inclusive hits outside waits | Function |
|---:|---|
| 2 | `lean::lthread::imp::_main(void*)` |
| 2 | `lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| 2 | `lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg` |
| 2 | `lp_lean_x2dgtk_LeanGtk_Presentation_surfaceChoice___redArg` |
| 2 | `lp_lean_x2dgtk_LeanGtk_Presentation_surfacePresent___redArg` |
| 2 | `lp_lean_x2dgtk_LeanGtk_Runtime_publish___redArg` |
| 2 | `lp_lean_x2dgtk_LeanGtk_Runtime_render___redArg` |
| 2 | `lp_lean_x2dgtk_LeanGtk_Runtime_stepWith___redArg` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 1 | `__GI__dl_debug_state ← dl_main ← _dl_sysdep_start ← _dl_start_final ← _dl_start` |
| Other | 1 | `l___private_Init_Data_Array_Sort_Basic_0__Array_MergeSort_Internal_merge___redArg ← lp_lean_x2dgtk_LeanGtk_Raster_sampleLoop ← lp_lean_x2dgtk_LeanGtk_Raster_rowStep ← lp_lean_x2dgtk_LeanGtk_Raster_rowLoop ← lp_lean_x2dgtk_LeanGtk_Raster_fillCounted` |
| Other | 1 | `lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk_LeanGtk_GRegion_instDecidableContains___redArg___lam__0___boxed ← l_List_decidableBEx___redArg ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Other | 1 | `lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk___private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_clipped___lam__0 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1` |
| Wait | 3 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |
| Wait | 3 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |

#### S2

`gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args .lake/build/bin/bench S2 20`

236 stops, 706 thread observations, 470 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 236 | 235 | 1 | `__syscall_cancel_arch` (235) |
| 2 | 235 | 235 | 0 | `__syscall_cancel_arch` (235) |
| 3 | 235 | 0 | 235 | `lean_apply_1` (79) |

| Inclusive hits outside waits | Function |
|---:|---|
| 232 | `lp_lean_x2dgtk_LeanGtk_Runtime_publish___redArg` |
| 232 | `lp_lean_x2dgtk_LeanGtk_Runtime_render___redArg` |
| 230 | `lean::lthread::imp::_main(void*)` |
| 230 | `lp_lean_x2dgtk_LeanGtk_Runtime_stepWith___redArg` |
| 230 | `lp_lean_x2dgtk___private_Tests_Bench_Layout_0__Tests_Bench_Layout_scroll` |
| 230 | `start_thread` |
| 230 | `std::__1::__function::__func<lean_run_main::$_0, void ()>::operator()[abi:nqe230101]()` |
| 230 | `thread_start` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 46 | `lean_apply_1 ← lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk___private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_clipped___lam__0 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1` |
| Other | 16 | `lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk___private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_clipped___lam__0 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1 ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel` |
| Other | 11 | `lean_apply_1 ← lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk_LeanGtk_GRegion_instDecidableContains___redArg___lam__0___boxed ← l_List_decidableBEx___redArg ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel` |
| Other | 11 | `lean_apply_2 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1 ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Other | 10 | `lean_dec_ref_cold ← lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk___private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_clipped___lam__0 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1` |
| Other | 8 | `lean_apply_1 ← lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk___private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_clipped___lam__0 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1 ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel` |
| Other | 7 | `lp_lean_x2dgtk___private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_clipped___lam__0 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1 ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Other | 6 | `lean_apply_1 ← lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk_LeanGtk_Mask_get ← lp_lean_x2dgtk___private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_blend ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1` |
| Wait | 235 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |
| Wait | 235 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |

#### S3

`gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args .lake/build/bin/bench S3 1`

20 stops, 58 thread observations, 39 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 20 | 19 | 1 | `__syscall_cancel_arch` (19) |
| 2 | 19 | 19 | 0 | `__syscall_cancel_arch` (19) |
| 3 | 19 | 1 | 18 | `lp_lean_x2dgtk_LeanGtk_Surface_instDecidableInB` (6) |

| Inclusive hits outside waits | Function |
|---:|---|
| 18 | `_lean_main` |
| 18 | `lean::lthread::imp::_main(void*)` |
| 18 | `lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__0` |
| 18 | `lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__1___boxed` |
| 18 | `lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| 18 | `lp_lean_x2dgtk_LeanGtk_Image_genByte` |
| 18 | `lp_lean_x2dgtk_LeanGtk_Image_genByte___boxed` |
| 18 | `lp_lean_x2dgtk_LeanGtk_Image_generate` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 6 | `lp_lean_x2dgtk_LeanGtk_Surface_instDecidableInB ← lp_lean_x2dgtk_LeanGtk_Surface_chanAt ← lp_lean_x2dgtk_LeanGtk_Surface_get ← lp_lean_x2dgtk_LeanGtk_Image_scaleNearest___lam__0 ← lp_lean_x2dgtk_LeanGtk_Image_scaleNearest___lam__0___boxed` |
| Other | 3 | `l_Int_toNat ← lp_lean_x2dgtk_LeanGtk_Surface_chanAt ← lp_lean_x2dgtk_LeanGtk_Surface_get ← lp_lean_x2dgtk_LeanGtk_Image_scaleNearest___lam__0 ← lp_lean_x2dgtk_LeanGtk_Image_scaleNearest___lam__0___boxed` |
| Other | 2 | `lean_apply_2 ← lp_lean_x2dgtk_LeanGtk_Image_genByte ← lp_lean_x2dgtk_LeanGtk_Image_genByte___boxed ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__0 ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Other | 2 | `lp_lean_x2dgtk_LeanGtk_Surface_chanAt ← lp_lean_x2dgtk_LeanGtk_Surface_get ← lp_lean_x2dgtk_LeanGtk_Image_scaleNearest___lam__0 ← lp_lean_x2dgtk_LeanGtk_Image_scaleNearest___lam__0___boxed ← lp_lean_x2dgtk_LeanGtk_Image_genByte` |
| Other | 2 | `lp_lean_x2dgtk_LeanGtk_Surface_off ← lp_lean_x2dgtk_LeanGtk_Surface_chanAt ← lp_lean_x2dgtk_LeanGtk_Surface_get ← lp_lean_x2dgtk_LeanGtk_Image_scaleNearest___lam__0 ← lp_lean_x2dgtk_LeanGtk_Image_scaleNearest___lam__0___boxed` |
| Other | 2 | `mi_free ← lean_dec_ref_cold ← lp_lean_x2dgtk_LeanGtk_Image_genByte ← lp_lean_x2dgtk_LeanGtk_Image_genByte___boxed ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__0` |
| Other | 1 | `__GI__dl_debug_state ← dl_main ← _dl_sysdep_start ← _dl_start_final ← _dl_start` |
| Other | 1 | `lp_lean_x2dgtk_LeanGtk_Image_scaleNearest___lam__0 ← lp_lean_x2dgtk_LeanGtk_Image_scaleNearest___lam__0___boxed ← lp_lean_x2dgtk_LeanGtk_Image_genByte ← lp_lean_x2dgtk_LeanGtk_Image_genByte___boxed ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__0` |
| Wait | 19 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |
| Wait | 19 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |
| Wait | 1 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __GI___clock_nanosleep ← __GI___nanosleep ← std::__1::this_thread::sleep_for(std::__1::chrono::duration<long long, std::__1::ratio<1l, 1000000000l> > const&)` |

#### S4

`gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args .lake/build/bin/bench S4 1`

2291 stops, 6871 thread observations, 4580 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 2291 | 2290 | 1 | `__syscall_cancel_arch` (2290) |
| 2 | 2290 | 2290 | 0 | `__syscall_cancel_arch` (2290) |
| 3 | 2290 | 0 | 2290 | `__GI___libc_free` (274) |

| Inclusive hits outside waits | Function |
|---:|---|
| 2288 | `lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| 2281 | `lp_lean_x2dgtk_LeanGtk_Runtime_publish___redArg` |
| 2281 | `lp_lean_x2dgtk_LeanGtk_Runtime_render___redArg` |
| 2270 | `lp_lean_x2dgtk_LeanGtk_Runtime_stepWith___redArg` |
| 2265 | `lp_lean_x2dgtk_LeanGtk_Surface_mapRegion` |
| 2265 | `lp_lean_x2dgtk_LeanGtk_Surface_mapRegion___lam__1___boxed` |
| 2260 | `lp_lean_x2dgtk_LeanGtk_Surface_mapPixel` |
| 2212 | `lp_lean_x2dgtk___private_Tests_Bench_Images_0__Tests_Bench_Images_scrolling` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 104 | `__GI___libc_realloc ← __gmp_default_reallocate ← __gmpz_realloc ← __gmpz_add ← lean::mpz::mpz(unsigned long)` |
| Other | 87 | `__gmpn_gcd_11 ← __gmpn_gcd_1 ← __gmpz_gcd ← lean_nat_gcd ← l_Rat_mul` |
| Other | 83 | `tcache_get_n ← tcache_get ← tcache_try_malloc ← __GI___libc_malloc ← __gmp_default_allocate` |
| Other | 79 | `__GI___libc_free ← lean::mpz::~mpz() ← lean::mpz::mpz(unsigned long) ← lean_nat_gcd ← l_Rat_mul` |
| Other | 73 | `__GI___libc_malloc ← __gmp_default_allocate ← __gmpz_init_set_ui ← lean::mpz::mpz(unsigned long) ← lean_nat_gcd` |
| Other | 64 | `__gmpz_add ← lean::mpz::mpz(unsigned long) ← lean_nat_gcd ← l_Rat_mul ← lp_lean_x2dgtk_LeanGtk_Aff_mul` |
| Other | 64 | `tcache_free ← _int_free ← __GI___libc_free ← lean::mpz::~mpz() ← lean_nat_gcd` |
| Other | 60 | `__gmpz_realloc ← __gmpz_add ← lean::mpz::mpz(unsigned long) ← lean_nat_gcd ← l_Rat_mul` |
| Wait | 2290 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |
| Wait | 2290 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |

#### S5

`gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args .lake/build/bin/bench S5 20`

196 stops, 586 thread observations, 390 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 196 | 195 | 1 | `__syscall_cancel_arch` (195) |
| 2 | 195 | 195 | 0 | `__syscall_cancel_arch` (195) |
| 3 | 195 | 0 | 195 | `lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_octet` (62) |

| Inclusive hits outside waits | Function |
|---:|---|
| 194 | `lp_lean_x2dgtk___private_Tests_Bench_Motion_0__Tests_Bench_Motion_typing` |
| 193 | `_lean_main` |
| 192 | `lp_lean_x2dgtk_LeanGtk_Runtime_stepWith___redArg` |
| 186 | `std::__1::__function::__func<lean_run_main::$_0, void ()>::operator()[abi:nqe230101]()` |
| 185 | `lp_lean_x2dgtk___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Tests_Bench_Motion_0__Tests_Bench_Motion_typing_spec__0___redArg` |
| 165 | `lean::lthread::imp::_main(void*)` |
| 147 | `start_thread` |
| 124 | `thread_start` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 21 | `lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_octet ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_start ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_upperBound ← lp_lean_x2dgtk_LeanGtk_Unicode_RangeTable_lookup ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_LineBreak_0__LeanGtk_Unicode_LineBreak_classOf` |
| Other | 17 | `lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_octet ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_start ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_upperBound ← lp_lean_x2dgtk_LeanGtk_Unicode_RangeTable_lookup ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Grapheme_0__LeanGtk_Grapheme_step` |
| Other | 11 | `lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_octet ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_start ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_upperBound ← lp_lean_x2dgtk_LeanGtk_Unicode_RangeTable_lookup ← lp_lean_x2dgtk_LeanGtk_LineBreak_mandatory___redArg` |
| Other | 8 | `lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_octet ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_start ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_upperBound ← lp_lean_x2dgtk_LeanGtk_Unicode_RangeTable_lookup ← lp_lean_x2dgtk_LeanGtk_Unicode_extendedPictographic` |
| Other | 5 | `lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_upperBound ← lp_lean_x2dgtk_LeanGtk_Unicode_RangeTable_lookup ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_LineBreak_0__LeanGtk_Unicode_LineBreak_classOf ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_LineBreak_0__LeanGtk_Unicode_LineBreak_step ← lp_lean_x2dgtk_WellFounded_opaqueFix_u2083___at___00LeanGtk_Unicode_LineBreak_boundaries_spec__0___redArg` |
| Other | 5 | `mi_free ← lp_lean_x2dgtk_LeanGtk_Sfnt_group12Find ← lp_lean_x2dgtk___private_LeanGtk_Text_Font_Cmap_0__LeanGtk_Sfnt_CmapRecord_lookup ← lp_lean_x2dgtk_LeanGtk_Sfnt_Cmap_lookupIn ← lp_lean_x2dgtk_LeanGtk_Sfnt_Cmap_glyphOfUnicode` |
| Other | 4 | `lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_start ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_upperBound ← lp_lean_x2dgtk_LeanGtk_Unicode_RangeTable_lookup ← lp_lean_x2dgtk_LeanGtk_Unicode_extendedPictographic ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Grapheme_0__LeanGtk_Grapheme_step` |
| Other | 4 | `lean_alloc_small_object_core ← lp_lean_x2dgtk_LeanGtk_Sfnt_Cmap_glyphOfUnicode ← lp_lean_x2dgtk_LeanGtk_Fallback_lookup ← lp_lean_x2dgtk___private_LeanGtk_Text_Shape_0__LeanGtk_Shape_glyph ← lp_lean_x2dgtk___private_LeanGtk_Text_Shape_0__LeanGtk_Shape_glyph___boxed` |
| Wait | 195 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |
| Wait | 195 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |

#### S6

`gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args .lake/build/bin/bench S6 200`

167 stops, 499 thread observations, 332 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 167 | 166 | 1 | `__syscall_cancel_arch` (166) |
| 2 | 166 | 166 | 0 | `__syscall_cancel_arch` (166) |
| 3 | 166 | 0 | 166 | `lean_apply_1` (31) |

| Inclusive hits outside waits | Function |
|---:|---|
| 164 | `lp_lean_x2dgtk_LeanGtk_Runtime_render___redArg` |
| 163 | `lp_lean_x2dgtk_LeanGtk_Runtime_publish___redArg` |
| 161 | `lp_lean_x2dgtk_LeanGtk_Runtime_stepWith___redArg` |
| 158 | `lp_lean_x2dgtk___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Tests_Bench_Motion_0__Tests_Bench_Motion_animate_spec__0___redArg` |
| 155 | `lp_lean_x2dgtk___private_Tests_Bench_Motion_0__Tests_Bench_Motion_animate` |
| 148 | `_lean_main` |
| 148 | `lp_lean_x2dgtk_LeanGtk_Presentation_present___redArg` |
| 146 | `std::__1::__function::__func<lean_run_main::$_0, void ()>::operator()[abi:nqe230101]()` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 25 | `lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk___private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_clipped___lam__0 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1 ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Other | 24 | `lean_apply_1 ← lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk___private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_clipped___lam__0 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1 ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel` |
| Other | 8 | `lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1 ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Surface_mapRegion___lam__1___boxed ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Other | 7 | `lean_dec_ref_cold ← lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk___private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_clipped___lam__0 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1 ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel` |
| Other | 7 | `lean_apply_2 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1 ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Surface_mapRegion___lam__1___boxed` |
| Other | 4 | `lp_lean_x2dgtk___private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_clipped___lam__0 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1 ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Surface_mapRegion___lam__1___boxed` |
| Other | 4 | `mi_free ← lean_dec_ref_cold ← lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk___private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_clipped___lam__0 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1` |
| Other | 3 | `lean_alloc_small_object_core ← lp_lean_x2dgtk___private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_clipped___lam__0 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1 ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Wait | 166 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |
| Wait | 166 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |

#### S7

`gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args .lake/build/bin/bench S7 2`

12 stops, 34 thread observations, 22 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 12 | 11 | 1 | `__syscall_cancel_arch` (11) |
| 2 | 11 | 11 | 0 | `__syscall_cancel_arch` (11) |
| 3 | 11 | 0 | 11 | `lean_apply_1` (2) |

| Inclusive hits outside waits | Function |
|---:|---|
| 8 | `lean::lthread::imp::_main(void*)` |
| 8 | `lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| 8 | `lp_lean_x2dgtk_LeanGtk_Presentation_surfaceChoice___redArg` |
| 8 | `lp_lean_x2dgtk_LeanGtk_Presentation_surfacePresent___redArg` |
| 8 | `lp_lean_x2dgtk_LeanGtk_Runtime_publish___redArg` |
| 8 | `lp_lean_x2dgtk_LeanGtk_Runtime_render___redArg` |
| 8 | `lp_lean_x2dgtk_LeanGtk_Runtime_stepWith___redArg` |
| 8 | `lp_lean_x2dgtk_LeanGtk_Surface_mapPixel` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 2 | `lean_apply_1 ← lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk___private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_clipped___lam__0 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1` |
| Other | 1 | `__GI__dl_debug_state ← dl_main ← _dl_sysdep_start ← _dl_start_final ← _dl_start` |
| Other | 1 | `__GI___libc_free ← lean::mpz::~mpz() ← lean_nat_gcd ← l_Rat_add ← lp_lean_x2dgtk_LeanGtk_elevate` |
| Other | 1 | `l_Int_toNat ← lp_lean_x2dgtk_LeanGtk_Surface_chanAt ← lp_lean_x2dgtk_LeanGtk_Surface_get ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Other | 1 | `__gmpz_realloc ← __gmpz_gcd ← lean_nat_gcd ← l_Rat_mul ← lp_lean_x2dgtk_LeanGtk_Aff_apply` |
| Other | 1 | `lean_apply_2 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1` |
| Other | 1 | `lean::lean_del_core_other(lean_object*, unsigned char, lean_object*) ← lean_dec_ref_cold ← l_List_decidableBEx___redArg ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Other | 1 | `lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_octet ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_start ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_upperBound ← lp_lean_x2dgtk_LeanGtk_Unicode_RangeTable_lookup ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_LineBreak_0__LeanGtk_Unicode_LineBreak_classOf` |
| Wait | 11 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |
| Wait | 11 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |

#### S8

`scripts/with-xvfb.sh gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args .lake/build/bin/bench S8`

728 stops, 2182 thread observations, 2177 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 728 | 727 | 1 | `__syscall_cancel_arch` (727) |
| 2 | 727 | 727 | 0 | `__syscall_cancel_arch` (727) |
| 3 | 727 | 723 | 4 | `__syscall_cancel_arch` (723) |

| Inclusive hits outside waits | Function |
|---:|---|
| 4 | `lp_lean_x2dgtk_LeanGtk_Runtime_publishWindow___redArg` |
| 4 | `lp_lean_x2dgtk_LeanGtk_Runtime_publish___redArg` |
| 4 | `lp_lean_x2dgtk_LeanGtk_Runtime_render___redArg` |
| 4 | `lp_lean_x2dgtk___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_LeanGtk_App_Windows_0__LeanGtk_Windows_publish_spec__1___redArg` |
| 3 | `lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| 3 | `lp_lean_x2dgtk_LeanGtk_Presentation_surfacePresent___redArg` |
| 3 | `lp_lean_x2dgtk_LeanGtk_Windows_resume___redArg` |
| 3 | `lp_lean_x2dgtk_LeanGtk_X11_Multi_step___redArg` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 1 | `__GI__dl_debug_state ← dl_main ← _dl_sysdep_start ← _dl_start_final ← _dl_start` |
| Other | 1 | `lean_alloc_small_object_core ← lp_lean_x2dgtk_LeanGtk_Surface_get ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Surface_mapRegion___lam__1___boxed` |
| Other | 1 | `mi_page_free_list_extend(mi_page_s*, unsigned long, unsigned long) ← mi_page_extend_free(mi_theap_s*, mi_page_s*) ← mi_page_queue_find_free_ex(mi_theap_s*, mi_page_queue_s*, bool) ← _mi_malloc_generic(mi_theap_s*, unsigned long, unsigned long, mi_page_s**) ← lean_alloc_small_object_core` |
| Other | 1 | `lp_lean_x2dgtk_LeanGtk_Surface_off ← lp_lean_x2dgtk_LeanGtk_Surface_rectBytes___lam__0 ← lp_lean_x2dgtk_LeanGtk_Surface_rectBytes___lam__0___boxed ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__0 ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Other | 1 | `l_id___boxed ← lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk___private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_clipped___lam__0 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1` |
| Wait | 727 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |
| Wait | 727 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |
| Wait | 723 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI___poll ← lgtk_poll` |

### Candidate arm

`/tmp/gtk103-arm/.lake/build/bin/bench` SHA-256 `57f57504ee1f8839a6b4c58aac51a2a4ac6206eb83bf96d0b3afd679337c4f47`

#### S1

`gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args /tmp/gtk103-arm/.lake/build/bin/bench S1 1`

2 stops, 4 thread observations, 2 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 2 | 1 | 1 | `__GI__dl_debug_state` (1) |
| 2 | 1 | 1 | 0 | `__syscall_cancel_arch` (1) |
| 3 | 1 | 0 | 1 | `tcache_get_n` (1) |

| Inclusive hits outside waits | Function |
|---:|---|
| 1 | `__GI__dl_debug_state` |
| 1 | `_dl_start` |
| 1 | `_dl_start_final` |
| 1 | `_dl_sysdep_start` |
| 1 | `_start` |
| 1 | `dl_main` |
| 1 | `__GI___libc_malloc` |
| 1 | `__gmp_default_allocate` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 1 | `__GI__dl_debug_state ← dl_main ← _dl_sysdep_start ← _dl_start_final ← _dl_start` |
| Other | 1 | `tcache_get_n ← tcache_get ← tcache_try_malloc ← __GI___libc_malloc ← __gmp_default_allocate` |
| Wait | 1 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |
| Wait | 1 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |

#### S1.4k

`gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args /tmp/gtk103-arm/.lake/build/bin/bench S1.4k 1`

2 stops, 4 thread observations, 2 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 2 | 1 | 1 | `__GI__dl_debug_state` (1) |
| 2 | 1 | 1 | 0 | `__syscall_cancel_arch` (1) |
| 3 | 1 | 0 | 1 | `tcache_try_malloc` (1) |

| Inclusive hits outside waits | Function |
|---:|---|
| 1 | `__GI__dl_debug_state` |
| 1 | `_dl_start` |
| 1 | `_dl_start_final` |
| 1 | `_dl_sysdep_start` |
| 1 | `_start` |
| 1 | `dl_main` |
| 1 | `__GI___libc_malloc` |
| 1 | `__gmp_default_allocate` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 1 | `__GI__dl_debug_state ← dl_main ← _dl_sysdep_start ← _dl_start_final ← _dl_start` |
| Other | 1 | `tcache_try_malloc ← __GI___libc_malloc ← __gmp_default_allocate ← __gmpz_init_set_ui ← lean::mpz::mpz(unsigned long)` |
| Wait | 1 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |
| Wait | 1 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |

#### S2

`gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args /tmp/gtk103-arm/.lake/build/bin/bench S2 20`

76 stops, 226 thread observations, 150 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 76 | 75 | 1 | `__syscall_cancel_arch` (75) |
| 2 | 75 | 75 | 0 | `__syscall_cancel_arch` (75) |
| 3 | 75 | 0 | 75 | `lean_apply_1` (18) |

| Inclusive hits outside waits | Function |
|---:|---|
| 74 | `lp_lean_x2dgtk_LeanGtk_Presentation_present___redArg` |
| 74 | `lp_lean_x2dgtk_LeanGtk_Runtime_render___redArg` |
| 73 | `lp_lean_x2dgtk_LeanGtk_Runtime_publish___redArg` |
| 73 | `lp_lean_x2dgtk_LeanGtk_Runtime_stepWith___redArg` |
| 73 | `lp_lean_x2dgtk___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Tests_Bench_Layout_0__Tests_Bench_Layout_scroll_spec__0___redArg` |
| 72 | `lean::lthread::imp::_main(void*)` |
| 72 | `lp_lean_x2dgtk___private_Tests_Bench_Layout_0__Tests_Bench_Layout_scroll` |
| 72 | `start_thread` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 8 | `lean_apply_1 ← lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk_LeanGtk_GRegion_instDecidableContains___redArg___lam__0___boxed ← l_List_decidableBEx___redArg ← lp_lean_x2dgtk___private_LeanGtk_Graphics_Fast_BlendRows_0__LeanGtk_Blend_loop___redArg` |
| Other | 5 | `lp_lean_x2dgtk_LeanGtk_Surface_rectBytes___lam__0 ← lp_lean_x2dgtk_LeanGtk_Surface_rectBytes___lam__0___boxed ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__0 ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__1___boxed` |
| Other | 5 | `lean_apply_1 ← lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk_LeanGtk_Mask_get ← lp_lean_x2dgtk___private_LeanGtk_Tree_Fast_Spans_0__LeanGtk_Spans_source ← lp_lean_x2dgtk___private_LeanGtk_Graphics_Fast_BlendRows_0__LeanGtk_Blend_loop___redArg` |
| Other | 4 | `l_Int_toNat ← lp_lean_x2dgtk_LeanGtk_Surface_chanAt ← lp_lean_x2dgtk_LeanGtk_Surface_get ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Other | 3 | `lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk_LeanGtk_GRegion_instDecidableContains___redArg___lam__0___boxed ← l_List_decidableBEx___redArg ← lp_lean_x2dgtk___private_LeanGtk_Graphics_Fast_BlendRows_0__LeanGtk_Blend_loop___redArg ← lp_lean_x2dgtk___private_LeanGtk_Graphics_Fast_BlendRows_0__LeanGtk_Blend_row` |
| Other | 3 | `lean_apply_2 ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Surface_mapRegion___lam__1___boxed ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Surface_mapRegion` |
| Other | 3 | `lp_lean_x2dgtk___private_LeanGtk_Graphics_Fast_BlendRows_0__LeanGtk_Blend_loop___redArg ← lp_lean_x2dgtk___private_LeanGtk_Graphics_Fast_BlendRows_0__LeanGtk_Blend_row ← lp_lean_x2dgtk___private_LeanGtk_Graphics_Fast_BlendRows_0__LeanGtk_Blend_row___boxed ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Blend_rows` |
| Other | 3 | `lp_lean_x2dgtk_LeanGtk_Mask_get ← lp_lean_x2dgtk___private_LeanGtk_Tree_Fast_Spans_0__LeanGtk_Spans_source ← lp_lean_x2dgtk___private_LeanGtk_Graphics_Fast_BlendRows_0__LeanGtk_Blend_loop___redArg ← lp_lean_x2dgtk___private_LeanGtk_Graphics_Fast_BlendRows_0__LeanGtk_Blend_row ← lp_lean_x2dgtk___private_LeanGtk_Graphics_Fast_BlendRows_0__LeanGtk_Blend_row___boxed` |
| Wait | 75 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |
| Wait | 75 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |

#### S3

`gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args /tmp/gtk103-arm/.lake/build/bin/bench S3 1`

20 stops, 58 thread observations, 39 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 20 | 19 | 1 | `__syscall_cancel_arch` (19) |
| 2 | 19 | 19 | 0 | `__syscall_cancel_arch` (19) |
| 3 | 19 | 1 | 18 | `lp_lean_x2dgtk_LeanGtk_Surface_off` (5) |

| Inclusive hits outside waits | Function |
|---:|---|
| 18 | `_lean_main` |
| 18 | `lean::lthread::imp::_main(void*)` |
| 18 | `lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__1___boxed` |
| 18 | `lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| 18 | `lp_lean_x2dgtk___private_Tests_Bench_Images_0__Tests_Bench_Images_indexed` |
| 18 | `start_thread` |
| 18 | `std::__1::__function::__func<lean_run_main::$_0, void ()>::operator()[abi:nqe230101]()` |
| 18 | `thread_start` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 5 | `lp_lean_x2dgtk_LeanGtk_Surface_off ← lp_lean_x2dgtk_LeanGtk_Surface_chanAt ← lp_lean_x2dgtk_LeanGtk_Surface_get ← lp_lean_x2dgtk_LeanGtk_Image_scaleNearest___lam__0 ← lp_lean_x2dgtk_LeanGtk_Image_scaleNearest___lam__0___boxed` |
| Other | 2 | `lean_apply_2 ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__1___boxed ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Image_ofFn` |
| Other | 2 | `lp_lean_x2dgtk_LeanGtk_Surface_instDecidableInB ← lp_lean_x2dgtk_LeanGtk_Surface_chanAt ← lp_lean_x2dgtk_LeanGtk_Surface_get ← lp_lean_x2dgtk_LeanGtk_Image_scaleNearest___lam__0 ← lp_lean_x2dgtk_LeanGtk_Image_scaleNearest___lam__0___boxed` |
| Other | 2 | `lp_lean_x2dgtk_LeanGtk_Surface_chanAt ← lp_lean_x2dgtk_LeanGtk_Surface_get ← lp_lean_x2dgtk_LeanGtk_Image_scaleNearest___lam__0 ← lp_lean_x2dgtk_LeanGtk_Image_scaleNearest___lam__0___boxed ← lp_lean_x2dgtk_LeanGtk_Image_genByte` |
| Other | 1 | `__GI__dl_debug_state ← dl_main ← _dl_sysdep_start ← _dl_start_final ← _dl_start` |
| Other | 1 | `lean_byte_array_push ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__1___boxed ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Image_ofFn` |
| Other | 1 | `lean_alloc_small_object_core ← lp_lean_x2dgtk_LeanGtk_Surface_get ← lp_lean_x2dgtk_LeanGtk_Image_scaleNearest___lam__0 ← lp_lean_x2dgtk_LeanGtk_Image_scaleNearest___lam__0___boxed ← lp_lean_x2dgtk_LeanGtk_Image_genByte` |
| Other | 1 | `l_Int_toNat ← lp_lean_x2dgtk_LeanGtk_Surface_chanAt ← lp_lean_x2dgtk_LeanGtk_Surface_get ← lp_lean_x2dgtk_LeanGtk_Image_scaleNearest___lam__0 ← lp_lean_x2dgtk_LeanGtk_Image_scaleNearest___lam__0___boxed` |
| Wait | 19 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |
| Wait | 19 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |
| Wait | 1 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __GI___clock_nanosleep ← __GI___nanosleep ← std::__1::this_thread::sleep_for(std::__1::chrono::duration<long long, std::__1::ratio<1l, 1000000000l> > const&)` |

#### S4

`gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args /tmp/gtk103-arm/.lake/build/bin/bench S4 1`

142 stops, 424 thread observations, 282 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 142 | 141 | 1 | `__syscall_cancel_arch` (141) |
| 2 | 141 | 141 | 0 | `__syscall_cancel_arch` (141) |
| 3 | 141 | 0 | 141 | `lean_apply_1` (19) |

| Inclusive hits outside waits | Function |
|---:|---|
| 141 | `_lean_main` |
| 141 | `lean::lthread::imp::_main(void*)` |
| 141 | `lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| 141 | `lp_lean_x2dgtk___private_Tests_Bench_Images_0__Tests_Bench_Images_scrolling` |
| 141 | `start_thread` |
| 141 | `std::__1::__function::__func<lean_run_main::$_0, void ()>::operator()[abi:nqe230101]()` |
| 136 | `thread_start` |
| 134 | `lp_lean_x2dgtk_LeanGtk_Runtime_publish___redArg` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 9 | `l_Int_toNat ← lp_lean_x2dgtk_LeanGtk_Surface_chanAt ← lp_lean_x2dgtk_LeanGtk_Surface_get ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Other | 8 | `lean_apply_1 ← lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk_LeanGtk_GridDraw_Draw_run ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Other | 7 | `lp_lean_x2dgtk_LeanGtk_Surface_chanAt ← lp_lean_x2dgtk_LeanGtk_Surface_get ← lp_lean_x2dgtk_LeanGtk_FastNearest_Grid_sample ← lp_lean_x2dgtk_LeanGtk_FastBilinear_sampleGrid ← lp_lean_x2dgtk___private_LeanGtk_Graphics_Fast_GridDraw_0__LeanGtk_GridDraw_imageDraw___lam__0___boxed` |
| Other | 7 | `lp_lean_x2dgtk_LeanGtk_Surface_chanAt ← lp_lean_x2dgtk_LeanGtk_Surface_get ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Surface_mapRegion___lam__1___boxed` |
| Other | 7 | `lp_lean_x2dgtk_LeanGtk_Surface_instDecidableInB ← lp_lean_x2dgtk_LeanGtk_Surface_chanAt ← lp_lean_x2dgtk_LeanGtk_Surface_get ← lp_lean_x2dgtk_LeanGtk_FastNearest_Grid_sample ← lp_lean_x2dgtk_LeanGtk_FastBilinear_sampleGrid` |
| Other | 7 | `lean_apply_1 ← lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk_LeanGtk_GRegion_instDecidableContains___redArg___lam__0___boxed ← l_List_decidableBEx___redArg ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel` |
| Other | 6 | `lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk_LeanGtk_GRegion_instDecidableContains___redArg___lam__0___boxed ← l_List_decidableBEx___redArg ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Other | 5 | `lp_lean_x2dgtk_LeanGtk_Surface_off ← lp_lean_x2dgtk_LeanGtk_Surface_chanAt ← lp_lean_x2dgtk_LeanGtk_Surface_get ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Wait | 141 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |
| Wait | 141 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |

#### S5

`gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args /tmp/gtk103-arm/.lake/build/bin/bench S5 20`

177 stops, 529 thread observations, 352 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 177 | 176 | 1 | `__syscall_cancel_arch` (176) |
| 2 | 176 | 176 | 0 | `__syscall_cancel_arch` (176) |
| 3 | 176 | 0 | 176 | `lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_octet` (45) |

| Inclusive hits outside waits | Function |
|---:|---|
| 176 | `_lean_main` |
| 176 | `lp_lean_x2dgtk___private_Tests_Bench_Motion_0__Tests_Bench_Motion_typing` |
| 175 | `lp_lean_x2dgtk_LeanGtk_Runtime_stepWith___redArg` |
| 172 | `std::__1::__function::__func<lean_run_main::$_0, void ()>::operator()[abi:nqe230101]()` |
| 166 | `lp_lean_x2dgtk___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Tests_Bench_Motion_0__Tests_Bench_Motion_typing_spec__0___redArg` |
| 159 | `lean::lthread::imp::_main(void*)` |
| 142 | `start_thread` |
| 117 | `thread_start` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 15 | `lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_octet ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_start ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_upperBound ← lp_lean_x2dgtk_LeanGtk_Unicode_RangeTable_lookup ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Grapheme_0__LeanGtk_Grapheme_step` |
| Other | 14 | `lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_octet ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_start ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_upperBound ← lp_lean_x2dgtk_LeanGtk_Unicode_RangeTable_lookup ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_LineBreak_0__LeanGtk_Unicode_LineBreak_classOf` |
| Other | 7 | `lp_lean_x2dgtk_LeanGtk_Sfnt_group12Find ← lp_lean_x2dgtk___private_LeanGtk_Text_Font_Cmap_0__LeanGtk_Sfnt_CmapRecord_lookup ← lp_lean_x2dgtk_LeanGtk_Sfnt_Cmap_lookupIn ← lp_lean_x2dgtk_LeanGtk_Sfnt_Cmap_glyphOfUnicode ← lp_lean_x2dgtk_LeanGtk_Fallback_lookup` |
| Other | 7 | `lean_alloc_small_object_core ← lp_lean_x2dgtk_LeanGtk_Sfnt_u32At ← lp_lean_x2dgtk_LeanGtk_Sfnt_group12Find ← lp_lean_x2dgtk___private_LeanGtk_Text_Font_Cmap_0__LeanGtk_Sfnt_CmapRecord_lookup ← lp_lean_x2dgtk_LeanGtk_Sfnt_Cmap_lookupIn` |
| Other | 7 | `lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_octet ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_start ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_upperBound ← lp_lean_x2dgtk_LeanGtk_Unicode_RangeTable_lookup ← lp_lean_x2dgtk_LeanGtk_LineBreak_mandatory___redArg` |
| Other | 7 | `lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_upperBound ← lp_lean_x2dgtk_LeanGtk_Unicode_RangeTable_lookup ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_LineBreak_0__LeanGtk_Unicode_LineBreak_classOf ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_LineBreak_0__LeanGtk_Unicode_LineBreak_step ← lp_lean_x2dgtk_WellFounded_opaqueFix_u2083___at___00LeanGtk_Unicode_LineBreak_boundaries_spec__0___redArg` |
| Other | 7 | `lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_start ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_upperBound ← lp_lean_x2dgtk_LeanGtk_Unicode_RangeTable_lookup ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Grapheme_0__LeanGtk_Grapheme_step ← lp_lean_x2dgtk_WellFounded_opaqueFix_u2083___at___00LeanGtk_Grapheme_clusters_spec__0___redArg` |
| Other | 6 | `lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_octet ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_start ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_upperBound ← lp_lean_x2dgtk_LeanGtk_Unicode_RangeTable_lookup ← lp_lean_x2dgtk_LeanGtk_Unicode_extendedPictographic` |
| Wait | 176 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |
| Wait | 176 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |

#### S6

`gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args /tmp/gtk103-arm/.lake/build/bin/bench S6 200`

162 stops, 484 thread observations, 322 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 162 | 161 | 1 | `__syscall_cancel_arch` (161) |
| 2 | 161 | 161 | 0 | `__syscall_cancel_arch` (161) |
| 3 | 161 | 0 | 161 | `lean_apply_1` (35) |

| Inclusive hits outside waits | Function |
|---:|---|
| 159 | `lp_lean_x2dgtk_LeanGtk_Runtime_render___redArg` |
| 158 | `lp_lean_x2dgtk_LeanGtk_Runtime_publish___redArg` |
| 157 | `lp_lean_x2dgtk_LeanGtk_Runtime_stepWith___redArg` |
| 153 | `lp_lean_x2dgtk___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Tests_Bench_Motion_0__Tests_Bench_Motion_animate_spec__0___redArg` |
| 152 | `lp_lean_x2dgtk___private_Tests_Bench_Motion_0__Tests_Bench_Motion_animate` |
| 147 | `_lean_main` |
| 145 | `lp_lean_x2dgtk_LeanGtk_Presentation_present___redArg` |
| 141 | `std::__1::__function::__func<lean_run_main::$_0, void ()>::operator()[abi:nqe230101]()` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 29 | `lean_apply_1 ← lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk___private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_clipped___lam__0 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1 ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel` |
| Other | 19 | `lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk___private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_clipped___lam__0 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1 ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Other | 9 | `lean_apply_2 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1 ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Surface_mapRegion___lam__1___boxed` |
| Other | 7 | `lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1 ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Surface_mapRegion___lam__1___boxed ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Other | 5 | `lean_dec_ref_cold ← lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk___private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_clipped___lam__0 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1 ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel` |
| Other | 4 | `mi_free ← lean_dec_ref_cold ← lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk___private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_clipped___lam__0 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1` |
| Other | 4 | `__gmpz_add ← lean::mpz::mpz(unsigned long) ← lean_nat_gcd ← l_Rat_mul ← lp_lean_x2dgtk_LeanGtk_Aff_apply` |
| Other | 4 | `lean_alloc_small_object_core ← lp_lean_x2dgtk___private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_clipped___lam__0 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1 ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Wait | 161 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |
| Wait | 161 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |

#### S7

`gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args /tmp/gtk103-arm/.lake/build/bin/bench S7 2`

4 stops, 10 thread observations, 6 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 4 | 3 | 1 | `__syscall_cancel_arch` (3) |
| 2 | 3 | 3 | 0 | `__syscall_cancel_arch` (3) |
| 3 | 3 | 0 | 3 | `mi_free` (1) |

| Inclusive hits outside waits | Function |
|---:|---|
| 2 | `lean::lthread::imp::_main(void*)` |
| 2 | `lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| 2 | `lp_lean_x2dgtk_LeanGtk_Presentation_clippedRaster` |
| 2 | `lp_lean_x2dgtk_LeanGtk_Presentation_surfaceChoice___redArg` |
| 2 | `lp_lean_x2dgtk_LeanGtk_Presentation_surfacePresent___redArg` |
| 2 | `lp_lean_x2dgtk_LeanGtk_Runtime_publish___redArg` |
| 2 | `lp_lean_x2dgtk_LeanGtk_Runtime_render___redArg` |
| 2 | `lp_lean_x2dgtk_LeanGtk_Runtime_stepWith___redArg` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 1 | `__GI__dl_debug_state ← dl_main ← _dl_sysdep_start ← _dl_start_final ← _dl_start` |
| Other | 1 | `mi_free ← lean_dec_ref_cold ← lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk_LeanGtk_Mask_get ← lp_lean_x2dgtk___private_LeanGtk_Tree_Fast_Spans_0__LeanGtk_Spans_source` |
| Other | 1 | `__memcpy_generic ← lean_byte_array_copy_slice ← lp_lean_x2dgtk___private_LeanGtk_Graphics_Fast_Solid_0__LeanGtk_FastSolid_bytes___lam__0___boxed ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_FastSolid_image` |
| Other | 1 | `__GI___libc_realloc ← __gmp_default_reallocate ← __gmpz_realloc ← __gmpz_add ← lean::mpz::mpz(unsigned long)` |
| Wait | 3 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |
| Wait | 3 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |

#### S8

`scripts/with-xvfb.sh gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args /tmp/gtk103-arm/.lake/build/bin/bench S8`

728 stops, 2182 thread observations, 2178 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 728 | 727 | 1 | `__syscall_cancel_arch` (727) |
| 2 | 727 | 727 | 0 | `__syscall_cancel_arch` (727) |
| 3 | 727 | 724 | 3 | `__syscall_cancel_arch` (724) |

| Inclusive hits outside waits | Function |
|---:|---|
| 2 | `lp_lean_x2dgtk_LeanGtk_Presentation_surfacePresent___redArg` |
| 2 | `lp_lean_x2dgtk_LeanGtk_Runtime_publishWindow___redArg` |
| 2 | `lp_lean_x2dgtk_LeanGtk_Runtime_publish___redArg` |
| 2 | `lp_lean_x2dgtk_LeanGtk_Runtime_render___redArg` |
| 2 | `lp_lean_x2dgtk_LeanGtk_Windows_resume___redArg` |
| 2 | `lp_lean_x2dgtk___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_LeanGtk_App_Windows_0__LeanGtk_Windows_publish_spec__1___redArg` |
| 2 | `lp_lean_x2dgtk___private_LeanGtk_App_Windows_0__LeanGtk_Windows_publish___redArg` |
| 1 | `__GI__dl_debug_state` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 1 | `__GI__dl_debug_state ← dl_main ← _dl_sysdep_start ← _dl_start_final ← _dl_start` |
| Other | 1 | `lp_lean_x2dgtk_LeanGtk_Surface_off ← lp_lean_x2dgtk_LeanGtk_Surface_rectBytes___lam__0 ← lp_lean_x2dgtk_LeanGtk_Surface_rectBytes___lam__0___boxed ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__0 ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Other | 1 | `__gmpz_realloc ← __gmpz_gcd ← lean_nat_gcd ← l_Rat_add ← lp_lean_x2dgtk_LeanGtk_elevate` |
| Other | 1 | `mi_theap_collect_ex(mi_theap_s*, mi_collect_e) ← _mi_thread_done(mi_theap_s*) ← __GI___nptl_deallocate_tsd ← start_thread ← thread_start` |
| Wait | 727 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |
| Wait | 727 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |
| Wait | 724 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI___poll ← lgtk_poll` |
