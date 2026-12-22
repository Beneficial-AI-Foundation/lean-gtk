### All-thread stack sampling

Collected 2026-12-22T14:44:01.909056+00:00 at `b66e46c5c5eb1a01171a3d9e877c5cd5105d1657` on `Linux-7.0.14-sailor.8-arm64-16k-aarch64-with-glibc2.41` with `GNU gdb (Debian 16.3-1) 16.3`.

`scripts/profile.sh --reference .lake/build/bin/bench --candidate /tmp/gtk108-arm/.lake/build/bin/bench --frames S3=120 --interval-ms 10 --out .lake/profile108.md`

GDB pauses every thread after 10 ms of requested run time per stop. The depth limit is 24. The top 8 entries per ranking are shown. Sampling spans process startup, setup, warm-up and measured work through exit. Debugger pauses invalidate frame timings.

One observation is one thread at one stop. Wait stacks contain a recognized futex, condition, join, sleep, poll or select symbol. This heuristic cannot measure CPU use. Inclusive counts credit each distinct function once per other stack. Stack rankings group the first five frames starting at the leaf.

### Reference arm

`.lake/build/bin/bench` SHA-256 `1017d79c887563ef72203aa8bc364728a3a171bb7af64d22afacb1f26b4ea88b`

#### S1

`gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args .lake/build/bin/bench S1 1`

4 stops, 10 thread observations, 6 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 4 | 3 | 1 | `__syscall_cancel_arch` (3) |
| 2 | 3 | 3 | 0 | `__syscall_cancel_arch` (3) |
| 3 | 3 | 0 | 3 | `__GI___libc_realloc` (1) |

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
| Other | 1 | `__GI___libc_realloc ← __gmp_default_reallocate ← __gmpz_realloc ← __gmpz_add ← lean::mpz::mpz(unsigned long)` |
| Other | 1 | `lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1 ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Surface_mapRegion___lam__1___boxed` |
| Other | 1 | `lean_apply_1 ← lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk_LeanGtk_GRegion_instDecidableContains___redArg___lam__0___boxed ← l_List_decidableBEx___redArg ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel` |
| Wait | 3 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |
| Wait | 3 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |

#### S1.4k

`gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args .lake/build/bin/bench S1.4k 1`

4 stops, 10 thread observations, 6 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 4 | 3 | 1 | `__syscall_cancel_arch` (3) |
| 2 | 3 | 3 | 0 | `__syscall_cancel_arch` (3) |
| 3 | 3 | 0 | 3 | `tcache_try_malloc` (1) |

| Inclusive hits outside waits | Function |
|---:|---|
| 2 | `lean::lthread::imp::_main(void*)` |
| 2 | `lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| 2 | `lp_lean_x2dgtk_LeanGtk_Presentation_surfaceChoice___redArg` |
| 2 | `lp_lean_x2dgtk_LeanGtk_Presentation_surfacePresent___redArg` |
| 2 | `lp_lean_x2dgtk_LeanGtk_Runtime_publish___redArg` |
| 2 | `lp_lean_x2dgtk_LeanGtk_Runtime_render___redArg` |
| 2 | `lp_lean_x2dgtk_LeanGtk_Runtime_stepWith___redArg` |
| 2 | `lp_lean_x2dgtk_LeanGtk_Surface_mapRegion` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 1 | `__GI__dl_debug_state ← dl_main ← _dl_sysdep_start ← _dl_start_final ← _dl_start` |
| Other | 1 | `tcache_try_malloc ← __GI___libc_malloc ← __gmp_default_allocate ← __gmpz_init_set_ui ← lean::mpz::mpz(unsigned long)` |
| Other | 1 | `lp_lean_x2dgtk_LeanGtk_Surface_set ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Surface_mapRegion___lam__1___boxed ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Other | 1 | `lean_apply_2 ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Surface_mapRegion___lam__1___boxed ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Surface_mapRegion` |
| Wait | 3 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |
| Wait | 3 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |

#### S2

`gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args .lake/build/bin/bench S2 20`

250 stops, 748 thread observations, 498 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 250 | 249 | 1 | `__syscall_cancel_arch` (249) |
| 2 | 249 | 249 | 0 | `__syscall_cancel_arch` (249) |
| 3 | 249 | 0 | 249 | `lean_apply_1` (77) |

| Inclusive hits outside waits | Function |
|---:|---|
| 249 | `lp_lean_x2dgtk_LeanGtk_Runtime_render___redArg` |
| 248 | `lp_lean_x2dgtk_LeanGtk_Runtime_publish___redArg` |
| 245 | `lean::lthread::imp::_main(void*)` |
| 245 | `lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| 245 | `lp_lean_x2dgtk_LeanGtk_Runtime_stepWith___redArg` |
| 245 | `lp_lean_x2dgtk___private_Tests_Bench_Layout_0__Tests_Bench_Layout_scroll` |
| 245 | `start_thread` |
| 245 | `std::__1::__function::__func<lean_run_main::$_0, void ()>::operator()[abi:nqe230101]()` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 52 | `lean_apply_1 ← lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk___private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_clipped___lam__0 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1` |
| Other | 21 | `lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk___private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_clipped___lam__0 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1 ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel` |
| Other | 12 | `lean_apply_2 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1 ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Other | 11 | `lp_lean_x2dgtk_LeanGtk_Surface_instDecidableInB ← lp_lean_x2dgtk_LeanGtk_Surface_chanAt ← lp_lean_x2dgtk_LeanGtk_Surface_get ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Other | 8 | `lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk_LeanGtk_Mask_get ← lp_lean_x2dgtk___private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_blend ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1` |
| Other | 7 | `lean_dec_ref_cold ← lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk___private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_clipped___lam__0 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1` |
| Other | 7 | `lp_lean_x2dgtk___private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_clipped___lam__0 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1 ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Other | 7 | `lean_apply_1 ← lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk_LeanGtk_Mask_get ← lp_lean_x2dgtk___private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_blend ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1` |
| Wait | 249 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |
| Wait | 249 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |

#### S3

`gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args .lake/build/bin/bench S3 120`

180 stops, 538 thread observations, 494 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 180 | 179 | 1 | `__syscall_cancel_arch` (179) |
| 2 | 179 | 179 | 0 | `__syscall_cancel_arch` (179) |
| 3 | 179 | 136 | 43 | `__syscall_cancel_arch` (136) |

| Inclusive hits outside waits | Function |
|---:|---|
| 43 | `_lean_main` |
| 43 | `lean::lthread::imp::_main(void*)` |
| 43 | `lp_lean_x2dgtk___private_Tests_Bench_Images_0__Tests_Bench_Images_indexed` |
| 43 | `start_thread` |
| 43 | `std::__1::__function::__func<lean_run_main::$_0, void ()>::operator()[abi:nqe230101]()` |
| 43 | `thread_start` |
| 25 | `lp_lean_x2dgtk___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Tests_Bench_Images_0__Tests_Bench_Images_indexed_spec__0_spec__0___redArg` |
| 24 | `lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 15 | `__kernel_clock_gettime ← __GI___clock_gettime ← std::__1::chrono::steady_clock::now() ← lean_io_mono_nanos_now ← lp_lean_x2dgtk___private_Init_While_0__repeatM_erased___at___00__private_Tests_Bench_Images_0__Tests_Bench_Images_waitUntil_spec__0___redArg` |
| Other | 4 | `l_Int_toNat ← lp_lean_x2dgtk_LeanGtk_Surface_chanAt ← lp_lean_x2dgtk_LeanGtk_Surface_get ← lp_lean_x2dgtk_LeanGtk_Image_scaleNearest___lam__0 ← lp_lean_x2dgtk_LeanGtk_Image_scaleNearest___lam__0___boxed` |
| Other | 4 | `lean_byte_array_push ← lp_lean_x2dgtk___private_LeanGtk_Graphics_Fast_Triple_0__LeanGtk_Image_Fast_Triple_loop___redArg ← lp_lean_x2dgtk_LeanGtk_Image_Fast_Triple_row ← lp_lean_x2dgtk___private_LeanGtk_Graphics_Fast_Image_0__LeanGtk_Image_Fast_tripleBytes___lam__0___boxed ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Other | 3 | `mi_free ← lean_dec_ref_cold ← lp_lean_x2dgtk_LeanGtk_Image_genByte ← lp_lean_x2dgtk_LeanGtk_Image_genByte___boxed ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__0` |
| Other | 3 | `lean_byte_array_push ← lp_lean_x2dgtk___private_LeanGtk_Tree_PixelStore_0__LeanGtk_PixelBuffer_Fast_scan___at___00LeanGtk_PixelBuffer_Fast_decode_spec__0 ← lp_lean_x2dgtk_LeanGtk_PixelBuffer_Fast_decode ← lp_lean_x2dgtk_LeanGtk_PixelStore_decode ← lp_lean_x2dgtk_LeanGtk_PixelView_checked___redArg` |
| Other | 2 | `lean_apply_2 ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__0 ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__1___boxed ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Other | 2 | `lp_lean_x2dgtk_LeanGtk_Image_scaleNearest___lam__0 ← lp_lean_x2dgtk_LeanGtk_Image_scaleNearest___lam__0___boxed ← lp_lean_x2dgtk_LeanGtk_Image_genByte ← lp_lean_x2dgtk_LeanGtk_Image_genByte___boxed ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__0` |
| Other | 2 | `lp_lean_x2dgtk_LeanGtk_Surface_chanAt ← lp_lean_x2dgtk_LeanGtk_Surface_get ← lp_lean_x2dgtk_LeanGtk_Image_scaleNearest___lam__0 ← lp_lean_x2dgtk_LeanGtk_Image_scaleNearest___lam__0___boxed ← lp_lean_x2dgtk_LeanGtk_Image_genByte` |
| Wait | 179 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |
| Wait | 179 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |
| Wait | 136 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __GI___clock_nanosleep ← __GI___nanosleep ← std::__1::this_thread::sleep_for(std::__1::chrono::duration<long long, std::__1::ratio<1l, 1000000000l> > const&)` |

#### S4

`gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args .lake/build/bin/bench S4 1`

2224 stops, 6670 thread observations, 4446 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 2224 | 2223 | 1 | `__syscall_cancel_arch` (2223) |
| 2 | 2223 | 2223 | 0 | `__syscall_cancel_arch` (2223) |
| 3 | 2223 | 0 | 2223 | `__GI___libc_free` (277) |

| Inclusive hits outside waits | Function |
|---:|---|
| 2220 | `lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| 2213 | `lp_lean_x2dgtk_LeanGtk_Runtime_publish___redArg` |
| 2213 | `lp_lean_x2dgtk_LeanGtk_Runtime_render___redArg` |
| 2204 | `lp_lean_x2dgtk_LeanGtk_Runtime_stepWith___redArg` |
| 2197 | `lp_lean_x2dgtk_LeanGtk_Surface_mapRegion` |
| 2197 | `lp_lean_x2dgtk_LeanGtk_Surface_mapRegion___lam__1___boxed` |
| 2196 | `lp_lean_x2dgtk_LeanGtk_Surface_mapPixel` |
| 2138 | `lp_lean_x2dgtk___private_Tests_Bench_Images_0__Tests_Bench_Images_scrolling` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 98 | `__GI___libc_realloc ← __gmp_default_reallocate ← __gmpz_realloc ← __gmpz_add ← lean::mpz::mpz(unsigned long)` |
| Other | 94 | `__gmpn_gcd_11 ← __gmpn_gcd_1 ← __gmpz_gcd ← lean_nat_gcd ← l_Rat_mul` |
| Other | 82 | `__GI___libc_free ← lean::mpz::~mpz() ← lean::mpz::mpz(unsigned long) ← lean_nat_gcd ← l_Rat_mul` |
| Other | 81 | `tcache_get_n ← tcache_get ← tcache_try_malloc ← __GI___libc_malloc ← __gmp_default_allocate` |
| Other | 78 | `__GI___libc_malloc ← __gmp_default_allocate ← __gmpz_init_set_ui ← lean::mpz::mpz(unsigned long) ← lean_nat_gcd` |
| Other | 71 | `tcache_free ← _int_free ← __GI___libc_free ← lean::mpz::~mpz() ← lean_nat_gcd` |
| Other | 62 | `__gmpz_realloc ← __gmpz_add ← lean::mpz::mpz(unsigned long) ← lean_nat_gcd ← l_Rat_mul` |
| Other | 55 | `__GI___libc_free ← lean::mpz::~mpz() ← lean_nat_gcd ← l_Rat_mul ← lp_lean_x2dgtk_LeanGtk_Aff_mul` |
| Wait | 2223 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |
| Wait | 2223 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |

#### S5

`gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args .lake/build/bin/bench S5 20`

182 stops, 544 thread observations, 362 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 182 | 181 | 1 | `__syscall_cancel_arch` (181) |
| 2 | 181 | 181 | 0 | `__syscall_cancel_arch` (181) |
| 3 | 181 | 0 | 181 | `lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_octet` (43) |

| Inclusive hits outside waits | Function |
|---:|---|
| 178 | `_lean_main` |
| 178 | `lp_lean_x2dgtk___private_Tests_Bench_Motion_0__Tests_Bench_Motion_typing` |
| 177 | `lp_lean_x2dgtk_LeanGtk_Runtime_stepWith___redArg` |
| 176 | `std::__1::__function::__func<lean_run_main::$_0, void ()>::operator()[abi:nqe230101]()` |
| 170 | `lp_lean_x2dgtk___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Tests_Bench_Motion_0__Tests_Bench_Motion_typing_spec__0___redArg` |
| 160 | `lean::lthread::imp::_main(void*)` |
| 137 | `start_thread` |
| 120 | `thread_start` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 16 | `lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_octet ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_start ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_upperBound ← lp_lean_x2dgtk_LeanGtk_Unicode_RangeTable_lookup ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Grapheme_0__LeanGtk_Grapheme_step` |
| Other | 12 | `lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_octet ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_start ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_upperBound ← lp_lean_x2dgtk_LeanGtk_Unicode_RangeTable_lookup ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_LineBreak_0__LeanGtk_Unicode_LineBreak_classOf` |
| Other | 7 | `lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_octet ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_start ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_upperBound ← lp_lean_x2dgtk_LeanGtk_Unicode_RangeTable_lookup ← lp_lean_x2dgtk_LeanGtk_LineBreak_mandatory___redArg` |
| Other | 6 | `lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_upperBound ← lp_lean_x2dgtk_LeanGtk_Unicode_RangeTable_lookup ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_LineBreak_0__LeanGtk_Unicode_LineBreak_classOf ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_LineBreak_0__LeanGtk_Unicode_LineBreak_step ← lp_lean_x2dgtk_WellFounded_opaqueFix_u2083___at___00LeanGtk_Unicode_LineBreak_boundaries_spec__0___redArg` |
| Other | 5 | `lp_lean_x2dgtk_LeanGtk_Sfnt_group12Find ← lp_lean_x2dgtk___private_LeanGtk_Text_Font_Cmap_0__LeanGtk_Sfnt_CmapRecord_lookup ← lp_lean_x2dgtk_LeanGtk_Sfnt_Cmap_lookupIn ← lp_lean_x2dgtk_LeanGtk_Sfnt_Cmap_glyphOfUnicode ← lp_lean_x2dgtk_LeanGtk_Fallback_lookup` |
| Other | 5 | `lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_start ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_upperBound ← lp_lean_x2dgtk_LeanGtk_Unicode_RangeTable_lookup ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Grapheme_0__LeanGtk_Grapheme_step ← lp_lean_x2dgtk_WellFounded_opaqueFix_u2083___at___00LeanGtk_Grapheme_clusters_spec__0___redArg` |
| Other | 5 | `lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_start ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_upperBound ← lp_lean_x2dgtk_LeanGtk_Unicode_RangeTable_lookup ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_LineBreak_0__LeanGtk_Unicode_LineBreak_classOf ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_LineBreak_0__LeanGtk_Unicode_LineBreak_step` |
| Other | 4 | `lean_alloc_small_object_core ← lp_lean_x2dgtk_LeanGtk_Sfnt_u32At ← lp_lean_x2dgtk_LeanGtk_Sfnt_group12Find ← lp_lean_x2dgtk___private_LeanGtk_Text_Font_Cmap_0__LeanGtk_Sfnt_CmapRecord_lookup ← lp_lean_x2dgtk_LeanGtk_Sfnt_Cmap_lookupIn` |
| Wait | 181 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |
| Wait | 181 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |

#### S6

`gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args .lake/build/bin/bench S6 200`

154 stops, 460 thread observations, 306 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 154 | 153 | 1 | `__syscall_cancel_arch` (153) |
| 2 | 153 | 153 | 0 | `__syscall_cancel_arch` (153) |
| 3 | 153 | 0 | 153 | `lean_apply_1` (22) |

| Inclusive hits outside waits | Function |
|---:|---|
| 152 | `lp_lean_x2dgtk_LeanGtk_Runtime_render___redArg` |
| 151 | `lp_lean_x2dgtk_LeanGtk_Runtime_publish___redArg` |
| 147 | `lp_lean_x2dgtk_LeanGtk_Runtime_stepWith___redArg` |
| 145 | `lp_lean_x2dgtk___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Tests_Bench_Motion_0__Tests_Bench_Motion_animate_spec__0___redArg` |
| 144 | `lp_lean_x2dgtk_LeanGtk_Presentation_present___redArg` |
| 140 | `lp_lean_x2dgtk___private_Tests_Bench_Motion_0__Tests_Bench_Motion_animate` |
| 132 | `_lean_main` |
| 125 | `std::__1::__function::__func<lean_run_main::$_0, void ()>::operator()[abi:nqe230101]()` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 19 | `lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk___private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_clipped___lam__0 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1 ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Other | 18 | `lean_apply_1 ← lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk___private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_clipped___lam__0 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1 ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel` |
| Other | 15 | `lean_apply_2 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1 ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Surface_mapRegion___lam__1___boxed` |
| Other | 7 | `lp_lean_x2dgtk___private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_clipped___lam__0 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1 ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Surface_mapRegion___lam__1___boxed` |
| Other | 5 | `lean_alloc_small_object_core ← lp_lean_x2dgtk___private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_clipped___lam__0 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1 ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Other | 5 | `mi_free ← lean_dec_ref_cold ← lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk___private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_clipped___lam__0 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1` |
| Other | 5 | `lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1 ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Surface_mapRegion___lam__1___boxed ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Other | 5 | `lean_dec_ref_cold ← lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk___private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_clipped___lam__0 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1 ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel` |
| Wait | 153 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |
| Wait | 153 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |

#### S7

`gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args .lake/build/bin/bench S7 2`

12 stops, 34 thread observations, 22 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 12 | 11 | 1 | `__syscall_cancel_arch` (11) |
| 2 | 11 | 11 | 0 | `__syscall_cancel_arch` (11) |
| 3 | 11 | 0 | 11 | `lean_apply_2` (2) |

| Inclusive hits outside waits | Function |
|---:|---|
| 8 | `lp_lean_x2dgtk_LeanGtk_Runtime_render___redArg` |
| 7 | `lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| 7 | `lp_lean_x2dgtk_LeanGtk_Presentation_surfaceChoice___redArg` |
| 7 | `lp_lean_x2dgtk_LeanGtk_Presentation_surfacePresent___redArg` |
| 7 | `lp_lean_x2dgtk_LeanGtk_Runtime_publish___redArg` |
| 7 | `lp_lean_x2dgtk_LeanGtk_Runtime_stepWith___redArg` |
| 7 | `lp_lean_x2dgtk_LeanGtk_Surface_mapPixel` |
| 7 | `lp_lean_x2dgtk_LeanGtk_Surface_mapRegion` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 1 | `__GI__dl_debug_state ← dl_main ← _dl_sysdep_start ← _dl_start_final ← _dl_start` |
| Other | 1 | `lp_lean_x2dgtk_LeanGtk_Raster_crossings___lam__0___boxed ← l___private_Init_Data_Array_Sort_Basic_0__Array_MergeSort_Internal_merge_go___redArg ← l_Subarray_mergeSort___redArg ← lp_lean_x2dgtk_LeanGtk_Raster_sampleLoop ← lp_lean_x2dgtk_LeanGtk_Raster_rowStep` |
| Other | 1 | `lean_dec_ref_cold ← lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk___private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_clipped___lam__0 ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Other | 1 | `lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1 ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel` |
| Other | 1 | `__gmpz_add ← lean::mpz::mpz(unsigned long) ← lean_nat_gcd ← l_Rat_add ← lp_lean_x2dgtk_LeanGtk_elevate` |
| Other | 1 | `lean_apply_2 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1 ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Other | 1 | `mi_free ← lean_dec_ref_cold ← lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk_LeanGtk_Mask_get ← lp_lean_x2dgtk___private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_blend` |
| Other | 1 | `lean_apply_1 ← lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk_LeanGtk_Mask_get ← lp_lean_x2dgtk___private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_blend ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__3` |
| Wait | 11 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |
| Wait | 11 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |

#### S8

`scripts/with-xvfb.sh gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args .lake/build/bin/bench S8`

725 stops, 2173 thread observations, 2168 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 725 | 724 | 1 | `__syscall_cancel_arch` (724) |
| 2 | 724 | 724 | 0 | `__syscall_cancel_arch` (724) |
| 3 | 724 | 720 | 4 | `__syscall_cancel_arch` (720) |

| Inclusive hits outside waits | Function |
|---:|---|
| 3 | `lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| 3 | `lp_lean_x2dgtk_LeanGtk_Presentation_surfaceChoice___redArg` |
| 3 | `lp_lean_x2dgtk_LeanGtk_Presentation_surfacePresent___redArg` |
| 3 | `lp_lean_x2dgtk_LeanGtk_Runtime_publishWindow___redArg` |
| 3 | `lp_lean_x2dgtk_LeanGtk_Runtime_publish___redArg` |
| 3 | `lp_lean_x2dgtk_LeanGtk_Runtime_render___redArg` |
| 3 | `lp_lean_x2dgtk_LeanGtk_Windows_resume___redArg` |
| 3 | `lp_lean_x2dgtk_LeanGtk_X11_Multi_step___redArg` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 1 | `__GI__dl_debug_state ← dl_main ← _dl_sysdep_start ← _dl_start_final ← _dl_start` |
| Other | 1 | `lean_apply_1 ← lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk___private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_clipped___lam__0 ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Other | 1 | `__gmpn_gcd_11 ← __gmpn_gcd_1 ← __gmpz_gcd ← lean_nat_gcd ← l_Rat_add` |
| Other | 1 | `lean_apply_2 ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__1___boxed ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Surface_rectBytes` |
| Other | 1 | `lp_lean_x2dgtk_LeanGtk_Mask_get ← lp_lean_x2dgtk___private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_blend ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1` |
| Wait | 724 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |
| Wait | 724 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |
| Wait | 720 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI___poll ← lgtk_poll` |

### Candidate arm

`/tmp/gtk108-arm/.lake/build/bin/bench` SHA-256 `fbf91fc27abb93474b178dd66bf73da96c00b825c8c1fb4f1b87c93d7016f720`

#### S1

`gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args /tmp/gtk108-arm/.lake/build/bin/bench S1 1`

2 stops, 4 thread observations, 2 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 2 | 1 | 1 | `__GI__dl_debug_state` (1) |
| 2 | 1 | 1 | 0 | `__syscall_cancel_arch` (1) |
| 3 | 1 | 0 | 1 | `lean::mpz::~mpz()` (1) |

| Inclusive hits outside waits | Function |
|---:|---|
| 1 | `__GI__dl_debug_state` |
| 1 | `_dl_start` |
| 1 | `_dl_start_final` |
| 1 | `_dl_sysdep_start` |
| 1 | `_start` |
| 1 | `dl_main` |
| 1 | `l_Rat_mul` |
| 1 | `lean::mpz::~mpz()` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 1 | `__GI__dl_debug_state ← dl_main ← _dl_sysdep_start ← _dl_start_final ← _dl_start` |
| Other | 1 | `lean::mpz::~mpz() ← lean_nat_gcd ← l_Rat_mul ← lp_lean_x2dgtk_LeanGtk_Aff_apply ← lp_lean_x2dgtk_LeanGtk_Raster_PState_step` |
| Wait | 1 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |
| Wait | 1 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |

#### S1.4k

`gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args /tmp/gtk108-arm/.lake/build/bin/bench S1.4k 1`

2 stops, 4 thread observations, 2 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 2 | 1 | 1 | `__GI__dl_debug_state` (1) |
| 2 | 1 | 1 | 0 | `__syscall_cancel_arch` (1) |
| 3 | 1 | 0 | 1 | `lean::mpz::~mpz()` (1) |

| Inclusive hits outside waits | Function |
|---:|---|
| 1 | `__GI__dl_debug_state` |
| 1 | `_dl_start` |
| 1 | `_dl_start_final` |
| 1 | `_dl_sysdep_start` |
| 1 | `_start` |
| 1 | `dl_main` |
| 1 | `l_Rat_mul` |
| 1 | `lean::mpz::~mpz()` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 1 | `__GI__dl_debug_state ← dl_main ← _dl_sysdep_start ← _dl_start_final ← _dl_start` |
| Other | 1 | `lean::mpz::~mpz() ← lean_nat_gcd ← l_Rat_mul ← lp_lean_x2dgtk_LeanGtk_Aff_apply ← lp_lean_x2dgtk_LeanGtk_Raster_PState_step` |
| Wait | 1 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |
| Wait | 1 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |

#### S2

`gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args /tmp/gtk108-arm/.lake/build/bin/bench S2 20`

70 stops, 208 thread observations, 138 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 70 | 69 | 1 | `__syscall_cancel_arch` (69) |
| 2 | 69 | 69 | 0 | `__syscall_cancel_arch` (69) |
| 3 | 69 | 0 | 69 | `lean_apply_1` (21) |

| Inclusive hits outside waits | Function |
|---:|---|
| 69 | `lp_lean_x2dgtk_LeanGtk_Presentation_present___redArg` |
| 69 | `lp_lean_x2dgtk_LeanGtk_Runtime_render___redArg` |
| 68 | `lp_lean_x2dgtk_LeanGtk_Runtime_publish___redArg` |
| 67 | `lean::lthread::imp::_main(void*)` |
| 67 | `lp_lean_x2dgtk_LeanGtk_Runtime_stepWith___redArg` |
| 67 | `lp_lean_x2dgtk___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Tests_Bench_Layout_0__Tests_Bench_Layout_scroll_spec__0___redArg` |
| 67 | `lp_lean_x2dgtk___private_Tests_Bench_Layout_0__Tests_Bench_Layout_scroll` |
| 67 | `start_thread` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 8 | `lean_apply_1 ← lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk_LeanGtk_Mask_get ← lp_lean_x2dgtk___private_LeanGtk_Tree_Fast_Spans_0__LeanGtk_Spans_source ← lp_lean_x2dgtk___private_LeanGtk_Graphics_Fast_BlendRows_0__LeanGtk_Blend_loop___redArg` |
| Other | 7 | `lean_apply_1 ← lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk_LeanGtk_GRegion_instDecidableContains___redArg___lam__0___boxed ← l_List_decidableBEx___redArg ← lp_lean_x2dgtk___private_LeanGtk_Graphics_Fast_BlendRows_0__LeanGtk_Blend_loop___redArg` |
| Other | 4 | `lp_lean_x2dgtk_LeanGtk_Surface_instDecidableInB ← lp_lean_x2dgtk_LeanGtk_Surface_chanAt ← lp_lean_x2dgtk_LeanGtk_Surface_get ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Other | 4 | `lp_lean_x2dgtk_LeanGtk_Surface_rectBytes___lam__0 ← lp_lean_x2dgtk_LeanGtk_Surface_rectBytes___lam__0___boxed ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__0 ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__1___boxed` |
| Other | 3 | `lean_apply_1 ← l_List_decidableBEx___redArg ← lp_lean_x2dgtk___private_LeanGtk_Graphics_Fast_BlendRows_0__LeanGtk_Blend_loop___redArg ← lp_lean_x2dgtk___private_LeanGtk_Graphics_Fast_BlendRows_0__LeanGtk_Blend_row ← lp_lean_x2dgtk___private_LeanGtk_Graphics_Fast_BlendRows_0__LeanGtk_Blend_row___boxed` |
| Other | 3 | `lp_lean_x2dgtk_LeanGtk_Mask_get ← lp_lean_x2dgtk___private_LeanGtk_Tree_Fast_Spans_0__LeanGtk_Spans_source ← lp_lean_x2dgtk___private_LeanGtk_Graphics_Fast_BlendRows_0__LeanGtk_Blend_loop___redArg ← lp_lean_x2dgtk___private_LeanGtk_Graphics_Fast_BlendRows_0__LeanGtk_Blend_row ← lp_lean_x2dgtk___private_LeanGtk_Graphics_Fast_BlendRows_0__LeanGtk_Blend_row___boxed` |
| Other | 3 | `l_id___boxed ← lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk_LeanGtk_GRegion_instDecidableContains___redArg___lam__0___boxed ← l_List_decidableBEx___redArg ← lp_lean_x2dgtk___private_LeanGtk_Graphics_Fast_BlendRows_0__LeanGtk_Blend_loop___redArg` |
| Other | 3 | `lean_apply_1 ← lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk_LeanGtk_GRegion_instDecidableContains___redArg___lam__0___boxed ← l_List_decidableBEx___redArg ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel` |
| Wait | 69 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |
| Wait | 69 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |

#### S3

`gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args /tmp/gtk108-arm/.lake/build/bin/bench S3 120`

164 stops, 490 thread observations, 450 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 164 | 163 | 1 | `__syscall_cancel_arch` (163) |
| 2 | 163 | 163 | 0 | `__syscall_cancel_arch` (163) |
| 3 | 163 | 124 | 39 | `__syscall_cancel_arch` (124) |

| Inclusive hits outside waits | Function |
|---:|---|
| 39 | `_lean_main` |
| 39 | `lean::lthread::imp::_main(void*)` |
| 39 | `lp_lean_x2dgtk___private_Tests_Bench_Images_0__Tests_Bench_Images_indexed` |
| 39 | `start_thread` |
| 39 | `std::__1::__function::__func<lean_run_main::$_0, void ()>::operator()[abi:nqe230101]()` |
| 39 | `thread_start` |
| 23 | `lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| 22 | `lp_lean_x2dgtk___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Tests_Bench_Images_0__Tests_Bench_Images_indexed_spec__0_spec__0___redArg` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 13 | `__kernel_clock_gettime ← __GI___clock_gettime ← std::__1::chrono::steady_clock::now() ← lean_io_mono_nanos_now ← lp_lean_x2dgtk___private_Init_While_0__repeatM_erased___at___00__private_Tests_Bench_Images_0__Tests_Bench_Images_waitUntil_spec__0___redArg` |
| Other | 4 | `lp_lean_x2dgtk_LeanGtk_Surface_instDecidableInB ← lp_lean_x2dgtk_LeanGtk_Surface_chanAt ← lp_lean_x2dgtk_LeanGtk_Surface_get ← lp_lean_x2dgtk_LeanGtk_Image_scaleNearest___lam__0 ← lp_lean_x2dgtk_LeanGtk_Image_scaleNearest___lam__0___boxed` |
| Other | 4 | `lean_byte_array_push ← lp_lean_x2dgtk___private_LeanGtk_Graphics_Fast_Triple_0__LeanGtk_Image_Fast_Triple_loop___redArg ← lp_lean_x2dgtk_LeanGtk_Image_Fast_Triple_row ← lp_lean_x2dgtk___private_LeanGtk_Graphics_Fast_Image_0__LeanGtk_Image_Fast_tripleBytes___lam__0___boxed ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Other | 3 | `lp_lean_x2dgtk_LeanGtk_Surface_off ← lp_lean_x2dgtk_LeanGtk_Surface_chanAt ← lp_lean_x2dgtk_LeanGtk_Surface_get ← lp_lean_x2dgtk_LeanGtk_Image_scaleNearest___lam__0 ← lp_lean_x2dgtk_LeanGtk_Image_scaleNearest___lam__0___boxed` |
| Other | 3 | `lean_byte_array_push ← lp_lean_x2dgtk___private_LeanGtk_Tree_PixelStore_0__LeanGtk_PixelBuffer_Fast_cursor___redArg ← lp_lean_x2dgtk___private_LeanGtk_Tree_PixelStore_0__LeanGtk_PixelBuffer_Fast_indexedCursor ← lp_lean_x2dgtk_LeanGtk_PixelBuffer_Fast_decodeCursor ← lp_lean_x2dgtk_LeanGtk_PixelStore_decode` |
| Other | 2 | `lp_lean_x2dgtk_LeanGtk_Surface_chanAt ← lp_lean_x2dgtk_LeanGtk_Surface_get ← lp_lean_x2dgtk_LeanGtk_Image_scaleNearest___lam__0 ← lp_lean_x2dgtk_LeanGtk_Image_scaleNearest___lam__0___boxed ← lp_lean_x2dgtk_LeanGtk_Image_genByte` |
| Other | 2 | `lp_lean_x2dgtk___private_LeanGtk_Graphics_Fast_Triple_0__LeanGtk_Image_Fast_Triple_loop___redArg ← lp_lean_x2dgtk_LeanGtk_Image_Fast_Triple_row ← lp_lean_x2dgtk___private_LeanGtk_Graphics_Fast_Image_0__LeanGtk_Image_Fast_tripleBytes___lam__0___boxed ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk___private_LeanGtk_Graphics_Fast_Image_0__LeanGtk_Image_Fast_tripleBytes` |
| Other | 1 | `__GI__dl_debug_state ← dl_main ← _dl_sysdep_start ← _dl_start_final ← _dl_start` |
| Wait | 163 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |
| Wait | 163 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |
| Wait | 124 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __GI___clock_nanosleep ← __GI___nanosleep ← std::__1::this_thread::sleep_for(std::__1::chrono::duration<long long, std::__1::ratio<1l, 1000000000l> > const&)` |

#### S4

`gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args /tmp/gtk108-arm/.lake/build/bin/bench S4 1`

140 stops, 418 thread observations, 278 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 140 | 139 | 1 | `__syscall_cancel_arch` (139) |
| 2 | 139 | 139 | 0 | `__syscall_cancel_arch` (139) |
| 3 | 139 | 0 | 139 | `lean_apply_1` (24) |

| Inclusive hits outside waits | Function |
|---:|---|
| 139 | `_lean_main` |
| 139 | `lean::lthread::imp::_main(void*)` |
| 139 | `lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| 139 | `lp_lean_x2dgtk___private_Tests_Bench_Images_0__Tests_Bench_Images_scrolling` |
| 139 | `start_thread` |
| 139 | `std::__1::__function::__func<lean_run_main::$_0, void ()>::operator()[abi:nqe230101]()` |
| 133 | `lp_lean_x2dgtk_LeanGtk_Runtime_publish___redArg` |
| 133 | `lp_lean_x2dgtk_LeanGtk_Runtime_render___redArg` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 11 | `lp_lean_x2dgtk_LeanGtk_Surface_instDecidableInB ← lp_lean_x2dgtk_LeanGtk_Surface_chanAt ← lp_lean_x2dgtk_LeanGtk_Surface_get ← lp_lean_x2dgtk_LeanGtk_FastNearest_Grid_sample ← lp_lean_x2dgtk_LeanGtk_FastBilinear_sampleGrid` |
| Other | 8 | `lean_apply_1 ← lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk_LeanGtk_GRegion_instDecidableContains___redArg___lam__0___boxed ← l_List_decidableBEx___redArg ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel` |
| Other | 7 | `lp_lean_x2dgtk_LeanGtk_Surface_instDecidableInB ← lp_lean_x2dgtk_LeanGtk_Surface_chanAt ← lp_lean_x2dgtk_LeanGtk_Surface_get ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Other | 7 | `l_Int_toNat ← lp_lean_x2dgtk_LeanGtk_Surface_chanAt ← lp_lean_x2dgtk_LeanGtk_Surface_get ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Other | 6 | `lean_apply_1 ← l_List_decidableBEx___redArg ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Surface_mapRegion___lam__1___boxed` |
| Other | 6 | `lp_lean_x2dgtk_LeanGtk_Surface_off ← lp_lean_x2dgtk_LeanGtk_Surface_chanAt ← lp_lean_x2dgtk_LeanGtk_Surface_get ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Other | 6 | `lp_lean_x2dgtk_LeanGtk_Surface_chanAt ← lp_lean_x2dgtk_LeanGtk_Surface_get ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Surface_mapRegion___lam__1___boxed` |
| Other | 5 | `lean_apply_2 ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__0 ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__1___boxed ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Wait | 139 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |
| Wait | 139 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |

#### S5

`gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args /tmp/gtk108-arm/.lake/build/bin/bench S5 20`

172 stops, 514 thread observations, 342 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 172 | 171 | 1 | `__syscall_cancel_arch` (171) |
| 2 | 171 | 171 | 0 | `__syscall_cancel_arch` (171) |
| 3 | 171 | 0 | 171 | `lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_octet` (47) |

| Inclusive hits outside waits | Function |
|---:|---|
| 171 | `lp_lean_x2dgtk___private_Tests_Bench_Motion_0__Tests_Bench_Motion_typing` |
| 170 | `_lean_main` |
| 169 | `lp_lean_x2dgtk_LeanGtk_Runtime_stepWith___redArg` |
| 162 | `lp_lean_x2dgtk___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Tests_Bench_Motion_0__Tests_Bench_Motion_typing_spec__0___redArg` |
| 161 | `std::__1::__function::__func<lean_run_main::$_0, void ()>::operator()[abi:nqe230101]()` |
| 146 | `lean::lthread::imp::_main(void*)` |
| 131 | `start_thread` |
| 108 | `thread_start` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 17 | `lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_octet ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_start ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_upperBound ← lp_lean_x2dgtk_LeanGtk_Unicode_RangeTable_lookup ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_LineBreak_0__LeanGtk_Unicode_LineBreak_classOf` |
| Other | 11 | `lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_octet ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_start ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_upperBound ← lp_lean_x2dgtk_LeanGtk_Unicode_RangeTable_lookup ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Grapheme_0__LeanGtk_Grapheme_step` |
| Other | 8 | `lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_octet ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_start ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_upperBound ← lp_lean_x2dgtk_LeanGtk_Unicode_RangeTable_lookup ← lp_lean_x2dgtk_LeanGtk_Unicode_extendedPictographic` |
| Other | 7 | `lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_start ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_upperBound ← lp_lean_x2dgtk_LeanGtk_Unicode_RangeTable_lookup ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Grapheme_0__LeanGtk_Grapheme_step ← lp_lean_x2dgtk_WellFounded_opaqueFix_u2083___at___00LeanGtk_Grapheme_clusters_spec__0___redArg` |
| Other | 6 | `lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_octet ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_start ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_upperBound ← lp_lean_x2dgtk_LeanGtk_Unicode_RangeTable_lookup ← lp_lean_x2dgtk___private_LeanGtk_Text_Shape_0__LeanGtk_Shape_hidden` |
| Other | 5 | `lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_upperBound ← lp_lean_x2dgtk_LeanGtk_Unicode_RangeTable_lookup ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_LineBreak_0__LeanGtk_Unicode_LineBreak_classOf ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_LineBreak_0__LeanGtk_Unicode_LineBreak_step ← lp_lean_x2dgtk_WellFounded_opaqueFix_u2083___at___00LeanGtk_Unicode_LineBreak_boundaries_spec__0___redArg` |
| Other | 5 | `lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_octet ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_start ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_upperBound ← lp_lean_x2dgtk_LeanGtk_Unicode_RangeTable_lookup ← lp_lean_x2dgtk_LeanGtk_LineBreak_mandatory___redArg` |
| Other | 4 | `lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_start ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_upperBound ← lp_lean_x2dgtk_LeanGtk_Unicode_RangeTable_lookup ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_LineBreak_0__LeanGtk_Unicode_LineBreak_classOf ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_LineBreak_0__LeanGtk_Unicode_LineBreak_step` |
| Wait | 171 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |
| Wait | 171 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |

#### S6

`gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args /tmp/gtk108-arm/.lake/build/bin/bench S6 200`

145 stops, 433 thread observations, 288 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 145 | 144 | 1 | `__syscall_cancel_arch` (144) |
| 2 | 144 | 144 | 0 | `__syscall_cancel_arch` (144) |
| 3 | 144 | 0 | 144 | `lean_apply_1` (29) |

| Inclusive hits outside waits | Function |
|---:|---|
| 144 | `lp_lean_x2dgtk_LeanGtk_Runtime_render___redArg` |
| 143 | `lp_lean_x2dgtk_LeanGtk_Runtime_publish___redArg` |
| 143 | `lp_lean_x2dgtk_LeanGtk_Runtime_stepWith___redArg` |
| 139 | `lp_lean_x2dgtk___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Tests_Bench_Motion_0__Tests_Bench_Motion_animate_spec__0___redArg` |
| 137 | `lp_lean_x2dgtk_LeanGtk_Presentation_present___redArg` |
| 137 | `lp_lean_x2dgtk___private_Tests_Bench_Motion_0__Tests_Bench_Motion_animate` |
| 132 | `_lean_main` |
| 129 | `std::__1::__function::__func<lean_run_main::$_0, void ()>::operator()[abi:nqe230101]()` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 22 | `lean_apply_1 ← lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk___private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_clipped___lam__0 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1 ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel` |
| Other | 17 | `lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk___private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_clipped___lam__0 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1 ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Other | 16 | `lean_apply_2 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1 ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Surface_mapRegion___lam__1___boxed` |
| Other | 5 | `lean_alloc_small_object_core ← lp_lean_x2dgtk___private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_clipped___lam__0 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1 ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Other | 5 | `l_Int_toNat ← lp_lean_x2dgtk_LeanGtk_Surface_chanAt ← lp_lean_x2dgtk_LeanGtk_Surface_get ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Other | 4 | `lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1 ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Surface_mapRegion___lam__1___boxed ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Other | 4 | `l_id___boxed ← lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk___private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_clipped___lam__0 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1 ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel` |
| Other | 4 | `mi_free ← lean_dec_ref_cold ← lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk___private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_clipped___lam__0 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1` |
| Wait | 144 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |
| Wait | 144 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |

#### S7

`gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args /tmp/gtk108-arm/.lake/build/bin/bench S7 2`

4 stops, 10 thread observations, 6 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 4 | 3 | 1 | `__syscall_cancel_arch` (3) |
| 2 | 3 | 3 | 0 | `__syscall_cancel_arch` (3) |
| 3 | 3 | 0 | 3 | `l_Rat_add` (1) |

| Inclusive hits outside waits | Function |
|---:|---|
| 2 | `lean::lthread::imp::_main(void*)` |
| 2 | `lp_lean_x2dgtk_LeanGtk_DisplayList_edges` |
| 2 | `lp_lean_x2dgtk_LeanGtk_Presentation_clippedRaster` |
| 2 | `lp_lean_x2dgtk_LeanGtk_Presentation_surfaceChoice___redArg` |
| 2 | `lp_lean_x2dgtk_LeanGtk_Presentation_surfacePresent___redArg` |
| 2 | `lp_lean_x2dgtk_LeanGtk_Raster_DPath_ofPath` |
| 2 | `lp_lean_x2dgtk_LeanGtk_Raster_PState_step` |
| 2 | `lp_lean_x2dgtk_LeanGtk_Raster_flattenPath` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 1 | `__GI__dl_debug_state ← dl_main ← _dl_sysdep_start ← _dl_start_final ← _dl_start` |
| Other | 1 | `l_Rat_add ← lp_lean_x2dgtk_LeanGtk_Aff_apply ← lp_lean_x2dgtk_LeanGtk_Raster_PState_step ← lp_lean_x2dgtk_LeanGtk_Raster_DPath_ofPath ← lp_lean_x2dgtk_LeanGtk_Raster_flattenPath` |
| Other | 1 | `l_Array_toSubarray___redArg ← l___private_Init_Data_Array_Sort_Basic_0__Array_MergeSort_Internal_merge___redArg ← lp_lean_x2dgtk_LeanGtk_Raster_Sparse_sampleLoop ← lp_lean_x2dgtk_LeanGtk_Raster_Sparse_rowStep ← lp_lean_x2dgtk___private_LeanGtk_Graphics_Fast_Fill_0__LeanGtk_Raster_Sparse_rows` |
| Other | 1 | `checked_request2size ← tcache_try_malloc ← __GI___libc_malloc ← __gmp_default_allocate ← __gmpz_init_set_ui` |
| Wait | 3 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |
| Wait | 3 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |

#### S8

`scripts/with-xvfb.sh gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args /tmp/gtk108-arm/.lake/build/bin/bench S8`

689 stops, 2065 thread observations, 2062 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 689 | 688 | 1 | `__syscall_cancel_arch` (688) |
| 2 | 688 | 688 | 0 | `__syscall_cancel_arch` (688) |
| 3 | 688 | 686 | 2 | `__syscall_cancel_arch` (686) |

| Inclusive hits outside waits | Function |
|---:|---|
| 2 | `lp_lean_x2dgtk_LeanGtk_Presentation_surfacePresent___redArg` |
| 2 | `lp_lean_x2dgtk_LeanGtk_Runtime_publishWindow___redArg` |
| 2 | `lp_lean_x2dgtk_LeanGtk_Runtime_publish___redArg` |
| 2 | `lp_lean_x2dgtk_LeanGtk_Runtime_render___redArg` |
| 2 | `lp_lean_x2dgtk___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_LeanGtk_App_Windows_0__LeanGtk_Windows_publish_spec__1___redArg` |
| 1 | `__GI__dl_debug_state` |
| 1 | `_dl_start` |
| 1 | `_dl_start_final` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 1 | `__GI__dl_debug_state ← dl_main ← _dl_sysdep_start ← _dl_start_final ← _dl_start` |
| Other | 1 | `tcache_try_malloc ← __GI___libc_malloc ← __gmp_default_allocate ← __gmpz_init_set_ui ← lean::mpz::mpz(unsigned long)` |
| Other | 1 | `lp_lean_x2dgtk_LeanGtk_Surface_rectBytes___lam__0 ← lp_lean_x2dgtk_LeanGtk_Surface_rectBytes___lam__0___boxed ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__0 ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__1___boxed` |
| Wait | 688 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |
| Wait | 688 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |
| Wait | 686 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI___poll ← lgtk_poll` |
