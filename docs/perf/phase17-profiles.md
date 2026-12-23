### All-thread stack sampling

Collected 2026-12-23T13:52:45.953046+00:00 at `4f3815a52333ecdd9753b728acfaab4307f2b6fd` on `Linux-7.0.14-sailor.8-arm64-16k-aarch64-with-glibc2.41` with `GNU gdb (Debian 16.3-1) 16.3`.

`scripts/profile.sh --reference .lake/build/bin/bench --frames S3=120 --interval-ms 10 --out docs/perf/phase17-profiles.md`

GDB pauses every thread after 10 ms of requested run time per stop. The depth limit is 24. The top 8 entries per ranking are shown. Sampling spans process startup, setup, warm-up and measured work through exit. Debugger pauses invalidate frame timings.

One observation is one thread at one stop. Wait stacks contain a recognized futex, condition, join, sleep, poll or select symbol. This heuristic cannot measure CPU use. Inclusive counts credit each distinct function once per other stack. Stack rankings group the first five frames starting at the leaf.

### Reference arm

`.lake/build/bin/bench` SHA-256 `7957d42961b563484ea3f2ebeb45e1b185451c9d847bd417e3a153880e3d62c1`

#### S1

`gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args .lake/build/bin/bench S1 1`

5 stops, 10 thread observations, 5 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 5 | 1 | 4 | `__GI__dl_debug_state` (1) |
| 2 | 4 | 4 | 0 | `__syscall_cancel_arch` (4) |
| 3 | 1 | 0 | 1 | `__gmp_default_allocate` (1) |

| Inclusive hits outside waits | Function |
|---:|---|
| 3 | `initialize_lean_x2dgtk_Bench` |
| 3 | `lean_obj_once_cold` |
| 3 | `main` |
| 2 | `_init_lp_lean_x2dgtk___private_Tests_Bench_Audio_0__Tests_Bench_Audio_mixing` |
| 2 | `_init_lp_lean_x2dgtk___private_Tests_Bench_Audio_0__Tests_Bench_Audio_mixing___closed__2` |
| 2 | `initialize_lean_x2dgtk_Tests_Bench_Audio` |
| 2 | `lp_lean_x2dgtk_LeanGtk_Audio_Pcm_ofFn` |
| 2 | `lp_lean_x2dgtk_List_mapTR_loop___at___00__private_Tests_Bench_Audio_0__Tests_Bench_Audio_mixing_spec__0` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 1 | `__GI__dl_debug_state ← dl_main ← _dl_sysdep_start ← _dl_start_final ← _dl_start` |
| Other | 1 | `lp_lean_x2dgtk___private_Tests_Bench_Audio_0__Tests_Bench_Audio_saw ← lp_lean_x2dgtk___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Tests_Bench_Audio_0__Tests_Bench_Audio_second_spec__0___lam__0 ← lp_lean_x2dgtk___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Tests_Bench_Audio_0__Tests_Bench_Audio_second_spec__0___lam__0___boxed ← lp_lean_x2dgtk_List_mapTR_loop___at___00LeanGtk_Audio_Pcm_ofFn_spec__0 ← lp_lean_x2dgtk_LeanGtk_Audio_Pcm_ofFn` |
| Other | 1 | `lean_alloc_small_object_core ← l_List_range_loop ← lp_lean_x2dgtk_LeanGtk_Audio_Pcm_ofFn ← lp_lean_x2dgtk___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Tests_Bench_Audio_0__Tests_Bench_Audio_second_spec__0 ← lp_lean_x2dgtk_List_mapTR_loop___at___00__private_Tests_Bench_Audio_0__Tests_Bench_Audio_mixing_spec__0` |
| Other | 1 | `lean_mark_persistent ← lean_obj_once_cold ← _init_lp_lean_x2dgtk_Tests_Apps_fonts ← initialize_lean_x2dgtk_Tests_Apps_Counter ← initialize_lean_x2dgtk_Tests_Bench_Counter` |
| Other | 1 | `__gmp_default_allocate ← __gmpz_init_set_ui ← lean::mpz::mpz(unsigned long) ← lean_nat_gcd ← l_Rat_add` |
| Wait | 4 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |
| Wait | 1 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |

#### S1.4k

`gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args .lake/build/bin/bench S1.4k 1`

6 stops, 13 thread observations, 7 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 6 | 2 | 4 | `__syscall_cancel_arch` (2) |
| 2 | 5 | 5 | 0 | `__syscall_cancel_arch` (5) |
| 3 | 2 | 0 | 2 | `l_Rat_mul` (1) |

| Inclusive hits outside waits | Function |
|---:|---|
| 3 | `initialize_lean_x2dgtk_Bench` |
| 3 | `main` |
| 2 | `_init_lp_lean_x2dgtk___private_Tests_Bench_Audio_0__Tests_Bench_Audio_mixing` |
| 2 | `_init_lp_lean_x2dgtk___private_Tests_Bench_Audio_0__Tests_Bench_Audio_mixing___closed__2` |
| 2 | `initialize_lean_x2dgtk_Tests_Bench_Audio` |
| 2 | `lean_obj_once_cold` |
| 2 | `lp_lean_x2dgtk_LeanGtk_Audio_Pcm_ofFn` |
| 2 | `lp_lean_x2dgtk_List_mapTR_loop___at___00__private_Tests_Bench_Audio_0__Tests_Bench_Audio_mixing_spec__0` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 1 | `__GI__dl_debug_state ← dl_main ← _dl_sysdep_start ← _dl_start_final ← _dl_start` |
| Other | 1 | `mi_free ← lean_dec_ref_cold ← lp_lean_x2dgtk_LeanGtk_Audio_Pcm_ofFn ← lp_lean_x2dgtk___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Tests_Bench_Audio_0__Tests_Bench_Audio_second_spec__0 ← lp_lean_x2dgtk_List_mapTR_loop___at___00__private_Tests_Bench_Audio_0__Tests_Bench_Audio_mixing_spec__0` |
| Other | 1 | `lean_alloc_small_object_core ← l_List_range_loop ← lp_lean_x2dgtk_LeanGtk_Audio_Pcm_ofFn ← lp_lean_x2dgtk___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Tests_Bench_Audio_0__Tests_Bench_Audio_second_spec__0 ← lp_lean_x2dgtk_List_mapTR_loop___at___00__private_Tests_Bench_Audio_0__Tests_Bench_Audio_mixing_spec__0` |
| Other | 1 | `initialize_Std_Time_Format_Basic ← initialize_Std_Time_Notation_Spec ← initialize_Std_Time_Format ← initialize_Std_Time ← initialize_Std_Async_System` |
| Other | 1 | `l_Rat_mul ← lp_lean_x2dgtk_LeanGtk_Aff_apply ← lp_lean_x2dgtk_LeanGtk_Raster_PState_step ← lp_lean_x2dgtk_LeanGtk_Raster_DPath_ofPath ← lp_lean_x2dgtk_LeanGtk_Raster_flattenPath` |
| Other | 1 | `lean_apply_1 ← lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk_LeanGtk_Mask_get ← lp_lean_x2dgtk___private_LeanGtk_Tree_Fast_Spans_0__LeanGtk_Spans_source ← lp_lean_x2dgtk___private_LeanGtk_Graphics_Fast_BlendRows_0__LeanGtk_Blend_loop___redArg` |
| Wait | 5 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |
| Wait | 2 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |

#### S2

`gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args .lake/build/bin/bench S2 20`

13 stops, 35 thread observations, 22 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 13 | 10 | 3 | `__syscall_cancel_arch` (10) |
| 2 | 12 | 12 | 0 | `__syscall_cancel_arch` (12) |
| 3 | 10 | 0 | 10 | `__gmpz_realloc` (2) |

| Inclusive hits outside waits | Function |
|---:|---|
| 9 | `lp_lean_x2dgtk_LeanGtk_Presentation_incrementalPresent___redArg` |
| 8 | `lp_lean_x2dgtk_LeanGtk_Presentation_dispatchPresent___boxed` |
| 8 | `lp_lean_x2dgtk_LeanGtk_Presentation_layerPresent___redArg` |
| 7 | `lp_lean_x2dgtk_LeanGtk_Runtime_publish___redArg` |
| 7 | `lp_lean_x2dgtk_LeanGtk_Runtime_render___redArg` |
| 7 | `lp_lean_x2dgtk_LeanGtk_Runtime_stepWith___redArg` |
| 6 | `lp_lean_x2dgtk_LeanGtk_Presentation_incrementalChoice___redArg` |
| 6 | `lp_lean_x2dgtk___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Tests_Bench_Layout_0__Tests_Bench_Layout_scroll_spec__0___redArg` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 1 | `__GI__dl_debug_state ← dl_main ← _dl_sysdep_start ← _dl_start_final ← _dl_start` |
| Other | 1 | `lean_apply_2 ← lp_lean_x2dgtk_List_mapTR_loop___at___00LeanGtk_Audio_Pcm_ofFn_spec__0 ← lp_lean_x2dgtk_LeanGtk_Audio_Pcm_ofFn ← lp_lean_x2dgtk___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Tests_Bench_Audio_0__Tests_Bench_Audio_second_spec__0 ← lp_lean_x2dgtk_List_mapTR_loop___at___00__private_Tests_Bench_Audio_0__Tests_Bench_Audio_mixing_spec__0` |
| Other | 1 | `lp_lean_x2dgtk___private_Tests_Bench_Audio_0__Tests_Bench_Audio_saw ← lp_lean_x2dgtk___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Tests_Bench_Audio_0__Tests_Bench_Audio_second_spec__0___lam__0 ← lp_lean_x2dgtk___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Tests_Bench_Audio_0__Tests_Bench_Audio_second_spec__0___lam__0___boxed ← lp_lean_x2dgtk_List_mapTR_loop___at___00LeanGtk_Audio_Pcm_ofFn_spec__0 ← lp_lean_x2dgtk_LeanGtk_Audio_Pcm_ofFn` |
| Other | 1 | `__gmpz_realloc ← __gmpz_add ← lean::mpz::mpz(unsigned long) ← lean_nat_gcd ← l_Rat_mul` |
| Other | 1 | `l___private_Init_Data_List_Sort_Impl_0__List_MergeSort_Internal_mergeTR_go___redArg ← l___private_Init_Data_List_Sort_Impl_0__List_MergeSort_Internal_mergeSortTR_u2082_run___redArg ← l_List_MergeSort_Internal_mergeSortTR_u2082___redArg ← lp_lean_x2dgtk_LeanGtk_Raster_Sparse_rowStep ← lp_lean_x2dgtk___private_LeanGtk_Graphics_Fast_Fill_0__LeanGtk_Raster_Sparse_rows` |
| Other | 1 | `__gmpz_add ← lean::mpz::mpz(unsigned long) ← lean_nat_gcd ← l_Rat_mul ← lp_lean_x2dgtk_LeanGtk_Len_toRat` |
| Other | 1 | `l___private_Init_Data_List_Sort_Impl_0__List_MergeSort_Internal_splitRevAt_go___redArg ← l_List_MergeSort_Internal_splitRevInTwo_x27___redArg ← l___private_Init_Data_List_Sort_Impl_0__List_MergeSort_Internal_mergeSortTR_u2082_run_x27___redArg ← l___private_Init_Data_List_Sort_Impl_0__List_MergeSort_Internal_mergeSortTR_u2082_run___redArg ← l_List_MergeSort_Internal_mergeSortTR_u2082___redArg` |
| Other | 1 | `__gmpz_realloc ← __gmpz_gcd ← lean_nat_gcd ← l_Rat_mul ← lp_lean_x2dgtk_LeanGtk_Aff_apply` |
| Wait | 12 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |
| Wait | 10 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |

#### S3

`gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args .lake/build/bin/bench S3 120`

182 stops, 542 thread observations, 500 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 182 | 179 | 3 | `__syscall_cancel_arch` (179) |
| 2 | 181 | 181 | 0 | `__syscall_cancel_arch` (181) |
| 3 | 179 | 140 | 39 | `__syscall_cancel_arch` (140) |

| Inclusive hits outside waits | Function |
|---:|---|
| 39 | `_lean_main` |
| 39 | `lean::lthread::imp::_main(void*)` |
| 39 | `lp_lean_x2dgtk___private_Tests_Bench_Images_0__Tests_Bench_Images_indexed` |
| 39 | `start_thread` |
| 39 | `std::__1::__function::__func<lean_run_main::$_0, void ()>::operator()[abi:nqe230101]()` |
| 39 | `thread_start` |
| 22 | `lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| 20 | `lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__1___boxed` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 10 | `__kernel_clock_gettime ← __GI___clock_gettime ← std::__1::chrono::steady_clock::now() ← lean_io_mono_nanos_now ← lp_lean_x2dgtk___private_Init_While_0__repeatM_erased___at___00__private_Tests_Bench_Images_0__Tests_Bench_Images_waitUntil_spec__0___redArg` |
| Other | 4 | `lp_lean_x2dgtk_LeanGtk_Surface_instDecidableInB ← lp_lean_x2dgtk_LeanGtk_Surface_chanAt ← lp_lean_x2dgtk_LeanGtk_Surface_get ← lp_lean_x2dgtk_LeanGtk_Image_scaleNearest___lam__0 ← lp_lean_x2dgtk_LeanGtk_Image_scaleNearest___lam__0___boxed` |
| Other | 3 | `l_Int_toNat ← lp_lean_x2dgtk_LeanGtk_Surface_chanAt ← lp_lean_x2dgtk_LeanGtk_Surface_get ← lp_lean_x2dgtk_LeanGtk_Image_scaleNearest___lam__0 ← lp_lean_x2dgtk_LeanGtk_Image_scaleNearest___lam__0___boxed` |
| Other | 3 | `lean_apply_2 ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__0 ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__1___boxed ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Other | 3 | `lp_lean_x2dgtk_LeanGtk_Surface_chanAt ← lp_lean_x2dgtk_LeanGtk_Surface_get ← lp_lean_x2dgtk_LeanGtk_Image_scaleNearest___lam__0 ← lp_lean_x2dgtk_LeanGtk_Image_scaleNearest___lam__0___boxed ← lp_lean_x2dgtk_LeanGtk_Image_genByte` |
| Other | 3 | `lean_byte_array_push ← lp_lean_x2dgtk___private_LeanGtk_Tree_PixelStore_0__LeanGtk_PixelBuffer_Fast_cursor___redArg ← lp_lean_x2dgtk___private_LeanGtk_Tree_PixelStore_0__LeanGtk_PixelBuffer_Fast_indexedCursor ← lp_lean_x2dgtk_LeanGtk_PixelBuffer_Fast_decodeCursor ← lp_lean_x2dgtk_LeanGtk_PixelStore_decode` |
| Other | 2 | `std::__1::chrono::steady_clock::now() ← lean_io_mono_nanos_now ← lp_lean_x2dgtk___private_Init_While_0__repeatM_erased___at___00__private_Tests_Bench_Images_0__Tests_Bench_Images_waitUntil_spec__0___redArg ← lp_lean_x2dgtk___private_Tests_Bench_Images_0__Tests_Bench_Images_waitUntil ← lp_lean_x2dgtk___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Tests_Bench_Images_0__Tests_Bench_Images_indexed_spec__0_spec__0___redArg` |
| Other | 1 | `__GI__dl_debug_state ← dl_main ← _dl_sysdep_start ← _dl_start_final ← _dl_start` |
| Wait | 181 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |
| Wait | 179 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |
| Wait | 140 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __GI___clock_nanosleep ← __GI___nanosleep ← std::__1::this_thread::sleep_for(std::__1::chrono::duration<long long, std::__1::ratio<1l, 1000000000l> > const&)` |

#### S4

`gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args .lake/build/bin/bench S4 1`

40 stops, 116 thread observations, 75 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 40 | 36 | 4 | `__syscall_cancel_arch` (36) |
| 2 | 39 | 39 | 0 | `__syscall_cancel_arch` (39) |
| 3 | 37 | 0 | 37 | `lean_apply_2` (7) |

| Inclusive hits outside waits | Function |
|---:|---|
| 37 | `_lean_main` |
| 37 | `std::__1::__function::__func<lean_run_main::$_0, void ()>::operator()[abi:nqe230101]()` |
| 36 | `lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| 36 | `lp_lean_x2dgtk___private_Tests_Bench_Images_0__Tests_Bench_Images_scrolling` |
| 33 | `lean::lthread::imp::_main(void*)` |
| 32 | `start_thread` |
| 28 | `thread_start` |
| 28 | `lp_lean_x2dgtk_LeanGtk_Presentation_dispatchPresent___boxed` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 3 | `lean_apply_2 ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__1___boxed ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Image_ofFn` |
| Other | 3 | `lean_apply_1 ← lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk_LeanGtk_GRegion_instDecidableContains___redArg___lam__0___boxed ← l_List_decidableBEx___redArg ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel` |
| Other | 3 | `lp_lean_x2dgtk_LeanGtk_Surface_instDecidableInB ← lp_lean_x2dgtk_LeanGtk_Surface_chanAt ← lp_lean_x2dgtk_LeanGtk_Surface_get ← lp_lean_x2dgtk_LeanGtk_FastNearest_Grid_sample ← lp_lean_x2dgtk_LeanGtk_FastBilinear_sampleGrid` |
| Other | 3 | `l_Int_toNat ← lp_lean_x2dgtk_LeanGtk_Surface_set ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Surface_mapRegion___lam__1___boxed` |
| Other | 2 | `lp_lean_x2dgtk___private_Tests_Bench_Images_0__Tests_Bench_Images_pagePixel ← lp_lean_x2dgtk___private_Tests_Bench_Images_0__Tests_Bench_Images_pagePixel___boxed ← lp_lean_x2dgtk_LeanGtk_Image_genByte ← lp_lean_x2dgtk_LeanGtk_Image_genByte___boxed ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__0` |
| Other | 2 | `lean_apply_2 ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__0 ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__1___boxed ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Other | 2 | `lean_alloc_small_object_core ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Surface_mapRegion___lam__1___boxed ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Other | 2 | `lp_lean_x2dgtk_LeanGtk_DisplayList_Bounds_instDecidableContains ← lp_lean_x2dgtk_LeanGtk_GridDraw_Draw_run ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Surface_mapRegion___lam__1___boxed` |
| Wait | 39 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |
| Wait | 36 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |

#### S5

`gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args .lake/build/bin/bench S5 20`

19 stops, 53 thread observations, 34 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 19 | 15 | 4 | `__syscall_cancel_arch` (15) |
| 2 | 18 | 18 | 0 | `__syscall_cancel_arch` (18) |
| 3 | 16 | 1 | 15 | `mi_free` (3) |

| Inclusive hits outside waits | Function |
|---:|---|
| 13 | `_lean_main` |
| 13 | `lp_lean_x2dgtk___private_Tests_Bench_Motion_0__Tests_Bench_Motion_typing` |
| 13 | `std::__1::__function::__func<lean_run_main::$_0, void ()>::operator()[abi:nqe230101]()` |
| 12 | `lean::lthread::imp::_main(void*)` |
| 12 | `start_thread` |
| 12 | `thread_start` |
| 12 | `lp_lean_x2dgtk_LeanGtk_Runtime_stepWith___redArg` |
| 11 | `lp_lean_x2dgtk___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Tests_Bench_Motion_0__Tests_Bench_Motion_typing_spec__0___redArg` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 2 | `mi_free ← lp_lean_x2dgtk_LeanGtk_Sfnt_group12Find ← lp_lean_x2dgtk___private_LeanGtk_Text_Font_Cmap_0__LeanGtk_Sfnt_CmapRecord_lookup ← lp_lean_x2dgtk_LeanGtk_Sfnt_Cmap_lookupIn ← lp_lean_x2dgtk_LeanGtk_Sfnt_Cmap_glyphOfUnicode` |
| Other | 2 | `lean_apply_1 ← lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk_LeanGtk_GRegion_instDecidableContains___redArg___lam__0___boxed ← l_List_decidableBEx___redArg ← lp_lean_x2dgtk___private_LeanGtk_Graphics_Fast_BlendRows_0__LeanGtk_Blend_loop___redArg` |
| Other | 1 | `__GI__dl_debug_state ← dl_main ← _dl_sysdep_start ← _dl_start_final ← _dl_start` |
| Other | 1 | `lean_apply_2 ← lp_lean_x2dgtk_List_mapTR_loop___at___00LeanGtk_Audio_Pcm_ofFn_spec__0 ← lp_lean_x2dgtk_LeanGtk_Audio_Pcm_ofFn ← lp_lean_x2dgtk___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Tests_Bench_Audio_0__Tests_Bench_Audio_second_spec__0 ← lp_lean_x2dgtk_List_mapTR_loop___at___00__private_Tests_Bench_Audio_0__Tests_Bench_Audio_mixing_spec__0` |
| Other | 1 | `l_List_reverseAux___redArg ← lp_lean_x2dgtk_LeanGtk_Audio_Pcm_ofFn ← lp_lean_x2dgtk___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Tests_Bench_Audio_0__Tests_Bench_Audio_second_spec__0 ← lp_lean_x2dgtk_List_mapTR_loop___at___00__private_Tests_Bench_Audio_0__Tests_Bench_Audio_mixing_spec__0 ← lean_obj_once_cold` |
| Other | 1 | `__GI___clone3 ← __clone3_internal ← __GI___clone_internal ← create_thread ← __pthread_create_2_1` |
| Other | 1 | `lp_lean_x2dgtk_LeanGtk_EditorInput_State_handle ← lp_lean_x2dgtk___private_LeanGtk_App_Route_0__LeanGtk_Route_multilineInput___redArg ← lp_lean_x2dgtk___private_LeanGtk_App_Route_0__LeanGtk_Route_routeEvent___redArg ← lp_lean_x2dgtk___private_LeanGtk_App_Route_0__LeanGtk_Route_deliver___redArg ← lp_lean_x2dgtk_List_foldl___at___00LeanGtk_Route_batch_spec__0___redArg` |
| Other | 1 | `__gmpz_realloc ← __gmpz_add ← lean::mpz::mpz(unsigned long) ← lean_nat_gcd ← l_Rat_add` |
| Wait | 18 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |
| Wait | 15 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |
| Wait | 1 | `lean::lean_del_core_other(lean_object*, unsigned char, lean_object*) ← lean_dec_ref_cold ← l_List_beq___redArg ← lp_lean_x2dgtk___private_LeanGtk_Text_Fast_Relayout_0__LeanGtk_TextRelayout_strip ← lp_lean_x2dgtk___private_LeanGtk_Text_Fast_Relayout_0__LeanGtk_TextRelayout_select` |

#### S6

`gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args .lake/build/bin/bench S6 200`

69 stops, 203 thread observations, 134 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 69 | 66 | 3 | `__syscall_cancel_arch` (66) |
| 2 | 68 | 68 | 0 | `__syscall_cancel_arch` (68) |
| 3 | 66 | 0 | 66 | `__GI___libc_malloc` (5) |

| Inclusive hits outside waits | Function |
|---:|---|
| 57 | `lp_lean_x2dgtk_LeanGtk_Runtime_render___redArg` |
| 55 | `lp_lean_x2dgtk_LeanGtk_Runtime_publish___redArg` |
| 55 | `lp_lean_x2dgtk_LeanGtk_Runtime_stepWith___redArg` |
| 53 | `lp_lean_x2dgtk___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Tests_Bench_Motion_0__Tests_Bench_Motion_animate_spec__0___redArg` |
| 48 | `lp_lean_x2dgtk___private_Tests_Bench_Motion_0__Tests_Bench_Motion_animate` |
| 46 | `lp_lean_x2dgtk_LeanGtk_Presentation_layerPresent___redArg` |
| 42 | `lean_nat_gcd` |
| 42 | `_lean_main` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 4 | `__GI___libc_malloc ← __gmp_default_allocate ← __gmpz_init_set_ui ← lean::mpz::mpz(unsigned long) ← lean_nat_gcd` |
| Other | 3 | `__GI___libc_realloc ← __gmp_default_reallocate ← __gmpz_realloc ← __gmpz_add ← lean::mpz::mpz(unsigned long)` |
| Other | 3 | `__gmpz_init_set_ui ← lean::mpz::mpz(unsigned long) ← lean_nat_gcd ← l_Rat_mul ← lp_lean_x2dgtk_LeanGtk_Aff_apply` |
| Other | 3 | `__GI___libc_free ← lean::mpz::~mpz() ← lean_nat_gcd ← l_Rat_mul ← lp_lean_x2dgtk_LeanGtk_Aff_apply` |
| Other | 2 | `__gmpz_mul_2exp ← lean::mpz::mpz(unsigned long) ← lean_nat_gcd ← l_Rat_mul ← lp_lean_x2dgtk_LeanGtk_Len_toRat` |
| Other | 2 | `tcache_get_n ← tcache_get ← tcache_try_malloc ← __GI___libc_malloc ← __gmp_default_allocate` |
| Other | 2 | `l_Rat_add ← lp_lean_x2dgtk_LeanGtk_Aff_apply ← lp_lean_x2dgtk_LeanGtk_Raster_PState_step ← lp_lean_x2dgtk_LeanGtk_Raster_DPath_ofPath ← lp_lean_x2dgtk_LeanGtk_Raster_flattenPath` |
| Other | 2 | `checked_request2size ← tcache_try_malloc ← __GI___libc_malloc ← __gmp_default_allocate ← __gmpz_init_set_ui` |
| Wait | 68 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |
| Wait | 66 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |

#### S7

`gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args .lake/build/bin/bench S7 2`

7 stops, 17 thread observations, 10 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 7 | 4 | 3 | `__syscall_cancel_arch` (4) |
| 2 | 6 | 6 | 0 | `__syscall_cancel_arch` (6) |
| 3 | 4 | 0 | 4 | `__gmpz_add` (1) |

| Inclusive hits outside waits | Function |
|---:|---|
| 3 | `lean_nat_gcd` |
| 3 | `lp_lean_x2dgtk_LeanGtk_DisplayList_edges` |
| 3 | `lp_lean_x2dgtk_LeanGtk_Raster_DPath_ofPath` |
| 3 | `lp_lean_x2dgtk_LeanGtk_Raster_PState_step` |
| 3 | `lp_lean_x2dgtk_LeanGtk_Raster_flattenPath` |
| 3 | `lp_lean_x2dgtk_LeanGtk_Runtime_render___redArg` |
| 2 | `_init_lp_lean_x2dgtk___private_Tests_Bench_Audio_0__Tests_Bench_Audio_mixing` |
| 2 | `_init_lp_lean_x2dgtk___private_Tests_Bench_Audio_0__Tests_Bench_Audio_mixing___closed__2` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 1 | `__GI__dl_debug_state ← dl_main ← _dl_sysdep_start ← _dl_start_final ← _dl_start` |
| Other | 1 | `lp_lean_x2dgtk___private_Tests_Bench_Audio_0__Tests_Bench_Audio_saw ← lp_lean_x2dgtk___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Tests_Bench_Audio_0__Tests_Bench_Audio_second_spec__0___lam__0 ← lp_lean_x2dgtk___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Tests_Bench_Audio_0__Tests_Bench_Audio_second_spec__0___lam__0___boxed ← lp_lean_x2dgtk_List_mapTR_loop___at___00LeanGtk_Audio_Pcm_ofFn_spec__0 ← lp_lean_x2dgtk_LeanGtk_Audio_Pcm_ofFn` |
| Other | 1 | `lp_lean_x2dgtk_LeanGtk_Audio_Sample_clamp ← lp_lean_x2dgtk_LeanGtk_Audio_Sample_encodeS16Hi ← lp_lean_x2dgtk_List_foldl___at___00LeanGtk_Audio_SampleFormat_encodeSamples_spec__0 ← lp_lean_x2dgtk_LeanGtk_Audio_Pcm_ofFn ← lp_lean_x2dgtk___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Tests_Bench_Audio_0__Tests_Bench_Audio_second_spec__0` |
| Other | 1 | `__gmpz_add ← lean::mpz::mpz(unsigned long) ← lean_nat_gcd ← l_Rat_mul ← lp_lean_x2dgtk_LeanGtk_Aff_apply` |
| Other | 1 | `lp_lean_x2dgtk___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Tests_Bench_Layout_0__Tests_Bench_Layout_hasInk_spec__0_spec__0___redArg ← lp_lean_x2dgtk___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Tests_Bench_Layout_0__Tests_Bench_Layout_hasInk_spec__1___redArg ← lp_lean_x2dgtk___private_Tests_Bench_Layout_0__Tests_Bench_Layout_hasInk ← lp_lean_x2dgtk___private_Tests_Bench_Layout_0__Tests_Bench_Layout_check ← lp_lean_x2dgtk___private_Tests_Bench_Layout_0__Tests_Bench_Layout_resize` |
| Other | 1 | `__gmpz_init ← lean_nat_gcd ← l_Rat_sub ← lp_lean_x2dgtk_LeanGtk_elevate ← lp_lean_x2dgtk_LeanGtk_Raster_PState_step` |
| Other | 1 | `__GI___libc_free ← lean::mpz::~mpz() ← lean_nat_gcd ← l_Rat_mul ← lp_lean_x2dgtk_LeanGtk_Aff_apply` |
| Wait | 6 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |
| Wait | 4 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |

#### S8

`scripts/with-xvfb.sh gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args .lake/build/bin/bench S8`

756 stops, 2264 thread observations, 2260 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 756 | 753 | 3 | `__syscall_cancel_arch` (753) |
| 2 | 755 | 755 | 0 | `__syscall_cancel_arch` (755) |
| 3 | 753 | 752 | 1 | `__syscall_cancel_arch` (752) |

| Inclusive hits outside waits | Function |
|---:|---|
| 2 | `initialize_lean_x2dgtk_Bench` |
| 2 | `lean_obj_once_cold` |
| 2 | `main` |
| 2 | `_mi_malloc_generic(mi_theap_s*, unsigned long, unsigned long, mi_page_s**)` |
| 2 | `mi_page_extend_free(mi_theap_s*, mi_page_s*)` |
| 2 | `mi_page_free_list_extend(mi_page_s*, unsigned long, unsigned long)` |
| 2 | `mi_page_queue_find_free_ex(mi_theap_s*, mi_page_queue_s*, bool)` |
| 1 | `__GI__dl_debug_state` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 1 | `__GI__dl_debug_state ← dl_main ← _dl_sysdep_start ← _dl_start_final ← _dl_start` |
| Other | 1 | `l_List_range_loop ← lp_lean_x2dgtk_LeanGtk_Audio_Pcm_ofFn ← lp_lean_x2dgtk___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Tests_Bench_Audio_0__Tests_Bench_Audio_second_spec__0 ← lp_lean_x2dgtk_List_mapTR_loop___at___00__private_Tests_Bench_Audio_0__Tests_Bench_Audio_mixing_spec__0 ← lean_obj_once_cold` |
| Other | 1 | `mi_page_free_list_extend(mi_page_s*, unsigned long, unsigned long) ← mi_page_extend_free(mi_theap_s*, mi_page_s*) ← mi_page_queue_find_free_ex(mi_theap_s*, mi_page_queue_s*, bool) ← _mi_malloc_generic(mi_theap_s*, unsigned long, unsigned long, mi_page_s**) ← lean_copy_expand_array` |
| Other | 1 | `mi_page_free_list_extend(mi_page_s*, unsigned long, unsigned long) ← mi_page_extend_free(mi_theap_s*, mi_page_s*) ← mi_page_queue_find_free_ex(mi_theap_s*, mi_page_queue_s*, bool) ← _mi_malloc_generic(mi_theap_s*, unsigned long, unsigned long, mi_page_s**) ← lean_copy_sarray` |
| Wait | 755 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |
| Wait | 753 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |
| Wait | 752 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI___poll ← lgtk_poll` |

#### S9

`gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args .lake/build/bin/bench S9-control 100`

80 stops, 236 thread observations, 156 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 80 | 77 | 3 | `__syscall_cancel_arch` (77) |
| 2 | 79 | 79 | 0 | `__syscall_cancel_arch` (79) |
| 3 | 77 | 0 | 77 | `lean_byte_array_push` (20) |

| Inclusive hits outside waits | Function |
|---:|---|
| 77 | `lean::lthread::imp::_main(void*)` |
| 77 | `lp_lean_x2dgtk_Tests_Bench_Audio_run` |
| 77 | `lp_lean_x2dgtk___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Tests_Bench_Audio_0__Tests_Bench_Audio_control_spec__0___redArg` |
| 77 | `lp_lean_x2dgtk___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Tests_Bench_Audio_0__Tests_Bench_Audio_time_spec__0___redArg` |
| 77 | `lp_lean_x2dgtk___private_Tests_Bench_Audio_0__Tests_Bench_Audio_control` |
| 77 | `lp_lean_x2dgtk___private_Tests_Bench_Audio_0__Tests_Bench_Audio_time___redArg` |
| 77 | `start_thread` |
| 77 | `std::__1::__function::__func<lean_run_main::$_0, void ()>::operator()[abi:nqe230101]()` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 17 | `lp_lean_x2dgtk_LeanGtk_Audio_Fast_up ← lp_lean_x2dgtk_LeanGtk_Audio_Fast_chunk ← lp_lean_x2dgtk_LeanGtk_Audio_Pcm_resampleChunkFast ← lp_lean_x2dgtk_LeanGtk_Audio_Voice_feed ← lp_lean_x2dgtk_LeanGtk_Audio_Voice_advance` |
| Other | 16 | `lean_byte_array_push ← lp_lean_x2dgtk_LeanGtk_Audio_Fast_upOut ← lp_lean_x2dgtk_LeanGtk_Audio_Fast_up ← lp_lean_x2dgtk_LeanGtk_Audio_Fast_chunk ← lp_lean_x2dgtk_LeanGtk_Audio_Pcm_resampleChunkFast` |
| Other | 14 | `lp_lean_x2dgtk_LeanGtk_Audio_Fast_upOut ← lp_lean_x2dgtk_LeanGtk_Audio_Fast_up ← lp_lean_x2dgtk_LeanGtk_Audio_Fast_chunk ← lp_lean_x2dgtk_LeanGtk_Audio_Pcm_resampleChunkFast ← lp_lean_x2dgtk_LeanGtk_Audio_Voice_feed` |
| Other | 11 | `lp_lean_x2dgtk_LeanGtk_Audio_Fast_build___at___00LeanGtk_Audio_Fast_convertBytes_spec__1 ← lp_lean_x2dgtk_LeanGtk_Audio_Pcm_convertFast ← lp_lean_x2dgtk_LeanGtk_Audio_Voice_chunk ← lp_lean_x2dgtk_LeanGtk_Audio_Voice_feed ← lp_lean_x2dgtk_LeanGtk_Audio_Voice_advance` |
| Other | 9 | `lp_lean_x2dgtk_LeanGtk_Audio_Fast_total___at___00LeanGtk_Audio_Fast_mixRuns___at___00LeanGtk_Audio_Fast_mixBytes_spec__2_spec__5 ← lp_lean_x2dgtk_LeanGtk_Audio_Fast_build___at___00LeanGtk_Audio_Fast_mixRuns___at___00LeanGtk_Audio_Fast_mixBytes_spec__2_spec__6 ← lp_lean_x2dgtk_LeanGtk_Audio_Fast_mixRuns___at___00LeanGtk_Audio_Fast_mixBytes_spec__2 ← lp_lean_x2dgtk_LeanGtk_Audio_Pcm_mixFramesFast___redArg ← lp_lean_x2dgtk_LeanGtk_Audio_Voices_renderFrames___redArg` |
| Other | 4 | `lean_byte_array_push ← lp_lean_x2dgtk_LeanGtk_Audio_Fast_build___at___00LeanGtk_Audio_Fast_convertBytes_spec__1 ← lp_lean_x2dgtk_LeanGtk_Audio_Pcm_convertFast ← lp_lean_x2dgtk_LeanGtk_Audio_Voice_chunk ← lp_lean_x2dgtk_LeanGtk_Audio_Voice_feed` |
| Other | 3 | `lp_lean_x2dgtk_LeanGtk_Checksum_crcGo ← lp_lean_x2dgtk___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Tests_Bench_Audio_0__Tests_Bench_Audio_time_spec__0___redArg ← lp_lean_x2dgtk___private_Tests_Bench_Audio_0__Tests_Bench_Audio_time___redArg ← lp_lean_x2dgtk___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Tests_Bench_Audio_0__Tests_Bench_Audio_control_spec__0___redArg ← lp_lean_x2dgtk___private_Tests_Bench_Audio_0__Tests_Bench_Audio_control` |
| Other | 1 | `__GI__dl_debug_state ← dl_main ← _dl_sysdep_start ← _dl_start_final ← _dl_start` |
| Wait | 79 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |
| Wait | 77 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |
