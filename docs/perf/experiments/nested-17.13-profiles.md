### All-thread stack sampling

Collected 2026-12-23T00:39:46.645033+00:00 at `dd27331ca12f3298d5674d4838a84b0d2c40cadd` on `Linux-7.0.14-sailor.8-arm64-16k-aarch64-with-glibc2.41` with `GNU gdb (Debian 16.3-1) 16.3`.

`scripts/profile.sh --reference .lake/build/bin/bench --candidate /tmp/gtk134-arm/.lake/build/bin/bench --frames S3=120 --interval-ms 10 --out .lake/profile134.md`

GDB pauses every thread after 10 ms of requested run time per stop. The depth limit is 24. The top 8 entries per ranking are shown. Sampling spans process startup, setup, warm-up and measured work through exit. Debugger pauses invalidate frame timings.

One observation is one thread at one stop. Wait stacks contain a recognized futex, condition, join, sleep, poll or select symbol. This heuristic cannot measure CPU use. Inclusive counts credit each distinct function once per other stack. Stack rankings group the first five frames starting at the leaf.

### Reference arm

`.lake/build/bin/bench` SHA-256 `a9e8cbad7663ccd881f0a309aea770d4dfe3c84032b6351b10d50c77a12cbd4b`

#### S1

`gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args .lake/build/bin/bench S1 1`

4 stops, 8 thread observations, 4 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 4 | 1 | 3 | `__GI__dl_debug_state` (1) |
| 2 | 3 | 3 | 0 | `__syscall_cancel_arch` (3) |
| 3 | 1 | 0 | 1 | `l___private_Init_Data_List_Sort_Impl_0__List_MergeSort_Internal_splitRevAt_go___redArg` (1) |

| Inclusive hits outside waits | Function |
|---:|---|
| 2 | `initialize_lean_x2dgtk_Bench` |
| 2 | `lean_obj_once_cold` |
| 2 | `main` |
| 1 | `__GI__dl_debug_state` |
| 1 | `_dl_start` |
| 1 | `_dl_start_final` |
| 1 | `_dl_sysdep_start` |
| 1 | `_start` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 1 | `__GI__dl_debug_state ← dl_main ← _dl_sysdep_start ← _dl_start_final ← _dl_start` |
| Other | 1 | `lp_lean_x2dgtk_LeanGtk_Audio_Sample_clamp ← lp_lean_x2dgtk_LeanGtk_Audio_Sample_encodeS16Hi ← lp_lean_x2dgtk_List_foldl___at___00LeanGtk_Audio_SampleFormat_encodeSamples_spec__0 ← lp_lean_x2dgtk_LeanGtk_Audio_Pcm_ofFn ← lp_lean_x2dgtk___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Tests_Bench_Audio_0__Tests_Bench_Audio_second_spec__0` |
| Other | 1 | `mi_page_free_list_extend(mi_page_s*, unsigned long, unsigned long) ← mi_page_extend_free(mi_theap_s*, mi_page_s*) ← mi_arenas_page_regular_alloc(mi_theap_s*, unsigned long, unsigned long) ← mi_page_queue_find_free_ex(mi_theap_s*, mi_page_queue_s*, bool) ← _mi_malloc_generic(mi_theap_s*, unsigned long, unsigned long, mi_page_s**)` |
| Other | 1 | `l___private_Init_Data_List_Sort_Impl_0__List_MergeSort_Internal_splitRevAt_go___redArg ← l_List_MergeSort_Internal_splitRevInTwo___redArg ← l___private_Init_Data_List_Sort_Impl_0__List_MergeSort_Internal_mergeSortTR_u2082_run___redArg ← l_List_MergeSort_Internal_mergeSortTR_u2082___redArg ← lp_lean_x2dgtk_LeanGtk_Raster_Sparse_rowStep` |
| Wait | 3 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |
| Wait | 1 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |

#### S1.4k

`gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args .lake/build/bin/bench S1.4k 1`

4 stops, 8 thread observations, 4 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 4 | 1 | 3 | `__GI__dl_debug_state` (1) |
| 2 | 3 | 3 | 0 | `__syscall_cancel_arch` (3) |
| 3 | 1 | 0 | 1 | `lean_copy_expand_array` (1) |

| Inclusive hits outside waits | Function |
|---:|---|
| 2 | `initialize_lean_x2dgtk_Bench` |
| 2 | `lean_obj_once_cold` |
| 2 | `main` |
| 2 | `lean_array_push` |
| 1 | `__GI__dl_debug_state` |
| 1 | `_dl_start` |
| 1 | `_dl_start_final` |
| 1 | `_dl_sysdep_start` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 1 | `__GI__dl_debug_state ← dl_main ← _dl_sysdep_start ← _dl_start_final ← _dl_start` |
| Other | 1 | `lp_lean_x2dgtk_LeanGtk_Audio_Sample_clamp ← lp_lean_x2dgtk_LeanGtk_Audio_Sample_encodeS16Hi ← lp_lean_x2dgtk_List_foldl___at___00LeanGtk_Audio_SampleFormat_encodeSamples_spec__0 ← lp_lean_x2dgtk_LeanGtk_Audio_Pcm_ofFn ← lp_lean_x2dgtk___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Tests_Bench_Audio_0__Tests_Bench_Audio_second_spec__0` |
| Other | 1 | `lean_array_push ← l_List_toArrayAux___redArg ← lp_lean_x2dgtk_LeanGtk_Sfnt_parseMetrics ← lp_lean_x2dgtk_LeanGtk_Sfnt_Directory_metrics ← lp_lean_x2dgtk___private_LeanGtk_Text_Font_Tables_0__LeanGtk_Sfnt_assemble` |
| Other | 1 | `lean_copy_expand_array ← lean_array_push ← l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Subarray_mergeSort_spec__0___redArg ← l_Subarray_mergeSort___redArg ← lp_lean_x2dgtk_LeanGtk_Raster_Sparse_sampleLoop` |
| Wait | 3 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |
| Wait | 1 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |

#### S2

`gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args .lake/build/bin/bench S2 20`

73 stops, 215 thread observations, 142 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 73 | 70 | 3 | `__syscall_cancel_arch` (70) |
| 2 | 72 | 72 | 0 | `__syscall_cancel_arch` (72) |
| 3 | 70 | 0 | 70 | `lean_apply_1` (8) |

| Inclusive hits outside waits | Function |
|---:|---|
| 70 | `lp_lean_x2dgtk_LeanGtk_Presentation_present___redArg` |
| 69 | `lp_lean_x2dgtk_LeanGtk_Runtime_render___redArg` |
| 68 | `lp_lean_x2dgtk_LeanGtk_Runtime_publish___redArg` |
| 68 | `lp_lean_x2dgtk_LeanGtk_Runtime_stepWith___redArg` |
| 68 | `lp_lean_x2dgtk___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Tests_Bench_Layout_0__Tests_Bench_Layout_scroll_spec__0___redArg` |
| 68 | `lp_lean_x2dgtk___private_Tests_Bench_Layout_0__Tests_Bench_Layout_scroll` |
| 67 | `lean::lthread::imp::_main(void*)` |
| 67 | `start_thread` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 5 | `lp_lean_x2dgtk___private_LeanGtk_Graphics_Fast_BlendRows_0__LeanGtk_Blend_loop___redArg ← lp_lean_x2dgtk___private_LeanGtk_Graphics_Fast_BlendRows_0__LeanGtk_Blend_row ← lp_lean_x2dgtk___private_LeanGtk_Graphics_Fast_BlendRows_0__LeanGtk_Blend_row___boxed ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Blend_rows` |
| Other | 4 | `l_Int_toNat ← lp_lean_x2dgtk_LeanGtk_Surface_chanAt ← lp_lean_x2dgtk_LeanGtk_Surface_get ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Other | 3 | `lp_lean_x2dgtk_LeanGtk_Surface_instDecidableInB ← lp_lean_x2dgtk_LeanGtk_Surface_chanAt ← lp_lean_x2dgtk_LeanGtk_Surface_get ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Other | 3 | `lean_dec_ref_cold ← lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk_LeanGtk_Mask_get ← lp_lean_x2dgtk___private_LeanGtk_Tree_Fast_Spans_0__LeanGtk_Spans_source ← lp_lean_x2dgtk___private_LeanGtk_Graphics_Fast_BlendRows_0__LeanGtk_Blend_loop___redArg` |
| Other | 3 | `lean_apply_1 ← lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk_LeanGtk_GRegion_instDecidableContains___redArg___lam__0___boxed ← l_List_decidableBEx___redArg ← lp_lean_x2dgtk___private_LeanGtk_Graphics_Fast_BlendRows_0__LeanGtk_Blend_loop___redArg` |
| Other | 3 | `lp_lean_x2dgtk_LeanGtk_Surface_off ← lp_lean_x2dgtk_LeanGtk_Surface_rectBytes___lam__0 ← lp_lean_x2dgtk_LeanGtk_Surface_rectBytes___lam__0___boxed ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__0 ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Other | 3 | `lp_lean_x2dgtk_LeanGtk_Mask_get ← lp_lean_x2dgtk___private_LeanGtk_Tree_Fast_Spans_0__LeanGtk_Spans_source ← lp_lean_x2dgtk___private_LeanGtk_Graphics_Fast_BlendRows_0__LeanGtk_Blend_loop___redArg ← lp_lean_x2dgtk___private_LeanGtk_Graphics_Fast_BlendRows_0__LeanGtk_Blend_row ← lp_lean_x2dgtk___private_LeanGtk_Graphics_Fast_BlendRows_0__LeanGtk_Blend_row___boxed` |
| Other | 2 | `lean_alloc_small_object_core ← lp_lean_x2dgtk___private_LeanGtk_Graphics_Fast_BlendRows_0__LeanGtk_Blend_loop___redArg ← lp_lean_x2dgtk___private_LeanGtk_Graphics_Fast_BlendRows_0__LeanGtk_Blend_row ← lp_lean_x2dgtk___private_LeanGtk_Graphics_Fast_BlendRows_0__LeanGtk_Blend_row___boxed ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Wait | 72 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |
| Wait | 70 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |

#### S3

`gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args .lake/build/bin/bench S3 120`

184 stops, 549 thread observations, 511 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 184 | 182 | 2 | `__syscall_cancel_arch` (182) |
| 2 | 183 | 183 | 0 | `__syscall_cancel_arch` (183) |
| 3 | 182 | 146 | 36 | `__syscall_cancel_arch` (146) |

| Inclusive hits outside waits | Function |
|---:|---|
| 36 | `_lean_main` |
| 36 | `lean::lthread::imp::_main(void*)` |
| 36 | `start_thread` |
| 36 | `std::__1::__function::__func<lean_run_main::$_0, void ()>::operator()[abi:nqe230101]()` |
| 36 | `thread_start` |
| 35 | `lp_lean_x2dgtk___private_Tests_Bench_Images_0__Tests_Bench_Images_indexed` |
| 18 | `lp_lean_x2dgtk___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Tests_Bench_Images_0__Tests_Bench_Images_indexed_spec__0_spec__0___redArg` |
| 17 | `lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__1___boxed` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 11 | `__kernel_clock_gettime ← __GI___clock_gettime ← std::__1::chrono::steady_clock::now() ← lean_io_mono_nanos_now ← lp_lean_x2dgtk___private_Init_While_0__repeatM_erased___at___00__private_Tests_Bench_Images_0__Tests_Bench_Images_waitUntil_spec__0___redArg` |
| Other | 6 | `lean_byte_array_push ← lp_lean_x2dgtk___private_LeanGtk_Tree_PixelStore_0__LeanGtk_PixelBuffer_Fast_cursor___redArg ← lp_lean_x2dgtk___private_LeanGtk_Tree_PixelStore_0__LeanGtk_PixelBuffer_Fast_indexedCursor ← lp_lean_x2dgtk_LeanGtk_PixelBuffer_Fast_decodeCursor ← lp_lean_x2dgtk_LeanGtk_PixelStore_decode` |
| Other | 4 | `lp_lean_x2dgtk_LeanGtk_Surface_instDecidableInB ← lp_lean_x2dgtk_LeanGtk_Surface_chanAt ← lp_lean_x2dgtk_LeanGtk_Surface_get ← lp_lean_x2dgtk_LeanGtk_Image_scaleNearest___lam__0 ← lp_lean_x2dgtk_LeanGtk_Image_scaleNearest___lam__0___boxed` |
| Other | 4 | `lp_lean_x2dgtk_LeanGtk_Surface_off ← lp_lean_x2dgtk_LeanGtk_Surface_chanAt ← lp_lean_x2dgtk_LeanGtk_Surface_get ← lp_lean_x2dgtk_LeanGtk_Image_scaleNearest___lam__0 ← lp_lean_x2dgtk_LeanGtk_Image_scaleNearest___lam__0___boxed` |
| Other | 2 | `lean_apply_2 ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__1___boxed ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Image_ofFn` |
| Other | 2 | `lean_apply_2 ← lp_lean_x2dgtk_LeanGtk_Image_genByte ← lp_lean_x2dgtk_LeanGtk_Image_genByte___boxed ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__0 ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Other | 1 | `__GI__dl_debug_state ← dl_main ← _dl_sysdep_start ← _dl_start_final ← _dl_start` |
| Other | 1 | `lean_byte_array_push ← lp_lean_x2dgtk_List_foldl___at___00LeanGtk_Audio_SampleFormat_encodeSamples_spec__0 ← lp_lean_x2dgtk_LeanGtk_Audio_Pcm_ofFn ← lp_lean_x2dgtk___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Tests_Bench_Audio_0__Tests_Bench_Audio_second_spec__0 ← lp_lean_x2dgtk_List_mapTR_loop___at___00__private_Tests_Bench_Audio_0__Tests_Bench_Audio_mixing_spec__0` |
| Wait | 183 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |
| Wait | 182 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |
| Wait | 146 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __GI___clock_nanosleep ← __GI___nanosleep ← std::__1::this_thread::sleep_for(std::__1::chrono::duration<long long, std::__1::ratio<1l, 1000000000l> > const&)` |

#### S4

`gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args .lake/build/bin/bench S4 1`

146 stops, 435 thread observations, 289 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 146 | 144 | 2 | `__syscall_cancel_arch` (144) |
| 2 | 145 | 145 | 0 | `__syscall_cancel_arch` (145) |
| 3 | 144 | 0 | 144 | `lean_apply_1` (22) |

| Inclusive hits outside waits | Function |
|---:|---|
| 144 | `_lean_main` |
| 144 | `lean::lthread::imp::_main(void*)` |
| 144 | `lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| 144 | `lp_lean_x2dgtk___private_Tests_Bench_Images_0__Tests_Bench_Images_scrolling` |
| 144 | `start_thread` |
| 144 | `std::__1::__function::__func<lean_run_main::$_0, void ()>::operator()[abi:nqe230101]()` |
| 141 | `thread_start` |
| 137 | `lp_lean_x2dgtk_LeanGtk_Runtime_publish___redArg` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 10 | `lp_lean_x2dgtk_LeanGtk_Surface_off ← lp_lean_x2dgtk_LeanGtk_Surface_chanAt ← lp_lean_x2dgtk_LeanGtk_Surface_get ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Other | 10 | `lp_lean_x2dgtk_LeanGtk_Surface_instDecidableInB ← lp_lean_x2dgtk_LeanGtk_Surface_chanAt ← lp_lean_x2dgtk_LeanGtk_Surface_get ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Other | 7 | `lean_apply_2 ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__0 ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__1___boxed ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Other | 7 | `lp_lean_x2dgtk_LeanGtk_Surface_chanAt ← lp_lean_x2dgtk_LeanGtk_Surface_get ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Surface_mapRegion___lam__1___boxed` |
| Other | 7 | `lean_apply_1 ← lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk_LeanGtk_GRegion_instDecidableContains___redArg___lam__0___boxed ← l_List_decidableBEx___redArg ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel` |
| Other | 6 | `lp_lean_x2dgtk_LeanGtk_Surface_chanAt ← lp_lean_x2dgtk_LeanGtk_Surface_get ← lp_lean_x2dgtk_LeanGtk_FastNearest_Grid_sample ← lp_lean_x2dgtk_LeanGtk_FastBilinear_sampleGrid ← lp_lean_x2dgtk___private_LeanGtk_Graphics_Fast_GridDraw_0__LeanGtk_GridDraw_imageDraw___lam__0___boxed` |
| Other | 6 | `lean_apply_1 ← lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk_LeanGtk_GridDraw_Draw_run ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Other | 5 | `l_Int_toNat ← lp_lean_x2dgtk_LeanGtk_Surface_chanAt ← lp_lean_x2dgtk_LeanGtk_Surface_get ← lp_lean_x2dgtk_LeanGtk_FastNearest_Grid_sample ← lp_lean_x2dgtk_LeanGtk_FastBilinear_sampleGrid` |
| Wait | 145 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |
| Wait | 144 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |

#### S5

`gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args .lake/build/bin/bench S5 20`

189 stops, 563 thread observations, 374 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 189 | 186 | 3 | `__syscall_cancel_arch` (186) |
| 2 | 188 | 188 | 0 | `__syscall_cancel_arch` (188) |
| 3 | 186 | 0 | 186 | `lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_octet` (62) |

| Inclusive hits outside waits | Function |
|---:|---|
| 186 | `lp_lean_x2dgtk_LeanGtk_Runtime_stepWith___redArg` |
| 186 | `lp_lean_x2dgtk___private_Tests_Bench_Motion_0__Tests_Bench_Motion_typing` |
| 183 | `_lean_main` |
| 176 | `lp_lean_x2dgtk___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Tests_Bench_Motion_0__Tests_Bench_Motion_typing_spec__0___redArg` |
| 164 | `std::__1::__function::__func<lean_run_main::$_0, void ()>::operator()[abi:nqe230101]()` |
| 145 | `lean::lthread::imp::_main(void*)` |
| 128 | `start_thread` |
| 117 | `thread_start` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 19 | `lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_octet ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_start ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_upperBound ← lp_lean_x2dgtk_LeanGtk_Unicode_RangeTable_lookup ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_LineBreak_0__LeanGtk_Unicode_LineBreak_classOf` |
| Other | 16 | `lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_octet ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_start ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_upperBound ← lp_lean_x2dgtk_LeanGtk_Unicode_RangeTable_lookup ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Grapheme_0__LeanGtk_Grapheme_step` |
| Other | 13 | `lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_octet ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_start ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_upperBound ← lp_lean_x2dgtk_LeanGtk_Unicode_RangeTable_lookup ← lp_lean_x2dgtk_LeanGtk_LineBreak_mandatory___redArg` |
| Other | 9 | `lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_octet ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_start ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_upperBound ← lp_lean_x2dgtk_LeanGtk_Unicode_RangeTable_lookup ← lp_lean_x2dgtk_LeanGtk_Unicode_extendedPictographic` |
| Other | 7 | `lp_lean_x2dgtk_LeanGtk_Sfnt_group12Find ← lp_lean_x2dgtk___private_LeanGtk_Text_Font_Cmap_0__LeanGtk_Sfnt_CmapRecord_lookup ← lp_lean_x2dgtk_LeanGtk_Sfnt_Cmap_lookupIn ← lp_lean_x2dgtk_LeanGtk_Sfnt_Cmap_glyphOfUnicode ← lp_lean_x2dgtk_LeanGtk_Fallback_lookup` |
| Other | 6 | `lp_lean_x2dgtk_LeanGtk_Sfnt_u32At ← lp_lean_x2dgtk_LeanGtk_Sfnt_group12Find ← lp_lean_x2dgtk___private_LeanGtk_Text_Font_Cmap_0__LeanGtk_Sfnt_CmapRecord_lookup ← lp_lean_x2dgtk_LeanGtk_Sfnt_Cmap_lookupIn ← lp_lean_x2dgtk_LeanGtk_Sfnt_Cmap_glyphOfUnicode` |
| Other | 5 | `lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_octet ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_start ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_upperBound ← lp_lean_x2dgtk_LeanGtk_Unicode_RangeTable_lookup ← lp_lean_x2dgtk___private_LeanGtk_Text_Shape_0__LeanGtk_Shape_hidden` |
| Other | 5 | `lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_upperBound ← lp_lean_x2dgtk_LeanGtk_Unicode_RangeTable_lookup ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_LineBreak_0__LeanGtk_Unicode_LineBreak_classOf ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_LineBreak_0__LeanGtk_Unicode_LineBreak_step ← lp_lean_x2dgtk_WellFounded_opaqueFix_u2083___at___00LeanGtk_Unicode_LineBreak_boundaries_spec__0___redArg` |
| Wait | 188 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |
| Wait | 186 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |

#### S6

`gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args .lake/build/bin/bench S6 200`

167 stops, 498 thread observations, 331 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 167 | 165 | 2 | `__syscall_cancel_arch` (165) |
| 2 | 166 | 166 | 0 | `__syscall_cancel_arch` (166) |
| 3 | 165 | 0 | 165 | `lean_dec_ref_cold` (20) |

| Inclusive hits outside waits | Function |
|---:|---|
| 162 | `lp_lean_x2dgtk_LeanGtk_Runtime_publish___redArg` |
| 162 | `lp_lean_x2dgtk_LeanGtk_Runtime_render___redArg` |
| 160 | `lp_lean_x2dgtk_LeanGtk_Runtime_stepWith___redArg` |
| 158 | `lp_lean_x2dgtk___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Tests_Bench_Motion_0__Tests_Bench_Motion_animate_spec__0___redArg` |
| 155 | `lp_lean_x2dgtk___private_Tests_Bench_Motion_0__Tests_Bench_Motion_animate` |
| 149 | `lp_lean_x2dgtk_LeanGtk_Presentation_present___redArg` |
| 148 | `_lean_main` |
| 140 | `std::__1::__function::__func<lean_run_main::$_0, void ()>::operator()[abi:nqe230101]()` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 17 | `lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk___private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_clipped___lam__0 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1 ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Other | 16 | `lean_apply_1 ← lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk___private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_clipped___lam__0 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1 ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel` |
| Other | 14 | `lean_apply_2 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1 ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Surface_mapRegion___lam__1___boxed` |
| Other | 11 | `lean_dec_ref_cold ← lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk___private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_clipped___lam__0 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1 ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel` |
| Other | 10 | `lp_lean_x2dgtk___private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_clipped___lam__0 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1 ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Surface_mapRegion___lam__1___boxed` |
| Other | 7 | `lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1 ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Surface_mapRegion___lam__1___boxed ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Other | 4 | `mi_free ← lean_dec_ref_cold ← lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk___private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_clipped___lam__0 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1` |
| Other | 4 | `__GI___libc_malloc ← __gmp_default_allocate ← __gmpz_init_set_ui ← lean::mpz::mpz(unsigned long) ← lean_nat_gcd` |
| Wait | 166 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |
| Wait | 165 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |

#### S7

`gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args .lake/build/bin/bench S7 2`

6 stops, 14 thread observations, 8 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 6 | 3 | 3 | `__syscall_cancel_arch` (3) |
| 2 | 5 | 5 | 0 | `__syscall_cancel_arch` (5) |
| 3 | 3 | 0 | 3 | `tcache_try_malloc` (1) |

| Inclusive hits outside waits | Function |
|---:|---|
| 3 | `lp_lean_x2dgtk_LeanGtk_Presentation_clippedRaster` |
| 3 | `lp_lean_x2dgtk_LeanGtk_Presentation_reusePresent___redArg` |
| 3 | `lp_lean_x2dgtk_LeanGtk_Presentation_surfaceChoice___redArg` |
| 3 | `lp_lean_x2dgtk_LeanGtk_Runtime_publish___redArg` |
| 3 | `lp_lean_x2dgtk_LeanGtk_Runtime_render___redArg` |
| 3 | `lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Fast_Spans_0__LeanGtk_Spans_run_spec__0` |
| 3 | `lp_lean_x2dgtk___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_LeanGtk_Tree_Fast_Spans_0__LeanGtk_Spans_run_spec__1` |
| 3 | `lp_lean_x2dgtk___private_LeanGtk_Tree_Fast_Spans_0__LeanGtk_Spans_run` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 1 | `__GI__dl_debug_state ← dl_main ← _dl_sysdep_start ← _dl_start_final ← _dl_start` |
| Other | 1 | `lp_lean_x2dgtk___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Tests_Bench_Audio_0__Tests_Bench_Audio_second_spec__0___lam__0___boxed ← lp_lean_x2dgtk_List_mapTR_loop___at___00LeanGtk_Audio_Pcm_ofFn_spec__0 ← lp_lean_x2dgtk_LeanGtk_Audio_Pcm_ofFn ← lp_lean_x2dgtk___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Tests_Bench_Audio_0__Tests_Bench_Audio_second_spec__0 ← lp_lean_x2dgtk_List_mapTR_loop___at___00__private_Tests_Bench_Audio_0__Tests_Bench_Audio_mixing_spec__0` |
| Other | 1 | `mi_page_queue_find_free_ex(mi_theap_s*, mi_page_queue_s*, bool) ← _mi_malloc_generic(mi_theap_s*, unsigned long, unsigned long, mi_page_s**) ← lean_copy_expand_array ← lean_array_push ← lp_lean_x2dgtk___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_LeanGtk_Text_Font_Post_0__LeanGtk_Sfnt_post2_spec__0___redArg` |
| Other | 1 | `tcache_try_malloc ← __GI___libc_malloc ← __gmp_default_allocate ← __gmpz_init_set_ui ← lean::mpz::mpz(unsigned long)` |
| Other | 1 | `_mi_malloc_generic(mi_theap_s*, unsigned long, unsigned long, mi_page_s**) ← lean_copy_expand_array ← lean_array_push ← lp_lean_x2dgtk_LeanGtk_Raster_crossings ← lp_lean_x2dgtk_LeanGtk_Raster_Sparse_sampleLoop` |
| Other | 1 | `lean::mpz::mpz(unsigned long) ← lean_nat_gcd ← l_Rat_mul ← lp_lean_x2dgtk_LeanGtk_Aff_apply ← lp_lean_x2dgtk_LeanGtk_Raster_PState_step` |
| Wait | 5 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |
| Wait | 3 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |

#### S8

`scripts/with-xvfb.sh gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args .lake/build/bin/bench S8`

675 stops, 2022 thread observations, 2017 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 675 | 673 | 2 | `__syscall_cancel_arch` (673) |
| 2 | 674 | 674 | 0 | `__syscall_cancel_arch` (674) |
| 3 | 673 | 670 | 3 | `__syscall_cancel_arch` (669) |

| Inclusive hits outside waits | Function |
|---:|---|
| 2 | `lean_obj_once_cold` |
| 2 | `lp_lean_x2dgtk_LeanGtk_Runtime_render___redArg` |
| 1 | `__GI__dl_debug_state` |
| 1 | `_dl_start` |
| 1 | `_dl_start_final` |
| 1 | `_dl_sysdep_start` |
| 1 | `_start` |
| 1 | `dl_main` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 1 | `__GI__dl_debug_state ← dl_main ← _dl_sysdep_start ← _dl_start_final ← _dl_start` |
| Other | 1 | `lp_lean_x2dgtk_LeanGtk_Audio_Channels_count ← lp_lean_x2dgtk_List_mapTR_loop___at___00LeanGtk_Audio_Pcm_ofFn_spec__0 ← lp_lean_x2dgtk_LeanGtk_Audio_Pcm_ofFn ← lp_lean_x2dgtk___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Tests_Bench_Audio_0__Tests_Bench_Audio_second_spec__0 ← lp_lean_x2dgtk_List_mapTR_loop___at___00__private_Tests_Bench_Audio_0__Tests_Bench_Audio_mixing_spec__0` |
| Other | 1 | `__memcpy_generic ← lean_byte_array_copy_slice ← lp_lean_x2dgtk_LeanGtk_Sfnt_tableBytes ← lp_lean_x2dgtk_LeanGtk_Sfnt_Directory_table ← lp_lean_x2dgtk_LeanGtk_Sfnt_Directory_requireTable` |
| Other | 1 | `__gmpz_init_set_ui ← lean::mpz::mpz(unsigned long) ← lean_nat_gcd ← l_Rat_add ← lp_lean_x2dgtk_LeanGtk_elevate` |
| Other | 1 | `lean::lean_del_core_other(lean_object*, unsigned char, lean_object*) ← lean_dec_ref_cold ← lp_lean_x2dgtk_LeanGtk_Raster_Sparse_fill ← lp_lean_x2dgtk___private_LeanGtk_Tree_Fast_Spans_0__LeanGtk_Spans_shape ← lp_lean_x2dgtk___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_LeanGtk_Tree_Fast_Spans_0__LeanGtk_Spans_run_spec__1` |
| Wait | 674 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |
| Wait | 673 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |
| Wait | 669 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI___poll ← lgtk_poll` |
| Wait | 1 | `lp_lean_x2dgtk_List_all___at___00__private_LeanGtk_Backend_X11_Resources_0__LeanGtk_X11_Resources_validate_spec__1 ← lp_lean_x2dgtk___private_LeanGtk_Backend_X11_Resources_0__LeanGtk_X11_Resources_validate ← lp_lean_x2dgtk_LeanGtk_X11_Resources_prepare ← lp_lean_x2dgtk___private_LeanGtk_Backend_X11_Resources_0__LeanGtk_X11_Resources_submit ← lp_lean_x2dgtk_LeanGtk_X11_Resources_issue` |

#### S9

`gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args .lake/build/bin/bench S9-control 100`

67 stops, 198 thread observations, 131 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 67 | 65 | 2 | `__syscall_cancel_arch` (65) |
| 2 | 66 | 66 | 0 | `__syscall_cancel_arch` (66) |
| 3 | 65 | 0 | 65 | `lean_byte_array_push` (18) |

| Inclusive hits outside waits | Function |
|---:|---|
| 65 | `lean::lthread::imp::_main(void*)` |
| 65 | `lp_lean_x2dgtk_Tests_Bench_Audio_run` |
| 65 | `lp_lean_x2dgtk___private_Tests_Bench_Audio_0__Tests_Bench_Audio_control` |
| 65 | `start_thread` |
| 65 | `std::__1::__function::__func<lean_run_main::$_0, void ()>::operator()[abi:nqe230101]()` |
| 65 | `thread_start` |
| 64 | `lp_lean_x2dgtk___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Tests_Bench_Audio_0__Tests_Bench_Audio_control_spec__0___redArg` |
| 64 | `lp_lean_x2dgtk___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Tests_Bench_Audio_0__Tests_Bench_Audio_time_spec__0___redArg` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 17 | `lp_lean_x2dgtk_LeanGtk_Audio_Fast_up ← lp_lean_x2dgtk_LeanGtk_Audio_Fast_chunk ← lp_lean_x2dgtk_LeanGtk_Audio_Pcm_resampleChunkFast ← lp_lean_x2dgtk_LeanGtk_Audio_Voice_feed ← lp_lean_x2dgtk_LeanGtk_Audio_Voice_advance` |
| Other | 10 | `lean_byte_array_push ← lp_lean_x2dgtk_LeanGtk_Audio_Fast_upOut ← lp_lean_x2dgtk_LeanGtk_Audio_Fast_up ← lp_lean_x2dgtk_LeanGtk_Audio_Fast_chunk ← lp_lean_x2dgtk_LeanGtk_Audio_Pcm_resampleChunkFast` |
| Other | 10 | `lp_lean_x2dgtk_LeanGtk_Audio_Fast_upOut ← lp_lean_x2dgtk_LeanGtk_Audio_Fast_up ← lp_lean_x2dgtk_LeanGtk_Audio_Fast_chunk ← lp_lean_x2dgtk_LeanGtk_Audio_Pcm_resampleChunkFast ← lp_lean_x2dgtk_LeanGtk_Audio_Voice_feed` |
| Other | 8 | `lp_lean_x2dgtk_LeanGtk_Audio_Fast_build___at___00LeanGtk_Audio_Fast_convertBytes_spec__1 ← lp_lean_x2dgtk_LeanGtk_Audio_Pcm_convertFast ← lp_lean_x2dgtk_LeanGtk_Audio_Voice_chunk ← lp_lean_x2dgtk_LeanGtk_Audio_Voice_feed ← lp_lean_x2dgtk_LeanGtk_Audio_Voice_advance` |
| Other | 8 | `lp_lean_x2dgtk_LeanGtk_Audio_Fast_total___at___00LeanGtk_Audio_Fast_mixRuns___at___00LeanGtk_Audio_Fast_mixBytes_spec__2_spec__5 ← lp_lean_x2dgtk_LeanGtk_Audio_Fast_build___at___00LeanGtk_Audio_Fast_mixRuns___at___00LeanGtk_Audio_Fast_mixBytes_spec__2_spec__6 ← lp_lean_x2dgtk_LeanGtk_Audio_Fast_mixRuns___at___00LeanGtk_Audio_Fast_mixBytes_spec__2 ← lp_lean_x2dgtk_LeanGtk_Audio_Pcm_mixFramesFast___redArg ← lp_lean_x2dgtk_LeanGtk_Audio_Voices_renderFrames___redArg` |
| Other | 7 | `lean_byte_array_push ← lp_lean_x2dgtk_LeanGtk_Audio_Fast_build___at___00LeanGtk_Audio_Fast_convertBytes_spec__1 ← lp_lean_x2dgtk_LeanGtk_Audio_Pcm_convertFast ← lp_lean_x2dgtk_LeanGtk_Audio_Voice_chunk ← lp_lean_x2dgtk_LeanGtk_Audio_Voice_feed` |
| Other | 1 | `__GI__dl_debug_state ← dl_main ← _dl_sysdep_start ← _dl_start_final ← _dl_start` |
| Other | 1 | `lp_lean_x2dgtk_LeanGtk_Audio_Channels_count ← lp_lean_x2dgtk_List_mapTR_loop___at___00LeanGtk_Audio_Pcm_ofFn_spec__0 ← lp_lean_x2dgtk_LeanGtk_Audio_Pcm_ofFn ← lp_lean_x2dgtk___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Tests_Bench_Audio_0__Tests_Bench_Audio_second_spec__0 ← lp_lean_x2dgtk_List_mapTR_loop___at___00__private_Tests_Bench_Audio_0__Tests_Bench_Audio_mixing_spec__0` |
| Wait | 66 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |
| Wait | 65 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |

### Candidate arm

`/tmp/gtk134-arm/.lake/build/bin/bench` SHA-256 `cde404b49b80326d508ed6060d9c51779cdf1af3e07a98ed77292d44d8986442`

#### S1

`gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args /tmp/gtk134-arm/.lake/build/bin/bench S1 1`

4 stops, 9 thread observations, 5 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 4 | 2 | 2 | `__syscall_cancel_arch` (2) |
| 2 | 3 | 3 | 0 | `__syscall_cancel_arch` (3) |
| 3 | 2 | 0 | 2 | `__GI___libc_free` (1) |

| Inclusive hits outside waits | Function |
|---:|---|
| 2 | `lp_lean_x2dgtk_LeanGtk_Runtime_render___redArg` |
| 1 | `__GI__dl_debug_state` |
| 1 | `_dl_start` |
| 1 | `_dl_start_final` |
| 1 | `_dl_sysdep_start` |
| 1 | `_start` |
| 1 | `dl_main` |
| 1 | `_init_lp_lean_x2dgtk___private_Tests_Bench_Audio_0__Tests_Bench_Audio_mixing` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 1 | `__GI__dl_debug_state ← dl_main ← _dl_sysdep_start ← _dl_start_final ← _dl_start` |
| Other | 1 | `l_List_range_loop ← lp_lean_x2dgtk_LeanGtk_Audio_Pcm_ofFn ← lp_lean_x2dgtk___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Tests_Bench_Audio_0__Tests_Bench_Audio_second_spec__0 ← lp_lean_x2dgtk_List_mapTR_loop___at___00__private_Tests_Bench_Audio_0__Tests_Bench_Audio_mixing_spec__0 ← lean_obj_once_cold` |
| Other | 1 | `__GI___libc_free ← lean::mpz::~mpz() ← lean_nat_gcd ← l_Rat_sub ← lp_lean_x2dgtk_LeanGtk_elevate` |
| Other | 1 | `lean_apply_1 ← lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk_LeanGtk_GRegion_instDecidableContains___redArg___lam__0___boxed ← l_List_decidableBEx___redArg ← lp_lean_x2dgtk___private_LeanGtk_Graphics_Fast_BlendRows_0__LeanGtk_Blend_loop___redArg` |
| Wait | 3 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |
| Wait | 2 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |

#### S1.4k

`gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args /tmp/gtk134-arm/.lake/build/bin/bench S1.4k 1`

4 stops, 9 thread observations, 5 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 4 | 2 | 2 | `__syscall_cancel_arch` (2) |
| 2 | 3 | 3 | 0 | `__syscall_cancel_arch` (3) |
| 3 | 2 | 0 | 2 | `__gmpn_gcd_1` (1) |

| Inclusive hits outside waits | Function |
|---:|---|
| 2 | `lp_lean_x2dgtk_LeanGtk_Runtime_render___redArg` |
| 1 | `__GI__dl_debug_state` |
| 1 | `_dl_start` |
| 1 | `_dl_start_final` |
| 1 | `_dl_sysdep_start` |
| 1 | `_start` |
| 1 | `dl_main` |
| 1 | `_init_lp_lean_x2dgtk___private_Tests_Bench_Audio_0__Tests_Bench_Audio_mixing` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 1 | `__GI__dl_debug_state ← dl_main ← _dl_sysdep_start ← _dl_start_final ← _dl_start` |
| Other | 1 | `lean_byte_array_push ← lp_lean_x2dgtk_List_foldl___at___00LeanGtk_Audio_SampleFormat_encodeSamples_spec__0 ← lp_lean_x2dgtk_LeanGtk_Audio_Pcm_ofFn ← lp_lean_x2dgtk___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Tests_Bench_Audio_0__Tests_Bench_Audio_second_spec__0 ← lp_lean_x2dgtk_List_mapTR_loop___at___00__private_Tests_Bench_Audio_0__Tests_Bench_Audio_mixing_spec__0` |
| Other | 1 | `__gmpn_gcd_1 ← __gmpz_gcd ← lean_nat_gcd ← l_Rat_add ← lp_lean_x2dgtk_LeanGtk_Aff_apply` |
| Other | 1 | `mi_malloc ← lean_alloc_object ← lp_lean_x2dgtk_LeanGtk_GRegion_instDecidableContains___redArg ← lp_lean_x2dgtk___private_LeanGtk_Graphics_Fast_BlendRows_0__LeanGtk_Blend_loop___redArg ← lp_lean_x2dgtk___private_LeanGtk_Graphics_Fast_BlendRows_0__LeanGtk_Blend_row` |
| Wait | 3 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |
| Wait | 2 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |

#### S2

`gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args /tmp/gtk134-arm/.lake/build/bin/bench S2 20`

193 stops, 576 thread observations, 383 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 193 | 191 | 2 | `__syscall_cancel_arch` (191) |
| 2 | 192 | 192 | 0 | `__syscall_cancel_arch` (192) |
| 3 | 191 | 0 | 191 | `lean_apply_1` (100) |

| Inclusive hits outside waits | Function |
|---:|---|
| 191 | `lp_lean_x2dgtk_LeanGtk_Runtime_publish___redArg` |
| 191 | `lp_lean_x2dgtk_LeanGtk_Runtime_render___redArg` |
| 191 | `lp_lean_x2dgtk_LeanGtk_Runtime_stepWith___redArg` |
| 190 | `lp_lean_x2dgtk___private_Tests_Bench_Layout_0__Tests_Bench_Layout_scroll` |
| 190 | `lp_lean_x2dgtk_LeanGtk_Presentation_present___redArg` |
| 189 | `lean::lthread::imp::_main(void*)` |
| 189 | `start_thread` |
| 189 | `std::__1::__function::__func<lean_run_main::$_0, void ()>::operator()[abi:nqe230101]()` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 39 | `lean_apply_1 ← lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk_LeanGtk_GRegion_instDecidableContains___redArg___lam__0___boxed ← l_List_decidableBEx___redArg ← lp_lean_x2dgtk___private_LeanGtk_Graphics_Fast_BlendRows_0__LeanGtk_Blend_loop___redArg` |
| Other | 35 | `lean_apply_1 ← lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk_LeanGtk_GRegion_instDecidableContains___redArg___lam__0___boxed ← l_List_decidableBEx___redArg ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel` |
| Other | 15 | `lean_apply_1 ← l_List_decidableBEx___redArg ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Surface_mapRegion___lam__1___boxed` |
| Other | 11 | `lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk_LeanGtk_GRegion_instDecidableContains___redArg___lam__0___boxed ← l_List_decidableBEx___redArg ← lp_lean_x2dgtk___private_LeanGtk_Graphics_Fast_BlendRows_0__LeanGtk_Blend_loop___redArg ← lp_lean_x2dgtk___private_LeanGtk_Graphics_Fast_BlendRows_0__LeanGtk_Blend_row` |
| Other | 9 | `lean_apply_1 ← l_List_decidableBEx___redArg ← lp_lean_x2dgtk___private_LeanGtk_Graphics_Fast_BlendRows_0__LeanGtk_Blend_loop___redArg ← lp_lean_x2dgtk___private_LeanGtk_Graphics_Fast_BlendRows_0__LeanGtk_Blend_row ← lp_lean_x2dgtk___private_LeanGtk_Graphics_Fast_BlendRows_0__LeanGtk_Blend_row___boxed` |
| Other | 9 | `l_id___boxed ← lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk_LeanGtk_GRegion_instDecidableContains___redArg___lam__0___boxed ← l_List_decidableBEx___redArg ← lp_lean_x2dgtk___private_LeanGtk_Graphics_Fast_BlendRows_0__LeanGtk_Blend_loop___redArg` |
| Other | 8 | `lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk_LeanGtk_GRegion_instDecidableContains___redArg___lam__0___boxed ← l_List_decidableBEx___redArg ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Other | 7 | `l_List_decidableBEx___redArg ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Surface_mapRegion___lam__1___boxed ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Wait | 192 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |
| Wait | 191 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |

#### S3

`gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args /tmp/gtk134-arm/.lake/build/bin/bench S3 120`

164 stops, 489 thread observations, 447 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 164 | 162 | 2 | `__syscall_cancel_arch` (162) |
| 2 | 163 | 163 | 0 | `__syscall_cancel_arch` (163) |
| 3 | 162 | 122 | 40 | `__syscall_cancel_arch` (122) |

| Inclusive hits outside waits | Function |
|---:|---|
| 40 | `_lean_main` |
| 40 | `lean::lthread::imp::_main(void*)` |
| 40 | `lp_lean_x2dgtk___private_Tests_Bench_Images_0__Tests_Bench_Images_indexed` |
| 40 | `start_thread` |
| 40 | `std::__1::__function::__func<lean_run_main::$_0, void ()>::operator()[abi:nqe230101]()` |
| 40 | `thread_start` |
| 23 | `lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| 23 | `lp_lean_x2dgtk___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Tests_Bench_Images_0__Tests_Bench_Images_indexed_spec__0_spec__0___redArg` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 8 | `lean_byte_array_push ← lp_lean_x2dgtk___private_LeanGtk_Tree_PixelStore_0__LeanGtk_PixelBuffer_Fast_cursor___redArg ← lp_lean_x2dgtk___private_LeanGtk_Tree_PixelStore_0__LeanGtk_PixelBuffer_Fast_indexedCursor ← lp_lean_x2dgtk_LeanGtk_PixelBuffer_Fast_decodeCursor ← lp_lean_x2dgtk_LeanGtk_PixelStore_decode` |
| Other | 8 | `__kernel_clock_gettime ← __GI___clock_gettime ← std::__1::chrono::steady_clock::now() ← lean_io_mono_nanos_now ← lp_lean_x2dgtk___private_Init_While_0__repeatM_erased___at___00__private_Tests_Bench_Images_0__Tests_Bench_Images_waitUntil_spec__0___redArg` |
| Other | 5 | `lp_lean_x2dgtk_LeanGtk_Surface_off ← lp_lean_x2dgtk_LeanGtk_Surface_chanAt ← lp_lean_x2dgtk_LeanGtk_Surface_get ← lp_lean_x2dgtk_LeanGtk_Image_scaleNearest___lam__0 ← lp_lean_x2dgtk_LeanGtk_Image_scaleNearest___lam__0___boxed` |
| Other | 5 | `lp_lean_x2dgtk_LeanGtk_Surface_instDecidableInB ← lp_lean_x2dgtk_LeanGtk_Surface_chanAt ← lp_lean_x2dgtk_LeanGtk_Surface_get ← lp_lean_x2dgtk_LeanGtk_Image_scaleNearest___lam__0 ← lp_lean_x2dgtk_LeanGtk_Image_scaleNearest___lam__0___boxed` |
| Other | 3 | `l_Int_toNat ← lp_lean_x2dgtk_LeanGtk_Surface_chanAt ← lp_lean_x2dgtk_LeanGtk_Surface_get ← lp_lean_x2dgtk_LeanGtk_Image_scaleNearest___lam__0 ← lp_lean_x2dgtk_LeanGtk_Image_scaleNearest___lam__0___boxed` |
| Other | 2 | `__memcpy_generic ← lean_byte_array_copy_slice ← lp_lean_x2dgtk_LeanGtk_Surface_row ← lp_lean_x2dgtk_LeanGtk_Image_Fast_reuseRow___redArg ← lp_lean_x2dgtk___private_LeanGtk_Graphics_Fast_Image_0__LeanGtk_Image_Fast_reuseBytes___redArg___lam__0___boxed` |
| Other | 1 | `__GI__dl_debug_state ← dl_main ← _dl_sysdep_start ← _dl_start_final ← _dl_start` |
| Other | 1 | `lean_dec_ref_cold ← lp_lean_x2dgtk_LeanGtk_Audio_Pcm_ofFn ← lp_lean_x2dgtk___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Tests_Bench_Audio_0__Tests_Bench_Audio_second_spec__0 ← lp_lean_x2dgtk_List_mapTR_loop___at___00__private_Tests_Bench_Audio_0__Tests_Bench_Audio_mixing_spec__0 ← lean_obj_once_cold` |
| Wait | 163 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |
| Wait | 162 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |
| Wait | 122 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __GI___clock_nanosleep ← __GI___nanosleep ← std::__1::this_thread::sleep_for(std::__1::chrono::duration<long long, std::__1::ratio<1l, 1000000000l> > const&)` |

#### S4

`gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args /tmp/gtk134-arm/.lake/build/bin/bench S4 1`

162 stops, 483 thread observations, 321 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 162 | 160 | 2 | `__syscall_cancel_arch` (160) |
| 2 | 161 | 161 | 0 | `__syscall_cancel_arch` (161) |
| 3 | 160 | 0 | 160 | `lean_apply_1` (32) |

| Inclusive hits outside waits | Function |
|---:|---|
| 160 | `_lean_main` |
| 160 | `lean::lthread::imp::_main(void*)` |
| 160 | `lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| 160 | `lp_lean_x2dgtk___private_Tests_Bench_Images_0__Tests_Bench_Images_scrolling` |
| 160 | `start_thread` |
| 160 | `std::__1::__function::__func<lean_run_main::$_0, void ()>::operator()[abi:nqe230101]()` |
| 154 | `thread_start` |
| 153 | `lp_lean_x2dgtk_LeanGtk_Runtime_publish___redArg` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 11 | `lean_apply_1 ← lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk_LeanGtk_GRegion_instDecidableContains___redArg___lam__0___boxed ← l_List_decidableBEx___redArg ← lp_lean_x2dgtk___private_LeanGtk_Graphics_Fast_BlendRows_0__LeanGtk_Blend_loop___redArg` |
| Other | 10 | `lp_lean_x2dgtk_LeanGtk_Surface_instDecidableInB ← lp_lean_x2dgtk_LeanGtk_Surface_chanAt ← lp_lean_x2dgtk_LeanGtk_Surface_get ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Other | 9 | `lp_lean_x2dgtk_LeanGtk_Surface_chanAt ← lp_lean_x2dgtk_LeanGtk_Surface_get ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Surface_mapRegion___lam__1___boxed` |
| Other | 7 | `lean_apply_1 ← lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk_LeanGtk_GRegion_instDecidableContains___redArg___lam__0___boxed ← l_List_decidableBEx___redArg ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel` |
| Other | 7 | `lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk_LeanGtk_GRegion_instDecidableContains___redArg___lam__0___boxed ← l_List_decidableBEx___redArg ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Other | 6 | `lp_lean_x2dgtk_LeanGtk_Surface_off ← lp_lean_x2dgtk_LeanGtk_Surface_chanAt ← lp_lean_x2dgtk_LeanGtk_Surface_get ← lp_lean_x2dgtk_LeanGtk_FastNearest_Grid_sample ← lp_lean_x2dgtk_LeanGtk_FastBilinear_sampleGrid` |
| Other | 6 | `l_Int_toNat ← lp_lean_x2dgtk_LeanGtk_Surface_chanAt ← lp_lean_x2dgtk_LeanGtk_Surface_get ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Other | 6 | `lp_lean_x2dgtk_LeanGtk_Surface_chanAt ← lp_lean_x2dgtk_LeanGtk_Surface_get ← lp_lean_x2dgtk_LeanGtk_FastNearest_Grid_sample ← lp_lean_x2dgtk_LeanGtk_FastBilinear_sampleGrid ← lp_lean_x2dgtk___private_LeanGtk_Graphics_Fast_GridDraw_0__LeanGtk_GridDraw_imageDraw___lam__0___boxed` |
| Wait | 161 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |
| Wait | 160 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |

#### S5

`gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args /tmp/gtk134-arm/.lake/build/bin/bench S5 20`

166 stops, 495 thread observations, 329 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 166 | 164 | 2 | `__syscall_cancel_arch` (164) |
| 2 | 165 | 165 | 0 | `__syscall_cancel_arch` (165) |
| 3 | 164 | 0 | 164 | `lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_octet` (58) |

| Inclusive hits outside waits | Function |
|---:|---|
| 162 | `lp_lean_x2dgtk_LeanGtk_Runtime_stepWith___redArg` |
| 161 | `lp_lean_x2dgtk___private_Tests_Bench_Motion_0__Tests_Bench_Motion_typing` |
| 159 | `_lean_main` |
| 154 | `lp_lean_x2dgtk___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Tests_Bench_Motion_0__Tests_Bench_Motion_typing_spec__0___redArg` |
| 141 | `std::__1::__function::__func<lean_run_main::$_0, void ()>::operator()[abi:nqe230101]()` |
| 130 | `lean::lthread::imp::_main(void*)` |
| 112 | `start_thread` |
| 97 | `lp_lean_x2dgtk___private_LeanGtk_Text_EditorLayout_0__LeanGtk_EditorLayout_flow` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 20 | `lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_octet ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_start ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_upperBound ← lp_lean_x2dgtk_LeanGtk_Unicode_RangeTable_lookup ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_LineBreak_0__LeanGtk_Unicode_LineBreak_classOf` |
| Other | 17 | `lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_octet ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_start ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_upperBound ← lp_lean_x2dgtk_LeanGtk_Unicode_RangeTable_lookup ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Grapheme_0__LeanGtk_Grapheme_step` |
| Other | 8 | `lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_octet ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_start ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_upperBound ← lp_lean_x2dgtk_LeanGtk_Unicode_RangeTable_lookup ← lp_lean_x2dgtk_LeanGtk_LineBreak_mandatory___redArg` |
| Other | 7 | `lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_octet ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_start ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_upperBound ← lp_lean_x2dgtk_LeanGtk_Unicode_RangeTable_lookup ← lp_lean_x2dgtk_LeanGtk_Unicode_extendedPictographic` |
| Other | 6 | `lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_upperBound ← lp_lean_x2dgtk_LeanGtk_Unicode_RangeTable_lookup ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_LineBreak_0__LeanGtk_Unicode_LineBreak_classOf ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_LineBreak_0__LeanGtk_Unicode_LineBreak_step ← lp_lean_x2dgtk_WellFounded_opaqueFix_u2083___at___00LeanGtk_Unicode_LineBreak_boundaries_spec__0___redArg` |
| Other | 5 | `lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_octet ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_start ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_upperBound ← lp_lean_x2dgtk_LeanGtk_Unicode_RangeTable_lookup ← lp_lean_x2dgtk___private_LeanGtk_Text_Shape_0__LeanGtk_Shape_hidden` |
| Other | 4 | `mi_free ← lp_lean_x2dgtk_LeanGtk_Sfnt_group12Find ← lp_lean_x2dgtk___private_LeanGtk_Text_Font_Cmap_0__LeanGtk_Sfnt_CmapRecord_lookup ← lp_lean_x2dgtk_LeanGtk_Sfnt_Cmap_lookupIn ← lp_lean_x2dgtk_LeanGtk_Sfnt_Cmap_glyphOfUnicode` |
| Other | 4 | `lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_start ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_upperBound ← lp_lean_x2dgtk_LeanGtk_Unicode_RangeTable_lookup ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_LineBreak_0__LeanGtk_Unicode_LineBreak_classOf ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_LineBreak_0__LeanGtk_Unicode_LineBreak_step` |
| Wait | 165 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |
| Wait | 164 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |

#### S6

`gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args /tmp/gtk134-arm/.lake/build/bin/bench S6 200`

261 stops, 780 thread observations, 519 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 261 | 259 | 2 | `__syscall_cancel_arch` (259) |
| 2 | 260 | 260 | 0 | `__syscall_cancel_arch` (260) |
| 3 | 259 | 0 | 259 | `lean_apply_1` (104) |

| Inclusive hits outside waits | Function |
|---:|---|
| 255 | `lp_lean_x2dgtk_LeanGtk_Runtime_render___redArg` |
| 253 | `lp_lean_x2dgtk_LeanGtk_Runtime_publish___redArg` |
| 252 | `lp_lean_x2dgtk_LeanGtk_Runtime_stepWith___redArg` |
| 250 | `lp_lean_x2dgtk___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Tests_Bench_Motion_0__Tests_Bench_Motion_animate_spec__0___redArg` |
| 245 | `lp_lean_x2dgtk___private_Tests_Bench_Motion_0__Tests_Bench_Motion_animate` |
| 241 | `_lean_main` |
| 241 | `lp_lean_x2dgtk_LeanGtk_Presentation_present___redArg` |
| 238 | `std::__1::__function::__func<lean_run_main::$_0, void ()>::operator()[abi:nqe230101]()` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 63 | `lean_apply_1 ← lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk_LeanGtk_GRegion_instDecidableContains___redArg___lam__0___boxed ← l_List_decidableBEx___redArg ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel` |
| Other | 36 | `lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk_LeanGtk_GRegion_instDecidableContains___redArg___lam__0___boxed ← l_List_decidableBEx___redArg ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Other | 28 | `lean_apply_1 ← l_List_decidableBEx___redArg ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Surface_mapRegion___lam__1___boxed` |
| Other | 9 | `lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk___private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_clipped___lam__0 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1 ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Other | 8 | `l_id___boxed ← lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk_LeanGtk_GRegion_instDecidableContains___redArg___lam__0___boxed ← l_List_decidableBEx___redArg ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel` |
| Other | 8 | `lean_apply_1 ← lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk___private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_clipped___lam__0 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1 ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel` |
| Other | 8 | `l_List_decidableBEx___redArg ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Surface_mapRegion___lam__1___boxed ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Other | 8 | `lean_apply_2 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1 ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Surface_mapRegion___lam__1___boxed` |
| Wait | 260 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |
| Wait | 259 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |

#### S7

`gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args /tmp/gtk134-arm/.lake/build/bin/bench S7 2`

7 stops, 17 thread observations, 10 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 7 | 4 | 3 | `__syscall_cancel_arch` (4) |
| 2 | 6 | 6 | 0 | `__syscall_cancel_arch` (6) |
| 3 | 4 | 0 | 4 | `lean_dec_ref_cold` (1) |

| Inclusive hits outside waits | Function |
|---:|---|
| 4 | `lp_lean_x2dgtk_LeanGtk_Runtime_publish___redArg` |
| 4 | `lp_lean_x2dgtk_LeanGtk_Runtime_render___redArg` |
| 4 | `lp_lean_x2dgtk_LeanGtk_Runtime_stepWith___redArg` |
| 3 | `lp_lean_x2dgtk_LeanGtk_Presentation_clippedRaster` |
| 3 | `lp_lean_x2dgtk_LeanGtk_Presentation_reusePresent___redArg` |
| 3 | `lp_lean_x2dgtk_LeanGtk_Presentation_surfaceChoice___redArg` |
| 3 | `lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Fast_Spans_0__LeanGtk_Spans_run_spec__0` |
| 3 | `lp_lean_x2dgtk_LeanGtk_Aff_apply` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 1 | `__GI__dl_debug_state ← dl_main ← _dl_sysdep_start ← _dl_start_final ← _dl_start` |
| Other | 1 | `lean_byte_array_push ← lp_lean_x2dgtk_List_foldl___at___00LeanGtk_Audio_SampleFormat_encodeSamples_spec__0 ← lp_lean_x2dgtk_LeanGtk_Audio_Pcm_ofFn ← lp_lean_x2dgtk___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Tests_Bench_Audio_0__Tests_Bench_Audio_second_spec__0 ← lp_lean_x2dgtk_List_mapTR_loop___at___00__private_Tests_Bench_Audio_0__Tests_Bench_Audio_mixing_spec__0` |
| Other | 1 | `tcache_available ← tcache_try_malloc ← __GI___libc_malloc ← __gmp_default_allocate ← __gmpz_realloc` |
| Other | 1 | `lean_dec_ref_cold ← lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk_LeanGtk_Mask_get ← lp_lean_x2dgtk___private_LeanGtk_Tree_Fast_Spans_0__LeanGtk_Spans_source ← lp_lean_x2dgtk___private_LeanGtk_Graphics_Fast_BlendRows_0__LeanGtk_Blend_loop___redArg` |
| Other | 1 | `l_Rat_add ← lp_lean_x2dgtk_LeanGtk_Aff_apply ← lp_lean_x2dgtk_LeanGtk_Raster_PState_step ← lp_lean_x2dgtk_LeanGtk_Raster_DPath_ofPath ← lp_lean_x2dgtk_LeanGtk_Raster_flattenPath` |
| Other | 1 | `__gmpz_realloc ← __gmpz_gcd ← lean_nat_gcd ← l_Rat_mul ← lp_lean_x2dgtk_LeanGtk_Aff_apply` |
| Other | 1 | `__GI___libc_free ← lean::mpz::~mpz() ← lean::mpz::mpz(unsigned long) ← lean_nat_gcd ← l_Rat_mul` |
| Wait | 6 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |
| Wait | 4 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |

#### S8

`scripts/with-xvfb.sh gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args /tmp/gtk134-arm/.lake/build/bin/bench S8`

747 stops, 2237 thread observations, 2232 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 747 | 744 | 3 | `__syscall_cancel_arch` (744) |
| 2 | 746 | 746 | 0 | `__syscall_cancel_arch` (746) |
| 3 | 744 | 742 | 2 | `__syscall_cancel_arch` (742) |

| Inclusive hits outside waits | Function |
|---:|---|
| 2 | `_init_lp_lean_x2dgtk___private_Tests_Bench_Audio_0__Tests_Bench_Audio_mixing` |
| 2 | `_init_lp_lean_x2dgtk___private_Tests_Bench_Audio_0__Tests_Bench_Audio_mixing___closed__2` |
| 2 | `initialize_lean_x2dgtk_Bench` |
| 2 | `initialize_lean_x2dgtk_Tests_Bench_Audio` |
| 2 | `lean_obj_once_cold` |
| 2 | `lp_lean_x2dgtk_LeanGtk_Audio_Pcm_ofFn` |
| 2 | `lp_lean_x2dgtk_List_mapTR_loop___at___00__private_Tests_Bench_Audio_0__Tests_Bench_Audio_mixing_spec__0` |
| 2 | `lp_lean_x2dgtk___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Tests_Bench_Audio_0__Tests_Bench_Audio_second_spec__0` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 1 | `__GI__dl_debug_state ← dl_main ← _dl_sysdep_start ← _dl_start_final ← _dl_start` |
| Other | 1 | `lp_lean_x2dgtk___private_Tests_Bench_Audio_0__Tests_Bench_Audio_saw ← lp_lean_x2dgtk___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Tests_Bench_Audio_0__Tests_Bench_Audio_second_spec__0___lam__0 ← lp_lean_x2dgtk___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Tests_Bench_Audio_0__Tests_Bench_Audio_second_spec__0___lam__0___boxed ← lp_lean_x2dgtk_List_mapTR_loop___at___00LeanGtk_Audio_Pcm_ofFn_spec__0 ← lp_lean_x2dgtk_LeanGtk_Audio_Pcm_ofFn` |
| Other | 1 | `l_List_reverseAux___redArg ← lp_lean_x2dgtk_LeanGtk_Audio_Pcm_ofFn ← lp_lean_x2dgtk___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Tests_Bench_Audio_0__Tests_Bench_Audio_second_spec__0 ← lp_lean_x2dgtk_List_mapTR_loop___at___00__private_Tests_Bench_Audio_0__Tests_Bench_Audio_mixing_spec__0 ← lean_obj_once_cold` |
| Other | 1 | `lean_apply_2 ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__1___boxed ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Surface_rectBytes` |
| Other | 1 | `__GI___libc_realloc ← __gmp_default_reallocate ← __gmpz_realloc ← __gmpz_add ← lean::mpz::mpz(unsigned long)` |
| Wait | 746 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |
| Wait | 744 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |
| Wait | 742 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI___poll ← lgtk_poll` |

#### S9

`gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args /tmp/gtk134-arm/.lake/build/bin/bench S9-control 100`

82 stops, 242 thread observations, 160 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 82 | 79 | 3 | `__syscall_cancel_arch` (79) |
| 2 | 81 | 81 | 0 | `__syscall_cancel_arch` (81) |
| 3 | 79 | 0 | 79 | `lean_byte_array_push` (27) |

| Inclusive hits outside waits | Function |
|---:|---|
| 79 | `lean::lthread::imp::_main(void*)` |
| 79 | `lp_lean_x2dgtk_Tests_Bench_Audio_run` |
| 79 | `lp_lean_x2dgtk___private_Tests_Bench_Audio_0__Tests_Bench_Audio_control` |
| 79 | `start_thread` |
| 79 | `std::__1::__function::__func<lean_run_main::$_0, void ()>::operator()[abi:nqe230101]()` |
| 79 | `thread_start` |
| 78 | `lp_lean_x2dgtk___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Tests_Bench_Audio_0__Tests_Bench_Audio_control_spec__0___redArg` |
| 78 | `lp_lean_x2dgtk___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Tests_Bench_Audio_0__Tests_Bench_Audio_time_spec__0___redArg` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 16 | `lean_byte_array_push ← lp_lean_x2dgtk_LeanGtk_Audio_Fast_upOut ← lp_lean_x2dgtk_LeanGtk_Audio_Fast_up ← lp_lean_x2dgtk_LeanGtk_Audio_Fast_chunk ← lp_lean_x2dgtk_LeanGtk_Audio_Pcm_resampleChunkFast` |
| Other | 15 | `lp_lean_x2dgtk_LeanGtk_Audio_Fast_up ← lp_lean_x2dgtk_LeanGtk_Audio_Fast_chunk ← lp_lean_x2dgtk_LeanGtk_Audio_Pcm_resampleChunkFast ← lp_lean_x2dgtk_LeanGtk_Audio_Voice_feed ← lp_lean_x2dgtk_LeanGtk_Audio_Voice_advance` |
| Other | 13 | `lp_lean_x2dgtk_LeanGtk_Audio_Fast_upOut ← lp_lean_x2dgtk_LeanGtk_Audio_Fast_up ← lp_lean_x2dgtk_LeanGtk_Audio_Fast_chunk ← lp_lean_x2dgtk_LeanGtk_Audio_Pcm_resampleChunkFast ← lp_lean_x2dgtk_LeanGtk_Audio_Voice_feed` |
| Other | 11 | `lean_byte_array_push ← lp_lean_x2dgtk_LeanGtk_Audio_Fast_build___at___00LeanGtk_Audio_Fast_convertBytes_spec__1 ← lp_lean_x2dgtk_LeanGtk_Audio_Pcm_convertFast ← lp_lean_x2dgtk_LeanGtk_Audio_Voice_chunk ← lp_lean_x2dgtk_LeanGtk_Audio_Voice_feed` |
| Other | 8 | `lp_lean_x2dgtk_LeanGtk_Audio_Fast_total___at___00LeanGtk_Audio_Fast_mixRuns___at___00LeanGtk_Audio_Fast_mixBytes_spec__2_spec__5 ← lp_lean_x2dgtk_LeanGtk_Audio_Fast_build___at___00LeanGtk_Audio_Fast_mixRuns___at___00LeanGtk_Audio_Fast_mixBytes_spec__2_spec__6 ← lp_lean_x2dgtk_LeanGtk_Audio_Fast_mixRuns___at___00LeanGtk_Audio_Fast_mixBytes_spec__2 ← lp_lean_x2dgtk_LeanGtk_Audio_Pcm_mixFramesFast___redArg ← lp_lean_x2dgtk_LeanGtk_Audio_Voices_renderFrames___redArg` |
| Other | 6 | `lp_lean_x2dgtk_LeanGtk_Checksum_crcGo ← lp_lean_x2dgtk___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Tests_Bench_Audio_0__Tests_Bench_Audio_time_spec__0___redArg ← lp_lean_x2dgtk___private_Tests_Bench_Audio_0__Tests_Bench_Audio_time___redArg ← lp_lean_x2dgtk___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Tests_Bench_Audio_0__Tests_Bench_Audio_control_spec__0___redArg ← lp_lean_x2dgtk___private_Tests_Bench_Audio_0__Tests_Bench_Audio_control` |
| Other | 5 | `lp_lean_x2dgtk_LeanGtk_Audio_Fast_build___at___00LeanGtk_Audio_Fast_convertBytes_spec__1 ← lp_lean_x2dgtk_LeanGtk_Audio_Pcm_convertFast ← lp_lean_x2dgtk_LeanGtk_Audio_Voice_chunk ← lp_lean_x2dgtk_LeanGtk_Audio_Voice_feed ← lp_lean_x2dgtk_LeanGtk_Audio_Voice_advance` |
| Other | 1 | `__GI__dl_debug_state ← dl_main ← _dl_sysdep_start ← _dl_start_final ← _dl_start` |
| Wait | 81 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |
| Wait | 79 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |
