### All-thread stack sampling

Collected 2026-12-22T17:38:59.425080+00:00 at `196284357ea837e36fbed46065e3d739e6313b53` on `Linux-7.0.14-sailor.8-arm64-16k-aarch64-with-glibc2.41` with `GNU gdb (Debian 16.3-1) 16.3`.

`scripts/profile.sh --reference .lake/build/bin/bench --candidate /tmp/gtk117-arm/.lake/build/bin/bench --frames S3=120 --interval-ms 10 --out .lake/profile117.md`

GDB pauses every thread after 10 ms of requested run time per stop. The depth limit is 24. The top 8 entries per ranking are shown. Sampling spans process startup, setup, warm-up and measured work through exit. Debugger pauses invalidate frame timings.

One observation is one thread at one stop. Wait stacks contain a recognized futex, condition, join, sleep, poll or select symbol. This heuristic cannot measure CPU use. Inclusive counts credit each distinct function once per other stack. Stack rankings group the first five frames starting at the leaf.

### Reference arm

`.lake/build/bin/bench` SHA-256 `5fae44430b12427f4edfe5aa5bd03c7c0f6580330dce2364e6925ea4cc0f9822`

#### S1

`gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args .lake/build/bin/bench S1 1`

2 stops, 4 thread observations, 2 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 2 | 1 | 1 | `__GI__dl_debug_state` (1) |
| 2 | 1 | 1 | 0 | `__syscall_cancel_arch` (1) |
| 3 | 1 | 0 | 1 | `l___private_Init_Data_List_Sort_Impl_0__List_MergeSort_Internal_splitRevAt_go___redArg` (1) |

| Inclusive hits outside waits | Function |
|---:|---|
| 1 | `__GI__dl_debug_state` |
| 1 | `_dl_start` |
| 1 | `_dl_start_final` |
| 1 | `_dl_sysdep_start` |
| 1 | `_start` |
| 1 | `dl_main` |
| 1 | `l_List_MergeSort_Internal_mergeSortTR_u2082___redArg` |
| 1 | `l_List_MergeSort_Internal_splitRevInTwo___redArg` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 1 | `__GI__dl_debug_state ← dl_main ← _dl_sysdep_start ← _dl_start_final ← _dl_start` |
| Other | 1 | `l___private_Init_Data_List_Sort_Impl_0__List_MergeSort_Internal_splitRevAt_go___redArg ← l_List_MergeSort_Internal_splitRevInTwo___redArg ← l___private_Init_Data_List_Sort_Impl_0__List_MergeSort_Internal_mergeSortTR_u2082_run___redArg ← l_List_MergeSort_Internal_mergeSortTR_u2082___redArg ← lp_lean_x2dgtk_LeanGtk_Raster_Sparse_rowStep` |
| Wait | 1 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |
| Wait | 1 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |

#### S1.4k

`gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args .lake/build/bin/bench S1.4k 1`

2 stops, 4 thread observations, 2 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 2 | 1 | 1 | `__GI__dl_debug_state` (1) |
| 2 | 1 | 1 | 0 | `__syscall_cancel_arch` (1) |
| 3 | 1 | 0 | 1 | `__memcpy_generic` (1) |

| Inclusive hits outside waits | Function |
|---:|---|
| 1 | `__GI__dl_debug_state` |
| 1 | `_dl_start` |
| 1 | `_dl_start_final` |
| 1 | `_dl_sysdep_start` |
| 1 | `_start` |
| 1 | `dl_main` |
| 1 | `__memcpy_generic` |
| 1 | `lean::lthread::imp::_main(void*)` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 1 | `__GI__dl_debug_state ← dl_main ← _dl_sysdep_start ← _dl_start_final ← _dl_start` |
| Other | 1 | `__memcpy_generic ← lean_byte_array_copy_slice ← lp_lean_x2dgtk___private_LeanGtk_Graphics_Fast_Solid_0__LeanGtk_FastSolid_bytes___lam__0___boxed ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_FastSolid_image` |
| Wait | 1 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |
| Wait | 1 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |

#### S2

`gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args .lake/build/bin/bench S2 20`

89 stops, 265 thread observations, 176 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 89 | 88 | 1 | `__syscall_cancel_arch` (88) |
| 2 | 88 | 88 | 0 | `__syscall_cancel_arch` (88) |
| 3 | 88 | 0 | 88 | `lean_apply_1` (15) |

| Inclusive hits outside waits | Function |
|---:|---|
| 88 | `lp_lean_x2dgtk_LeanGtk_Presentation_present___redArg` |
| 88 | `lp_lean_x2dgtk_LeanGtk_Runtime_render___redArg` |
| 87 | `lp_lean_x2dgtk_LeanGtk_Runtime_publish___redArg` |
| 86 | `lp_lean_x2dgtk_LeanGtk_Runtime_stepWith___redArg` |
| 85 | `lean::lthread::imp::_main(void*)` |
| 85 | `lp_lean_x2dgtk___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Tests_Bench_Layout_0__Tests_Bench_Layout_scroll_spec__0___redArg` |
| 85 | `lp_lean_x2dgtk___private_Tests_Bench_Layout_0__Tests_Bench_Layout_scroll` |
| 85 | `start_thread` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 5 | `lean_apply_2 ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__0 ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__1___boxed ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Other | 5 | `lp_lean_x2dgtk_LeanGtk_Surface_instDecidableInB ← lp_lean_x2dgtk_LeanGtk_Surface_chanAt ← lp_lean_x2dgtk_LeanGtk_Surface_get ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Other | 5 | `lean_apply_1 ← lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk_LeanGtk_GRegion_instDecidableContains___redArg___lam__0___boxed ← l_List_decidableBEx___redArg ← lp_lean_x2dgtk___private_LeanGtk_Graphics_Fast_BlendRows_0__LeanGtk_Blend_loop___redArg` |
| Other | 4 | `lp_lean_x2dgtk_LeanGtk_Surface_rectBytes___lam__0 ← lp_lean_x2dgtk_LeanGtk_Surface_rectBytes___lam__0___boxed ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__0 ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__1___boxed` |
| Other | 4 | `lean_dec_ref_cold ← lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk_LeanGtk_Mask_get ← lp_lean_x2dgtk___private_LeanGtk_Tree_Fast_Spans_0__LeanGtk_Spans_source ← lp_lean_x2dgtk___private_LeanGtk_Graphics_Fast_BlendRows_0__LeanGtk_Blend_loop___redArg` |
| Other | 3 | `lp_lean_x2dgtk_LeanGtk_Surface_off ← lp_lean_x2dgtk_LeanGtk_Surface_chanAt ← lp_lean_x2dgtk_LeanGtk_Surface_get ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Other | 3 | `lp_lean_x2dgtk_LeanGtk_Surface_set ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Surface_mapRegion___lam__1___boxed ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Other | 3 | `l_List_decidableBEx___redArg ← lp_lean_x2dgtk___private_LeanGtk_Graphics_Fast_BlendRows_0__LeanGtk_Blend_loop___redArg ← lp_lean_x2dgtk___private_LeanGtk_Graphics_Fast_BlendRows_0__LeanGtk_Blend_row ← lp_lean_x2dgtk___private_LeanGtk_Graphics_Fast_BlendRows_0__LeanGtk_Blend_row___boxed ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Wait | 88 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |
| Wait | 88 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |

#### S3

`gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args .lake/build/bin/bench S3 120`

167 stops, 499 thread observations, 464 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 167 | 166 | 1 | `__syscall_cancel_arch` (166) |
| 2 | 166 | 166 | 0 | `__syscall_cancel_arch` (166) |
| 3 | 166 | 132 | 34 | `__syscall_cancel_arch` (132) |

| Inclusive hits outside waits | Function |
|---:|---|
| 34 | `_lean_main` |
| 34 | `lean::lthread::imp::_main(void*)` |
| 34 | `lp_lean_x2dgtk___private_Tests_Bench_Images_0__Tests_Bench_Images_indexed` |
| 34 | `start_thread` |
| 34 | `std::__1::__function::__func<lean_run_main::$_0, void ()>::operator()[abi:nqe230101]()` |
| 34 | `thread_start` |
| 23 | `lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| 20 | `lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__0` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 9 | `__kernel_clock_gettime ← __GI___clock_gettime ← std::__1::chrono::steady_clock::now() ← lean_io_mono_nanos_now ← lp_lean_x2dgtk___private_Init_While_0__repeatM_erased___at___00__private_Tests_Bench_Images_0__Tests_Bench_Images_waitUntil_spec__0___redArg` |
| Other | 6 | `lp_lean_x2dgtk_LeanGtk_Surface_instDecidableInB ← lp_lean_x2dgtk_LeanGtk_Surface_chanAt ← lp_lean_x2dgtk_LeanGtk_Surface_get ← lp_lean_x2dgtk_LeanGtk_Image_scaleNearest___lam__0 ← lp_lean_x2dgtk_LeanGtk_Image_scaleNearest___lam__0___boxed` |
| Other | 4 | `l_Int_toNat ← lp_lean_x2dgtk_LeanGtk_Surface_chanAt ← lp_lean_x2dgtk_LeanGtk_Surface_get ← lp_lean_x2dgtk_LeanGtk_Image_scaleNearest___lam__0 ← lp_lean_x2dgtk_LeanGtk_Image_scaleNearest___lam__0___boxed` |
| Other | 4 | `lp_lean_x2dgtk_LeanGtk_Surface_chanAt ← lp_lean_x2dgtk_LeanGtk_Surface_get ← lp_lean_x2dgtk_LeanGtk_Image_scaleNearest___lam__0 ← lp_lean_x2dgtk_LeanGtk_Image_scaleNearest___lam__0___boxed ← lp_lean_x2dgtk_LeanGtk_Image_genByte` |
| Other | 3 | `lp_lean_x2dgtk_LeanGtk_Surface_off ← lp_lean_x2dgtk_LeanGtk_Surface_chanAt ← lp_lean_x2dgtk_LeanGtk_Surface_get ← lp_lean_x2dgtk_LeanGtk_Image_scaleNearest___lam__0 ← lp_lean_x2dgtk_LeanGtk_Image_scaleNearest___lam__0___boxed` |
| Other | 2 | `lean_byte_array_push ← lp_lean_x2dgtk___private_LeanGtk_Tree_PixelStore_0__LeanGtk_PixelBuffer_Fast_cursor___redArg ← lp_lean_x2dgtk___private_LeanGtk_Tree_PixelStore_0__LeanGtk_PixelBuffer_Fast_indexedCursor ← lp_lean_x2dgtk_LeanGtk_PixelBuffer_Fast_decodeCursor ← lp_lean_x2dgtk_LeanGtk_PixelStore_decode` |
| Other | 1 | `__GI__dl_debug_state ← dl_main ← _dl_sysdep_start ← _dl_start_final ← _dl_start` |
| Other | 1 | `lean_dec_ref_cold ← lp_lean_x2dgtk_LeanGtk_Image_genByte ← lp_lean_x2dgtk_LeanGtk_Image_genByte___boxed ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__0 ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Wait | 166 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |
| Wait | 166 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |
| Wait | 132 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __GI___clock_nanosleep ← __GI___nanosleep ← std::__1::this_thread::sleep_for(std::__1::chrono::duration<long long, std::__1::ratio<1l, 1000000000l> > const&)` |

#### S4

`gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args .lake/build/bin/bench S4 1`

244 stops, 730 thread observations, 486 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 244 | 243 | 1 | `__syscall_cancel_arch` (243) |
| 2 | 243 | 243 | 0 | `__syscall_cancel_arch` (243) |
| 3 | 243 | 0 | 243 | `lean_apply_1` (38) |

| Inclusive hits outside waits | Function |
|---:|---|
| 243 | `_lean_main` |
| 243 | `lean::lthread::imp::_main(void*)` |
| 243 | `lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| 243 | `lp_lean_x2dgtk___private_Tests_Bench_Images_0__Tests_Bench_Images_scrolling` |
| 243 | `start_thread` |
| 243 | `std::__1::__function::__func<lean_run_main::$_0, void ()>::operator()[abi:nqe230101]()` |
| 236 | `thread_start` |
| 231 | `lp_lean_x2dgtk_LeanGtk_Runtime_publish___redArg` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 19 | `lean_apply_1 ← lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk_LeanGtk_GRegion_instDecidableContains___redArg___lam__0___boxed ← l_List_decidableBEx___redArg ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel` |
| Other | 15 | `lp_lean_x2dgtk_LeanGtk_Surface_instDecidableInB ← lp_lean_x2dgtk_LeanGtk_Surface_chanAt ← lp_lean_x2dgtk_LeanGtk_Surface_get ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Other | 12 | `lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk_LeanGtk_GRegion_instDecidableContains___redArg___lam__0___boxed ← l_List_decidableBEx___redArg ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Other | 9 | `lp_lean_x2dgtk_LeanGtk_Surface_instDecidableInB ← lp_lean_x2dgtk_LeanGtk_Surface_chanAt ← lp_lean_x2dgtk_LeanGtk_Surface_get ← lp_lean_x2dgtk_LeanGtk_FastNearest_Grid_sample ← lp_lean_x2dgtk_LeanGtk_FastBilinear_sampleGrid` |
| Other | 9 | `lp_lean_x2dgtk_LeanGtk_Surface_chanAt ← lp_lean_x2dgtk_LeanGtk_Surface_get ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Surface_mapRegion___lam__1___boxed` |
| Other | 8 | `lean_apply_1 ← lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk_LeanGtk_GridDraw_Draw_run ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Other | 7 | `lean_apply_2 ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Surface_mapRegion___lam__1___boxed ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Other | 7 | `lp_lean_x2dgtk_LeanGtk_Surface_rectBytes___lam__0 ← lp_lean_x2dgtk_LeanGtk_Surface_rectBytes___lam__0___boxed ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__0 ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__1___boxed` |
| Wait | 243 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |
| Wait | 243 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |

#### S5

`gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args .lake/build/bin/bench S5 20`

190 stops, 568 thread observations, 378 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 190 | 189 | 1 | `__syscall_cancel_arch` (189) |
| 2 | 189 | 189 | 0 | `__syscall_cancel_arch` (189) |
| 3 | 189 | 0 | 189 | `lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_octet` (48) |

| Inclusive hits outside waits | Function |
|---:|---|
| 189 | `lp_lean_x2dgtk_LeanGtk_Runtime_stepWith___redArg` |
| 187 | `lp_lean_x2dgtk___private_Tests_Bench_Motion_0__Tests_Bench_Motion_typing` |
| 186 | `_lean_main` |
| 183 | `std::__1::__function::__func<lean_run_main::$_0, void ()>::operator()[abi:nqe230101]()` |
| 178 | `lp_lean_x2dgtk___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Tests_Bench_Motion_0__Tests_Bench_Motion_typing_spec__0___redArg` |
| 165 | `lean::lthread::imp::_main(void*)` |
| 153 | `start_thread` |
| 133 | `thread_start` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 17 | `lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_octet ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_start ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_upperBound ← lp_lean_x2dgtk_LeanGtk_Unicode_RangeTable_lookup ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_LineBreak_0__LeanGtk_Unicode_LineBreak_classOf` |
| Other | 17 | `lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_octet ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_start ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_upperBound ← lp_lean_x2dgtk_LeanGtk_Unicode_RangeTable_lookup ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Grapheme_0__LeanGtk_Grapheme_step` |
| Other | 8 | `lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_octet ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_start ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_upperBound ← lp_lean_x2dgtk_LeanGtk_Unicode_RangeTable_lookup ← lp_lean_x2dgtk_LeanGtk_LineBreak_mandatory___redArg` |
| Other | 5 | `lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_start ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_upperBound ← lp_lean_x2dgtk_LeanGtk_Unicode_RangeTable_lookup ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_LineBreak_0__LeanGtk_Unicode_LineBreak_classOf ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_LineBreak_0__LeanGtk_Unicode_LineBreak_step` |
| Other | 5 | `lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_upperBound ← lp_lean_x2dgtk_LeanGtk_Unicode_RangeTable_lookup ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_LineBreak_0__LeanGtk_Unicode_LineBreak_classOf ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_LineBreak_0__LeanGtk_Unicode_LineBreak_step ← lp_lean_x2dgtk_WellFounded_opaqueFix_u2083___at___00LeanGtk_Unicode_LineBreak_boundaries_spec__0___redArg` |
| Other | 4 | `lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_start ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_upperBound ← lp_lean_x2dgtk_LeanGtk_Unicode_RangeTable_lookup ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Grapheme_0__LeanGtk_Grapheme_step ← lp_lean_x2dgtk_WellFounded_opaqueFix_u2083___at___00LeanGtk_Grapheme_clusters_spec__0___redArg` |
| Other | 4 | `l_List_reverseAux___redArg ← lp_lean_x2dgtk_LeanGtk_LineBreak_marked___redArg ← lp_lean_x2dgtk_LeanGtk_LineBreak_segmentsBy___redArg ← lp_lean_x2dgtk___private_LeanGtk_Text_Paragraph_0__LeanGtk_Paragraph_wrap ← lp_lean_x2dgtk_LeanGtk_Paragraph_layout` |
| Other | 3 | `std::__1::basic_string<char, std::__1::char_traits<char>, std::__1::allocator<char> >::push_back(char) ← unsigned int lean::push_unicode_scalar_core<std::__1::basic_string<char, std::__1::char_traits<char>, std::__1::allocator<char> > >(std::__1::basic_string<char, std::__1::char_traits<char>, std::__1::allocator<char> >&, unsigned int) ← lean_string_mk ← lp_lean_x2dgtk_LeanGtk_ShapedCluster_hardBreak___redArg ← lp_lean_x2dgtk_LeanGtk_Paragraph_mandatory___boxed` |
| Wait | 189 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |
| Wait | 189 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |

#### S6

`gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args .lake/build/bin/bench S6 200`

166 stops, 496 thread observations, 330 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 166 | 165 | 1 | `__syscall_cancel_arch` (165) |
| 2 | 165 | 165 | 0 | `__syscall_cancel_arch` (165) |
| 3 | 165 | 0 | 165 | `lean_apply_1` (30) |

| Inclusive hits outside waits | Function |
|---:|---|
| 165 | `lp_lean_x2dgtk_LeanGtk_Runtime_publish___redArg` |
| 165 | `lp_lean_x2dgtk_LeanGtk_Runtime_render___redArg` |
| 163 | `lp_lean_x2dgtk_LeanGtk_Runtime_stepWith___redArg` |
| 161 | `lp_lean_x2dgtk___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Tests_Bench_Motion_0__Tests_Bench_Motion_animate_spec__0___redArg` |
| 159 | `lp_lean_x2dgtk___private_Tests_Bench_Motion_0__Tests_Bench_Motion_animate` |
| 150 | `_lean_main` |
| 147 | `lp_lean_x2dgtk_LeanGtk_Presentation_present___redArg` |
| 143 | `std::__1::__function::__func<lean_run_main::$_0, void ()>::operator()[abi:nqe230101]()` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 24 | `lean_apply_1 ← lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk___private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_clipped___lam__0 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1 ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel` |
| Other | 16 | `lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk___private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_clipped___lam__0 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1 ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Other | 11 | `lean_apply_2 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1 ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Surface_mapRegion___lam__1___boxed` |
| Other | 9 | `lean_dec_ref_cold ← lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk___private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_clipped___lam__0 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1 ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel` |
| Other | 8 | `lp_lean_x2dgtk___private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_clipped___lam__0 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1 ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Surface_mapRegion___lam__1___boxed` |
| Other | 5 | `mi_free ← lean_dec_ref_cold ← lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk___private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_clipped___lam__0 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1` |
| Other | 4 | `lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1 ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Surface_mapRegion___lam__1___boxed ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Other | 3 | `__GI___libc_free ← lean::mpz::~mpz() ← lean_nat_gcd ← l_Rat_mul ← lp_lean_x2dgtk_LeanGtk_Aff_apply` |
| Wait | 165 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |
| Wait | 165 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |

#### S7

`gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args .lake/build/bin/bench S7 2`

5 stops, 13 thread observations, 8 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 5 | 4 | 1 | `__syscall_cancel_arch` (4) |
| 2 | 4 | 4 | 0 | `__syscall_cancel_arch` (4) |
| 3 | 4 | 0 | 4 | `__memcpy_generic` (1) |

| Inclusive hits outside waits | Function |
|---:|---|
| 4 | `lp_lean_x2dgtk_LeanGtk_Runtime_publish___redArg` |
| 4 | `lp_lean_x2dgtk_LeanGtk_Runtime_render___redArg` |
| 4 | `lp_lean_x2dgtk_LeanGtk_Runtime_stepWith___redArg` |
| 3 | `lp_lean_x2dgtk_LeanGtk_Presentation_clippedRaster` |
| 3 | `lp_lean_x2dgtk_LeanGtk_Presentation_reusePresent___redArg` |
| 3 | `lp_lean_x2dgtk_LeanGtk_Presentation_surfaceChoice___redArg` |
| 3 | `lp_lean_x2dgtk___private_Tests_Bench_Layout_0__Tests_Bench_Layout_resize` |
| 2 | `std::__1::__function::__func<lean_run_main::$_0, void ()>::operator()[abi:nqe230101]()` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 1 | `__GI__dl_debug_state ← dl_main ← _dl_sysdep_start ← _dl_start_final ← _dl_start` |
| Other | 1 | `__memcpy_generic ← lean_byte_array_copy_slice ← lp_lean_x2dgtk___private_LeanGtk_Graphics_Fast_Solid_0__LeanGtk_FastSolid_bytes___lam__0___boxed ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_FastSolid_image` |
| Other | 1 | `lp_lean_x2dgtk_LeanGtk_Raster_flattenCubic ← lp_lean_x2dgtk_LeanGtk_Raster_flattenSeg ← lp_lean_x2dgtk_LeanGtk_Raster_flatten ← lp_lean_x2dgtk_LeanGtk_Raster_flattenPath ← lp_lean_x2dgtk_LeanGtk_DisplayList_edges` |
| Other | 1 | `__GI___libc_free ← lean::mpz::~mpz() ← lean::mpz::mpz(unsigned long) ← lean_nat_gcd ← l_Rat_add` |
| Other | 1 | `l___private_Init_Data_Array_Sort_Basic_0__Array_MergeSort_Internal_merge_go___redArg ← l_Subarray_mergeSort___redArg ← lp_lean_x2dgtk_LeanGtk_Raster_Sparse_sampleLoop ← lp_lean_x2dgtk_LeanGtk_Raster_Sparse_rowStep ← lp_lean_x2dgtk___private_LeanGtk_Graphics_Fast_Fill_0__LeanGtk_Raster_Sparse_rows` |
| Wait | 4 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |
| Wait | 4 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |

#### S8

`scripts/with-xvfb.sh gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args .lake/build/bin/bench S8`

757 stops, 2269 thread observations, 2265 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 757 | 756 | 1 | `__syscall_cancel_arch` (756) |
| 2 | 756 | 756 | 0 | `__syscall_cancel_arch` (756) |
| 3 | 756 | 753 | 3 | `__syscall_cancel_arch` (753) |

| Inclusive hits outside waits | Function |
|---:|---|
| 2 | `lean_apply_2` |
| 2 | `lp_lean_x2dgtk_LeanGtk_Presentation_reusePresent___redArg` |
| 2 | `lp_lean_x2dgtk_LeanGtk_Runtime_publishWindow___redArg` |
| 2 | `lp_lean_x2dgtk_LeanGtk_Runtime_publish___redArg` |
| 2 | `lp_lean_x2dgtk_LeanGtk_Runtime_render___redArg` |
| 2 | `lp_lean_x2dgtk_LeanGtk_Windows_resume___redArg` |
| 2 | `lp_lean_x2dgtk_LeanGtk_Windows_start___redArg` |
| 2 | `lp_lean_x2dgtk_LeanGtk_X11_Multi_step___redArg` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 1 | `__GI__dl_debug_state ← dl_main ← _dl_sysdep_start ← _dl_start_final ← _dl_start` |
| Other | 1 | `lean_apply_2 ← l___private_Init_Data_List_Sort_Impl_0__List_MergeSort_Internal_mergeTR_go___redArg ← l___private_Init_Data_List_Sort_Impl_0__List_MergeSort_Internal_mergeSortTR_u2082_run___redArg ← l_List_MergeSort_Internal_mergeSortTR_u2082___redArg ← lp_lean_x2dgtk_LeanGtk_Raster_Sparse_rowStep` |
| Other | 1 | `lean_apply_2 ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__1___boxed ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Surface_rectBytes` |
| Other | 1 | `lean::lean_del_core_other(lean_object*, unsigned char, lean_object*) ← lean_dec_ref_cold ← lp_lean_x2dgtk___private_LeanGtk_Text_Font_Kern_0__LeanGtk_Sfnt_RecordSpan_search ← lp_lean_x2dgtk_LeanGtk_Sfnt_RecordSpan_lowerBound___redArg ← lp_lean_x2dgtk___private_LeanGtk_Text_Font_Gpos_0__LeanGtk_Sfnt_Gpos_coverage` |
| Wait | 756 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |
| Wait | 756 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |
| Wait | 753 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI___poll ← lgtk_poll` |

### Candidate arm

`/tmp/gtk117-arm/.lake/build/bin/bench` SHA-256 `2ceebe28f60a7f632cffa072f2ec14de4ea59e408e69fe9dda2503776ecdb785`

#### S1

`gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args /tmp/gtk117-arm/.lake/build/bin/bench S1 1`

2 stops, 4 thread observations, 2 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 2 | 1 | 1 | `__GI__dl_debug_state` (1) |
| 2 | 1 | 1 | 0 | `__syscall_cancel_arch` (1) |
| 3 | 1 | 0 | 1 | `lp_lean_x2dgtk___private_LeanGtk_Graphics_Fast_Fill_0__LeanGtk_Raster_Sparse_scan___redArg` (1) |

| Inclusive hits outside waits | Function |
|---:|---|
| 1 | `__GI__dl_debug_state` |
| 1 | `_dl_start` |
| 1 | `_dl_start_final` |
| 1 | `_dl_sysdep_start` |
| 1 | `_start` |
| 1 | `dl_main` |
| 1 | `lean::lthread::imp::_main(void*)` |
| 1 | `lp_lean_x2dgtk_LeanGtk_Presentation_clippedRaster` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 1 | `__GI__dl_debug_state ← dl_main ← _dl_sysdep_start ← _dl_start_final ← _dl_start` |
| Other | 1 | `lp_lean_x2dgtk___private_LeanGtk_Graphics_Fast_Fill_0__LeanGtk_Raster_Sparse_scan___redArg ← lp_lean_x2dgtk_LeanGtk_Raster_Sparse_rowStep ← lp_lean_x2dgtk___private_LeanGtk_Graphics_Fast_Fill_0__LeanGtk_Raster_Sparse_rows ← lp_lean_x2dgtk_LeanGtk_Raster_Sparse_fill ← lp_lean_x2dgtk___private_LeanGtk_Tree_Fast_Spans_0__LeanGtk_Spans_shape` |
| Wait | 1 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |
| Wait | 1 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |

#### S1.4k

`gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args /tmp/gtk117-arm/.lake/build/bin/bench S1.4k 1`

2 stops, 4 thread observations, 2 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 2 | 1 | 1 | `__GI__dl_debug_state` (1) |
| 2 | 1 | 1 | 0 | `__syscall_cancel_arch` (1) |
| 3 | 1 | 0 | 1 | `__memcpy_generic` (1) |

| Inclusive hits outside waits | Function |
|---:|---|
| 1 | `__GI__dl_debug_state` |
| 1 | `_dl_start` |
| 1 | `_dl_start_final` |
| 1 | `_dl_sysdep_start` |
| 1 | `_start` |
| 1 | `dl_main` |
| 1 | `__memcpy_generic` |
| 1 | `lean::lthread::imp::_main(void*)` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 1 | `__GI__dl_debug_state ← dl_main ← _dl_sysdep_start ← _dl_start_final ← _dl_start` |
| Other | 1 | `__memcpy_generic ← lean_byte_array_copy_slice ← lp_lean_x2dgtk___private_LeanGtk_Graphics_Fast_Solid_0__LeanGtk_FastSolid_bytes___lam__0___boxed ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_FastSolid_image` |
| Wait | 1 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |
| Wait | 1 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |

#### S2

`gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args /tmp/gtk117-arm/.lake/build/bin/bench S2 20`

81 stops, 241 thread observations, 160 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 81 | 80 | 1 | `__syscall_cancel_arch` (80) |
| 2 | 80 | 80 | 0 | `__syscall_cancel_arch` (80) |
| 3 | 80 | 0 | 80 | `lean_apply_1` (24) |

| Inclusive hits outside waits | Function |
|---:|---|
| 80 | `lp_lean_x2dgtk_LeanGtk_Presentation_present___redArg` |
| 80 | `lp_lean_x2dgtk_LeanGtk_Runtime_publish___redArg` |
| 80 | `lp_lean_x2dgtk_LeanGtk_Runtime_render___redArg` |
| 79 | `lp_lean_x2dgtk_LeanGtk_Runtime_stepWith___redArg` |
| 79 | `lp_lean_x2dgtk___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Tests_Bench_Layout_0__Tests_Bench_Layout_scroll_spec__0___redArg` |
| 79 | `lp_lean_x2dgtk___private_Tests_Bench_Layout_0__Tests_Bench_Layout_scroll` |
| 78 | `lean::lthread::imp::_main(void*)` |
| 78 | `start_thread` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 9 | `lean_apply_1 ← lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk_LeanGtk_GRegion_instDecidableContains___redArg___lam__0___boxed ← l_List_decidableBEx___redArg ← lp_lean_x2dgtk___private_LeanGtk_Graphics_Fast_BlendRows_0__LeanGtk_Blend_loop___redArg` |
| Other | 6 | `lean_apply_2 ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__1___boxed ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Surface_rectBytes` |
| Other | 5 | `lean_apply_1 ← lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk_LeanGtk_Mask_get ← lp_lean_x2dgtk___private_LeanGtk_Tree_Fast_Spans_0__LeanGtk_Spans_source ← lp_lean_x2dgtk___private_LeanGtk_Graphics_Fast_BlendRows_0__LeanGtk_Blend_loop___redArg` |
| Other | 5 | `lp_lean_x2dgtk_LeanGtk_Surface_rectBytes___lam__0 ← lp_lean_x2dgtk_LeanGtk_Surface_rectBytes___lam__0___boxed ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__0 ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__1___boxed` |
| Other | 4 | `lean_apply_1 ← l_List_decidableBEx___redArg ← lp_lean_x2dgtk___private_LeanGtk_Graphics_Fast_BlendRows_0__LeanGtk_Blend_loop___redArg ← lp_lean_x2dgtk___private_LeanGtk_Graphics_Fast_BlendRows_0__LeanGtk_Blend_row ← lp_lean_x2dgtk___private_LeanGtk_Graphics_Fast_BlendRows_0__LeanGtk_Blend_row___boxed` |
| Other | 4 | `l_Int_toNat ← lp_lean_x2dgtk_LeanGtk_Surface_chanAt ← lp_lean_x2dgtk_LeanGtk_Surface_get ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Other | 3 | `lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk_LeanGtk_GRegion_instDecidableContains___redArg___lam__0___boxed ← l_List_decidableBEx___redArg ← lp_lean_x2dgtk___private_LeanGtk_Graphics_Fast_BlendRows_0__LeanGtk_Blend_loop___redArg ← lp_lean_x2dgtk___private_LeanGtk_Graphics_Fast_BlendRows_0__LeanGtk_Blend_row` |
| Other | 2 | `l_List_decidableBEx___redArg ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Surface_mapRegion___lam__1___boxed ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Wait | 80 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |
| Wait | 80 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |

#### S3

`gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args /tmp/gtk117-arm/.lake/build/bin/bench S3 120`

191 stops, 571 thread observations, 530 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 191 | 190 | 1 | `__syscall_cancel_arch` (190) |
| 2 | 190 | 190 | 0 | `__syscall_cancel_arch` (190) |
| 3 | 190 | 150 | 40 | `__syscall_cancel_arch` (150) |

| Inclusive hits outside waits | Function |
|---:|---|
| 40 | `_lean_main` |
| 40 | `lean::lthread::imp::_main(void*)` |
| 40 | `lp_lean_x2dgtk___private_Tests_Bench_Images_0__Tests_Bench_Images_indexed` |
| 40 | `start_thread` |
| 40 | `std::__1::__function::__func<lean_run_main::$_0, void ()>::operator()[abi:nqe230101]()` |
| 40 | `thread_start` |
| 21 | `lp_lean_x2dgtk___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Tests_Bench_Images_0__Tests_Bench_Images_indexed_spec__0_spec__0___redArg` |
| 20 | `lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 14 | `__kernel_clock_gettime ← __GI___clock_gettime ← std::__1::chrono::steady_clock::now() ← lean_io_mono_nanos_now ← lp_lean_x2dgtk___private_Init_While_0__repeatM_erased___at___00__private_Tests_Bench_Images_0__Tests_Bench_Images_waitUntil_spec__0___redArg` |
| Other | 6 | `lp_lean_x2dgtk_LeanGtk_Surface_chanAt ← lp_lean_x2dgtk_LeanGtk_Surface_get ← lp_lean_x2dgtk_LeanGtk_Image_scaleNearest___lam__0 ← lp_lean_x2dgtk_LeanGtk_Image_scaleNearest___lam__0___boxed ← lp_lean_x2dgtk_LeanGtk_Image_genByte` |
| Other | 4 | `lp_lean_x2dgtk_LeanGtk_Surface_instDecidableInB ← lp_lean_x2dgtk_LeanGtk_Surface_chanAt ← lp_lean_x2dgtk_LeanGtk_Surface_get ← lp_lean_x2dgtk_LeanGtk_Image_scaleNearest___lam__0 ← lp_lean_x2dgtk_LeanGtk_Image_scaleNearest___lam__0___boxed` |
| Other | 3 | `lean_byte_array_push ← lp_lean_x2dgtk___private_LeanGtk_Tree_PixelStore_0__LeanGtk_PixelBuffer_Fast_cursor___redArg ← lp_lean_x2dgtk___private_LeanGtk_Tree_PixelStore_0__LeanGtk_PixelBuffer_Fast_indexedCursor ← lp_lean_x2dgtk_LeanGtk_PixelBuffer_Fast_decodeCursor ← lp_lean_x2dgtk_LeanGtk_PixelStore_decode` |
| Other | 2 | `l_Int_toNat ← lp_lean_x2dgtk_LeanGtk_Surface_chanAt ← lp_lean_x2dgtk_LeanGtk_Surface_get ← lp_lean_x2dgtk_LeanGtk_Image_scaleNearest___lam__0 ← lp_lean_x2dgtk_LeanGtk_Image_scaleNearest___lam__0___boxed` |
| Other | 2 | `lean_apply_2 ← lp_lean_x2dgtk_LeanGtk_Image_genByte ← lp_lean_x2dgtk_LeanGtk_Image_genByte___boxed ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__0 ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Other | 2 | `lp_lean_x2dgtk_LeanGtk_Rgba_chan ← lp_lean_x2dgtk_LeanGtk_Image_genByte ← lp_lean_x2dgtk_LeanGtk_Image_genByte___boxed ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__0 ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Other | 2 | `lp_lean_x2dgtk___private_LeanGtk_Tree_PixelStore_0__LeanGtk_PixelBuffer_Fast_cursor___redArg ← lp_lean_x2dgtk___private_LeanGtk_Tree_PixelStore_0__LeanGtk_PixelBuffer_Fast_indexedCursor ← lp_lean_x2dgtk_LeanGtk_PixelBuffer_Fast_decodeCursor ← lp_lean_x2dgtk_LeanGtk_PixelStore_decode ← lp_lean_x2dgtk_LeanGtk_PixelView_checked___redArg` |
| Wait | 190 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |
| Wait | 190 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |
| Wait | 150 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __GI___clock_nanosleep ← __GI___nanosleep ← std::__1::this_thread::sleep_for(std::__1::chrono::duration<long long, std::__1::ratio<1l, 1000000000l> > const&)` |

#### S4

`gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args /tmp/gtk117-arm/.lake/build/bin/bench S4 1`

151 stops, 451 thread observations, 300 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 151 | 150 | 1 | `__syscall_cancel_arch` (150) |
| 2 | 150 | 150 | 0 | `__syscall_cancel_arch` (150) |
| 3 | 150 | 0 | 150 | `lean_apply_1` (26) |

| Inclusive hits outside waits | Function |
|---:|---|
| 150 | `_lean_main` |
| 150 | `lean::lthread::imp::_main(void*)` |
| 150 | `lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| 150 | `lp_lean_x2dgtk___private_Tests_Bench_Images_0__Tests_Bench_Images_scrolling` |
| 150 | `start_thread` |
| 150 | `std::__1::__function::__func<lean_run_main::$_0, void ()>::operator()[abi:nqe230101]()` |
| 146 | `thread_start` |
| 143 | `lp_lean_x2dgtk_LeanGtk_Runtime_publish___redArg` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 13 | `lean_apply_1 ← lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk_LeanGtk_GridDraw_Draw_run ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Other | 13 | `lp_lean_x2dgtk_LeanGtk_Surface_instDecidableInB ← lp_lean_x2dgtk_LeanGtk_Surface_chanAt ← lp_lean_x2dgtk_LeanGtk_Surface_get ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Other | 8 | `lean_apply_1 ← lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk_LeanGtk_GRegion_instDecidableContains___redArg___lam__0___boxed ← l_List_decidableBEx___redArg ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel` |
| Other | 7 | `lp_lean_x2dgtk_LeanGtk_Surface_chanAt ← lp_lean_x2dgtk_LeanGtk_Surface_get ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Surface_mapRegion___lam__1___boxed` |
| Other | 7 | `l_Int_toNat ← lp_lean_x2dgtk_LeanGtk_Surface_chanAt ← lp_lean_x2dgtk_LeanGtk_Surface_get ← lp_lean_x2dgtk_LeanGtk_FastNearest_Grid_sample ← lp_lean_x2dgtk_LeanGtk_FastBilinear_sampleGrid` |
| Other | 6 | `lean_apply_2 ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__0 ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__1___boxed ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Other | 6 | `lean::lean_del_core_other(lean_object*, unsigned char, lean_object*) ← lean_dec_ref_cold ← l_List_decidableBEx___redArg ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Other | 5 | `lp_lean_x2dgtk_LeanGtk_Surface_instDecidableInB ← lp_lean_x2dgtk_LeanGtk_Surface_chanAt ← lp_lean_x2dgtk_LeanGtk_Surface_get ← lp_lean_x2dgtk_LeanGtk_FastNearest_Grid_sample ← lp_lean_x2dgtk_LeanGtk_FastBilinear_sampleGrid` |
| Wait | 150 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |
| Wait | 150 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |

#### S5

`gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args /tmp/gtk117-arm/.lake/build/bin/bench S5 20`

193 stops, 577 thread observations, 384 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 193 | 192 | 1 | `__syscall_cancel_arch` (192) |
| 2 | 192 | 192 | 0 | `__syscall_cancel_arch` (192) |
| 3 | 192 | 0 | 192 | `lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_octet` (51) |

| Inclusive hits outside waits | Function |
|---:|---|
| 192 | `lp_lean_x2dgtk___private_Tests_Bench_Motion_0__Tests_Bench_Motion_typing` |
| 190 | `_lean_main` |
| 190 | `lp_lean_x2dgtk_LeanGtk_Runtime_stepWith___redArg` |
| 187 | `std::__1::__function::__func<lean_run_main::$_0, void ()>::operator()[abi:nqe230101]()` |
| 183 | `lp_lean_x2dgtk___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Tests_Bench_Motion_0__Tests_Bench_Motion_typing_spec__0___redArg` |
| 175 | `lean::lthread::imp::_main(void*)` |
| 156 | `start_thread` |
| 135 | `thread_start` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 13 | `lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_octet ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_start ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_upperBound ← lp_lean_x2dgtk_LeanGtk_Unicode_RangeTable_lookup ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Grapheme_0__LeanGtk_Grapheme_step` |
| Other | 13 | `lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_octet ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_start ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_upperBound ← lp_lean_x2dgtk_LeanGtk_Unicode_RangeTable_lookup ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_LineBreak_0__LeanGtk_Unicode_LineBreak_classOf` |
| Other | 11 | `lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_octet ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_start ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_upperBound ← lp_lean_x2dgtk_LeanGtk_Unicode_RangeTable_lookup ← lp_lean_x2dgtk_LeanGtk_LineBreak_mandatory___redArg` |
| Other | 6 | `lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_upperBound ← lp_lean_x2dgtk_LeanGtk_Unicode_RangeTable_lookup ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Grapheme_0__LeanGtk_Grapheme_step ← lp_lean_x2dgtk_WellFounded_opaqueFix_u2083___at___00LeanGtk_Grapheme_clusters_spec__0___redArg ← lp_lean_x2dgtk_LeanGtk_Grapheme_clusters` |
| Other | 6 | `lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_octet ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_start ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_upperBound ← lp_lean_x2dgtk_LeanGtk_Unicode_RangeTable_lookup ← lp_lean_x2dgtk___private_LeanGtk_Text_Shape_0__LeanGtk_Shape_hidden` |
| Other | 6 | `lp_lean_x2dgtk_LeanGtk_Sfnt_group12Find ← lp_lean_x2dgtk___private_LeanGtk_Text_Font_Cmap_0__LeanGtk_Sfnt_CmapRecord_lookup ← lp_lean_x2dgtk_LeanGtk_Sfnt_Cmap_lookupIn ← lp_lean_x2dgtk_LeanGtk_Sfnt_Cmap_glyphOfUnicode ← lp_lean_x2dgtk_LeanGtk_Fallback_lookup` |
| Other | 5 | `lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_start ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_upperBound ← lp_lean_x2dgtk_LeanGtk_Unicode_RangeTable_lookup ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Grapheme_0__LeanGtk_Grapheme_step ← lp_lean_x2dgtk_WellFounded_opaqueFix_u2083___at___00LeanGtk_Grapheme_clusters_spec__0___redArg` |
| Other | 5 | `lp_lean_x2dgtk_LeanGtk_Sfnt_u32At ← lp_lean_x2dgtk_LeanGtk_Sfnt_group12Find ← lp_lean_x2dgtk___private_LeanGtk_Text_Font_Cmap_0__LeanGtk_Sfnt_CmapRecord_lookup ← lp_lean_x2dgtk_LeanGtk_Sfnt_Cmap_lookupIn ← lp_lean_x2dgtk_LeanGtk_Sfnt_Cmap_glyphOfUnicode` |
| Wait | 192 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |
| Wait | 192 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |

#### S6

`gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args /tmp/gtk117-arm/.lake/build/bin/bench S6 200`

169 stops, 505 thread observations, 336 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 169 | 168 | 1 | `__syscall_cancel_arch` (168) |
| 2 | 168 | 168 | 0 | `__syscall_cancel_arch` (168) |
| 3 | 168 | 0 | 168 | `lean_apply_1` (31) |

| Inclusive hits outside waits | Function |
|---:|---|
| 167 | `lp_lean_x2dgtk_LeanGtk_Runtime_publish___redArg` |
| 167 | `lp_lean_x2dgtk_LeanGtk_Runtime_render___redArg` |
| 165 | `lp_lean_x2dgtk_LeanGtk_Runtime_stepWith___redArg` |
| 163 | `lp_lean_x2dgtk___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Tests_Bench_Motion_0__Tests_Bench_Motion_animate_spec__0___redArg` |
| 162 | `lp_lean_x2dgtk___private_Tests_Bench_Motion_0__Tests_Bench_Motion_animate` |
| 156 | `_lean_main` |
| 155 | `lp_lean_x2dgtk_LeanGtk_Presentation_present___redArg` |
| 153 | `std::__1::__function::__func<lean_run_main::$_0, void ()>::operator()[abi:nqe230101]()` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 27 | `lean_apply_1 ← lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk___private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_clipped___lam__0 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1 ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel` |
| Other | 23 | `lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk___private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_clipped___lam__0 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1 ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Other | 15 | `lean_apply_2 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1 ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Surface_mapRegion___lam__1___boxed` |
| Other | 6 | `lean_dec_ref_cold ← lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk___private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_clipped___lam__0 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1 ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel` |
| Other | 6 | `lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1 ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Surface_mapRegion___lam__1___boxed ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Other | 5 | `lp_lean_x2dgtk___private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_clipped___lam__0 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1 ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Surface_mapRegion___lam__1___boxed` |
| Other | 4 | `l_id___boxed ← lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk___private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_clipped___lam__0 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1 ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel` |
| Other | 4 | `lp_lean_x2dgtk_LeanGtk_Surface_instDecidableInB ← lp_lean_x2dgtk_LeanGtk_Surface_chanAt ← lp_lean_x2dgtk_LeanGtk_Surface_get ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Wait | 168 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |
| Wait | 168 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |

#### S7

`gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args /tmp/gtk117-arm/.lake/build/bin/bench S7 2`

5 stops, 13 thread observations, 8 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 5 | 4 | 1 | `__syscall_cancel_arch` (4) |
| 2 | 4 | 4 | 0 | `__syscall_cancel_arch` (4) |
| 3 | 4 | 0 | 4 | `lean::mpz::~mpz()` (1) |

| Inclusive hits outside waits | Function |
|---:|---|
| 3 | `lean::lthread::imp::_main(void*)` |
| 3 | `lp_lean_x2dgtk_LeanGtk_Presentation_clippedRaster` |
| 3 | `lp_lean_x2dgtk_LeanGtk_Presentation_reusePresent___redArg` |
| 3 | `lp_lean_x2dgtk_LeanGtk_Presentation_surfaceChoice___redArg` |
| 3 | `lp_lean_x2dgtk_LeanGtk_Runtime_publish___redArg` |
| 3 | `lp_lean_x2dgtk_LeanGtk_Runtime_render___redArg` |
| 3 | `lp_lean_x2dgtk_LeanGtk_Runtime_stepWith___redArg` |
| 3 | `lp_lean_x2dgtk___private_Tests_Bench_Layout_0__Tests_Bench_Layout_resize` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 1 | `__GI__dl_debug_state ← dl_main ← _dl_sysdep_start ← _dl_start_final ← _dl_start` |
| Other | 1 | `lean::mpz::~mpz() ← lean_nat_gcd ← l_Rat_mul ← lp_lean_x2dgtk_LeanGtk_elevate ← lp_lean_x2dgtk_LeanGtk_Raster_PState_step` |
| Other | 1 | `__memcpy_generic ← lean_byte_array_copy_slice ← lp_lean_x2dgtk___private_LeanGtk_Graphics_Fast_Solid_0__LeanGtk_FastSolid_bytes___lam__0___boxed ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_FastSolid_image` |
| Other | 1 | `__GI___libc_malloc ← __gmp_default_allocate ← __gmpz_realloc ← __gmpz_gcd ← lean_nat_gcd` |
| Other | 1 | `lp_lean_x2dgtk___private_LeanGtk_Tree_Fast_Spans_0__LeanGtk_Spans_source ← lp_lean_x2dgtk___private_LeanGtk_Graphics_Fast_BlendRows_0__LeanGtk_Blend_loop___redArg ← lp_lean_x2dgtk___private_LeanGtk_Graphics_Fast_BlendRows_0__LeanGtk_Blend_row ← lp_lean_x2dgtk___private_LeanGtk_Graphics_Fast_BlendRows_0__LeanGtk_Blend_row___boxed ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Wait | 4 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |
| Wait | 4 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |

#### S8

`scripts/with-xvfb.sh gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args /tmp/gtk117-arm/.lake/build/bin/bench S8`

752 stops, 2253 thread observations, 2249 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 752 | 751 | 1 | `__syscall_cancel_arch` (751) |
| 2 | 751 | 751 | 0 | `__syscall_cancel_arch` (751) |
| 3 | 750 | 747 | 3 | `__syscall_cancel_arch` (747) |

| Inclusive hits outside waits | Function |
|---:|---|
| 3 | `lp_lean_x2dgtk_LeanGtk_Presentation_reusePresent___redArg` |
| 3 | `lp_lean_x2dgtk_LeanGtk_Runtime_publishWindow___redArg` |
| 3 | `lp_lean_x2dgtk_LeanGtk_Runtime_publish___redArg` |
| 3 | `lp_lean_x2dgtk_LeanGtk_Runtime_render___redArg` |
| 3 | `lp_lean_x2dgtk_LeanGtk_Windows_resume___redArg` |
| 3 | `lp_lean_x2dgtk___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_LeanGtk_App_Windows_0__LeanGtk_Windows_publish_spec__1___redArg` |
| 3 | `lp_lean_x2dgtk___private_LeanGtk_App_Windows_0__LeanGtk_Windows_publish___redArg` |
| 2 | `lean_apply_2` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 1 | `__GI__dl_debug_state ← dl_main ← _dl_sysdep_start ← _dl_start_final ← _dl_start` |
| Other | 1 | `lean::lean_del_core_other(lean_object*, unsigned char, lean_object*) ← lean_dec_ref_cold ← l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Subarray_mergeSort_spec__0___redArg ← l_Subarray_mergeSort___redArg ← l_Subarray_mergeSort___redArg` |
| Other | 1 | `lp_lean_x2dgtk_LeanGtk_PixelFormat_src ← lp_lean_x2dgtk_LeanGtk_Surface_rectBytes___lam__0 ← lp_lean_x2dgtk_LeanGtk_Surface_rectBytes___lam__0___boxed ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__0 ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Other | 1 | `lp_lean_x2dgtk_LeanGtk_Surface_off ← lp_lean_x2dgtk_LeanGtk_Surface_rectBytes___lam__0 ← lp_lean_x2dgtk_LeanGtk_Surface_rectBytes___lam__0___boxed ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__0 ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Wait | 751 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |
| Wait | 751 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |
| Wait | 747 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI___poll ← lgtk_poll` |
