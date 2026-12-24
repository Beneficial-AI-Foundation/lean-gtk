### All-thread stack sampling

Collected 2026-12-23T01:27:59.072973+00:00 at `a2553da652a09d14589554f850d1c85b2104a270` on `Linux-7.0.14-sailor.8-arm64-16k-aarch64-with-glibc2.41` with `GNU gdb (Debian 16.3-1) 16.3`.

`scripts/profile.sh --reference /tmp/gtk135-base/.lake/build/bin/bench --candidate /tmp/gtk135-arm/.lake/build/bin/bench --frames S3=120 --interval-ms 10 --out .lake/profile135.md`

GDB pauses every thread after 10 ms of requested run time per stop. The depth limit is 24. The top 8 entries per ranking are shown. Sampling spans process startup, setup, warm-up and measured work through exit. Debugger pauses invalidate frame timings.

One observation is one thread at one stop. Wait stacks contain a recognized futex, condition, join, sleep, poll or select symbol. This heuristic cannot measure CPU use. Inclusive counts credit each distinct function once per other stack. Stack rankings group the first five frames starting at the leaf.

### Reference arm

`/tmp/gtk135-base/.lake/build/bin/bench` SHA-256 `a9e8cbad7663ccd881f0a309aea770d4dfe3c84032b6351b10d50c77a12cbd4b`

#### S1

`gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args /tmp/gtk135-base/.lake/build/bin/bench S1 1`

4 stops, 9 thread observations, 5 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 4 | 2 | 2 | `__syscall_cancel_arch` (2) |
| 2 | 3 | 3 | 0 | `__syscall_cancel_arch` (3) |
| 3 | 2 | 0 | 2 | `lp_lean_x2dgtk_LeanGtk_Sfnt_u32At` (1) |

| Inclusive hits outside waits | Function |
|---:|---|
| 1 | `__GI__dl_debug_state` |
| 1 | `_dl_start` |
| 1 | `_dl_start_final` |
| 1 | `_dl_sysdep_start` |
| 1 | `_start` |
| 1 | `dl_main` |
| 1 | `_init_lp_lean_x2dgtk___private_Tests_Bench_Audio_0__Tests_Bench_Audio_mixing` |
| 1 | `_init_lp_lean_x2dgtk___private_Tests_Bench_Audio_0__Tests_Bench_Audio_mixing___closed__2` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 1 | `__GI__dl_debug_state ← dl_main ← _dl_sysdep_start ← _dl_start_final ← _dl_start` |
| Other | 1 | `lean_apply_2 ← lp_lean_x2dgtk_List_mapTR_loop___at___00LeanGtk_Audio_Pcm_ofFn_spec__0 ← lp_lean_x2dgtk_LeanGtk_Audio_Pcm_ofFn ← lp_lean_x2dgtk___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Tests_Bench_Audio_0__Tests_Bench_Audio_second_spec__0 ← lp_lean_x2dgtk_List_mapTR_loop___at___00__private_Tests_Bench_Audio_0__Tests_Bench_Audio_mixing_spec__0` |
| Other | 1 | `lp_lean_x2dgtk_LeanGtk_Sfnt_u32At ← lp_lean_x2dgtk_LeanGtk_Sfnt_group12Find ← lp_lean_x2dgtk___private_LeanGtk_Text_Font_Cmap_0__LeanGtk_Sfnt_CmapRecord_lookup ← lp_lean_x2dgtk_LeanGtk_Sfnt_Cmap_lookupIn ← lp_lean_x2dgtk_LeanGtk_Sfnt_Cmap_glyphOfUnicode` |
| Other | 1 | `lean_apply_1 ← lp_lean_x2dgtk___private_LeanGtk_Graphics_Fast_BlendRows_0__LeanGtk_Blend_loop___redArg ← lp_lean_x2dgtk___private_LeanGtk_Graphics_Fast_BlendRows_0__LeanGtk_Blend_row ← lp_lean_x2dgtk___private_LeanGtk_Graphics_Fast_BlendRows_0__LeanGtk_Blend_row___boxed ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Wait | 3 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |
| Wait | 2 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |

#### S1.4k

`gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args /tmp/gtk135-base/.lake/build/bin/bench S1.4k 1`

4 stops, 8 thread observations, 4 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 4 | 1 | 3 | `__GI__dl_debug_state` (1) |
| 2 | 3 | 3 | 0 | `__syscall_cancel_arch` (3) |
| 3 | 1 | 0 | 1 | `lean_apply_1` (1) |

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
| Other | 1 | `lean_byte_array_push ← lp_lean_x2dgtk_List_foldl___at___00LeanGtk_Audio_SampleFormat_encodeSamples_spec__0 ← lp_lean_x2dgtk_LeanGtk_Audio_Pcm_ofFn ← lp_lean_x2dgtk___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Tests_Bench_Audio_0__Tests_Bench_Audio_second_spec__0 ← lp_lean_x2dgtk_List_mapTR_loop___at___00__private_Tests_Bench_Audio_0__Tests_Bench_Audio_mixing_spec__0` |
| Other | 1 | `lp_lean_x2dgtk_List_filterMapTR_go___at___00LeanGtk_Sfnt_parseMetrics_spec__0 ← lp_lean_x2dgtk_LeanGtk_Sfnt_parseMetrics ← lp_lean_x2dgtk_LeanGtk_Sfnt_Directory_metrics ← lp_lean_x2dgtk___private_LeanGtk_Text_Font_Tables_0__LeanGtk_Sfnt_assemble ← lp_lean_x2dgtk_LeanGtk_Sfnt_Directory_tables` |
| Other | 1 | `lean_apply_1 ← l_List_decidableBEx___redArg ← lp_lean_x2dgtk___private_LeanGtk_Graphics_Fast_BlendRows_0__LeanGtk_Blend_loop___redArg ← lp_lean_x2dgtk___private_LeanGtk_Graphics_Fast_BlendRows_0__LeanGtk_Blend_row ← lp_lean_x2dgtk___private_LeanGtk_Graphics_Fast_BlendRows_0__LeanGtk_Blend_row___boxed` |
| Wait | 3 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |
| Wait | 1 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |

#### S2

`gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args /tmp/gtk135-base/.lake/build/bin/bench S2 20`

81 stops, 240 thread observations, 159 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 81 | 79 | 2 | `__syscall_cancel_arch` (79) |
| 2 | 80 | 80 | 0 | `__syscall_cancel_arch` (80) |
| 3 | 79 | 0 | 79 | `lean_apply_1` (15) |

| Inclusive hits outside waits | Function |
|---:|---|
| 78 | `lean::lthread::imp::_main(void*)` |
| 78 | `start_thread` |
| 78 | `std::__1::__function::__func<lean_run_main::$_0, void ()>::operator()[abi:nqe230101]()` |
| 78 | `thread_start` |
| 78 | `lp_lean_x2dgtk_LeanGtk_Presentation_present___redArg` |
| 77 | `lp_lean_x2dgtk_LeanGtk_Runtime_publish___redArg` |
| 77 | `lp_lean_x2dgtk_LeanGtk_Runtime_render___redArg` |
| 77 | `lp_lean_x2dgtk_LeanGtk_Runtime_stepWith___redArg` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 7 | `lean_apply_1 ← lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk_LeanGtk_GRegion_instDecidableContains___redArg___lam__0___boxed ← l_List_decidableBEx___redArg ← lp_lean_x2dgtk___private_LeanGtk_Graphics_Fast_BlendRows_0__LeanGtk_Blend_loop___redArg` |
| Other | 6 | `lean_apply_2 ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__0 ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__1___boxed ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Other | 4 | `lp_lean_x2dgtk_LeanGtk_Surface_rectBytes___lam__0 ← lp_lean_x2dgtk_LeanGtk_Surface_rectBytes___lam__0___boxed ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__0 ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__1___boxed` |
| Other | 4 | `lean_apply_2 ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__1___boxed ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Surface_rectBytes` |
| Other | 4 | `lp_lean_x2dgtk___private_LeanGtk_Graphics_Fast_BlendRows_0__LeanGtk_Blend_loop___redArg ← lp_lean_x2dgtk___private_LeanGtk_Graphics_Fast_BlendRows_0__LeanGtk_Blend_row ← lp_lean_x2dgtk___private_LeanGtk_Graphics_Fast_BlendRows_0__LeanGtk_Blend_row___boxed ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Blend_rows` |
| Other | 3 | `lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Surface_mapRegion___lam__1___boxed ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Surface_mapRegion` |
| Other | 3 | `lean_apply_1 ← lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk_LeanGtk_GRegion_instDecidableContains___redArg___lam__0___boxed ← l_List_decidableBEx___redArg ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel` |
| Other | 3 | `l_List_decidableBEx___redArg ← lp_lean_x2dgtk___private_LeanGtk_Graphics_Fast_BlendRows_0__LeanGtk_Blend_loop___redArg ← lp_lean_x2dgtk___private_LeanGtk_Graphics_Fast_BlendRows_0__LeanGtk_Blend_row ← lp_lean_x2dgtk___private_LeanGtk_Graphics_Fast_BlendRows_0__LeanGtk_Blend_row___boxed ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Wait | 80 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |
| Wait | 79 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |

#### S3

`gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args /tmp/gtk135-base/.lake/build/bin/bench S3 120`

192 stops, 572 thread observations, 535 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 192 | 189 | 3 | `__syscall_cancel_arch` (189) |
| 2 | 191 | 191 | 0 | `__syscall_cancel_arch` (191) |
| 3 | 189 | 155 | 34 | `__syscall_cancel_arch` (155) |

| Inclusive hits outside waits | Function |
|---:|---|
| 34 | `_lean_main` |
| 34 | `lean::lthread::imp::_main(void*)` |
| 34 | `lp_lean_x2dgtk___private_Tests_Bench_Images_0__Tests_Bench_Images_indexed` |
| 34 | `start_thread` |
| 34 | `std::__1::__function::__func<lean_run_main::$_0, void ()>::operator()[abi:nqe230101]()` |
| 34 | `thread_start` |
| 21 | `lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| 18 | `lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__1___boxed` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 9 | `__kernel_clock_gettime ← __GI___clock_gettime ← std::__1::chrono::steady_clock::now() ← lean_io_mono_nanos_now ← lp_lean_x2dgtk___private_Init_While_0__repeatM_erased___at___00__private_Tests_Bench_Images_0__Tests_Bench_Images_waitUntil_spec__0___redArg` |
| Other | 4 | `l_Int_toNat ← lp_lean_x2dgtk_LeanGtk_Surface_chanAt ← lp_lean_x2dgtk_LeanGtk_Surface_get ← lp_lean_x2dgtk_LeanGtk_Image_scaleNearest___lam__0 ← lp_lean_x2dgtk_LeanGtk_Image_scaleNearest___lam__0___boxed` |
| Other | 4 | `lp_lean_x2dgtk_LeanGtk_Surface_instDecidableInB ← lp_lean_x2dgtk_LeanGtk_Surface_chanAt ← lp_lean_x2dgtk_LeanGtk_Surface_get ← lp_lean_x2dgtk_LeanGtk_Image_scaleNearest___lam__0 ← lp_lean_x2dgtk_LeanGtk_Image_scaleNearest___lam__0___boxed` |
| Other | 3 | `lean_byte_array_push ← lp_lean_x2dgtk___private_LeanGtk_Tree_PixelStore_0__LeanGtk_PixelBuffer_Fast_cursor___redArg ← lp_lean_x2dgtk___private_LeanGtk_Tree_PixelStore_0__LeanGtk_PixelBuffer_Fast_indexedCursor ← lp_lean_x2dgtk_LeanGtk_PixelBuffer_Fast_decodeCursor ← lp_lean_x2dgtk_LeanGtk_PixelStore_decode` |
| Other | 2 | `lp_lean_x2dgtk_LeanGtk_Surface_off ← lp_lean_x2dgtk_LeanGtk_Surface_chanAt ← lp_lean_x2dgtk_LeanGtk_Surface_get ← lp_lean_x2dgtk_LeanGtk_Image_scaleNearest___lam__0 ← lp_lean_x2dgtk_LeanGtk_Image_scaleNearest___lam__0___boxed` |
| Other | 2 | `lean_apply_2 ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__0 ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__1___boxed ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Other | 2 | `lp_lean_x2dgtk_LeanGtk_Surface_chanAt ← lp_lean_x2dgtk_LeanGtk_Surface_get ← lp_lean_x2dgtk_LeanGtk_Image_scaleNearest___lam__0 ← lp_lean_x2dgtk_LeanGtk_Image_scaleNearest___lam__0___boxed ← lp_lean_x2dgtk_LeanGtk_Image_genByte` |
| Other | 2 | `__memcpy_generic ← lean_byte_array_copy_slice ← lp_lean_x2dgtk___private_Init_Data_Nat_Basic_0__Nat_repeatTR_loop___at___00__private_LeanGtk_Graphics_Fast_Image_0__LeanGtk_Image_Fast_bytes_spec__0 ← lp_lean_x2dgtk___private_LeanGtk_Graphics_Fast_Image_0__LeanGtk_Image_Fast_reuseBytes___redArg___lam__0___boxed ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Wait | 191 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |
| Wait | 189 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |
| Wait | 155 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __GI___clock_nanosleep ← __GI___nanosleep ← std::__1::this_thread::sleep_for(std::__1::chrono::duration<long long, std::__1::ratio<1l, 1000000000l> > const&)` |

#### S4

`gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args /tmp/gtk135-base/.lake/build/bin/bench S4 1`

148 stops, 441 thread observations, 293 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 148 | 146 | 2 | `__syscall_cancel_arch` (146) |
| 2 | 147 | 147 | 0 | `__syscall_cancel_arch` (147) |
| 3 | 146 | 0 | 146 | `lean_apply_1` (21) |

| Inclusive hits outside waits | Function |
|---:|---|
| 146 | `_lean_main` |
| 146 | `lean::lthread::imp::_main(void*)` |
| 146 | `lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| 146 | `lp_lean_x2dgtk___private_Tests_Bench_Images_0__Tests_Bench_Images_scrolling` |
| 146 | `start_thread` |
| 146 | `std::__1::__function::__func<lean_run_main::$_0, void ()>::operator()[abi:nqe230101]()` |
| 143 | `thread_start` |
| 139 | `lp_lean_x2dgtk_LeanGtk_Runtime_publish___redArg` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 9 | `lp_lean_x2dgtk_LeanGtk_Surface_chanAt ← lp_lean_x2dgtk_LeanGtk_Surface_get ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Surface_mapRegion___lam__1___boxed` |
| Other | 7 | `lean_apply_1 ← lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk_LeanGtk_GridDraw_Draw_run ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Other | 7 | `lp_lean_x2dgtk_LeanGtk_Surface_off ← lp_lean_x2dgtk_LeanGtk_Surface_chanAt ← lp_lean_x2dgtk_LeanGtk_Surface_get ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Other | 6 | `lean_apply_1 ← lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk_LeanGtk_GRegion_instDecidableContains___redArg___lam__0___boxed ← l_List_decidableBEx___redArg ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel` |
| Other | 6 | `lean_apply_1 ← lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk_LeanGtk_GRegion_instDecidableContains___redArg___lam__0___boxed ← l_List_decidableBEx___redArg ← lp_lean_x2dgtk___private_LeanGtk_Graphics_Fast_BlendRows_0__LeanGtk_Blend_loop___redArg` |
| Other | 5 | `lp_lean_x2dgtk_LeanGtk_Surface_chanAt ← lp_lean_x2dgtk_LeanGtk_Surface_get ← lp_lean_x2dgtk_LeanGtk_FastNearest_Grid_sample ← lp_lean_x2dgtk_LeanGtk_FastBilinear_sampleGrid ← lp_lean_x2dgtk___private_LeanGtk_Graphics_Fast_GridDraw_0__LeanGtk_GridDraw_imageDraw___lam__0___boxed` |
| Other | 5 | `l_Int_toNat ← lp_lean_x2dgtk_LeanGtk_Surface_chanAt ← lp_lean_x2dgtk_LeanGtk_Surface_get ← lp_lean_x2dgtk_LeanGtk_FastNearest_Grid_sample ← lp_lean_x2dgtk_LeanGtk_FastBilinear_sampleGrid` |
| Other | 5 | `lp_lean_x2dgtk_LeanGtk_Surface_off ← lp_lean_x2dgtk_LeanGtk_Surface_rectBytes___lam__0 ← lp_lean_x2dgtk_LeanGtk_Surface_rectBytes___lam__0___boxed ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__0 ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Wait | 147 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |
| Wait | 146 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |

#### S5

`gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args /tmp/gtk135-base/.lake/build/bin/bench S5 20`

190 stops, 566 thread observations, 376 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 190 | 187 | 3 | `__syscall_cancel_arch` (187) |
| 2 | 189 | 189 | 0 | `__syscall_cancel_arch` (189) |
| 3 | 187 | 0 | 187 | `lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_octet` (50) |

| Inclusive hits outside waits | Function |
|---:|---|
| 186 | `lp_lean_x2dgtk___private_Tests_Bench_Motion_0__Tests_Bench_Motion_typing` |
| 185 | `lp_lean_x2dgtk_LeanGtk_Runtime_stepWith___redArg` |
| 182 | `_lean_main` |
| 178 | `lp_lean_x2dgtk___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Tests_Bench_Motion_0__Tests_Bench_Motion_typing_spec__0___redArg` |
| 173 | `std::__1::__function::__func<lean_run_main::$_0, void ()>::operator()[abi:nqe230101]()` |
| 152 | `lean::lthread::imp::_main(void*)` |
| 122 | `start_thread` |
| 114 | `lp_lean_x2dgtk___private_LeanGtk_Text_EditorLayout_0__LeanGtk_EditorLayout_flow` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 19 | `lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_octet ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_start ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_upperBound ← lp_lean_x2dgtk_LeanGtk_Unicode_RangeTable_lookup ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Grapheme_0__LeanGtk_Grapheme_step` |
| Other | 13 | `lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_octet ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_start ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_upperBound ← lp_lean_x2dgtk_LeanGtk_Unicode_RangeTable_lookup ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_LineBreak_0__LeanGtk_Unicode_LineBreak_classOf` |
| Other | 12 | `lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_upperBound ← lp_lean_x2dgtk_LeanGtk_Unicode_RangeTable_lookup ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_LineBreak_0__LeanGtk_Unicode_LineBreak_classOf ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_LineBreak_0__LeanGtk_Unicode_LineBreak_step ← lp_lean_x2dgtk_WellFounded_opaqueFix_u2083___at___00LeanGtk_Unicode_LineBreak_boundaries_spec__0___redArg` |
| Other | 10 | `lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_octet ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_start ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_upperBound ← lp_lean_x2dgtk_LeanGtk_Unicode_RangeTable_lookup ← lp_lean_x2dgtk_LeanGtk_LineBreak_mandatory___redArg` |
| Other | 6 | `lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_start ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_upperBound ← lp_lean_x2dgtk_LeanGtk_Unicode_RangeTable_lookup ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_LineBreak_0__LeanGtk_Unicode_LineBreak_classOf ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_LineBreak_0__LeanGtk_Unicode_LineBreak_step` |
| Other | 6 | `lp_lean_x2dgtk_LeanGtk_Sfnt_u32At ← lp_lean_x2dgtk_LeanGtk_Sfnt_group12Find ← lp_lean_x2dgtk___private_LeanGtk_Text_Font_Cmap_0__LeanGtk_Sfnt_CmapRecord_lookup ← lp_lean_x2dgtk_LeanGtk_Sfnt_Cmap_lookupIn ← lp_lean_x2dgtk_LeanGtk_Sfnt_Cmap_glyphOfUnicode` |
| Other | 4 | `lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_upperBound ← lp_lean_x2dgtk_LeanGtk_Unicode_RangeTable_lookup ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Grapheme_0__LeanGtk_Grapheme_step ← lp_lean_x2dgtk_WellFounded_opaqueFix_u2083___at___00LeanGtk_Grapheme_clusters_spec__0___redArg ← lp_lean_x2dgtk_LeanGtk_Grapheme_clusters` |
| Other | 4 | `lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_octet ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_start ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_Tables_Lookup_0__LeanGtk_Unicode_RangeTable_upperBound ← lp_lean_x2dgtk_LeanGtk_Unicode_RangeTable_lookup ← lp_lean_x2dgtk_LeanGtk_Unicode_extendedPictographic` |
| Wait | 189 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |
| Wait | 187 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |

#### S6

`gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args /tmp/gtk135-base/.lake/build/bin/bench S6 200`

166 stops, 494 thread observations, 328 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 166 | 163 | 3 | `__syscall_cancel_arch` (163) |
| 2 | 165 | 165 | 0 | `__syscall_cancel_arch` (165) |
| 3 | 163 | 0 | 163 | `lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg` (23) |

| Inclusive hits outside waits | Function |
|---:|---|
| 160 | `lp_lean_x2dgtk_LeanGtk_Runtime_render___redArg` |
| 159 | `lp_lean_x2dgtk_LeanGtk_Runtime_publish___redArg` |
| 159 | `lp_lean_x2dgtk_LeanGtk_Runtime_stepWith___redArg` |
| 157 | `lp_lean_x2dgtk___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Tests_Bench_Motion_0__Tests_Bench_Motion_animate_spec__0___redArg` |
| 154 | `lp_lean_x2dgtk___private_Tests_Bench_Motion_0__Tests_Bench_Motion_animate` |
| 149 | `lp_lean_x2dgtk_LeanGtk_Presentation_present___redArg` |
| 147 | `_lean_main` |
| 143 | `std::__1::__function::__func<lean_run_main::$_0, void ()>::operator()[abi:nqe230101]()` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 23 | `lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk___private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_clipped___lam__0 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1 ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Other | 23 | `lean_apply_1 ← lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk___private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_clipped___lam__0 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1 ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel` |
| Other | 11 | `lean_apply_2 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1 ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Surface_mapRegion___lam__1___boxed` |
| Other | 10 | `lp_lean_x2dgtk___private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_clipped___lam__0 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1 ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Surface_mapRegion___lam__1___boxed` |
| Other | 6 | `lean_dec_ref_cold ← lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk___private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_clipped___lam__0 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1 ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel` |
| Other | 6 | `lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1 ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Surface_mapRegion___lam__1___boxed ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Other | 3 | `lp_lean_x2dgtk_LeanGtk_Surface_chanAt ← lp_lean_x2dgtk_LeanGtk_Surface_get ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Surface_mapRegion___lam__1___boxed` |
| Other | 3 | `mi_free ← lean_dec_ref_cold ← lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk___private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_clipped___lam__0 ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Paint_0__LeanGtk_PaintedTree_prepare_spec__1` |
| Wait | 165 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |
| Wait | 163 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |

#### S7

`gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args /tmp/gtk135-base/.lake/build/bin/bench S7 2`

6 stops, 14 thread observations, 8 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 6 | 3 | 3 | `__syscall_cancel_arch` (3) |
| 2 | 5 | 5 | 0 | `__syscall_cancel_arch` (5) |
| 3 | 3 | 0 | 3 | `lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg` (1) |

| Inclusive hits outside waits | Function |
|---:|---|
| 2 | `initialize_lean_x2dgtk_Bench` |
| 2 | `lean_obj_once_cold` |
| 2 | `main` |
| 2 | `lp_lean_x2dgtk_LeanGtk_Presentation_clippedRaster` |
| 2 | `lp_lean_x2dgtk_LeanGtk_Presentation_reusePresent___redArg` |
| 2 | `lp_lean_x2dgtk_LeanGtk_Presentation_surfaceChoice___redArg` |
| 2 | `lp_lean_x2dgtk_LeanGtk_Runtime_publish___redArg` |
| 2 | `lp_lean_x2dgtk_LeanGtk_Runtime_render___redArg` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 1 | `__GI__dl_debug_state ← dl_main ← _dl_sysdep_start ← _dl_start_final ← _dl_start` |
| Other | 1 | `lp_lean_x2dgtk_LeanGtk_Audio_Sample_encodeS16Hi ← lp_lean_x2dgtk_List_foldl___at___00LeanGtk_Audio_SampleFormat_encodeSamples_spec__0 ← lp_lean_x2dgtk_LeanGtk_Audio_Pcm_ofFn ← lp_lean_x2dgtk___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Tests_Bench_Audio_0__Tests_Bench_Audio_second_spec__0 ← lp_lean_x2dgtk_List_mapTR_loop___at___00__private_Tests_Bench_Audio_0__Tests_Bench_Audio_mixing_spec__0` |
| Other | 1 | `lean_alloc_small_object_core ← lp_lean_x2dgtk___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_LeanGtk_Text_Font_Post_0__LeanGtk_Sfnt_post2_spec__2 ← lp_lean_x2dgtk___private_LeanGtk_Text_Font_Post_0__LeanGtk_Sfnt_post2 ← lp_lean_x2dgtk_LeanGtk_Sfnt_parsePost ← lp_lean_x2dgtk_LeanGtk_Sfnt_Directory_post` |
| Other | 1 | `lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk_LeanGtk_GRegion_instDecidableContains___redArg___lam__0___boxed ← l_List_decidableBEx___redArg ← lp_lean_x2dgtk___private_LeanGtk_Graphics_Fast_BlendRows_0__LeanGtk_Blend_loop___redArg ← lp_lean_x2dgtk___private_LeanGtk_Graphics_Fast_BlendRows_0__LeanGtk_Blend_row` |
| Other | 1 | `lean_copy_expand_array ← lean_array_push ← lp_lean_x2dgtk_LeanGtk_Raster_crossings ← lp_lean_x2dgtk_LeanGtk_Raster_Sparse_sampleLoop ← lp_lean_x2dgtk_LeanGtk_Raster_Sparse_rowStep` |
| Other | 1 | `__gmpn_gcd_11 ← __gmpn_gcd_1 ← __gmpz_gcd ← lean_nat_gcd ← l_Rat_add` |
| Wait | 5 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |
| Wait | 3 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |

#### S8

`scripts/with-xvfb.sh gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args /tmp/gtk135-base/.lake/build/bin/bench S8`

755 stops, 2261 thread observations, 2256 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 755 | 752 | 3 | `__syscall_cancel_arch` (752) |
| 2 | 754 | 754 | 0 | `__syscall_cancel_arch` (754) |
| 3 | 752 | 750 | 2 | `__syscall_cancel_arch` (750) |

| Inclusive hits outside waits | Function |
|---:|---|
| 2 | `initialize_lean_x2dgtk_Bench` |
| 2 | `lean_obj_once_cold` |
| 2 | `main` |
| 2 | `lp_lean_x2dgtk_LeanGtk_Presentation_reusePresent___redArg` |
| 2 | `lp_lean_x2dgtk_LeanGtk_Runtime_publishWindow___redArg` |
| 2 | `lp_lean_x2dgtk_LeanGtk_Runtime_publish___redArg` |
| 2 | `lp_lean_x2dgtk_LeanGtk_Runtime_render___redArg` |
| 2 | `lp_lean_x2dgtk___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_LeanGtk_App_Windows_0__LeanGtk_Windows_publish_spec__1___redArg` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 1 | `__GI__dl_debug_state ← dl_main ← _dl_sysdep_start ← _dl_start_final ← _dl_start` |
| Other | 1 | `lp_lean_x2dgtk_LeanGtk_Audio_Sample_clamp ← lp_lean_x2dgtk_LeanGtk_Audio_Sample_encodeS16Lo ← lp_lean_x2dgtk_List_foldl___at___00LeanGtk_Audio_SampleFormat_encodeSamples_spec__0 ← lp_lean_x2dgtk_LeanGtk_Audio_Pcm_ofFn ← lp_lean_x2dgtk___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Tests_Bench_Audio_0__Tests_Bench_Audio_second_spec__0` |
| Other | 1 | `lp_lean_x2dgtk_LeanGtk_Sfnt_bearingOffset ← lp_lean_x2dgtk_List_filterMapTR_go___at___00LeanGtk_Sfnt_parseMetrics_spec__0 ← lp_lean_x2dgtk_LeanGtk_Sfnt_parseMetrics ← lp_lean_x2dgtk_LeanGtk_Sfnt_Directory_metrics ← lp_lean_x2dgtk___private_LeanGtk_Text_Font_Tables_0__LeanGtk_Sfnt_assemble` |
| Other | 1 | `lean_apply_2 ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__1___boxed ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Surface_rectBytes` |
| Other | 1 | `free@plt ← lean::mpz::~mpz() ← lean::mpz::mpz(unsigned long) ← lean_nat_gcd ← l_Rat_sub` |
| Wait | 754 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |
| Wait | 752 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |
| Wait | 750 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI___poll ← lgtk_poll` |

#### S9

`gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args /tmp/gtk135-base/.lake/build/bin/bench S9-control 100`

81 stops, 239 thread observations, 158 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 81 | 78 | 3 | `__syscall_cancel_arch` (78) |
| 2 | 80 | 80 | 0 | `__syscall_cancel_arch` (80) |
| 3 | 78 | 0 | 78 | `lp_lean_x2dgtk_LeanGtk_Audio_Fast_total___at___00LeanGtk_Audio_Fast_mixRuns___at___00LeanGtk_Audio_Fast_mixBytes_spec__2_spec__5` (18) |

| Inclusive hits outside waits | Function |
|---:|---|
| 78 | `lean::lthread::imp::_main(void*)` |
| 78 | `lp_lean_x2dgtk_Tests_Bench_Audio_run` |
| 78 | `lp_lean_x2dgtk___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Tests_Bench_Audio_0__Tests_Bench_Audio_control_spec__0___redArg` |
| 78 | `lp_lean_x2dgtk___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Tests_Bench_Audio_0__Tests_Bench_Audio_time_spec__0___redArg` |
| 78 | `lp_lean_x2dgtk___private_Tests_Bench_Audio_0__Tests_Bench_Audio_control` |
| 78 | `lp_lean_x2dgtk___private_Tests_Bench_Audio_0__Tests_Bench_Audio_time___redArg` |
| 78 | `start_thread` |
| 78 | `std::__1::__function::__func<lean_run_main::$_0, void ()>::operator()[abi:nqe230101]()` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 18 | `lp_lean_x2dgtk_LeanGtk_Audio_Fast_total___at___00LeanGtk_Audio_Fast_mixRuns___at___00LeanGtk_Audio_Fast_mixBytes_spec__2_spec__5 ← lp_lean_x2dgtk_LeanGtk_Audio_Fast_build___at___00LeanGtk_Audio_Fast_mixRuns___at___00LeanGtk_Audio_Fast_mixBytes_spec__2_spec__6 ← lp_lean_x2dgtk_LeanGtk_Audio_Fast_mixRuns___at___00LeanGtk_Audio_Fast_mixBytes_spec__2 ← lp_lean_x2dgtk_LeanGtk_Audio_Pcm_mixFramesFast___redArg ← lp_lean_x2dgtk_LeanGtk_Audio_Voices_renderFrames___redArg` |
| Other | 16 | `lp_lean_x2dgtk_LeanGtk_Audio_Fast_up ← lp_lean_x2dgtk_LeanGtk_Audio_Fast_chunk ← lp_lean_x2dgtk_LeanGtk_Audio_Pcm_resampleChunkFast ← lp_lean_x2dgtk_LeanGtk_Audio_Voice_feed ← lp_lean_x2dgtk_LeanGtk_Audio_Voice_advance` |
| Other | 15 | `lp_lean_x2dgtk_LeanGtk_Audio_Fast_upOut ← lp_lean_x2dgtk_LeanGtk_Audio_Fast_up ← lp_lean_x2dgtk_LeanGtk_Audio_Fast_chunk ← lp_lean_x2dgtk_LeanGtk_Audio_Pcm_resampleChunkFast ← lp_lean_x2dgtk_LeanGtk_Audio_Voice_feed` |
| Other | 9 | `lean_byte_array_push ← lp_lean_x2dgtk_LeanGtk_Audio_Fast_build___at___00LeanGtk_Audio_Fast_convertBytes_spec__1 ← lp_lean_x2dgtk_LeanGtk_Audio_Pcm_convertFast ← lp_lean_x2dgtk_LeanGtk_Audio_Voice_chunk ← lp_lean_x2dgtk_LeanGtk_Audio_Voice_feed` |
| Other | 8 | `lp_lean_x2dgtk_LeanGtk_Audio_Fast_build___at___00LeanGtk_Audio_Fast_convertBytes_spec__1 ← lp_lean_x2dgtk_LeanGtk_Audio_Pcm_convertFast ← lp_lean_x2dgtk_LeanGtk_Audio_Voice_chunk ← lp_lean_x2dgtk_LeanGtk_Audio_Voice_feed ← lp_lean_x2dgtk_LeanGtk_Audio_Voice_advance` |
| Other | 8 | `lean_byte_array_push ← lp_lean_x2dgtk_LeanGtk_Audio_Fast_upOut ← lp_lean_x2dgtk_LeanGtk_Audio_Fast_up ← lp_lean_x2dgtk_LeanGtk_Audio_Fast_chunk ← lp_lean_x2dgtk_LeanGtk_Audio_Pcm_resampleChunkFast` |
| Other | 2 | `lp_lean_x2dgtk_LeanGtk_Checksum_crcGo ← lp_lean_x2dgtk___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Tests_Bench_Audio_0__Tests_Bench_Audio_time_spec__0___redArg ← lp_lean_x2dgtk___private_Tests_Bench_Audio_0__Tests_Bench_Audio_time___redArg ← lp_lean_x2dgtk___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Tests_Bench_Audio_0__Tests_Bench_Audio_control_spec__0___redArg ← lp_lean_x2dgtk___private_Tests_Bench_Audio_0__Tests_Bench_Audio_control` |
| Other | 1 | `__GI__dl_debug_state ← dl_main ← _dl_sysdep_start ← _dl_start_final ← _dl_start` |
| Wait | 80 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |
| Wait | 78 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |

### Candidate arm

`/tmp/gtk135-arm/.lake/build/bin/bench` SHA-256 `7957d42961b563484ea3f2ebeb45e1b185451c9d847bd417e3a153880e3d62c1`

#### S1

`gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args /tmp/gtk135-arm/.lake/build/bin/bench S1 1`

4 stops, 8 thread observations, 4 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 4 | 1 | 3 | `__GI__dl_debug_state` (1) |
| 2 | 3 | 3 | 0 | `__syscall_cancel_arch` (3) |
| 3 | 1 | 0 | 1 | `__gmpn_gcd_11` (1) |

| Inclusive hits outside waits | Function |
|---:|---|
| 2 | `lean_obj_once_cold` |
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
| Other | 1 | `lp_lean_x2dgtk___private_Tests_Bench_Audio_0__Tests_Bench_Audio_saw ← lp_lean_x2dgtk___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Tests_Bench_Audio_0__Tests_Bench_Audio_second_spec__0___lam__0 ← lp_lean_x2dgtk___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Tests_Bench_Audio_0__Tests_Bench_Audio_second_spec__0___lam__0___boxed ← lp_lean_x2dgtk_List_mapTR_loop___at___00LeanGtk_Audio_Pcm_ofFn_spec__0 ← lp_lean_x2dgtk_LeanGtk_Audio_Pcm_ofFn` |
| Other | 1 | `mi_page_free_list_extend(mi_page_s*, unsigned long, unsigned long) ← mi_page_extend_free(mi_theap_s*, mi_page_s*) ← mi_page_queue_find_free_ex(mi_theap_s*, mi_page_queue_s*, bool) ← _mi_malloc_generic(mi_theap_s*, unsigned long, unsigned long, mi_page_s**) ← lean_copy_expand_array` |
| Other | 1 | `__gmpn_gcd_11 ← __gmpn_gcd_1 ← __gmpz_gcd ← lean_nat_gcd ← l_Rat_mul` |
| Wait | 3 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |
| Wait | 1 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |

#### S1.4k

`gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args /tmp/gtk135-arm/.lake/build/bin/bench S1.4k 1`

4 stops, 8 thread observations, 4 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 4 | 1 | 3 | `__GI__dl_debug_state` (1) |
| 2 | 3 | 3 | 0 | `__syscall_cancel_arch` (3) |
| 3 | 1 | 0 | 1 | `__memcpy_generic` (1) |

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
| Other | 1 | `lean_apply_2 ← lp_lean_x2dgtk_List_mapTR_loop___at___00LeanGtk_Audio_Pcm_ofFn_spec__0 ← lp_lean_x2dgtk_LeanGtk_Audio_Pcm_ofFn ← lp_lean_x2dgtk___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Tests_Bench_Audio_0__Tests_Bench_Audio_second_spec__0 ← lp_lean_x2dgtk_List_mapTR_loop___at___00__private_Tests_Bench_Audio_0__Tests_Bench_Audio_mixing_spec__0` |
| Other | 1 | `lean_byte_array_push ← lp_lean_x2dgtk_List_foldl___at___00LeanGtk_Audio_SampleFormat_encodeSamples_spec__0 ← lp_lean_x2dgtk_LeanGtk_Audio_Pcm_ofFn ← lp_lean_x2dgtk___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Tests_Bench_Audio_0__Tests_Bench_Audio_second_spec__0 ← lp_lean_x2dgtk_List_mapTR_loop___at___00__private_Tests_Bench_Audio_0__Tests_Bench_Audio_mixing_spec__0` |
| Other | 1 | `__memcpy_generic ← lean_byte_array_copy_slice ← lp_lean_x2dgtk___private_LeanGtk_Graphics_Fast_Solid_0__LeanGtk_FastSolid_bytes___lam__0___boxed ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_FastSolid_image` |
| Wait | 3 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |
| Wait | 1 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |

#### S2

`gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args /tmp/gtk135-arm/.lake/build/bin/bench S2 20`

11 stops, 29 thread observations, 18 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 11 | 8 | 3 | `__syscall_cancel_arch` (8) |
| 2 | 10 | 10 | 0 | `__syscall_cancel_arch` (10) |
| 3 | 8 | 0 | 8 | `lp_lean_x2dgtk___private_LeanGtk_Graphics_Fast_Fill_0__LeanGtk_Raster_Sparse_step` (1) |

| Inclusive hits outside waits | Function |
|---:|---|
| 6 | `lp_lean_x2dgtk_LeanGtk_Presentation_dispatchPresent___boxed` |
| 6 | `lp_lean_x2dgtk_LeanGtk_Presentation_incrementalPresent___redArg` |
| 6 | `lp_lean_x2dgtk_LeanGtk_Presentation_layerPresent___redArg` |
| 6 | `lp_lean_x2dgtk___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Tests_Bench_Layout_0__Tests_Bench_Layout_scroll_spec__0___redArg` |
| 5 | `lp_lean_x2dgtk_LeanGtk_Presentation_clippedRaster` |
| 5 | `lp_lean_x2dgtk_LeanGtk_Presentation_incrementalChoice___redArg` |
| 5 | `lp_lean_x2dgtk_LeanGtk_Runtime_publish___redArg` |
| 5 | `lp_lean_x2dgtk_LeanGtk_Runtime_render___redArg` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 1 | `__GI__dl_debug_state ← dl_main ← _dl_sysdep_start ← _dl_start_final ← _dl_start` |
| Other | 1 | `lp_lean_x2dgtk_LeanGtk_Audio_Sample_encodeS16Lo ← lp_lean_x2dgtk_List_foldl___at___00LeanGtk_Audio_SampleFormat_encodeSamples_spec__0 ← lp_lean_x2dgtk_LeanGtk_Audio_Pcm_ofFn ← lp_lean_x2dgtk___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Tests_Bench_Audio_0__Tests_Bench_Audio_second_spec__0 ← lp_lean_x2dgtk_List_mapTR_loop___at___00__private_Tests_Bench_Audio_0__Tests_Bench_Audio_mixing_spec__0` |
| Other | 1 | `lean_alloc_small_object_core ← lp_lean_x2dgtk_LeanGtk_Sfnt_u16At ← lp_lean_x2dgtk___private_LeanGtk_Text_Font_Name_0__LeanGtk_Sfnt_spanAt ← lp_lean_x2dgtk___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00LeanGtk_Sfnt_parseName_spec__1___redArg ← lp_lean_x2dgtk_LeanGtk_Sfnt_parseName` |
| Other | 1 | `lp_lean_x2dgtk___private_LeanGtk_Graphics_Fast_Fill_0__LeanGtk_Raster_Sparse_step ← lp_lean_x2dgtk___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_LeanGtk_Graphics_Fast_Fill_0__LeanGtk_Raster_Sparse_sweep_spec__0 ← lp_lean_x2dgtk___private_LeanGtk_Graphics_Fast_Fill_0__LeanGtk_Raster_Sparse_sweep ← lp_lean_x2dgtk_LeanGtk_Raster_Sparse_sampleLoop ← lp_lean_x2dgtk_LeanGtk_Raster_Sparse_rowStep` |
| Other | 1 | `lean_dec_ref_cold ← lp_lean_x2dgtk___private_LeanGtk_Graphics_Fast_Fill_0__LeanGtk_Raster_Sparse_sweep ← lp_lean_x2dgtk_LeanGtk_Raster_Sparse_sampleLoop ← lp_lean_x2dgtk_LeanGtk_Raster_Sparse_rowStep ← lp_lean_x2dgtk___private_LeanGtk_Graphics_Fast_Fill_0__LeanGtk_Raster_Sparse_rows` |
| Other | 1 | `tcache_put ← tcache_free ← _int_free ← __GI___libc_free ← lean::mpz::~mpz()` |
| Other | 1 | `lean_alloc_small_object_core ← lp_lean_x2dgtk_LeanGtk_Raster_Sparse_addSpan ← lp_lean_x2dgtk___private_LeanGtk_Graphics_Fast_Fill_0__LeanGtk_Raster_Sparse_step ← lp_lean_x2dgtk___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_LeanGtk_Graphics_Fast_Fill_0__LeanGtk_Raster_Sparse_sweep_spec__0 ← lp_lean_x2dgtk___private_LeanGtk_Graphics_Fast_Fill_0__LeanGtk_Raster_Sparse_sweep` |
| Other | 1 | `__gmpz_realloc ← __gmpz_add ← lean::mpz::mpz(unsigned long) ← lean_nat_gcd ← l_Rat_mul` |
| Wait | 10 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |
| Wait | 8 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |

#### S3

`gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args /tmp/gtk135-arm/.lake/build/bin/bench S3 120`

196 stops, 584 thread observations, 543 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 196 | 193 | 3 | `__syscall_cancel_arch` (193) |
| 2 | 195 | 195 | 0 | `__syscall_cancel_arch` (195) |
| 3 | 193 | 155 | 38 | `__syscall_cancel_arch` (155) |

| Inclusive hits outside waits | Function |
|---:|---|
| 38 | `_lean_main` |
| 38 | `lean::lthread::imp::_main(void*)` |
| 38 | `lp_lean_x2dgtk___private_Tests_Bench_Images_0__Tests_Bench_Images_indexed` |
| 38 | `start_thread` |
| 38 | `std::__1::__function::__func<lean_run_main::$_0, void ()>::operator()[abi:nqe230101]()` |
| 38 | `thread_start` |
| 21 | `lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| 20 | `lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__1___boxed` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 11 | `__kernel_clock_gettime ← __GI___clock_gettime ← std::__1::chrono::steady_clock::now() ← lean_io_mono_nanos_now ← lp_lean_x2dgtk___private_Init_While_0__repeatM_erased___at___00__private_Tests_Bench_Images_0__Tests_Bench_Images_waitUntil_spec__0___redArg` |
| Other | 5 | `lp_lean_x2dgtk_LeanGtk_Surface_chanAt ← lp_lean_x2dgtk_LeanGtk_Surface_get ← lp_lean_x2dgtk_LeanGtk_Image_scaleNearest___lam__0 ← lp_lean_x2dgtk_LeanGtk_Image_scaleNearest___lam__0___boxed ← lp_lean_x2dgtk_LeanGtk_Image_genByte` |
| Other | 5 | `lean_byte_array_push ← lp_lean_x2dgtk___private_LeanGtk_Tree_PixelStore_0__LeanGtk_PixelBuffer_Fast_cursor___redArg ← lp_lean_x2dgtk___private_LeanGtk_Tree_PixelStore_0__LeanGtk_PixelBuffer_Fast_indexedCursor ← lp_lean_x2dgtk_LeanGtk_PixelBuffer_Fast_decodeCursor ← lp_lean_x2dgtk_LeanGtk_PixelStore_decode` |
| Other | 4 | `l_Int_toNat ← lp_lean_x2dgtk_LeanGtk_Surface_chanAt ← lp_lean_x2dgtk_LeanGtk_Surface_get ← lp_lean_x2dgtk_LeanGtk_Image_scaleNearest___lam__0 ← lp_lean_x2dgtk_LeanGtk_Image_scaleNearest___lam__0___boxed` |
| Other | 4 | `lp_lean_x2dgtk_LeanGtk_Surface_instDecidableInB ← lp_lean_x2dgtk_LeanGtk_Surface_chanAt ← lp_lean_x2dgtk_LeanGtk_Surface_get ← lp_lean_x2dgtk_LeanGtk_Image_scaleNearest___lam__0 ← lp_lean_x2dgtk_LeanGtk_Image_scaleNearest___lam__0___boxed` |
| Other | 2 | `lean_apply_2 ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__1___boxed ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Image_ofFn` |
| Other | 1 | `__GI__dl_debug_state ← dl_main ← _dl_sysdep_start ← _dl_start_final ← _dl_start` |
| Other | 1 | `lp_lean_x2dgtk___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Tests_Bench_Audio_0__Tests_Bench_Audio_second_spec__0___lam__0 ← lp_lean_x2dgtk___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Tests_Bench_Audio_0__Tests_Bench_Audio_second_spec__0___lam__0___boxed ← lp_lean_x2dgtk_List_mapTR_loop___at___00LeanGtk_Audio_Pcm_ofFn_spec__0 ← lp_lean_x2dgtk_LeanGtk_Audio_Pcm_ofFn ← lp_lean_x2dgtk___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Tests_Bench_Audio_0__Tests_Bench_Audio_second_spec__0` |
| Wait | 195 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |
| Wait | 193 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |
| Wait | 155 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __GI___clock_nanosleep ← __GI___nanosleep ← std::__1::this_thread::sleep_for(std::__1::chrono::duration<long long, std::__1::ratio<1l, 1000000000l> > const&)` |

#### S4

`gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args /tmp/gtk135-arm/.lake/build/bin/bench S4 1`

39 stops, 114 thread observations, 75 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 39 | 37 | 2 | `__syscall_cancel_arch` (37) |
| 2 | 38 | 38 | 0 | `__syscall_cancel_arch` (38) |
| 3 | 37 | 0 | 37 | `lp_lean_x2dgtk_LeanGtk_Surface_instDecidableInB` (5) |

| Inclusive hits outside waits | Function |
|---:|---|
| 37 | `_lean_main` |
| 37 | `std::__1::__function::__func<lean_run_main::$_0, void ()>::operator()[abi:nqe230101]()` |
| 36 | `lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| 36 | `lp_lean_x2dgtk___private_Tests_Bench_Images_0__Tests_Bench_Images_scrolling` |
| 33 | `lean::lthread::imp::_main(void*)` |
| 32 | `start_thread` |
| 29 | `lp_lean_x2dgtk_LeanGtk_Presentation_dispatchPresent___boxed` |
| 29 | `lp_lean_x2dgtk_LeanGtk_Presentation_layerPresent___redArg` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 3 | `lp_lean_x2dgtk_LeanGtk_Surface_chanAt ← lp_lean_x2dgtk_LeanGtk_Surface_get ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Surface_mapRegion___lam__1___boxed` |
| Other | 3 | `l_id___boxed ← lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk_LeanGtk_GRegion_instDecidableContains___redArg___lam__0___boxed ← l_List_decidableBEx___redArg ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel` |
| Other | 2 | `lean_apply_2 ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__1___boxed ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Image_ofFn` |
| Other | 2 | `lp_lean_x2dgtk_LeanGtk_Image_genByte ← lp_lean_x2dgtk_LeanGtk_Image_genByte___boxed ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__0 ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__1___boxed` |
| Other | 2 | `lp_lean_x2dgtk_LeanGtk_Surface_instDecidableInB ← lp_lean_x2dgtk_LeanGtk_Surface_chanAt ← lp_lean_x2dgtk_LeanGtk_Surface_get ← lp_lean_x2dgtk_LeanGtk_FastNearest_Grid_sample ← lp_lean_x2dgtk_LeanGtk_FastBilinear_sampleGrid` |
| Other | 2 | `lp_lean_x2dgtk_LeanGtk_Surface_instDecidableInB ← lp_lean_x2dgtk_LeanGtk_Surface_set ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Surface_mapRegion___lam__1___boxed` |
| Other | 2 | `lp_lean_x2dgtk_LeanGtk_Surface_get ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Surface_mapRegion___lam__1___boxed ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Other | 2 | `lean_apply_1 ← lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk_LeanGtk_GridDraw_Draw_run ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Wait | 38 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |
| Wait | 37 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |

#### S5

`gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args /tmp/gtk135-arm/.lake/build/bin/bench S5 20`

16 stops, 44 thread observations, 29 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 16 | 13 | 3 | `__syscall_cancel_arch` (13) |
| 2 | 15 | 15 | 0 | `__syscall_cancel_arch` (15) |
| 3 | 13 | 1 | 12 | `lean_dec_ref_cold` (2) |

| Inclusive hits outside waits | Function |
|---:|---|
| 11 | `lp_lean_x2dgtk_LeanGtk_Runtime_stepWith___redArg` |
| 10 | `_lean_main` |
| 10 | `lp_lean_x2dgtk___private_Tests_Bench_Motion_0__Tests_Bench_Motion_typing` |
| 9 | `lean::lthread::imp::_main(void*)` |
| 9 | `start_thread` |
| 9 | `std::__1::__function::__func<lean_run_main::$_0, void ()>::operator()[abi:nqe230101]()` |
| 9 | `thread_start` |
| 9 | `lp_lean_x2dgtk___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Tests_Bench_Motion_0__Tests_Bench_Motion_typing_spec__0___redArg` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 1 | `__GI__dl_debug_state ← dl_main ← _dl_sysdep_start ← _dl_start_final ← _dl_start` |
| Other | 1 | `lp_lean_x2dgtk___private_Tests_Bench_Audio_0__Tests_Bench_Audio_saw ← lp_lean_x2dgtk___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Tests_Bench_Audio_0__Tests_Bench_Audio_second_spec__0___lam__0 ← lp_lean_x2dgtk___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Tests_Bench_Audio_0__Tests_Bench_Audio_second_spec__0___lam__0___boxed ← lp_lean_x2dgtk_List_mapTR_loop___at___00LeanGtk_Audio_Pcm_ofFn_spec__0 ← lp_lean_x2dgtk_LeanGtk_Audio_Pcm_ofFn` |
| Other | 1 | `lean_mark_persistent ← runtime_initialize_Std_Time_Format ← initialize_Std_Time_Format ← initialize_Std_Time ← initialize_Std_Async_System` |
| Other | 1 | `__GI___libc_malloc ← __gmp_default_allocate ← __gmpz_realloc ← __gmpz_gcd ← lean_nat_gcd` |
| Other | 1 | `memcpy@plt ← lean_string_mk ← lp_lean_x2dgtk___private_LeanGtk_Text_Fast_Segments_0__LeanGtk_LineBreak_collect___at___00LeanGtk_ShapedRun_segments_spec__1___redArg ← lp_lean_x2dgtk_LeanGtk_ShapedRun_segments ← lp_lean_x2dgtk_LeanGtk_TextRelayout_layout` |
| Other | 1 | `__gmpz_realloc ← __gmpz_gcd ← lean_nat_gcd ← l_Rat_sub ← lp_lean_x2dgtk_LeanGtk_elevate` |
| Other | 1 | `lp_lean_x2dgtk_LeanGtk_Surface_instDecidableInB ← lp_lean_x2dgtk_LeanGtk_Surface_chanAt ← lp_lean_x2dgtk_LeanGtk_Surface_get ← lp_lean_x2dgtk_LeanGtk_Surface_mapPixel ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Other | 1 | `__gmpn_gcd_1 ← __gmpz_gcd ← lean_nat_gcd ← l_Rat_add ← lp_lean_x2dgtk_LeanGtk_Aff_apply` |
| Wait | 15 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |
| Wait | 13 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |
| Wait | 1 | `mi_malloc ← lean_alloc_object ← l_instDecidableEqList___redArg ← lp_lean_x2dgtk___private_LeanGtk_Text_Fast_Relayout_0__LeanGtk_TextRelayout_instDecidableEqShapedCluster___boxed ← l_instBEqOfDecidableEq___redArg___lam__0___boxed` |

#### S6

`gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args /tmp/gtk135-arm/.lake/build/bin/bench S6 200`

60 stops, 176 thread observations, 116 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 60 | 57 | 3 | `__syscall_cancel_arch` (57) |
| 2 | 59 | 59 | 0 | `__syscall_cancel_arch` (59) |
| 3 | 57 | 0 | 57 | `__GI___libc_free` (6) |

| Inclusive hits outside waits | Function |
|---:|---|
| 49 | `lp_lean_x2dgtk_LeanGtk_Runtime_publish___redArg` |
| 49 | `lp_lean_x2dgtk_LeanGtk_Runtime_render___redArg` |
| 47 | `lp_lean_x2dgtk_LeanGtk_Runtime_stepWith___redArg` |
| 44 | `lp_lean_x2dgtk___private_Tests_Bench_Motion_0__Tests_Bench_Motion_animate` |
| 42 | `lp_lean_x2dgtk___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Tests_Bench_Motion_0__Tests_Bench_Motion_animate_spec__0___redArg` |
| 41 | `lp_lean_x2dgtk_LeanGtk_Presentation_layerPresent___redArg` |
| 37 | `_lean_main` |
| 35 | `lean_nat_gcd` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 3 | `__GI___libc_realloc ← __gmp_default_reallocate ← __gmpz_realloc ← __gmpz_add ← lean::mpz::mpz(unsigned long)` |
| Other | 3 | `l_Rat_mul ← lp_lean_x2dgtk_LeanGtk_Aff_apply ← lp_lean_x2dgtk_LeanGtk_Raster_PState_step ← lp_lean_x2dgtk_LeanGtk_Raster_DPath_ofPath ← lp_lean_x2dgtk_LeanGtk_Raster_flattenPath` |
| Other | 2 | `__gmpz_mul_2exp ← lean::mpz::mpz(unsigned long) ← lean_nat_gcd ← l_Rat_add ← lp_lean_x2dgtk_LeanGtk_Aff_apply` |
| Other | 2 | `tcache_get_n ← tcache_get ← tcache_try_malloc ← __GI___libc_malloc ← __gmp_default_allocate` |
| Other | 2 | `__gmpz_clear ← lean::mpz::~mpz() ← lean_nat_gcd ← l_Rat_add ← lp_lean_x2dgtk_LeanGtk_Aff_apply` |
| Other | 2 | `__GI___libc_free ← lean::mpz::~mpz() ← lean_nat_gcd ← l_Rat_add ← lp_lean_x2dgtk_LeanGtk_Aff_apply` |
| Other | 2 | `malloc@plt ← __gmp_default_allocate ← __gmpz_init_set_ui ← lean::mpz::mpz(unsigned long) ← lean_nat_gcd` |
| Other | 2 | `tcache_free ← _int_free ← __GI___libc_free ← lean::mpz::~mpz() ← lean_nat_gcd` |
| Wait | 59 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |
| Wait | 57 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |

#### S7

`gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args /tmp/gtk135-arm/.lake/build/bin/bench S7 2`

6 stops, 15 thread observations, 9 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 6 | 4 | 2 | `__syscall_cancel_arch` (4) |
| 2 | 5 | 5 | 0 | `__syscall_cancel_arch` (5) |
| 3 | 4 | 0 | 4 | `lean_alloc_small_object_core` (1) |

| Inclusive hits outside waits | Function |
|---:|---|
| 3 | `lp_lean_x2dgtk_LeanGtk_Presentation_clippedRaster` |
| 3 | `lp_lean_x2dgtk_LeanGtk_Presentation_dispatchPresent___boxed` |
| 3 | `lp_lean_x2dgtk_LeanGtk_Presentation_layerPresent___redArg` |
| 3 | `lp_lean_x2dgtk_LeanGtk_Presentation_surfaceChoice___redArg` |
| 3 | `lp_lean_x2dgtk_LeanGtk_Runtime_publish___redArg` |
| 3 | `lp_lean_x2dgtk_LeanGtk_Runtime_render___redArg` |
| 3 | `lp_lean_x2dgtk_LeanGtk_Runtime_stepWith___redArg` |
| 3 | `lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_Tree_Fast_Spans_0__LeanGtk_Spans_run_spec__0` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 1 | `__GI__dl_debug_state ← dl_main ← _dl_sysdep_start ← _dl_start_final ← _dl_start` |
| Other | 1 | `lean_alloc_small_object_core ← l_List_range_loop ← lp_lean_x2dgtk_LeanGtk_Audio_Pcm_ofFn ← lp_lean_x2dgtk___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Tests_Bench_Audio_0__Tests_Bench_Audio_second_spec__0 ← lp_lean_x2dgtk_List_mapTR_loop___at___00__private_Tests_Bench_Audio_0__Tests_Bench_Audio_mixing_spec__0` |
| Other | 1 | `lean_alloc_small_object_core ← lp_lean_x2dgtk_LeanGtk_Sfnt_u16At ← lp_lean_x2dgtk_LeanGtk_Sfnt_i16At ← lp_lean_x2dgtk_List_filterMapTR_go___at___00LeanGtk_Sfnt_parseMetrics_spec__0 ← lp_lean_x2dgtk_LeanGtk_Sfnt_parseMetrics` |
| Other | 1 | `lean_dec_ref_cold ← lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk_LeanGtk_Mask_get ← lp_lean_x2dgtk___private_LeanGtk_Tree_Fast_Spans_0__LeanGtk_Spans_source ← lp_lean_x2dgtk___private_LeanGtk_Graphics_Fast_BlendRows_0__LeanGtk_Blend_loop___redArg` |
| Other | 1 | `lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk_LeanGtk_Mask_get ← lp_lean_x2dgtk___private_LeanGtk_Tree_Fast_Spans_0__LeanGtk_Spans_source ← lp_lean_x2dgtk___private_LeanGtk_Graphics_Fast_BlendRows_0__LeanGtk_Blend_loop___redArg ← lp_lean_x2dgtk___private_LeanGtk_Graphics_Fast_BlendRows_0__LeanGtk_Blend_row` |
| Other | 1 | `l_WellFounded_opaqueFix_u2083___at___00__private_Init_Data_Array_Sort_Basic_0__Array_MergeSort_Internal_merge_go_spec__0___redArg ← l_Subarray_mergeSort___redArg ← l_Subarray_mergeSort___redArg ← l_Subarray_mergeSort___redArg ← l_Subarray_mergeSort___redArg` |
| Wait | 5 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |
| Wait | 4 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |

#### S8

`scripts/with-xvfb.sh gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args /tmp/gtk135-arm/.lake/build/bin/bench S8`

743 stops, 2225 thread observations, 2220 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 743 | 740 | 3 | `__syscall_cancel_arch` (740) |
| 2 | 742 | 742 | 0 | `__syscall_cancel_arch` (742) |
| 3 | 740 | 738 | 2 | `__syscall_cancel_arch` (738) |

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
| Other | 1 | `lp_lean_x2dgtk___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Tests_Bench_Audio_0__Tests_Bench_Audio_second_spec__0___lam__0 ← lp_lean_x2dgtk___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Tests_Bench_Audio_0__Tests_Bench_Audio_second_spec__0___lam__0___boxed ← lp_lean_x2dgtk_List_mapTR_loop___at___00LeanGtk_Audio_Pcm_ofFn_spec__0 ← lp_lean_x2dgtk_LeanGtk_Audio_Pcm_ofFn ← lp_lean_x2dgtk___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Tests_Bench_Audio_0__Tests_Bench_Audio_second_spec__0` |
| Other | 1 | `lp_lean_x2dgtk_LeanGtk_Audio_Sample_encodeS16Lo ← lp_lean_x2dgtk_List_foldl___at___00LeanGtk_Audio_SampleFormat_encodeSamples_spec__0 ← lp_lean_x2dgtk_LeanGtk_Audio_Pcm_ofFn ← lp_lean_x2dgtk___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Tests_Bench_Audio_0__Tests_Bench_Audio_second_spec__0 ← lp_lean_x2dgtk_List_mapTR_loop___at___00__private_Tests_Bench_Audio_0__Tests_Bench_Audio_mixing_spec__0` |
| Other | 1 | `mi_free ← l_WellFounded_opaqueFix_u2083___at___00__private_Init_Data_Array_Sort_Basic_0__Array_MergeSort_Internal_merge_go_spec__0___redArg ← l_Subarray_mergeSort___redArg ← lp_lean_x2dgtk_LeanGtk_Raster_Sparse_sampleLoop ← lp_lean_x2dgtk_LeanGtk_Raster_Sparse_rowStep` |
| Other | 1 | `__gmp_default_allocate ← __gmpz_init_set_ui ← lean::mpz::mpz(unsigned long) ← lean_nat_gcd ← l_Rat_sub` |
| Wait | 742 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |
| Wait | 740 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |
| Wait | 738 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI___poll ← lgtk_poll` |

#### S9

`gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args /tmp/gtk135-arm/.lake/build/bin/bench S9-control 100`

75 stops, 222 thread observations, 147 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 75 | 73 | 2 | `__syscall_cancel_arch` (73) |
| 2 | 74 | 74 | 0 | `__syscall_cancel_arch` (74) |
| 3 | 73 | 0 | 73 | `lean_byte_array_push` (19) |

| Inclusive hits outside waits | Function |
|---:|---|
| 73 | `lean::lthread::imp::_main(void*)` |
| 73 | `lp_lean_x2dgtk_Tests_Bench_Audio_run` |
| 73 | `lp_lean_x2dgtk___private_Tests_Bench_Audio_0__Tests_Bench_Audio_control` |
| 73 | `start_thread` |
| 73 | `std::__1::__function::__func<lean_run_main::$_0, void ()>::operator()[abi:nqe230101]()` |
| 73 | `thread_start` |
| 72 | `lp_lean_x2dgtk___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Tests_Bench_Audio_0__Tests_Bench_Audio_control_spec__0___redArg` |
| 72 | `lp_lean_x2dgtk___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Tests_Bench_Audio_0__Tests_Bench_Audio_time_spec__0___redArg` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 16 | `lp_lean_x2dgtk_LeanGtk_Audio_Fast_up ← lp_lean_x2dgtk_LeanGtk_Audio_Fast_chunk ← lp_lean_x2dgtk_LeanGtk_Audio_Pcm_resampleChunkFast ← lp_lean_x2dgtk_LeanGtk_Audio_Voice_feed ← lp_lean_x2dgtk_LeanGtk_Audio_Voice_advance` |
| Other | 12 | `lp_lean_x2dgtk_LeanGtk_Audio_Fast_total___at___00LeanGtk_Audio_Fast_mixRuns___at___00LeanGtk_Audio_Fast_mixBytes_spec__2_spec__5 ← lp_lean_x2dgtk_LeanGtk_Audio_Fast_build___at___00LeanGtk_Audio_Fast_mixRuns___at___00LeanGtk_Audio_Fast_mixBytes_spec__2_spec__6 ← lp_lean_x2dgtk_LeanGtk_Audio_Fast_mixRuns___at___00LeanGtk_Audio_Fast_mixBytes_spec__2 ← lp_lean_x2dgtk_LeanGtk_Audio_Pcm_mixFramesFast___redArg ← lp_lean_x2dgtk_LeanGtk_Audio_Voices_renderFrames___redArg` |
| Other | 10 | `lp_lean_x2dgtk_LeanGtk_Audio_Fast_upOut ← lp_lean_x2dgtk_LeanGtk_Audio_Fast_up ← lp_lean_x2dgtk_LeanGtk_Audio_Fast_chunk ← lp_lean_x2dgtk_LeanGtk_Audio_Pcm_resampleChunkFast ← lp_lean_x2dgtk_LeanGtk_Audio_Voice_feed` |
| Other | 9 | `lean_byte_array_push ← lp_lean_x2dgtk_LeanGtk_Audio_Fast_upOut ← lp_lean_x2dgtk_LeanGtk_Audio_Fast_up ← lp_lean_x2dgtk_LeanGtk_Audio_Fast_chunk ← lp_lean_x2dgtk_LeanGtk_Audio_Pcm_resampleChunkFast` |
| Other | 8 | `lean_byte_array_push ← lp_lean_x2dgtk_LeanGtk_Audio_Fast_build___at___00LeanGtk_Audio_Fast_convertBytes_spec__1 ← lp_lean_x2dgtk_LeanGtk_Audio_Pcm_convertFast ← lp_lean_x2dgtk_LeanGtk_Audio_Voice_chunk ← lp_lean_x2dgtk_LeanGtk_Audio_Voice_feed` |
| Other | 8 | `lp_lean_x2dgtk_LeanGtk_Audio_Fast_build___at___00LeanGtk_Audio_Fast_convertBytes_spec__1 ← lp_lean_x2dgtk_LeanGtk_Audio_Pcm_convertFast ← lp_lean_x2dgtk_LeanGtk_Audio_Voice_chunk ← lp_lean_x2dgtk_LeanGtk_Audio_Voice_feed ← lp_lean_x2dgtk_LeanGtk_Audio_Voice_advance` |
| Other | 7 | `lp_lean_x2dgtk_LeanGtk_Checksum_crcGo ← lp_lean_x2dgtk___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Tests_Bench_Audio_0__Tests_Bench_Audio_time_spec__0___redArg ← lp_lean_x2dgtk___private_Tests_Bench_Audio_0__Tests_Bench_Audio_time___redArg ← lp_lean_x2dgtk___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Tests_Bench_Audio_0__Tests_Bench_Audio_control_spec__0___redArg ← lp_lean_x2dgtk___private_Tests_Bench_Audio_0__Tests_Bench_Audio_control` |
| Other | 2 | `lean_byte_array_push ← lp_lean_x2dgtk_LeanGtk_Audio_Fast_build___at___00LeanGtk_Audio_Fast_mixRuns___at___00LeanGtk_Audio_Fast_mixBytes_spec__2_spec__6 ← lp_lean_x2dgtk_LeanGtk_Audio_Fast_mixRuns___at___00LeanGtk_Audio_Fast_mixBytes_spec__2 ← lp_lean_x2dgtk_LeanGtk_Audio_Pcm_mixFramesFast___redArg ← lp_lean_x2dgtk_LeanGtk_Audio_Voices_renderFrames___redArg` |
| Wait | 74 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |
| Wait | 73 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |
