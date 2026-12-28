# Profiles of phase 26

Before (`bench-base`) and after (`bench-end`) the rows 26.12 to 26.17. See [phase26.md](phase26.md). `bin/` stands for the
directory of the kept binaries.

## Before

### All-thread stack sampling

Collected 2026-12-28T18:34:30.250428+00:00 at `66ca6ba39f35fd424f772b63e89c79b806dd4821` on `Linux-7.0.14-sailor.15-arm64-16k-aarch64-with-glibc2.41` with `GNU gdb (Debian 16.3-1) 16.3`.

`scripts/profile.sh --reference bin/bench-base --scene S10.move --frames S10.move=400 --scene S10.scale2 --frames S10.scale2=400 --scene S10.pinch --frames S10.pinch=400 --scene S10.bgra --frames S10.bgra=400 --out .lake/timing26/profile-base.md`

GDB pauses every thread after 50 ms of requested run time per stop. The depth limit is 24. The top 8 entries per ranking are shown. Sampling spans process startup, setup, warm-up and measured work through exit. Debugger pauses invalidate frame timings.

One observation is one thread at one stop. Wait stacks contain a recognized futex, condition, join, sleep, poll or select symbol. This heuristic cannot measure CPU use. Inclusive counts credit each distinct function once per other stack. Stack rankings group the first five frames starting at the leaf.

### Reference arm

`bin/bench-base` SHA-256 `089e54b16533ee49828537014244d7fbb9634d6e4b77f409a077a9056faf9acd`

#### S10.move

`gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args bin/bench-base S10.move 400`

137 stops, 410 thread observations, 273 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 137 | 136 | 1 | `__syscall_cancel_arch` (136) |
| 2 | 137 | 137 | 0 | `__syscall_cancel_arch` (137) |
| 3 | 136 | 0 | 136 | `lp_lean_x2dgtk_LeanGtk_Surface_clampTo` (88) |

| Inclusive hits outside waits | Function |
|---:|---|
| 136 | `_lean_main` |
| 136 | `lean::lthread::imp::_main(void*)` |
| 136 | `start_thread` |
| 136 | `std::__1::__function::__func<lean_run_main::$_0, void ()>::operator()[abi:nqe230101]()` |
| 136 | `thread_start` |
| 135 | `lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| 122 | `lp_lean_x2dgtk_LeanGtk_Runtime_stepWith___redArg` |
| 122 | `lp_lean_x2dgtk___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Tests_Bench_Page_0__Tests_Bench_Page_moving_spec__2_spec__3___redArg` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 88 | `lp_lean_x2dgtk_LeanGtk_Surface_clampTo ← lp_lean_x2dgtk_LeanGtk_SolidRow_loop___at___00__private_LeanGtk_Graphics_Fast_ImageRow_0__LeanGtk_ImageRow_row_spec__1___redArg ← lp_lean_x2dgtk___private_LeanGtk_Graphics_Fast_ImageRow_0__LeanGtk_ImageRow_row ← lp_lean_x2dgtk___private_LeanGtk_Graphics_Fast_ImageRow_0__LeanGtk_ImageRow_row___boxed ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Other | 31 | `lp_lean_x2dgtk_LeanGtk_SolidRow_loop___at___00__private_LeanGtk_Graphics_Fast_ImageRow_0__LeanGtk_ImageRow_row_spec__1___redArg ← lp_lean_x2dgtk___private_LeanGtk_Graphics_Fast_ImageRow_0__LeanGtk_ImageRow_row ← lp_lean_x2dgtk___private_LeanGtk_Graphics_Fast_ImageRow_0__LeanGtk_ImageRow_row___boxed ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_ImageRow_rows` |
| Other | 3 | `lean_alloc_small_object_core ← lp_lean_x2dgtk_LeanGtk_Rgba_ofRgb ← lp_lean_x2dgtk___private_Tests_Bench_Page_0__Tests_Bench_Page_pagePixel___boxed ← lp_lean_x2dgtk_LeanGtk_Image_genByte ← lp_lean_x2dgtk_LeanGtk_Image_genByte___boxed` |
| Other | 3 | `lean_byte_array_push ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__1___boxed ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Image_ofFn` |
| Other | 2 | `lp_lean_x2dgtk_LeanGtk_Image_genByte ← lp_lean_x2dgtk_LeanGtk_Image_genByte___boxed ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__0 ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__1___boxed` |
| Other | 2 | `lean_apply_2 ← lp_lean_x2dgtk_LeanGtk_Image_genByte ← lp_lean_x2dgtk_LeanGtk_Image_genByte___boxed ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__0 ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Other | 2 | `__memcpy_generic ← lean_byte_array_copy_slice ← lp_lean_x2dgtk___private_LeanGtk_Graphics_Fast_Solid_0__LeanGtk_FastSolid_bytes___lam__0___boxed ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_FastSolid_image` |
| Other | 1 | `lp_lean_x2dgtk___private_Tests_Bench_Audio_0__Tests_Bench_Audio_saw ← lp_lean_x2dgtk___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Tests_Bench_Audio_0__Tests_Bench_Audio_second_spec__0___lam__0 ← lp_lean_x2dgtk___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Tests_Bench_Audio_0__Tests_Bench_Audio_second_spec__0___lam__0___boxed ← lp_lean_x2dgtk_List_mapTR_loop___at___00LeanGtk_Audio_Pcm_ofFn_spec__0 ← lp_lean_x2dgtk_LeanGtk_Audio_Pcm_ofFn` |
| Wait | 137 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |
| Wait | 136 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |

#### S10.scale2

`gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args bin/bench-base S10.scale2 400`

128 stops, 383 thread observations, 255 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 128 | 127 | 1 | `__syscall_cancel_arch` (127) |
| 2 | 128 | 128 | 0 | `__syscall_cancel_arch` (128) |
| 3 | 127 | 0 | 127 | `lp_lean_x2dgtk_LeanGtk_Surface_clampTo` (69) |

| Inclusive hits outside waits | Function |
|---:|---|
| 127 | `_lean_main` |
| 127 | `lean::lthread::imp::_main(void*)` |
| 127 | `start_thread` |
| 127 | `std::__1::__function::__func<lean_run_main::$_0, void ()>::operator()[abi:nqe230101]()` |
| 127 | `thread_start` |
| 125 | `lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| 123 | `lp_lean_x2dgtk___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Tests_Bench_Page_0__Tests_Bench_Page_moving_spec__2_spec__3___redArg` |
| 123 | `lp_lean_x2dgtk___private_Tests_Bench_Page_0__Tests_Bench_Page_moving` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 69 | `lp_lean_x2dgtk_LeanGtk_Surface_clampTo ← lp_lean_x2dgtk_LeanGtk_SolidRow_loop___at___00__private_LeanGtk_Graphics_Fast_ImageRow_0__LeanGtk_ImageRow_row_spec__1___redArg ← lp_lean_x2dgtk___private_LeanGtk_Graphics_Fast_ImageRow_0__LeanGtk_ImageRow_row ← lp_lean_x2dgtk___private_LeanGtk_Graphics_Fast_ImageRow_0__LeanGtk_ImageRow_row___boxed ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Other | 48 | `lp_lean_x2dgtk_LeanGtk_SolidRow_loop___at___00__private_LeanGtk_Graphics_Fast_ImageRow_0__LeanGtk_ImageRow_row_spec__1___redArg ← lp_lean_x2dgtk___private_LeanGtk_Graphics_Fast_ImageRow_0__LeanGtk_ImageRow_row ← lp_lean_x2dgtk___private_LeanGtk_Graphics_Fast_ImageRow_0__LeanGtk_ImageRow_row___boxed ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_ImageRow_rows` |
| Other | 4 | `__memcpy_generic ← lean_byte_array_copy_slice ← lp_lean_x2dgtk___private_LeanGtk_Graphics_Fast_Solid_0__LeanGtk_FastSolid_bytes___lam__0___boxed ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_FastSolid_image` |
| Other | 1 | `lp_lean_x2dgtk___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Tests_Bench_Audio_0__Tests_Bench_Audio_second_spec__0___lam__0 ← lp_lean_x2dgtk___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Tests_Bench_Audio_0__Tests_Bench_Audio_second_spec__0___lam__0___boxed ← lp_lean_x2dgtk_List_mapTR_loop___at___00LeanGtk_Audio_Pcm_ofFn_spec__0 ← lp_lean_x2dgtk_LeanGtk_Audio_Pcm_ofFn ← lp_lean_x2dgtk___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Tests_Bench_Audio_0__Tests_Bench_Audio_second_spec__0` |
| Other | 1 | `lean_apply_2 ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__1___boxed ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Image_ofFn` |
| Other | 1 | `lean_apply_2 ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__0 ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__1___boxed ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Other | 1 | `lean_apply_2 ← lp_lean_x2dgtk_LeanGtk_Image_genByte ← lp_lean_x2dgtk_LeanGtk_Image_genByte___boxed ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__0 ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Other | 1 | `lean_byte_array_push ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__1___boxed ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Image_ofFn` |
| Wait | 128 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |
| Wait | 127 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |

#### S10.pinch

`gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args bin/bench-base S10.pinch 400`

122 stops, 365 thread observations, 243 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 122 | 121 | 1 | `__syscall_cancel_arch` (121) |
| 2 | 122 | 122 | 0 | `__syscall_cancel_arch` (122) |
| 3 | 121 | 0 | 121 | `lp_lean_x2dgtk_LeanGtk_Surface_clampTo` (66) |

| Inclusive hits outside waits | Function |
|---:|---|
| 121 | `_lean_main` |
| 121 | `lean::lthread::imp::_main(void*)` |
| 121 | `lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| 121 | `start_thread` |
| 121 | `std::__1::__function::__func<lean_run_main::$_0, void ()>::operator()[abi:nqe230101]()` |
| 121 | `thread_start` |
| 118 | `lp_lean_x2dgtk_LeanGtk_Presentation_clippedRaster` |
| 118 | `lp_lean_x2dgtk_LeanGtk_Presentation_dispatchPresent___boxed` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 66 | `lp_lean_x2dgtk_LeanGtk_Surface_clampTo ← lp_lean_x2dgtk_LeanGtk_SolidRow_loop___at___00__private_LeanGtk_Graphics_Fast_ImageRow_0__LeanGtk_ImageRow_row_spec__1___redArg ← lp_lean_x2dgtk___private_LeanGtk_Graphics_Fast_ImageRow_0__LeanGtk_ImageRow_row ← lp_lean_x2dgtk___private_LeanGtk_Graphics_Fast_ImageRow_0__LeanGtk_ImageRow_row___boxed ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Other | 44 | `lp_lean_x2dgtk_LeanGtk_SolidRow_loop___at___00__private_LeanGtk_Graphics_Fast_ImageRow_0__LeanGtk_ImageRow_row_spec__1___redArg ← lp_lean_x2dgtk___private_LeanGtk_Graphics_Fast_ImageRow_0__LeanGtk_ImageRow_row ← lp_lean_x2dgtk___private_LeanGtk_Graphics_Fast_ImageRow_0__LeanGtk_ImageRow_row___boxed ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_ImageRow_rows` |
| Other | 8 | `__memcpy_generic ← lean_byte_array_copy_slice ← lp_lean_x2dgtk___private_LeanGtk_Graphics_Fast_Solid_0__LeanGtk_FastSolid_bytes___lam__0___boxed ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_FastSolid_image` |
| Other | 1 | `lean_alloc_small_object_core ← l_List_range_loop ← lp_lean_x2dgtk_LeanGtk_Audio_Pcm_ofFn ← lp_lean_x2dgtk___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Tests_Bench_Audio_0__Tests_Bench_Audio_second_spec__0 ← lp_lean_x2dgtk_List_mapTR_loop___at___00__private_Tests_Bench_Audio_0__Tests_Bench_Audio_mixing_spec__0` |
| Other | 1 | `lp_lean_x2dgtk___private_Tests_Bench_Page_0__Tests_Bench_Page_pagePixel ← lp_lean_x2dgtk___private_Tests_Bench_Page_0__Tests_Bench_Page_pagePixel___boxed ← lp_lean_x2dgtk_LeanGtk_Image_genByte ← lp_lean_x2dgtk_LeanGtk_Image_genByte___boxed ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__0` |
| Other | 1 | `lp_lean_x2dgtk___private_Tests_Bench_Page_0__Tests_Bench_Page_pagePixel___boxed ← lp_lean_x2dgtk_LeanGtk_Image_genByte ← lp_lean_x2dgtk_LeanGtk_Image_genByte___boxed ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__0 ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Other | 1 | `lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__1___boxed ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Image_ofFn ← lp_lean_x2dgtk_Tests_Bench_Page_run` |
| Wait | 122 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |
| Wait | 121 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |

#### S10.bgra

`gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args bin/bench-base S10.bgra 400`

190 stops, 569 thread observations, 379 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 190 | 189 | 1 | `__syscall_cancel_arch` (189) |
| 2 | 190 | 190 | 0 | `__syscall_cancel_arch` (190) |
| 3 | 189 | 0 | 189 | `lp_lean_x2dgtk_LeanGtk_Surface_clampTo` (61) |

| Inclusive hits outside waits | Function |
|---:|---|
| 189 | `_lean_main` |
| 189 | `lean::lthread::imp::_main(void*)` |
| 189 | `start_thread` |
| 189 | `std::__1::__function::__func<lean_run_main::$_0, void ()>::operator()[abi:nqe230101]()` |
| 189 | `thread_start` |
| 188 | `lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| 176 | `lp_lean_x2dgtk___private_Tests_Bench_Page_0__Tests_Bench_Page_moving` |
| 175 | `lp_lean_x2dgtk___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Tests_Bench_Page_0__Tests_Bench_Page_moving_spec__2_spec__3___redArg` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 61 | `lp_lean_x2dgtk_LeanGtk_Surface_clampTo ← lp_lean_x2dgtk_LeanGtk_SolidRow_loop___at___00__private_LeanGtk_Graphics_Fast_ImageRow_0__LeanGtk_ImageRow_row_spec__1___redArg ← lp_lean_x2dgtk___private_LeanGtk_Graphics_Fast_ImageRow_0__LeanGtk_ImageRow_row ← lp_lean_x2dgtk___private_LeanGtk_Graphics_Fast_ImageRow_0__LeanGtk_ImageRow_row___boxed ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Other | 60 | `lp_lean_x2dgtk_LeanGtk_SolidRow_loop___at___00__private_LeanGtk_Graphics_Fast_ImageRow_0__LeanGtk_ImageRow_row_spec__1___redArg ← lp_lean_x2dgtk___private_LeanGtk_Graphics_Fast_ImageRow_0__LeanGtk_ImageRow_row ← lp_lean_x2dgtk___private_LeanGtk_Graphics_Fast_ImageRow_0__LeanGtk_ImageRow_row___boxed ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_ImageRow_rows` |
| Other | 19 | `lp_lean_x2dgtk___private_LeanGtk_Graphics_Fast_PixelFormat_0__LeanGtk_PixelFormat_Fast_loop___redArg ← lp_lean_x2dgtk_LeanGtk_Transfer_rectBytes___lam__0___boxed ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Transfer_rectBytes ← lp_lean_x2dgtk_LeanGtk_Mac_Surfaces_rows` |
| Other | 15 | `lp_lean_x2dgtk___private_Tests_Bench_Page_0__Tests_Bench_Page_matchesBgra___lam__0 ← lp_lean_x2dgtk___private_Tests_Bench_Page_0__Tests_Bench_Page_matchesBgra___lam__2 ← lp_lean_x2dgtk___private_Tests_Bench_Page_0__Tests_Bench_Page_matchesBgra___lam__2___boxed ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk___private_Tests_Bench_Page_0__Tests_Bench_Page_matchesBgra` |
| Other | 12 | `lp_lean_x2dgtk___private_Tests_Bench_Page_0__Tests_Bench_Page_matchesBgra___lam__1 ← lp_lean_x2dgtk___private_Tests_Bench_Page_0__Tests_Bench_Page_matchesBgra___lam__2 ← lp_lean_x2dgtk___private_Tests_Bench_Page_0__Tests_Bench_Page_matchesBgra___lam__2___boxed ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk___private_Tests_Bench_Page_0__Tests_Bench_Page_matchesBgra` |
| Other | 4 | `lp_lean_x2dgtk_LeanGtk_Rgba_chan ← lp_lean_x2dgtk_LeanGtk_Image_genByte ← lp_lean_x2dgtk_LeanGtk_Image_genByte___boxed ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__0 ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Other | 4 | `lp_lean_x2dgtk___private_Tests_Bench_Page_0__Tests_Bench_Page_pagePixel ← lp_lean_x2dgtk___private_Tests_Bench_Page_0__Tests_Bench_Page_pagePixel___boxed ← lp_lean_x2dgtk_LeanGtk_Image_genByte ← lp_lean_x2dgtk_LeanGtk_Image_genByte___boxed ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__0` |
| Other | 4 | `__memcpy_generic ← lean_byte_array_copy_slice ← lp_lean_x2dgtk___private_LeanGtk_Graphics_Fast_Solid_0__LeanGtk_FastSolid_bytes___lam__0___boxed ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_FastSolid_image` |
| Wait | 190 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |
| Wait | 189 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |

## After

### All-thread stack sampling

Collected 2026-12-28T18:35:01.469686+00:00 at `66ca6ba39f35fd424f772b63e89c79b806dd4821` on `Linux-7.0.14-sailor.15-arm64-16k-aarch64-with-glibc2.41` with `GNU gdb (Debian 16.3-1) 16.3`.

`scripts/profile.sh --reference bin/bench-end --scene S10.move --frames S10.move=400 --scene S10.scale2 --frames S10.scale2=400 --scene S10.pinch --frames S10.pinch=400 --scene S10.bgra --frames S10.bgra=400 --scene S10.scroll --frames S10.scroll=400 --out .lake/timing26/profile-end.md`

GDB pauses every thread after 50 ms of requested run time per stop. The depth limit is 24. The top 8 entries per ranking are shown. Sampling spans process startup, setup, warm-up and measured work through exit. Debugger pauses invalidate frame timings.

One observation is one thread at one stop. Wait stacks contain a recognized futex, condition, join, sleep, poll or select symbol. This heuristic cannot measure CPU use. Inclusive counts credit each distinct function once per other stack. Stack rankings group the first five frames starting at the leaf.

### Reference arm

`bin/bench-end` SHA-256 `fbaf66b88d04f64944cac678dbfb4ca268076ef2d9fbe3beba698ac1bfc7cadc`

#### S10.move

`gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args bin/bench-end S10.move 400`

28 stops, 83 thread observations, 55 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 28 | 27 | 1 | `__syscall_cancel_arch` (27) |
| 2 | 28 | 28 | 0 | `__syscall_cancel_arch` (28) |
| 3 | 27 | 0 | 27 | `__memcpy_generic` (9) |

| Inclusive hits outside waits | Function |
|---:|---|
| 27 | `_lean_main` |
| 27 | `lean::lthread::imp::_main(void*)` |
| 27 | `start_thread` |
| 27 | `std::__1::__function::__func<lean_run_main::$_0, void ()>::operator()[abi:nqe230101]()` |
| 27 | `thread_start` |
| 26 | `lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| 14 | `lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__1___boxed` |
| 14 | `lp_lean_x2dgtk_LeanGtk_Image_ofFn` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 5 | `__memcpy_generic ← lean_byte_array_copy_slice ← lp_lean_x2dgtk___private_LeanGtk_Graphics_Fast_Solid_0__LeanGtk_FastSolid_bytes___lam__0___boxed ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_FastSolid_image` |
| Other | 4 | `__memcpy_generic ← lean_byte_array_copy_slice ← lp_lean_x2dgtk___private_LeanGtk_Graphics_Fast_ImageRow_0__LeanGtk_ImageRow_row ← lp_lean_x2dgtk___private_LeanGtk_Graphics_Fast_ImageRow_0__LeanGtk_ImageRow_row___boxed ← lean_apply_2` |
| Other | 3 | `lp_lean_x2dgtk___private_Tests_Bench_Page_0__Tests_Bench_Page_pagePixel ← lp_lean_x2dgtk___private_Tests_Bench_Page_0__Tests_Bench_Page_pagePixel___boxed ← lp_lean_x2dgtk_LeanGtk_Image_genByte ← lp_lean_x2dgtk_LeanGtk_Image_genByte___boxed ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__0` |
| Other | 2 | `lean_apply_2 ← lp_lean_x2dgtk_LeanGtk_Image_genByte ← lp_lean_x2dgtk_LeanGtk_Image_genByte___boxed ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__0 ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Other | 2 | `lean_apply_2 ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__0 ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__1___boxed ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Other | 2 | `lean_alloc_small_object_core ← lp_lean_x2dgtk_LeanGtk_Rgba_ofRgb ← lp_lean_x2dgtk___private_Tests_Bench_Page_0__Tests_Bench_Page_pagePixel___boxed ← lp_lean_x2dgtk_LeanGtk_Image_genByte ← lp_lean_x2dgtk_LeanGtk_Image_genByte___boxed` |
| Other | 2 | `mi_free ← lean_dec_ref_cold ← lp_lean_x2dgtk_LeanGtk_Image_genByte ← lp_lean_x2dgtk_LeanGtk_Image_genByte___boxed ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__0` |
| Other | 1 | `mi_free ← lean_dec_ref_cold ← lp_lean_x2dgtk_LeanGtk_Audio_Pcm_ofFn ← lp_lean_x2dgtk___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Tests_Bench_Audio_0__Tests_Bench_Audio_second_spec__0 ← lp_lean_x2dgtk_List_mapTR_loop___at___00__private_Tests_Bench_Audio_0__Tests_Bench_Audio_mixing_spec__0` |
| Wait | 28 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |
| Wait | 27 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |

#### S10.scale2

`gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args bin/bench-end S10.scale2 400`

42 stops, 125 thread observations, 83 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 42 | 41 | 1 | `__syscall_cancel_arch` (41) |
| 2 | 42 | 42 | 0 | `__syscall_cancel_arch` (42) |
| 3 | 41 | 0 | 41 | `lp_lean_x2dgtk_LeanGtk_SolidRow_loop___at___00__private_LeanGtk_Graphics_Fast_ImageRow_0__LeanGtk_ImageRow_row_spec__1___redArg` (25) |

| Inclusive hits outside waits | Function |
|---:|---|
| 41 | `_lean_main` |
| 41 | `lean::lthread::imp::_main(void*)` |
| 41 | `start_thread` |
| 41 | `std::__1::__function::__func<lean_run_main::$_0, void ()>::operator()[abi:nqe230101]()` |
| 41 | `thread_start` |
| 40 | `lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| 37 | `lp_lean_x2dgtk_LeanGtk_Runtime_stepWith___redArg` |
| 37 | `lp_lean_x2dgtk___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Tests_Bench_Page_0__Tests_Bench_Page_moving_spec__2_spec__3___redArg` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 25 | `lp_lean_x2dgtk_LeanGtk_SolidRow_loop___at___00__private_LeanGtk_Graphics_Fast_ImageRow_0__LeanGtk_ImageRow_row_spec__1___redArg ← lp_lean_x2dgtk___private_LeanGtk_Graphics_Fast_ImageRow_0__LeanGtk_ImageRow_row ← lp_lean_x2dgtk___private_LeanGtk_Graphics_Fast_ImageRow_0__LeanGtk_ImageRow_row___boxed ← lean_apply_2 ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Other | 6 | `__memcpy_generic ← lean_byte_array_copy_slice ← lp_lean_x2dgtk___private_LeanGtk_Graphics_Fast_Solid_0__LeanGtk_FastSolid_bytes___lam__0___boxed ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_FastSolid_image` |
| Other | 3 | `__memcpy_generic ← lean_byte_array_copy_slice ← lp_lean_x2dgtk___private_LeanGtk_Graphics_Fast_ImageRow_0__LeanGtk_ImageRow_row ← lp_lean_x2dgtk___private_LeanGtk_Graphics_Fast_ImageRow_0__LeanGtk_ImageRow_row___boxed ← lean_apply_2` |
| Other | 1 | `lp_lean_x2dgtk___private_Tests_Bench_Audio_0__Tests_Bench_Audio_saw ← lp_lean_x2dgtk___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Tests_Bench_Audio_0__Tests_Bench_Audio_second_spec__0___lam__0 ← lp_lean_x2dgtk___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Tests_Bench_Audio_0__Tests_Bench_Audio_second_spec__0___lam__0___boxed ← lp_lean_x2dgtk_List_mapTR_loop___at___00LeanGtk_Audio_Pcm_ofFn_spec__0 ← lp_lean_x2dgtk_LeanGtk_Audio_Pcm_ofFn` |
| Other | 1 | `lp_lean_x2dgtk_LeanGtk_Image_genByte___boxed ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__0 ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__1___boxed ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Other | 1 | `lp_lean_x2dgtk_LeanGtk_Rgba_chan ← lp_lean_x2dgtk_LeanGtk_Image_genByte ← lp_lean_x2dgtk_LeanGtk_Image_genByte___boxed ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__0 ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Other | 1 | `lean_apply_2 ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__1___boxed ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Image_ofFn` |
| Other | 1 | `lp_lean_x2dgtk_LeanGtk_Image_genByte ← lp_lean_x2dgtk_LeanGtk_Image_genByte___boxed ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__0 ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__1___boxed` |
| Wait | 42 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |
| Wait | 41 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |

#### S10.pinch

`gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args bin/bench-end S10.pinch 400`

36 stops, 107 thread observations, 71 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 36 | 35 | 1 | `__syscall_cancel_arch` (35) |
| 2 | 36 | 36 | 0 | `__syscall_cancel_arch` (36) |
| 3 | 35 | 0 | 35 | `lp_lean_x2dgtk_LeanGtk_SolidRow_loop___at___00__private_LeanGtk_Graphics_Fast_ImageRow_0__LeanGtk_ImageRow_row_spec__1___redArg` (19) |

| Inclusive hits outside waits | Function |
|---:|---|
| 35 | `_lean_main` |
| 35 | `lean::lthread::imp::_main(void*)` |
| 35 | `lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| 35 | `start_thread` |
| 35 | `std::__1::__function::__func<lean_run_main::$_0, void ()>::operator()[abi:nqe230101]()` |
| 35 | `thread_start` |
| 32 | `lp_lean_x2dgtk_LeanGtk_Presentation_clippedRaster` |
| 32 | `lp_lean_x2dgtk_LeanGtk_Presentation_dispatchPresent___boxed` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 19 | `lp_lean_x2dgtk_LeanGtk_SolidRow_loop___at___00__private_LeanGtk_Graphics_Fast_ImageRow_0__LeanGtk_ImageRow_row_spec__1___redArg ← lp_lean_x2dgtk___private_LeanGtk_Graphics_Fast_ImageRow_0__LeanGtk_ImageRow_row ← lp_lean_x2dgtk___private_LeanGtk_Graphics_Fast_ImageRow_0__LeanGtk_ImageRow_row___boxed ← lean_apply_2 ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Other | 6 | `__memcpy_generic ← lean_byte_array_copy_slice ← lp_lean_x2dgtk___private_LeanGtk_Graphics_Fast_Solid_0__LeanGtk_FastSolid_bytes___lam__0___boxed ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_FastSolid_image` |
| Other | 5 | `__memcpy_generic ← lean_byte_array_copy_slice ← lp_lean_x2dgtk___private_LeanGtk_Graphics_Fast_ImageRow_0__LeanGtk_ImageRow_row ← lp_lean_x2dgtk___private_LeanGtk_Graphics_Fast_ImageRow_0__LeanGtk_ImageRow_row___boxed ← lean_apply_2` |
| Other | 1 | `l_Int_toNat ← lp_lean_x2dgtk_LeanGtk_Audio_Sample_encodeS16Hi ← lp_lean_x2dgtk_List_foldl___at___00LeanGtk_Audio_SampleFormat_encodeSamples_spec__0 ← lp_lean_x2dgtk_LeanGtk_Audio_Pcm_ofFn ← lp_lean_x2dgtk___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Tests_Bench_Audio_0__Tests_Bench_Audio_second_spec__0` |
| Other | 1 | `lean_apply_2 ← lp_lean_x2dgtk_LeanGtk_Image_genByte ← lp_lean_x2dgtk_LeanGtk_Image_genByte___boxed ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__0 ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Other | 1 | `lean_dec_ref_cold ← lp_lean_x2dgtk_LeanGtk_Image_genByte ← lp_lean_x2dgtk_LeanGtk_Image_genByte___boxed ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__0 ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Other | 1 | `lean_byte_array_push ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__1___boxed ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Image_ofFn` |
| Other | 1 | `lean_int_big_lt ← lean_int_dec_lt ← lp_lean_x2dgtk___private_LeanGtk_Graphics_Fast_ImageRow_0__LeanGtk_ImageRow_row ← lp_lean_x2dgtk___private_LeanGtk_Graphics_Fast_ImageRow_0__LeanGtk_ImageRow_row___boxed ← lean_apply_2` |
| Wait | 36 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |
| Wait | 35 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |

#### S10.bgra

`gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args bin/bench-end S10.bgra 400`

80 stops, 239 thread observations, 159 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 80 | 79 | 1 | `__syscall_cancel_arch` (79) |
| 2 | 80 | 80 | 0 | `__syscall_cancel_arch` (80) |
| 3 | 79 | 0 | 79 | `lp_lean_x2dgtk___private_Tests_Bench_Page_0__Tests_Bench_Page_matchesBgra___lam__1` (17) |

| Inclusive hits outside waits | Function |
|---:|---|
| 79 | `_lean_main` |
| 79 | `lean::lthread::imp::_main(void*)` |
| 79 | `lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| 79 | `start_thread` |
| 79 | `std::__1::__function::__func<lean_run_main::$_0, void ()>::operator()[abi:nqe230101]()` |
| 79 | `thread_start` |
| 65 | `lp_lean_x2dgtk___private_Tests_Bench_Page_0__Tests_Bench_Page_moving` |
| 64 | `lp_lean_x2dgtk___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Tests_Bench_Page_0__Tests_Bench_Page_moving_spec__2_spec__3___redArg` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 17 | `lp_lean_x2dgtk___private_Tests_Bench_Page_0__Tests_Bench_Page_matchesBgra___lam__1 ← lp_lean_x2dgtk___private_Tests_Bench_Page_0__Tests_Bench_Page_matchesBgra___lam__2 ← lp_lean_x2dgtk___private_Tests_Bench_Page_0__Tests_Bench_Page_matchesBgra___lam__2___boxed ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk___private_Tests_Bench_Page_0__Tests_Bench_Page_matchesBgra` |
| Other | 14 | `lp_lean_x2dgtk___private_LeanGtk_Graphics_Fast_PixelFormat_0__LeanGtk_PixelFormat_Fast_pairs___redArg ← lp_lean_x2dgtk_LeanGtk_Transfer_rectBytes___lam__0___boxed ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Transfer_rectBytes ← lp_lean_x2dgtk_LeanGtk_Mac_Surfaces_rows` |
| Other | 10 | `lp_lean_x2dgtk___private_Tests_Bench_Page_0__Tests_Bench_Page_matchesBgra___lam__0 ← lp_lean_x2dgtk___private_Tests_Bench_Page_0__Tests_Bench_Page_matchesBgra___lam__2 ← lp_lean_x2dgtk___private_Tests_Bench_Page_0__Tests_Bench_Page_matchesBgra___lam__2___boxed ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk___private_Tests_Bench_Page_0__Tests_Bench_Page_matchesBgra` |
| Other | 7 | `__memcpy_generic ← lean_byte_array_copy_slice ← lp_lean_x2dgtk___private_LeanGtk_Graphics_Fast_Solid_0__LeanGtk_FastSolid_bytes___lam__0___boxed ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_FastSolid_image` |
| Other | 6 | `lp_lean_x2dgtk___private_LeanGtk_Graphics_Fast_ImageRow_0__LeanGtk_ImageRow_solid ← lp_lean_x2dgtk___private_LeanGtk_Graphics_Fast_ImageRow_0__LeanGtk_ImageRow_row ← lp_lean_x2dgtk___private_LeanGtk_Graphics_Fast_ImageRow_0__LeanGtk_ImageRow_row___boxed ← lean_apply_2 ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Other | 5 | `__memcpy_generic ← lean_byte_array_copy_slice ← lp_lean_x2dgtk_LeanGtk_PixelFormat_Fast_appendRow ← lp_lean_x2dgtk_LeanGtk_Transfer_rectBytes___lam__0___boxed ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Other | 4 | `lean_apply_2 ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__0 ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__1___boxed ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Other | 2 | `mi_free ← lean_dec_ref_cold ← lp_lean_x2dgtk_LeanGtk_Image_genByte ← lp_lean_x2dgtk_LeanGtk_Image_genByte___boxed ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__0` |
| Wait | 80 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |
| Wait | 79 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |

#### S10.scroll

`gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args bin/bench-end S10.scroll 400`

22 stops, 65 thread observations, 43 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 22 | 21 | 1 | `__syscall_cancel_arch` (21) |
| 2 | 22 | 22 | 0 | `__syscall_cancel_arch` (22) |
| 3 | 21 | 0 | 21 | `__memcpy_generic` (6) |

| Inclusive hits outside waits | Function |
|---:|---|
| 21 | `_lean_main` |
| 21 | `lean::lthread::imp::_main(void*)` |
| 21 | `start_thread` |
| 21 | `std::__1::__function::__func<lean_run_main::$_0, void ()>::operator()[abi:nqe230101]()` |
| 21 | `thread_start` |
| 14 | `lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| 13 | `lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__0` |
| 13 | `lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__1___boxed` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 3 | `__memcpy_generic ← lean_byte_array_copy_slice ← lp_lean_x2dgtk_LeanGtk_Scroll_shift ← lp_lean_x2dgtk_LeanGtk_Scroll_raster___redArg ← lp_lean_x2dgtk_LeanGtk_Presentation_scrollChoice___redArg` |
| Other | 3 | `__memcpy_generic ← lean_copy_sarray ← lean_byte_array_copy_slice ← lp_lean_x2dgtk_LeanGtk_Scroll_shift ← lp_lean_x2dgtk_LeanGtk_Scroll_raster___redArg` |
| Other | 2 | `lp_lean_x2dgtk___private_Tests_Bench_Page_0__Tests_Bench_Page_pagePixel ← lp_lean_x2dgtk___private_Tests_Bench_Page_0__Tests_Bench_Page_pagePixel___boxed ← lp_lean_x2dgtk_LeanGtk_Image_genByte ← lp_lean_x2dgtk_LeanGtk_Image_genByte___boxed ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__0` |
| Other | 2 | `lean_apply_2 ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__0 ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__1___boxed ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Other | 2 | `lean_dec_ref_cold ← lp_lean_x2dgtk_LeanGtk_Image_genByte ← lp_lean_x2dgtk_LeanGtk_Image_genByte___boxed ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__0 ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Other | 2 | `mi_free ← lean_dec_ref_cold ← lp_lean_x2dgtk_LeanGtk_Image_genByte ← lp_lean_x2dgtk_LeanGtk_Image_genByte___boxed ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__0` |
| Other | 1 | `lp_lean_x2dgtk___private_Tests_Bench_Audio_0__Tests_Bench_Audio_saw ← lp_lean_x2dgtk___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Tests_Bench_Audio_0__Tests_Bench_Audio_second_spec__0___lam__0 ← lp_lean_x2dgtk___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Tests_Bench_Audio_0__Tests_Bench_Audio_second_spec__0___lam__0___boxed ← lp_lean_x2dgtk_List_mapTR_loop___at___00LeanGtk_Audio_Pcm_ofFn_spec__0 ← lp_lean_x2dgtk_LeanGtk_Audio_Pcm_ofFn` |
| Other | 1 | `lp_lean_x2dgtk___private_Tests_Bench_Page_0__Tests_Bench_Page_pagePixel___boxed ← lp_lean_x2dgtk_LeanGtk_Image_genByte ← lp_lean_x2dgtk_LeanGtk_Image_genByte___boxed ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__0 ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| Wait | 22 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |
| Wait | 21 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |
