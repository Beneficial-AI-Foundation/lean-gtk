### All-thread stack sampling

Collected 2026-12-22T19:03:26.777203+00:00 at `943151047a7d3875171fcdba2f377dba92e9bbb3` on `Linux-7.0.14-sailor.8-arm64-16k-aarch64-with-glibc2.41` with `GNU gdb (Debian 16.3-1) 16.3`.

`scripts/profile.sh --reference .lake/png-ref --candidate .lake/png-test --scene S1 --interval-ms 1 --out .lake/png-direct-profile.md`

GDB pauses every thread after 1 ms of requested run time per stop. The depth limit is 24. The top 8 entries per ranking are shown. Sampling spans process startup, setup, warm-up and measured work through exit. Debugger pauses invalidate frame timings.

One observation is one thread at one stop. Wait stacks contain a recognized futex, condition, join, sleep, poll or select symbol. This heuristic cannot measure CPU use. Inclusive counts credit each distinct function once per other stack. Stack rankings group the first five frames starting at the leaf.

### Reference arm

`.lake/png-ref` SHA-256 `cbec0f3a6d0ad739eb6f4f44ad97733f99e3141898e44509ae81698c0ce4c53d`

#### S1

`gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args .lake/png-ref S1 1`

16 stops, 45 thread observations, 30 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 16 | 15 | 1 | `__syscall_cancel_arch` (15) |
| 2 | 15 | 15 | 0 | `__syscall_cancel_arch` (15) |
| 3 | 14 | 0 | 14 | `lean_apply_2` (2) |

| Inclusive hits outside waits | Function |
|---:|---|
| 14 | `_lean_main` |
| 14 | `lean::lthread::imp::_main(void*)` |
| 14 | `start_thread` |
| 14 | `std::__1::__function::__func<lean_run_main::$_0, void ()>::operator()[abi:nqe230101]()` |
| 14 | `thread_start` |
| 10 | `lp_lean_x2dgtk___private_LeanGtk_Graphics_Png_Pixels_0__LeanGtk_Png_Pixels_reconstruct` |
| 6 | `lp_lean_x2dgtk_LeanGtk_Fold_range___redArg` |
| 6 | `lp_lean_x2dgtk_List_forIn_x27_loop___at___00__private_LeanGtk_Graphics_Png_Pixels_0__LeanGtk_Png_Pixels_reconstruct_spec__2___redArg` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 2 | `lp_lean_x2dgtk___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_LeanGtk_Graphics_Png_Pixels_0__LeanGtk_Png_Pixels_reconstruct_spec__0_spec__0___redArg ← lp_lean_x2dgtk___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_LeanGtk_Graphics_Png_Pixels_0__LeanGtk_Png_Pixels_reconstruct_spec__1_spec__2___redArg ← lp_lean_x2dgtk_List_forIn_x27_loop___at___00__private_LeanGtk_Graphics_Png_Pixels_0__LeanGtk_Png_Pixels_reconstruct_spec__2___redArg ← lp_lean_x2dgtk___private_LeanGtk_Graphics_Png_Pixels_0__LeanGtk_Png_Pixels_reconstruct ← _lean_main` |
| Other | 1 | `__GI__dl_debug_state ← dl_main ← _dl_sysdep_start ← _dl_start_final ← _dl_start` |
| Other | 1 | `do_lookup_x ← _dl_lookup_symbol_x ← _dl_fixup ← _dl_runtime_resolve ← lean_io_prim_handle_read` |
| Other | 1 | `mi_free ← lean_dec_ref_cold ← lp_lean_x2dgtk_LeanGtk_Checksum_crcUpdate ← lp_lean_x2dgtk_LeanGtk_Checksum_crc32 ← lp_lean_x2dgtk_LeanGtk_Png_Chunks_readChunk` |
| Other | 1 | `lp_lean_x2dgtk_LeanGtk_Inflate_codes ← lp_lean_x2dgtk_LeanGtk_Inflate_blocks ← lp_lean_x2dgtk_LeanGtk_Inflate_zlibDecodeOut ← lp_lean_x2dgtk_LeanGtk_Inflate_zlibDecode ← lp_lean_x2dgtk_LeanGtk_Png_decode` |
| Other | 1 | `lp_lean_x2dgtk_LeanGtk_Checksum_adlerGo ← lp_lean_x2dgtk_LeanGtk_Checksum_adler32Fast ← lp_lean_x2dgtk_LeanGtk_Inflate_zlibDecodeOut ← lp_lean_x2dgtk_LeanGtk_Inflate_zlibDecode ← lp_lean_x2dgtk_LeanGtk_Png_decode` |
| Other | 1 | `lean_apply_1 ← lp_lean_x2dgtk_LeanGtk_Buf_build___lam__0___boxed ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__0 ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__1___boxed` |
| Other | 1 | `lp_lean_x2dgtk_LeanGtk_Surface_new___lam__0___boxed ← lp_lean_x2dgtk_LeanGtk_Buf_build___lam__0___boxed ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__0 ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__1___boxed` |
| Wait | 15 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |
| Wait | 15 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |

### Candidate arm

`.lake/png-test` SHA-256 `3af2e01bcd1c56167aabfa7019d0e5691054a06f140842a0fcdb76663737a386`

#### S1

`gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args .lake/png-test S1 1`

14 stops, 40 thread observations, 27 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 14 | 13 | 1 | `__syscall_cancel_arch` (13) |
| 2 | 13 | 13 | 0 | `__syscall_cancel_arch` (13) |
| 3 | 13 | 1 | 12 | `lean_apply_2` (2) |

| Inclusive hits outside waits | Function |
|---:|---|
| 12 | `_lean_main` |
| 12 | `lean::lthread::imp::_main(void*)` |
| 12 | `start_thread` |
| 12 | `std::__1::__function::__func<lean_run_main::$_0, void ()>::operator()[abi:nqe230101]()` |
| 12 | `thread_start` |
| 9 | `lp_lean_x2dgtk___private_LeanGtk_Graphics_Png_Pixels_0__LeanGtk_Png_Pixels_reconstruct` |
| 6 | `lp_lean_x2dgtk_List_forIn_x27_loop___at___00__private_LeanGtk_Graphics_Png_Pixels_0__LeanGtk_Png_Pixels_reconstruct_spec__2___redArg` |
| 6 | `lp_lean_x2dgtk___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_LeanGtk_Graphics_Png_Pixels_0__LeanGtk_Png_Pixels_reconstruct_spec__0_spec__0___redArg` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 2 | `lean_apply_2 ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__1___boxed ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Surface_new` |
| Other | 1 | `__GI__dl_debug_state ← dl_main ← _dl_sysdep_start ← _dl_start_final ← _dl_start` |
| Other | 1 | `mi_page_free_list_extend(mi_page_s*, unsigned long, unsigned long) ← mi_page_extend_free(mi_theap_s*, mi_page_s*) ← mi_page_queue_find_free_ex(mi_theap_s*, mi_page_queue_s*, bool) ← _mi_malloc_generic(mi_theap_s*, unsigned long, unsigned long, mi_page_s**) ← lean_alloc_small_object_core` |
| Other | 1 | `lean::lean_del_core_other(lean_object*, unsigned char, lean_object*) ← lean_dec_ref_cold ← lp_lean_x2dgtk_LeanGtk_Inflate_repeatTo___redArg ← lp_lean_x2dgtk_LeanGtk_Inflate_copyBackFast___redArg ← lp_lean_x2dgtk_LeanGtk_Inflate_codes` |
| Other | 1 | `lp_lean_x2dgtk_LeanGtk_Checksum_adlerGo ← lp_lean_x2dgtk_LeanGtk_Checksum_adler32Fast ← lp_lean_x2dgtk_LeanGtk_Inflate_zlibDecodeOut ← lp_lean_x2dgtk_LeanGtk_Inflate_zlibDecode ← lp_lean_x2dgtk_LeanGtk_Png_decode` |
| Other | 1 | `lp_lean_x2dgtk_LeanGtk_Surface_new___lam__0___boxed ← lp_lean_x2dgtk_LeanGtk_Buf_build___lam__0___boxed ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__0 ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk_LeanGtk_Buf_buildRows___lam__1___boxed` |
| Other | 1 | `l_Int_toNat ← lp_lean_x2dgtk_LeanGtk_Surface_set ← lp_lean_x2dgtk___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_LeanGtk_Graphics_Png_Pixels_0__LeanGtk_Png_Pixels_reconstruct_spec__0_spec__0___redArg ← lp_lean_x2dgtk___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_LeanGtk_Graphics_Png_Pixels_0__LeanGtk_Png_Pixels_reconstruct_spec__1_spec__2___redArg ← lp_lean_x2dgtk_List_forIn_x27_loop___at___00__private_LeanGtk_Graphics_Png_Pixels_0__LeanGtk_Png_Pixels_reconstruct_spec__2___redArg` |
| Other | 1 | `lp_lean_x2dgtk___private_LeanGtk_Graphics_Png_Pixels_0__LeanGtk_Png_Pixels_sample ← lp_lean_x2dgtk___private_LeanGtk_Graphics_Png_Pixels_0__LeanGtk_Png_Pixels_pixel___lam__1 ← lp_lean_x2dgtk___private_LeanGtk_Graphics_Png_Pixels_0__LeanGtk_Png_Pixels_pixel ← lp_lean_x2dgtk___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_LeanGtk_Graphics_Png_Pixels_0__LeanGtk_Png_Pixels_reconstruct_spec__0_spec__0___redArg ← lp_lean_x2dgtk___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_LeanGtk_Graphics_Png_Pixels_0__LeanGtk_Png_Pixels_reconstruct_spec__1_spec__2___redArg` |
| Wait | 13 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |
| Wait | 13 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |
| Wait | 1 | `lean_byte_array_push ← lp_lean_x2dgtk___private_LeanGtk_Graphics_Png_Pixels_0__LeanGtk_Png_FastFilters_rows___lam__3___boxed ← lp_lean_x2dgtk_LeanGtk_Fold_range___redArg ← lp_lean_x2dgtk___private_LeanGtk_Graphics_Png_Pixels_0__LeanGtk_Png_FastFilters_rows___lam__4___boxed ← lp_lean_x2dgtk___private_LeanGtk_Graphics_Png_Pixels_0__LeanGtk_Png_FastFilters_select` |
