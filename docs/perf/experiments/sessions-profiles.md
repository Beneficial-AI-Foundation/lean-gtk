# Session profiles

Both arms use SHA-256 `54e6c97e4fca7cd4525313a27680a355bfaaf56bc0d5ad36df4918fa3c00a028`.

## placement ref

`gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args .lake/session-probe placement ref 3000`

66 stops, 196 thread observations, 130 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 66 | 65 | 1 | `__syscall_cancel_arch` (65) |
| 2 | 65 | 65 | 0 | `__syscall_cancel_arch` (65) |
| 3 | 65 | 0 | 65 | `__GI___memcmpeq` (10) |

| Inclusive hits outside waits | Function |
|---:|---|
| 65 | `l_Placement_time` |
| 65 | `l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Placement_time_spec__0___redArg` |
| 63 | `lp_lean_x2dgtk_LeanGtk_LayoutSession_reference___redArg` |
| 63 | `lp_lean_x2dgtk_LeanGtk_MeasuredTree_place___redArg` |
| 61 | `_lean_main` |
| 54 | `std::__1::__function::__func<lean_run_main::$_0, void ()>::operator()[abi:nqe230101]()` |
| 52 | `lean::lthread::imp::_main(void*)` |
| 44 | `start_thread` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 4 | `__GI___memcmpeq ← lean_string_eq_cold ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_LineBreak_0__LeanGtk_Unicode_LineBreak_allowed ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_LineBreak_0__LeanGtk_Unicode_LineBreak_shift ← lp_lean_x2dgtk_WellFounded_opaqueFix_u2083___at___00LeanGtk_Unicode_LineBreak_boundaries_spec__0___redArg` |
| Other | 2 | `__GI___memcmpeq ← lean_string_eq_cold ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_LineBreak_0__LeanGtk_Unicode_LineBreak_classOf ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_LineBreak_0__LeanGtk_Unicode_LineBreak_step ← lp_lean_x2dgtk_WellFounded_opaqueFix_u2083___at___00LeanGtk_Unicode_LineBreak_boundaries_spec__0___redArg` |
| Other | 2 | `__GI___memcmpeq ← lean_string_eq_cold ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_LineBreak_0__LeanGtk_Unicode_LineBreak_hard ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_LineBreak_0__LeanGtk_Unicode_LineBreak_allowed ← lp_lean_x2dgtk___private_LeanGtk_Text_Unicode_LineBreak_0__LeanGtk_Unicode_LineBreak_shift` |
| Other | 2 | `lp_lean_x2dgtk_LeanGtk_LinearStack_parentBox ← lp_lean_x2dgtk_LeanGtk_LinearStack_finish ← lp_lean_x2dgtk_LeanGtk_LinearStack_finish___boxed ← lp_lean_x2dgtk___private_LeanGtk_Tree_ToLayout_0__LeanGtk_MeasuredTree_localize___lam__1 ← lp_lean_x2dgtk_LeanGtk_LayoutRule_prepare___lam__0` |
| Other | 1 | `__GI__dl_debug_state ← dl_main ← _dl_sysdep_start ← _dl_start_final ← _dl_start` |
| Other | 1 | `lp_lean_x2dgtk_LeanGtk_MaxLen_cap ← lp_lean_x2dgtk_LeanGtk_Constraints_constrain ← lp_lean_x2dgtk_LeanGtk_Constraints_constrain ← lp_lean_x2dgtk_LeanGtk_Box_constrain ← lp_lean_x2dgtk_LeanGtk_LayoutPlan_checked___lam__0___boxed` |
| Other | 1 | `lean_apply_2 ← lp_lean_x2dgtk_LeanGtk_LayoutBatch_step ← lp_lean_x2dgtk_List_foldl___at___00LeanGtk_LayoutRule_prepare_spec__2 ← lp_lean_x2dgtk_LeanGtk_LayoutRule_prepare___lam__0 ← lp_lean_x2dgtk_LeanGtk_LayoutBatch_step` |
| Other | 1 | `mi_free ← lean_dec_ref_cold ← lean_string_mk ← lp_lean_x2dgtk___private_LeanGtk_Text_Fast_Segments_0__LeanGtk_LineBreak_collect___at___00LeanGtk_ShapedRun_segments_spec__1___redArg ← lp_lean_x2dgtk_LeanGtk_ShapedRun_segments` |
| Wait | 65 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |
| Wait | 65 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |

## placement fast

`gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args .lake/session-probe placement fast 2000000`

13 stops, 37 thread observations, 24 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 13 | 12 | 1 | `__syscall_cancel_arch` (12) |
| 2 | 12 | 12 | 0 | `__syscall_cancel_arch` (12) |
| 3 | 12 | 0 | 12 | `lp_lean_x2dgtk_LeanGtk_LayoutSession_instDecidableEqRequest_decEq` (7) |

| Inclusive hits outside waits | Function |
|---:|---|
| 12 | `_lean_main` |
| 12 | `l_Placement_time` |
| 12 | `l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Placement_time_spec__0___redArg` |
| 12 | `lean::lthread::imp::_main(void*)` |
| 12 | `start_thread` |
| 12 | `std::__1::__function::__func<lean_run_main::$_0, void ()>::operator()[abi:nqe230101]()` |
| 12 | `thread_start` |
| 10 | `lp_lean_x2dgtk_LeanGtk_LayoutSession_Session_resize___redArg` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 7 | `lp_lean_x2dgtk_LeanGtk_LayoutSession_instDecidableEqRequest_decEq ← lp_lean_x2dgtk_LeanGtk_LayoutSession_Session_resize___redArg ← l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Placement_time_spec__0___redArg ← l_Placement_time ← _lean_main` |
| Other | 2 | `l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Placement_time_spec__0___redArg ← l_Placement_time ← _lean_main ← std::__1::__function::__func<lean_run_main::$_0, void ()>::operator()[abi:nqe230101]() ← lean::lthread::imp::_main(void*)` |
| Other | 1 | `__GI__dl_debug_state ← dl_main ← _dl_sysdep_start ← _dl_start_final ← _dl_start` |
| Other | 1 | `lp_lean_x2dgtk_LeanGtk_LayoutSession_Session_resize___redArg ← l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Placement_time_spec__0___redArg ← l_Placement_time ← _lean_main ← std::__1::__function::__func<lean_run_main::$_0, void ()>::operator()[abi:nqe230101]()` |
| Other | 1 | `lean_free_object ← lean_apply_2 ← lp_lean_x2dgtk_LeanGtk_instDecidableEqGPoint_decEq___redArg ← lp_lean_x2dgtk_LeanGtk_LayoutSession_instDecidableEqRequest_decEq ← lp_lean_x2dgtk_LeanGtk_LayoutSession_Session_resize___redArg` |
| Other | 1 | `mi_free ← lean_apply_2 ← lp_lean_x2dgtk_LeanGtk_instDecidableEqGPoint_decEq___redArg ← lp_lean_x2dgtk_LeanGtk_LayoutSession_instDecidableEqRequest_decEq ← lp_lean_x2dgtk_LeanGtk_LayoutSession_Session_resize___redArg` |
| Wait | 12 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |
| Wait | 12 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |

## snapshot ref

`gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args .lake/session-probe snapshot ref 120`

73 stops, 217 thread observations, 144 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 73 | 72 | 1 | `__syscall_cancel_arch` (72) |
| 2 | 72 | 72 | 0 | `__syscall_cancel_arch` (72) |
| 3 | 72 | 0 | 72 | `__GI___libc_free` (9) |

| Inclusive hits outside waits | Function |
|---:|---|
| 72 | `_lean_main` |
| 72 | `lean::lthread::imp::_main(void*)` |
| 72 | `lp_lean_x2dgtk_LeanGtk_Snapshot_buildWith___redArg` |
| 72 | `lp_lean_x2dgtk_Tests_Tree_UpdateSession_probe` |
| 72 | `lp_lean_x2dgtk___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Tests_Tree_UpdateSession_0__Tests_Tree_UpdateSession_exercise_spec__0` |
| 72 | `lp_lean_x2dgtk___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Tests_Tree_UpdateSession_0__Tests_Tree_UpdateSession_exercise_spec__1___redArg` |
| 72 | `lp_lean_x2dgtk___private_Tests_Tree_UpdateSession_0__Tests_Tree_UpdateSession_exercise` |
| 72 | `start_thread` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 5 | `__GI___libc_free ← lean::mpz::~mpz() ← lean::mpz::mpz(unsigned long) ← lean_nat_gcd ← l_Rat_mul` |
| Other | 4 | `__gmpn_gcd_11 ← __gmpn_gcd_1 ← __gmpz_gcd ← lean_nat_gcd ← l_Rat_mul` |
| Other | 3 | `malloc@plt ← __gmp_default_allocate ← __gmpz_init_set_ui ← lean::mpz::mpz(unsigned long) ← lean_nat_gcd` |
| Other | 2 | `__gmpz_clear ← lean::mpz::~mpz() ← lean_nat_gcd ← l_Rat_sub ← lp_lean_x2dgtk_LeanGtk_elevate` |
| Other | 2 | `_int_free_check ← _int_free ← __GI___libc_free ← lean::mpz::~mpz() ← lean::mpz::mpz(unsigned long)` |
| Other | 2 | `__gmpz_realloc ← __gmpz_add ← lean::mpz::mpz(unsigned long) ← lean_nat_gcd ← l_Rat_mul` |
| Other | 2 | `__gmpz_init_set_ui ← lean::mpz::mpz(unsigned long) ← lean_nat_gcd ← l_Rat_mul ← lp_lean_x2dgtk_LeanGtk_Aff_apply` |
| Other | 2 | `tcache_free ← _int_free ← __GI___libc_free ← lean::mpz::~mpz() ← lean::mpz::mpz(unsigned long)` |
| Wait | 72 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |
| Wait | 72 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |

## snapshot fast

`gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args .lake/session-probe snapshot fast 400`

51 stops, 151 thread observations, 100 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 51 | 50 | 1 | `__syscall_cancel_arch` (50) |
| 2 | 50 | 50 | 0 | `__syscall_cancel_arch` (50) |
| 3 | 50 | 0 | 50 | `__GI___libc_free` (7) |

| Inclusive hits outside waits | Function |
|---:|---|
| 49 | `_lean_main` |
| 49 | `lean::lthread::imp::_main(void*)` |
| 49 | `lp_lean_x2dgtk_LeanGtk_Snapshot_Incremental_draw___redArg` |
| 49 | `lp_lean_x2dgtk_LeanGtk_Snapshot_Incremental_step___at___00__private_Tests_Tree_UpdateSession_0__Tests_Tree_UpdateSession_updates_spec__0___redArg` |
| 49 | `lp_lean_x2dgtk_Tests_Tree_UpdateSession_probe` |
| 49 | `lp_lean_x2dgtk___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Tests_Tree_UpdateSession_0__Tests_Tree_UpdateSession_exercise_spec__0` |
| 49 | `lp_lean_x2dgtk___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Tests_Tree_UpdateSession_0__Tests_Tree_UpdateSession_exercise_spec__1___redArg` |
| 49 | `lp_lean_x2dgtk___private_LeanGtk_Tree_Fast_Update_0__LeanGtk_UpdateSession_finish___redArg` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 3 | `tcache_available ← tcache_try_malloc ← __GI___libc_malloc ← __gmp_default_allocate ← __gmpz_init_set_ui` |
| Other | 3 | `tcache_free ← _int_free ← __GI___libc_free ← lean::mpz::~mpz() ← lean_nat_gcd` |
| Other | 2 | `__GI___libc_free ← lean::mpz::~mpz() ← lean_nat_gcd ← l_Rat_add ← lp_lean_x2dgtk_LeanGtk_Aff_apply` |
| Other | 2 | `__gmpn_gcd_11 ← __gmpn_gcd_1 ← __gmpz_gcd ← lean_nat_gcd ← l_Rat_mul` |
| Other | 2 | `__gmpz_init_set_ui ← lean::mpz::mpz(unsigned long) ← lean_nat_gcd ← l_Rat_mul ← lp_lean_x2dgtk_LeanGtk_Aff_apply` |
| Other | 2 | `__GI___libc_free ← lean::mpz::~mpz() ← lean::mpz::mpz(unsigned long) ← lean_nat_gcd ← l_Rat_mul` |
| Other | 2 | `__GI___libc_realloc ← __gmp_default_reallocate ← __gmpz_realloc ← __gmpz_add ← lean::mpz::mpz(unsigned long)` |
| Other | 2 | `__GI___libc_free ← lean::mpz::~mpz() ← lean_nat_gcd ← l_Rat_mul ← lp_lean_x2dgtk_LeanGtk_Aff_apply` |
| Wait | 50 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |
| Wait | 50 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |

## motion ref

`gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args .lake/session-probe motion ref 4500`

83 stops, 247 thread observations, 242 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 83 | 82 | 1 | `__syscall_cancel_arch` (82) |
| 2 | 82 | 82 | 0 | `__syscall_cancel_arch` (82) |
| 3 | 82 | 78 | 4 | `mi_free` (13) |

| Inclusive hits outside waits | Function |
|---:|---|
| 4 | `lean_dec_ref_cold` |
| 3 | `l_Option_instDecidableEq___redArg` |
| 1 | `__GI__dl_debug_state` |
| 1 | `_dl_start` |
| 1 | `_dl_start_final` |
| 1 | `_dl_sysdep_start` |
| 1 | `_start` |
| 1 | `dl_main` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 3 | `lean_dec_ref_cold ← l_Option_instDecidableEq___redArg` |
| Other | 1 | `__GI__dl_debug_state ← dl_main ← _dl_sysdep_start ← _dl_start_final ← _dl_start` |
| Other | 1 | `lean_dec_ref_cold ← lp_lean_x2dgtk_LeanGtk_Runtime_Input_stepAccessible___redArg ← l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Motion_time_spec__2___redArg ← l_Motion_time ← _lean_main` |
| Wait | 82 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |
| Wait | 82 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |
| Wait | 2 | `lp_lean_x2dgtk_LeanGtk_instDecidableEqIdPart___boxed ← l_instDecidableEqList___redArg ← lp_lean_x2dgtk_LeanGtk_instDecidableEqNodeId_decEq ← lp_lean_x2dgtk_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00LeanGtk_Lifecycle_event_spec__0_spec__0___redArg ← lp_lean_x2dgtk_LeanGtk_Lifecycle_birth___redArg` |
| Wait | 2 | `lean_apply_1 ← lp_lean_x2dgtk___private_LeanGtk_Event_Dispatch_0__LeanGtk_EventDispatch_visit___redArg ← lp_lean_x2dgtk___private_LeanGtk_App_Route_0__LeanGtk_Route_notify___redArg ← lp_lean_x2dgtk___private_LeanGtk_App_Route_0__LeanGtk_Route_delivery___redArg ← lp_lean_x2dgtk_List_foldl___at___00__private_LeanGtk_App_Route_0__LeanGtk_Route_dispatch_spec__0___redArg` |
| Wait | 2 | `lean_dec_ref_cold ← l_List_beq___redArg ← lp_lean_x2dgtk_LeanGtk_instDecidableEqNodeId_decEq ← lp_lean_x2dgtk_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00LeanGtk_Lifecycle_event_spec__0_spec__0___redArg ← lp_lean_x2dgtk_LeanGtk_Lifecycle_birth___redArg` |
| Wait | 2 | `mi_free ← lean_dec_ref_cold ← lp_lean_x2dgtk_LeanGtk_Lifecycle_instDecidableEqOwner_decEq ← lp_lean_x2dgtk_LeanGtk_Grab_hoverChange___redArg ← lp_lean_x2dgtk___private_LeanGtk_App_Route_0__LeanGtk_Route_hover___redArg` |
| Wait | 2 | `lp_lean_x2dgtk___private_LeanGtk_App_Route_0__LeanGtk_Route_merge___redArg ← lp_lean_x2dgtk___private_LeanGtk_App_Route_0__LeanGtk_Route_pointer___redArg ← lp_lean_x2dgtk___private_LeanGtk_App_Route_0__LeanGtk_Route_deliver___redArg ← lp_lean_x2dgtk_List_foldl___at___00LeanGtk_Route_batch_spec__0___redArg ← lp_lean_x2dgtk_LeanGtk_Route_batch___redArg` |
| Wait | 2 | `lean::lean_del_core_other(lean_object*, unsigned char, lean_object*) ← lean_dec_ref_cold ← l_List_decidableBAll___redArg ← l_List_decidableBAll___redArg ← lp_lean_x2dgtk_LeanGtk_Grab_pick___redArg` |

## motion fast

`gdb -nx -q -iex 'set auto-load off' -iex 'set debuginfod enabled off' --interpreter=mi2 --args .lake/session-probe motion fast 45000`

49 stops, 145 thread observations, 133 with wait symbols.

| GDB thread | Observations | Wait | Other | Most frequent leaf |
|---:|---:|---:|---:|---|
| 1 | 49 | 48 | 1 | `__syscall_cancel_arch` (48) |
| 2 | 48 | 48 | 0 | `__syscall_cancel_arch` (48) |
| 3 | 48 | 37 | 11 | `mi_free` (7) |

| Inclusive hits outside waits | Function |
|---:|---|
| 9 | `_lean_main` |
| 9 | `l_Motion_time` |
| 9 | `l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Motion_time_spec__2___redArg` |
| 9 | `lean::lthread::imp::_main(void*)` |
| 9 | `start_thread` |
| 9 | `std::__1::__function::__func<lean_run_main::$_0, void ()>::operator()[abi:nqe230101]()` |
| 9 | `thread_start` |
| 5 | `lean_dec_ref_cold` |

| Group | Hits | Leaf ← callers |
|---|---:|---|
| Other | 1 | `__GI__dl_debug_state ← dl_main ← _dl_sysdep_start ← _dl_start_final ← _dl_start` |
| Other | 1 | `mi_free ← lean_dec_ref_cold ← lp_lean_x2dgtk_LeanGtk_Runtime_Input_stepAccessible___redArg ← l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Motion_time_spec__2___redArg ← l_Motion_time` |
| Other | 1 | `lean_apply_2 ← l_instBEqOfDecidableEq___redArg___lam__0___boxed ← l_List_beq___redArg ← lp_lean_x2dgtk_LeanGtk_A11y_instDecidableEqEntry___boxed ← l_instDecidableEqList___redArg` |
| Other | 1 | `lp_lean_x2dgtk_LeanGtk_instDecidableEqNodeId_decEq ← lp_lean_x2dgtk_LeanGtk_A11y_instDecidableEqTree_decEq ← l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Motion_time_spec__2___redArg ← l_Motion_time ← _lean_main` |
| Other | 1 | `lean::lean_del_core_other(lean_object*, unsigned char, lean_object*) ← lean_dec_ref_cold ← l_Option_instDecidableEq___redArg` |
| Other | 1 | `l_List_lengthTR___redArg ← lean_list_to_array ← lp_lean_x2dgtk_LeanGtk_Runtime_finish___redArg ← lp_lean_x2dgtk_LeanGtk_Runtime_Input_stepAccessible___redArg ← l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Motion_time_spec__2___redArg` |
| Other | 1 | `l_Option_instDecidableEq___redArg ← lp_lean_x2dgtk_LeanGtk_A11y_instDecidableEqEntry_decEq ← lp_lean_x2dgtk_LeanGtk_A11y_instDecidableEqEntry___boxed ← l_instDecidableEqList___redArg ← l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Motion_time_spec__2___redArg` |
| Other | 1 | `lean_dec_ref_cold ← lp_lean_x2dgtk_LeanGtk_Runtime_Input_stepAccessible___redArg ← l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Motion_time_spec__2___redArg ← l_Motion_time ← _lean_main` |
| Wait | 48 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __futex_abstimed_wait_common64 ← __futex_abstimed_wait_common ← __GI___futex_abstimed_wait_cancelable64` |
| Wait | 48 | `__syscall_cancel_arch ← __internal_syscall_cancel ← __syscall_cancel ← __GI_epoll_pwait ← uv.io_poll` |
| Wait | 4 | `mi_free ← lean_dec_ref_cold ← lp_lean_x2dgtk___private_LeanGtk_App_Fast_Input_0__LeanGtk_Runtime_Input_select___redArg ← lp_lean_x2dgtk_LeanGtk_Runtime_Input_stepAccessible___redArg ← l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Motion_time_spec__2___redArg` |
| Wait | 3 | `lp_lean_x2dgtk___private_LeanGtk_Event_Input_0__LeanGtk_RawEvent_point ← lp_lean_x2dgtk_LeanGtk_RawEvent_clamp ← lp_lean_x2dgtk_LeanGtk_Validator_step ← lp_lean_x2dgtk___private_LeanGtk_Event_Validate_0__LeanGtk_Validator_loop ← lp_lean_x2dgtk___private_LeanGtk_App_Fast_Input_0__LeanGtk_Runtime_Input_select___redArg` |
| Wait | 3 | `lean_dec_ref_cold ← lp_lean_x2dgtk___private_LeanGtk_App_Fast_Input_0__LeanGtk_Runtime_Input_select___redArg ← lp_lean_x2dgtk_LeanGtk_Runtime_Input_stepAccessible___redArg ← l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Motion_time_spec__2___redArg ← l_Motion_time` |
| Wait | 2 | `lp_lean_x2dgtk_LeanGtk_RawEvent_clamp ← lp_lean_x2dgtk_LeanGtk_Validator_step ← lp_lean_x2dgtk___private_LeanGtk_Event_Validate_0__LeanGtk_Validator_loop ← lp_lean_x2dgtk___private_LeanGtk_App_Fast_Input_0__LeanGtk_Runtime_Input_select___redArg ← lp_lean_x2dgtk_LeanGtk_Runtime_Input_stepAccessible___redArg` |
| Wait | 2 | `lean_apply_1 ← lp_lean_x2dgtk_LeanGtk_GRect_instDecidableContains___redArg ← lp_lean_x2dgtk_LeanGtk_HitTarget_accepts___redArg ← lp_lean_x2dgtk_List_find_x3f___at___00LeanGtk_hitTest_spec__0___redArg ← lp_lean_x2dgtk_LeanGtk_Grab_pick___redArg` |
| Wait | 1 | `lean::lean_del_core_other(lean_object*, unsigned char, lean_object*) ← lean_dec_ref_cold ← l_List_decidableBAll___redArg ← l_List_decidableBAll___redArg ← lp_lean_x2dgtk_LeanGtk_EventDispatch_run___redArg` |
