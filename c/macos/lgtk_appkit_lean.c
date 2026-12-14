/* Plan.md §3.4, §4.10 B-9. Lean 4.36 declarations for Driver.Mac:

@[extern "lgtk_mac_lean_open"] private opaque openWindow (w h : UInt32) (title : @& String) : IO Unit
@[extern "lgtk_mac_lean_close"] private opaque closeWindow : IO Unit
@[extern "lgtk_mac_lean_next"] private opaque next (ms : UInt32) : IO (Option ByteArray)
@[extern "lgtk_mac_lean_present"] private opaque present (w h : UInt32) (pixels : @& ByteArray) : IO Unit
@[extern "lgtk_mac_lean_readback"] private opaque readback (w h budget : UInt32) : IO ByteArray

The synchronous native calls retain no borrowed Lean storage. Errors carry
the native errno. Only a timed-out event wait returns none. The bytes
remain untrusted until LeanGtk.Mac.Event.decode validates the record. */
#include "lgtk_appkit.h"
#include <lean/lean.h>
#include <errno.h>
#include <string.h>

_Static_assert(sizeof(lgtk_mac_event) == 128, "AppKit event ABI v1");
_Static_assert(offsetof(lgtk_mac_event, text) == 48, "AppKit inline text offset");

static lean_obj_res lgtkMacError(const char *op, int code) {
    return lean_io_result_mk_error(
        lean_mk_io_error_other_error((uint32_t)code, lean_mk_string(op)));
}

static lean_obj_res lgtkMacStatus(const char *op, int code) {
    return code ? lgtkMacError(op, code) : lean_io_result_mk_ok(lean_box(0));
}

LEAN_EXPORT lean_obj_res lgtk_mac_lean_open(uint32_t w, uint32_t h, b_lean_obj_arg title) {
    size_t n = lean_string_size(title) - 1; /* Exclude only the final terminator. */
    if (!lgtk_mac_frame_size(w, h) || n > LGTK_MAC_TITLE_BYTES)
        return lgtkMacError("AppKit window dimensions or title", EINVAL);
    return lgtkMacStatus("AppKit open",
        lgtk_mac_open(w, h, (const uint8_t *)lean_string_cstr(title), n));
}

LEAN_EXPORT lean_obj_res lgtk_mac_lean_close(void) {
    return lgtkMacStatus("AppKit close", lgtk_mac_close());
}

LEAN_EXPORT lean_obj_res lgtk_mac_lean_next(uint32_t ms) {
    lgtk_mac_event event = {0};
    int code = lgtk_mac_next(&event, ms);
    if (code == EAGAIN) return lean_io_result_mk_ok(lean_box(0));
    if (code) return lgtkMacError("AppKit next", code);
    lean_object *bytes = lean_alloc_sarray(1, sizeof(event), sizeof(event));
    memcpy(lean_sarray_cptr(bytes), &event, sizeof(event));
    lean_object *some = lean_alloc_ctor(1, 1, 0);
    lean_ctor_set(some, 0, bytes);
    return lean_io_result_mk_ok(some);
}

LEAN_EXPORT lean_obj_res lgtk_mac_lean_present(uint32_t w, uint32_t h, b_lean_obj_arg pixels) {
    size_t n = lgtk_mac_frame_size(w, h);
    if (!n || n != lean_sarray_size(pixels))
        return lgtkMacError("AppKit frame dimensions or length", EINVAL);
    return lgtkMacStatus("AppKit present", lgtk_mac_present(w, h, lean_sarray_cptr(pixels), n));
}

LEAN_EXPORT lean_obj_res lgtk_mac_lean_readback(uint32_t w, uint32_t h, uint32_t budget) {
    size_t n = lgtk_mac_frame_size(w, h);
    if (!n) return lgtkMacError("AppKit readback dimensions", EINVAL);
    if (n > budget) return lgtkMacError("AppKit readback budget", EFBIG);
    lean_object *bytes = lean_alloc_sarray(1, 0, n);
    int code = lgtk_mac_readback(w, h, lean_sarray_cptr(bytes), n);
    if (code) {
        lean_dec(bytes);
        return lgtkMacError("AppKit readback", code);
    }
    lean_sarray_set_size(bytes, n);
    return lean_io_result_mk_ok(bytes);
}
