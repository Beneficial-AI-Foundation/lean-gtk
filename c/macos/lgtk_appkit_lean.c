/* Plan.md §3.4, §4.10 B-9. Lean 4.36 declarations for Driver.Mac:

@[extern "lgtk_mac_lean_open"] private opaque openWindow (w h : UInt32) (title : @& String) (about : Bool) : IO Unit
@[extern "lgtk_mac_lean_close"] private opaque closeWindow : IO Unit
@[extern "lgtk_mac_lean_configure"] private opaque configure (title : @& String) (minW minH maxW maxH : UInt32) : IO Unit
@[extern "lgtk_mac_lean_next"] private opaque next (ms : UInt32) : IO (Option ByteArray)
@[extern "lgtk_mac_lean_wake"] private opaque wakeWindow : IO Unit
@[extern "lgtk_mac_lean_present"] private opaque present (w h : UInt32) (pixels : @& ByteArray) : IO Unit
@[extern "lgtk_mac_lean_readback"] private opaque readback (w h budget : UInt32) : IO ByteArray
@[extern "lgtk_mac_lean_surface_busy"] private opaque surfacesInUse : IO UInt32
@[extern "lgtk_mac_lean_surface_create"] private opaque createSurface (slot w h : UInt32) : IO UInt32
@[extern "lgtk_mac_lean_surface_write"] private opaque writeSurface (slot row : UInt32) (rows : @& ByteArray) : IO UInt32
@[extern "lgtk_mac_lean_surface_show"] private opaque showSurface (slot : UInt32) : IO UInt32
@[extern "lgtk_mac_lean_surface_clear"] private opaque clearSurfaces : IO Unit
@[extern "lgtk_mac_lean_drag_answer"] private opaque answerDrag (takes : Bool) : IO Unit
@[extern "lgtk_mac_lean_fullscreen"] private opaque askFullScreen (on : Bool) : IO Bool
@[extern "lgtk_mac_lean_ime"] private opaque tellEditor (editor x0 y0 x1 y1 : UInt32) : IO Unit
@[extern "lgtk_mac_lean_pointer"] private opaque setPointer (shape : UInt32) : IO Unit

The synchronous native calls retain no borrowed Lean storage. Errors carry
the native errno. An event wait that timed out or was ended by
lgtk_mac_wake returns none. The bytes
remain untrusted until LeanGtk.Mac.Event.decode validates the record. */
#include "lgtk_appkit.h"
#include <lean/lean.h>
#include <errno.h>
#include <string.h>
#include <stdlib.h>

_Static_assert(sizeof(lgtk_mac_event) == 128, "AppKit event ABI v1");
_Static_assert(offsetof(lgtk_mac_event, editor) == 44, "AppKit editor offset");
_Static_assert(offsetof(lgtk_mac_event, text) == 48, "AppKit inline text offset");
_Static_assert(offsetof(lgtk_mac_event, stamped) == 40 && offsetof(lgtk_mac_event, stamp) == 44, "AppKit time offsets");

static lean_obj_res lgtkMacError(const char *op, int code) {
    return lean_io_result_mk_error(
        lean_mk_io_error_other_error((uint32_t)code, lean_mk_string(op)));
}

static lean_obj_res lgtkMacStatus(const char *op, int code) {
    return code ? lgtkMacError(op, code) : lean_io_result_mk_ok(lean_box(0));
}

LEAN_EXPORT lean_obj_res lgtk_mac_lean_open(uint32_t w, uint32_t h, b_lean_obj_arg title, uint8_t about) {
    size_t n = lean_string_size(title) - 1; /* Exclude only the final terminator. */
    if (!lgtk_mac_frame_size(w, h) || n > LGTK_MAC_TITLE_BYTES)
        return lgtkMacError("AppKit window dimensions or title", EINVAL);
    return lgtkMacStatus("AppKit open",
        lgtk_mac_open(w, h, (const uint8_t *)lean_string_cstr(title), n, about));
}

LEAN_EXPORT lean_obj_res lgtk_mac_lean_close(void) {
    return lgtkMacStatus("AppKit close", lgtk_mac_close());
}

LEAN_EXPORT lean_obj_res lgtk_mac_lean_room(void) {
    uint32_t w = 0, h = 0;
    int code = lgtk_mac_room(&w, &h);
    if (code) return lgtkMacStatus("AppKit screen", code);
    return lean_io_result_mk_ok(lean_box_uint64((uint64_t)w << 32 | h));
}

LEAN_EXPORT lean_obj_res lgtk_mac_lean_configure(b_lean_obj_arg title, uint32_t min_w, uint32_t min_h,
                                                 uint32_t max_w, uint32_t max_h) {
    return lgtkMacStatus("AppKit configure",
        lgtk_mac_configure((const uint8_t *)lean_string_cstr(title), lean_string_size(title) - 1,
                           min_w, min_h, max_w, max_h));
}

LEAN_EXPORT lean_obj_res lgtk_mac_lean_next(uint32_t ms) {
    lgtk_mac_event event = {0};
    uint8_t *action = NULL;
    size_t size = 0;
    int code = lgtk_mac_record(&event, ms, &action, &size);
    if (code == EAGAIN) return lean_io_result_mk_ok(lean_box(0));
    if (code) return lgtkMacError("AppKit next", code);
    if (action && (size < 24 || size > LGTK_TRANSFER_CAP)) {
        free(action);
        return lgtkMacError("AppKit accessibility action or text", EFBIG);
    }
    size_t n = action ? size : sizeof(event);
    lean_object *bytes = lean_alloc_sarray(1, n, n);
    memcpy(lean_sarray_cptr(bytes), action ? (const void *)action : (const void *)&event, n);
    free(action);
    lean_object *some = lean_alloc_ctor(1, 1, 0);
    lean_ctor_set(some, 0, bytes);
    return lean_io_result_mk_ok(some);
}

LEAN_EXPORT lean_obj_res lgtk_mac_lean_wake(void) {
    lgtk_mac_wake();
    return lean_io_result_mk_ok(lean_box(0));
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

/* Lean decides what follows from a failed creation, write or assignment, so
   these return the errno as a value. */
LEAN_EXPORT lean_obj_res lgtk_mac_lean_surface_busy(void) {
    uint32_t mask = 0;
    int code = lgtk_mac_surface_busy(&mask);
    return code ? lgtkMacError("AppKit surfaces", code)
                : lean_io_result_mk_ok(lean_box_uint32(mask));
}

LEAN_EXPORT lean_obj_res lgtk_mac_lean_surface_create(uint32_t slot, uint32_t w, uint32_t h) {
    return lean_io_result_mk_ok(lean_box_uint32((uint32_t)lgtk_mac_surface_create(slot, w, h)));
}

LEAN_EXPORT lean_obj_res lgtk_mac_lean_surface_write(uint32_t slot, uint32_t row, b_lean_obj_arg rows) {
    return lean_io_result_mk_ok(lean_box_uint32((uint32_t)
        lgtk_mac_surface_write(slot, row, lean_sarray_cptr(rows), lean_sarray_size(rows))));
}

LEAN_EXPORT lean_obj_res lgtk_mac_lean_surface_show(uint32_t slot) {
    return lean_io_result_mk_ok(lean_box_uint32((uint32_t)lgtk_mac_surface_show(slot)));
}

LEAN_EXPORT lean_obj_res lgtk_mac_lean_surface_clear(void) {
    return lgtkMacStatus("AppKit surfaces", lgtk_mac_surface_clear());
}

/* Borrow boxed pairs only for the duration of this synchronous call.
   Lean's checked menu has at most 2^20 nodes including groups. */
LEAN_EXPORT lean_obj_res lgtk_mac_lean_service(uint64_t revision, b_lean_obj_arg rows) {
    size_t count = lean_array_size(rows), remaining = 1u << 20;
    if (count > remaining) return lgtkMacError("AppKit groups", EFBIG);
    remaining -= count;
    lgtk_mac_group *groups = count ? calloc(count, sizeof(*groups)) : NULL;
    if (count && !groups) return lgtkMacError("AppKit groups", ENOMEM);
    int error = 0;
    for (size_t j = 0; j < count; ++j) {
        lean_object *group = lean_array_get_core(rows, j);
        lean_object *entries = lean_ctor_get(group, 1);
        size_t n = lean_array_size(entries);
        if (n > remaining) { error = EFBIG; break; }
        remaining -= n;
        lgtk_mac_item *items = n ? calloc(n, sizeof(*items)) : NULL;
        if (n && !items) { error = ENOMEM; break; }
        groups[j] = (lgtk_mac_group){lean_string_cstr(lean_ctor_get(group, 0)), items, n};
        for (size_t k = 0; k < n; ++k) {
            lean_object *row = lean_array_get_core(entries, k);
            lean_object *target = lean_ctor_get(row, 1);
            items[k] = (lgtk_mac_item){lean_string_cstr(lean_ctor_get(row, 0)),
                lean_unbox_uint32(lean_ctor_get(target, 0)), (int)lean_unbox(lean_ctor_get(target, 1))};
        }
    }
    if (!error) error = lgtk_mac_service(revision, groups, count);
    for (size_t j = 0; j < count; ++j) free((void *)groups[j].items);
    free(groups);
    return lgtkMacStatus("AppKit service", error);
}

LEAN_EXPORT lean_obj_res lgtk_mac_lean_now(void) {
    return lean_io_result_mk_ok(lean_uint64_to_nat(lgtk_mac_now()));
}

LEAN_EXPORT lean_obj_res lgtk_mac_lean_transfer(uint32_t op, uint64_t serial, uint64_t expiry,
                                                b_lean_obj_arg data, uint32_t cap) {
    size_t length = lean_sarray_size(data), size = 0;
    uint8_t *out = NULL;
    if (cap > LGTK_TRANSFER_CAP || length > LGTK_TRANSFER_CAP - 32)
        return lgtkMacError("AppKit transfer budget", EFBIG);
    int code = lgtk_mac_transfer(op, serial, expiry, lean_sarray_cptr(data), length, cap, &out, &size);
    if (code || size > cap || (size && !out)) {
        free(out);
        return lgtkMacError("AppKit transfer", code ? code : EPROTO);
    }
    lean_object *bytes = lean_alloc_sarray(1, size, size);
    if (size) memcpy(lean_sarray_cptr(bytes), out, size);
    free(out);
    return lean_io_result_mk_ok(bytes);
}

LEAN_EXPORT lean_obj_res lgtk_mac_lean_drag_answer(uint8_t takes) {
    return lgtkMacStatus("AppKit drag answer", lgtk_mac_drag_answer(takes));
}

/* False if a change is under way already, so that its report comes. */
LEAN_EXPORT lean_obj_res lgtk_mac_lean_fullscreen(uint8_t on) {
    int code = lgtk_mac_fullscreen(on);
    if (code && code != EALREADY) return lgtkMacError("AppKit full screen", code);
    return lean_io_result_mk_ok(lean_box(!code));
}

/* The coordinates are the two's complement of signed numbers. */
LEAN_EXPORT lean_obj_res lgtk_mac_lean_ime(uint32_t editor, uint32_t x0, uint32_t y0, uint32_t x1, uint32_t y1) {
    return lgtkMacStatus("AppKit input method",
        lgtk_mac_ime(editor, (int32_t)x0, (int32_t)y0, (int32_t)x1, (int32_t)y1));
}

LEAN_EXPORT lean_obj_res lgtk_mac_lean_pointer(uint32_t shape) {
    return lgtkMacStatus("AppKit mouse pointer", lgtk_mac_pointer(shape));
}

_Static_assert(sizeof(lgtk_ax_fields) == 56, "LAX1 fixed row");
LEAN_EXPORT lean_obj_res lgtk_mac_lean_ax(uint64_t revision, b_lean_obj_arg rows) {
    size_t count = lean_array_size(rows);
    if (count > (LGTK_TRANSFER_CAP - 16) / 64) return lgtkMacError("AppKit AX rows", EFBIG);
    lgtk_ax_row *items = count ? calloc(count, sizeof(*items)) : NULL;
    if (count && !items) return lgtkMacError("AppKit AX rows", ENOMEM);
    int code = 0;
    for (size_t i = 0; i < count; ++i) {
        lean_object *row = lean_array_get_core(rows, i);
        lean_object *fixed = lean_ctor_get(row, 0), *strings = lean_ctor_get(row, 1);
        if (lean_sarray_size(fixed) != sizeof(items[i].fields)) { code = EINVAL; break; }
        memcpy(&items[i].fields, lean_sarray_cptr(fixed), sizeof(items[i].fields));
        items[i].label = lean_string_cstr(lean_ctor_get(strings, 0));
        items[i].value = lean_string_cstr(lean_ctor_get(strings, 1));
    }
    if (!code) code = lgtk_mac_ax(revision, items, count);
    free(items);
    return lgtkMacStatus("AppKit AX publication", code);
}
