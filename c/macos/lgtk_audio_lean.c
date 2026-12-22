/* Plan.md §3.4, §4.15. Lean 4.36 declarations for Driver.MacAudio:

private opaque Queue : Type
@[extern "lgtk_audio_lean_open"] private opaque openQueue (rate channels bits ring period : UInt32) : IO Queue
@[extern "lgtk_audio_lean_write"] private opaque write (q : @& Queue) (data : @& ByteArray) : IO UInt32
@[extern "lgtk_audio_lean_status"] private opaque status (q : @& Queue) : IO ByteArray
@[extern "lgtk_audio_lean_pause"] private opaque hold (q : @& Queue) (paused : Bool) : IO Unit
@[extern "lgtk_audio_lean_flush"] private opaque flush (q : @& Queue) : IO Unit
@[extern "lgtk_audio_lean_close"] private opaque closeQueue (q : @& Queue) : IO Unit

A Queue is a cell that owns one stream of lgtk_audio.h. The driver makes all
calls for it inside one mutex, which also keeps it alive. Close empties the
cell first, so a second close does nothing and every other call is refused.
The finalizer closes what was not closed; it is only a fallback. No Lean
object is retained, and the callback of AudioToolbox never gets here: this
file runs on Lean's threads only. The status stays untrusted: the bytes of
the struct go to LeanGtk.Audio.Mac.Report.decode. */
#include "lgtk_audio.h"
#include <lean/lean.h>
#include <errno.h>
#include <pthread.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

_Static_assert(sizeof(lgtk_audio_status_t) == 64, "audio status ABI v1");

typedef struct { lgtk_audio *stream; } cell;

static int release(cell *c) {
    lgtk_audio *a = c->stream;
    c->stream = NULL;
    return a ? lgtk_audio_close(a) : 0;
}

static void finalize(void *data) { (void)release(data); free(data); }
static void visit(void *data, b_lean_obj_arg f) { (void)data; (void)f; }
static lean_external_class *cls;
static pthread_once_t once = PTHREAD_ONCE_INIT;
static void register_class(void) { cls = lean_register_external_class(finalize, visit); }

static lean_obj_res failure(const char *what, int code) {
    return lean_io_result_mk_error(
        lean_mk_io_error_other_error((uint32_t)code, lean_mk_string(what)));
}

static lean_obj_res done(const char *what, int code) {
    return code ? failure(what, code) : lean_io_result_mk_ok(lean_box(0));
}

/* "OSStatus -66680", and the four characters if it is a code of that kind. */
static lean_obj_res refused(const char *what, int32_t status, int code) {
    char text[96], tag[5] = {0};
    int letters = 1;
    for (int i = 0; i < 4; i++) {
        tag[i] = (char)((uint32_t)status >> (24 - 8 * i) & 0xff);
        if (tag[i] < 0x20 || tag[i] > 0x7e) letters = 0;
    }
    if (letters) snprintf(text, sizeof text, "%s: OSStatus %d '%s'", what, (int)status, tag);
    else snprintf(text, sizeof text, "%s: OSStatus %d", what, (int)status);
    return failure(text, code);
}

/* NULL if it is no cell or was closed. */
static lgtk_audio *stream(b_lean_obj_arg q) {
    if (lean_is_scalar(q) || !lean_is_external(q) || lean_get_external_class(q) != cls) return NULL;
    return ((cell *)lean_get_external_data(q))->stream;
}

LEAN_EXPORT lean_obj_res lgtk_audio_lean_open(uint32_t rate, uint32_t channels, uint32_t bits,
                                              uint32_t ring, uint32_t period) {
    int32_t detail = 0;
    pthread_once(&once, register_class);
    cell *c = calloc(1, sizeof *c);
    if (!c) return failure("sound queue cell", ENOMEM);
    int code = lgtk_audio_open(&c->stream, rate, channels, bits, ring, period, &detail);
    if (code) {
        free(c);
        return detail ? refused("sound queue open", detail, code) : failure("sound queue open", code);
    }
    return lean_io_result_mk_ok(lean_alloc_external(cls, c));
}

LEAN_EXPORT lean_obj_res lgtk_audio_lean_write(b_lean_obj_arg q, b_lean_obj_arg data) {
    uint32_t accepted = 0;
    int code = lgtk_audio_write(stream(q), lean_sarray_cptr(data), lean_sarray_size(data), &accepted);
    if (code) return failure("sound queue write", code);
    return lean_io_result_mk_ok(lean_box_uint32(accepted));
}

LEAN_EXPORT lean_obj_res lgtk_audio_lean_status(b_lean_obj_arg q) {
    lgtk_audio_status_t status;
    int code = lgtk_audio_status(stream(q), &status);
    if (code) return failure("sound queue status", code);
    lean_object *bytes = lean_alloc_sarray(1, sizeof status, sizeof status);
    memcpy(lean_sarray_cptr(bytes), &status, sizeof status);
    return lean_io_result_mk_ok(bytes);
}

/* The OSStatus of a refused pause or flush is in the status. */
static lean_obj_res later(const char *what, lgtk_audio *a, int code) {
    lgtk_audio_status_t status;
    if (code == EIO && !lgtk_audio_status(a, &status)) return refused(what, status.error, code);
    return done(what, code);
}

LEAN_EXPORT lean_obj_res lgtk_audio_lean_pause(b_lean_obj_arg q, uint8_t paused) {
    lgtk_audio *a = stream(q);
    return later(paused ? "sound queue pause" : "sound queue resume", a, lgtk_audio_pause(a, paused));
}

LEAN_EXPORT lean_obj_res lgtk_audio_lean_flush(b_lean_obj_arg q) {
    lgtk_audio *a = stream(q);
    return later("sound queue flush", a, lgtk_audio_flush(a));
}

LEAN_EXPORT lean_obj_res lgtk_audio_lean_close(b_lean_obj_arg q) {
    if (lean_is_scalar(q) || !lean_is_external(q) || lean_get_external_class(q) != cls)
        return failure("sound queue close", EINVAL);
    return done("sound queue close", release(lean_get_external_data(q)));
}
