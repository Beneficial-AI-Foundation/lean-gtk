/* Plan.md §3.4, §4.15. Lean 4.36 declarations: LeanGtk/Driver/WinAudio.lean.

   A stream is a cell that owns one stream of lgtk_wasapi.h. The driver makes all calls for it
   inside one mutex. Close empties the cell first, so a second close does nothing and every other
   call is refused. The finalizer closes what was not closed; it is only a fallback. A bell is an
   event that wakes one waiting thread. No Lean object is retained, and the stream's own thread never
   gets here. The status stays untrusted: LeanGtk.Audio.Mac.Report.decode reads it.

   Without LGTK_WIN_NATIVE the functions of a stream refuse, as in lgtk_win_lean.c, but on Windows
   the bell still works: the session then goes on in silence. */
#include <lean/lean.h>

#ifdef LGTK_WIN_NATIVE
#define WIN32_LEAN_AND_MEAN
#include <windows.h>
#include <errno.h>
#include <stdlib.h>
#include <string.h>
#include "lgtk_wasapi.h"
#elif defined _WIN32
/* Lean's own clang has no Windows headers. */
typedef void *HANDLE, *PVOID;
typedef int BOOL;
typedef struct { void *p; } INIT_ONCE, *PINIT_ONCE;
#define CALLBACK __stdcall
__declspec(dllimport) HANDLE __stdcall CreateEventW(void *, BOOL, BOOL, const void *);
__declspec(dllimport) BOOL __stdcall SetEvent(HANDLE);
__declspec(dllimport) BOOL __stdcall CloseHandle(HANDLE);
__declspec(dllimport) uint32_t __stdcall WaitForSingleObject(HANDLE, uint32_t);
typedef union { int64_t QuadPart; } LARGE_INTEGER;
__declspec(dllimport) BOOL __stdcall QueryPerformanceCounter(LARGE_INTEGER *);
__declspec(dllimport) BOOL __stdcall QueryPerformanceFrequency(LARGE_INTEGER *);
__declspec(dllimport) BOOL __stdcall InitOnceExecuteOnce(PINIT_ONCE,
    BOOL (__stdcall *)(PINIT_ONCE, PVOID, PVOID *), PVOID, PVOID *);
#endif

#ifdef _WIN32
static lean_obj_res failed(lean_obj_arg what, int code) {
    return lean_io_result_mk_error(lean_mk_io_error_other_error((uint32_t)code, what));
}

static lean_obj_res failure(const char *what, int code) { return failed(lean_mk_string(what), code); }

static lean_obj_res done(const char *what, int code) {
    return code ? failure(what, code) : lean_io_result_mk_ok(lean_box(0));
}

/* NULL if it is of another class. */
static void *held(b_lean_obj_arg o, lean_external_class *class) {
    if (lean_is_scalar(o) || !lean_is_external(o) || lean_get_external_class(o) != class) return NULL;
    return lean_get_external_data(o);
}

static void visit(void *data, b_lean_obj_arg f) { (void)data; (void)f; }
#endif

#ifdef LGTK_WIN_NATIVE
typedef struct { lgtk_wasapi *stream; } cell;

static int release(cell *c) {
    lgtk_wasapi *a = c->stream;
    c->stream = NULL;
    return a ? lgtk_wasapi_close(a) : 0;
}

static void finalize_cell(void *data) { (void)release(data); free(data); }
static lean_external_class *cells;
static INIT_ONCE once = INIT_ONCE_STATIC_INIT;
static BOOL CALLBACK register_classes(PINIT_ONCE o, PVOID p, PVOID *c) {
    (void)o; (void)p; (void)c;
    cells = lean_register_external_class(finalize_cell, visit);
    return TRUE;
}

static lean_obj_res refused(const char *what, int32_t detail, int code) {
    if ((uint32_t)detail == 0x80070490u) return failure("no sound device", code);
    char digits[] = ": HRESULT 0x00000000";
    for (int i = 0; i < 8; ++i) digits[12 + i] = "0123456789ABCDEF"[(uint32_t)detail >> (28 - 4 * i) & 15];
    lean_object *number = lean_mk_string(digits), *text = lean_string_append(lean_mk_string(what), number);
    lean_dec(number); /* Only borrowed. */
    return failed(text, code);
}

static lgtk_wasapi *stream(b_lean_obj_arg q) {
    cell *c = cells ? held(q, cells) : NULL;
    return c ? c->stream : NULL;
}

LEAN_EXPORT lean_obj_res lgtk_wasapi_lean_open(uint32_t rate, uint32_t channels, uint32_t bits,
                                               uint32_t ring, uint32_t period) {
    int32_t detail = 0;
    InitOnceExecuteOnce(&once, register_classes, NULL, NULL);
    cell *c = calloc(1, sizeof *c);
    if (!c) return failure("sound stream cell", ENOMEM);
    int code = lgtk_wasapi_open(&c->stream, rate, channels, bits, ring, period, &detail);
    if (code) {
        free(c);
        return detail ? refused("sound stream open", detail, code) : failure("sound stream open", code);
    }
    return lean_io_result_mk_ok(lean_alloc_external(cells, c));
}

LEAN_EXPORT lean_obj_res lgtk_wasapi_lean_write(b_lean_obj_arg q, b_lean_obj_arg data) {
    uint32_t accepted = 0;
    int code = lgtk_wasapi_write(stream(q), lean_sarray_cptr(data), lean_sarray_size(data), &accepted);
    if (code) return failure("sound stream write", code);
    return lean_io_result_mk_ok(lean_box_uint32(accepted));
}

LEAN_EXPORT lean_obj_res lgtk_wasapi_lean_status(b_lean_obj_arg q) {
    lgtk_wasapi_status_t status;
    int code = lgtk_wasapi_status(stream(q), &status);
    if (code) return failure("sound stream status", code);
    lean_object *bytes = lean_alloc_sarray(1, sizeof status, sizeof status);
    memcpy(lean_sarray_cptr(bytes), &status, sizeof status);
    return lean_io_result_mk_ok(bytes);
}

/* The HRESULT of a refused pause or flush is in the status. */
static lean_obj_res later(const char *what, lgtk_wasapi *a, int code) {
    lgtk_wasapi_status_t status;
    if (code == EIO && !lgtk_wasapi_status(a, &status)) return refused(what, status.error, code);
    return done(what, code);
}

LEAN_EXPORT lean_obj_res lgtk_wasapi_lean_pause(b_lean_obj_arg q, uint8_t paused) {
    lgtk_wasapi *a = stream(q);
    return later(paused ? "sound stream pause" : "sound stream resume", a, lgtk_wasapi_pause(a, paused));
}

LEAN_EXPORT lean_obj_res lgtk_wasapi_lean_flush(b_lean_obj_arg q) {
    lgtk_wasapi *a = stream(q);
    return later("sound stream flush", a, lgtk_wasapi_flush(a));
}

LEAN_EXPORT lean_obj_res lgtk_wasapi_lean_close(b_lean_obj_arg q) {
    cell *c = cells ? held(q, cells) : NULL;
    return done("sound stream close", c ? release(c) : EINVAL);
}

#else

static lean_obj_res refuse(void) {
    return lean_io_result_mk_error(lean_mk_io_error_unsupported_operation(0, lean_mk_string(
        "sound on Windows needs a build with MSYS2 CLANG64 (docs/windows.md)")));
}

LEAN_EXPORT lean_obj_res lgtk_wasapi_lean_open(uint32_t rate, uint32_t channels, uint32_t bits,
                                               uint32_t ring, uint32_t period) {
    (void)rate; (void)channels; (void)bits; (void)ring; (void)period;
    return refuse();
}
LEAN_EXPORT lean_obj_res lgtk_wasapi_lean_write(b_lean_obj_arg q, b_lean_obj_arg data) {
    (void)q; (void)data;
    return refuse();
}
LEAN_EXPORT lean_obj_res lgtk_wasapi_lean_status(b_lean_obj_arg q) { (void)q; return refuse(); }
LEAN_EXPORT lean_obj_res lgtk_wasapi_lean_pause(b_lean_obj_arg q, uint8_t paused) {
    (void)q; (void)paused;
    return refuse();
}
LEAN_EXPORT lean_obj_res lgtk_wasapi_lean_flush(b_lean_obj_arg q) { (void)q; return refuse(); }
LEAN_EXPORT lean_obj_res lgtk_wasapi_lean_close(b_lean_obj_arg q) { (void)q; return refuse(); }
#endif

#ifdef _WIN32
static lean_external_class *bells;
static INIT_ONCE bell_once;
static void finalize_bell(void *data) { CloseHandle(data); }
static BOOL CALLBACK register_bells(PINIT_ONCE o, PVOID p, PVOID *c) {
    (void)o; (void)p; (void)c;
    bells = lean_register_external_class(finalize_bell, visit);
    return 1;
}

LEAN_EXPORT lean_obj_res lgtk_wasapi_lean_bell(void) {
    InitOnceExecuteOnce(&bell_once, register_bells, NULL, NULL);
    HANDLE event = CreateEventW(NULL, 0, 0, NULL);
    return event ? lean_io_result_mk_ok(lean_alloc_external(bells, event)) : failure("bell", 12);
}

LEAN_EXPORT lean_obj_res lgtk_wasapi_lean_ring(b_lean_obj_arg bell) {
    HANDLE event = bells ? held(bell, bells) : NULL;
    return done("bell ring", event && SetEvent(event) ? 0 : 22);
}

/* So many milliseconds or until the bell rings; UINT32_MAX has no end. Windows counts a timeout in ticks of
   its timer, so a wait can end a little early. Then the rest is waited for. */
LEAN_EXPORT lean_obj_res lgtk_wasapi_lean_wait(b_lean_obj_arg bell, uint32_t ms) {
    HANDLE event = bells ? held(bell, bells) : NULL;
    LARGE_INTEGER second, now;
    if (!event) return done("bell wait", 22);
    QueryPerformanceFrequency(&second);
    QueryPerformanceCounter(&now);
    const int64_t end = now.QuadPart + ((int64_t)ms * second.QuadPart + 999) / 1000;
    for (;;) {
        uint32_t status = WaitForSingleObject(event, ms);
        if (status != 0x102) return done("bell wait", status != 0xffffffffu ? 0 : 22); /* WAIT_TIMEOUT */
        QueryPerformanceCounter(&now);
        if (now.QuadPart >= end) return done("bell wait", 0);
        ms = (uint32_t)(((end - now.QuadPart) * 1000 + second.QuadPart - 1) / second.QuadPart);
    }
}
#else
LEAN_EXPORT lean_obj_res lgtk_wasapi_lean_bell(void) { return refuse(); }
LEAN_EXPORT lean_obj_res lgtk_wasapi_lean_ring(b_lean_obj_arg bell) { (void)bell; return refuse(); }
LEAN_EXPORT lean_obj_res lgtk_wasapi_lean_wait(b_lean_obj_arg bell, uint32_t ms) {
    (void)bell; (void)ms;
    return refuse();
}
#endif
