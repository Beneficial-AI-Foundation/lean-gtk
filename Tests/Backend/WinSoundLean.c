/* docs/windows.md (22.10). c/win/lgtk_wasapi_lean.c with Lean's real runtime, run twice by
   scripts/test-win-sound.sh: with LGTK_WIN_NATIVE over the real shim and the stand-in device of
   WinSound.c, and without, where every stream is refused. The bell works in both. */
#ifdef LGTK_WIN_NATIVE
#define main shim_test
#include "WinSound.c"
#undef main
#endif
#include <lean/lean.h>
#ifndef LGTK_WIN_NATIVE /* Lean's own clang: no C library headers */
extern int puts(const char *);
extern _Noreturn void exit(int);
typedef union { int64_t QuadPart; } LARGE_INTEGER;
__declspec(dllimport) int __stdcall QueryPerformanceCounter(LARGE_INTEGER *);
__declspec(dllimport) int __stdcall QueryPerformanceFrequency(LARGE_INTEGER *);
#define CHECK(x) do { if (!(x)) { puts("win-sound-lean: " #x); exit(1); } } while (0)
#endif

extern void lean_initialize_runtime_module(void);
extern lean_obj_res lgtk_wasapi_lean_open(uint32_t, uint32_t, uint32_t, uint32_t, uint32_t);
extern lean_obj_res lgtk_wasapi_lean_write(b_lean_obj_arg, b_lean_obj_arg);
extern lean_obj_res lgtk_wasapi_lean_status(b_lean_obj_arg);
extern lean_obj_res lgtk_wasapi_lean_pause(b_lean_obj_arg, uint8_t);
extern lean_obj_res lgtk_wasapi_lean_flush(b_lean_obj_arg);
extern lean_obj_res lgtk_wasapi_lean_close(b_lean_obj_arg);
extern lean_obj_res lgtk_wasapi_lean_bell(void);
extern lean_obj_res lgtk_wasapi_lean_ring(b_lean_obj_arg);
extern lean_obj_res lgtk_wasapi_lean_wait(b_lean_obj_arg, uint32_t);

static int ok(lean_obj_arg r) {
    int yes = lean_io_result_is_ok(r);
    lean_dec(r);
    return yes;
}

static lean_object *value(lean_obj_arg r) {
    CHECK(lean_io_result_is_ok(r));
    lean_object *v = lean_io_result_get_value(r);
    lean_inc(v);
    lean_dec(r);
    return v;
}

static void bells(lean_object *data) {
    CHECK(!ok(lgtk_wasapi_lean_ring(lean_box(0))) && !ok(lgtk_wasapi_lean_wait(data, 0)));
    lean_object *b = value(lgtk_wasapi_lean_bell());
    CHECK(!ok(lgtk_wasapi_lean_ring(lean_box(0))) && !ok(lgtk_wasapi_lean_wait(data, 0)));
    /* No wait ends early, whatever its place between two ticks of the timer. */
    LARGE_INTEGER second, start, end;
    QueryPerformanceFrequency(&second);
    for (uint32_t i = 0; i < 60; ++i) {
        const uint32_t ms = i % 4;
        QueryPerformanceCounter(&start);
        CHECK(ok(lgtk_wasapi_lean_wait(b, ms)));
        QueryPerformanceCounter(&end);
        CHECK((end.QuadPart - start.QuadPart) * 1000 >= (int64_t)ms * second.QuadPart);
    }
    CHECK(ok(lgtk_wasapi_lean_ring(b)) && ok(lgtk_wasapi_lean_ring(b)));
    CHECK(ok(lgtk_wasapi_lean_wait(b, UINT32_MAX))); /* returns, for it was rung */
    CHECK(!ok(lgtk_wasapi_lean_write(b, data)));      /* a bell is not a stream */
    lean_dec(b);
}

#ifdef LGTK_WIN_NATIVE
/* The errno of a refusal whose text contains `text`; 0 for a success. */
static int code(lean_obj_arg r, const char *text) {
    int n = 0;
    if (!lean_io_result_is_ok(r)) {
        lean_object *e = lean_io_result_get_error(r);
        n = (int)lean_ctor_get_uint32(e, sizeof(void *));
        CHECK(!text || strstr(lean_string_cstr(lean_ctor_get(e, 0)), text));
    }
    lean_dec(r);
    return n;
}

static void streams(lean_object *data, lean_object *odd) {
    lean_object *wrong[] = {lean_box(0), data};
    for (int pass = 0; pass < 2; pass++) {
        for (int i = 0; i < 2; i++) {
            CHECK(code(lgtk_wasapi_lean_write(wrong[i], data), NULL) == EINVAL);
            CHECK(code(lgtk_wasapi_lean_status(wrong[i]), NULL) == EINVAL);
            CHECK(code(lgtk_wasapi_lean_pause(wrong[i], 1), NULL) == EINVAL);
            CHECK(code(lgtk_wasapi_lean_flush(wrong[i]), NULL) == EINVAL);
            CHECK(code(lgtk_wasapi_lean_close(wrong[i]), NULL) == EINVAL);
        }
        lean_dec(value(lgtk_wasapi_lean_open(8000, 2, 16, 32, 8))); /* the finalizer closes */
        CHECK(!fake.alive);
    }
    CHECK(code(lgtk_wasapi_lean_open(0, 2, 16, 32, 8), "sound stream open") == EINVAL);
    fake.fail[ENDPOINT] = HRESULT_FROM_WIN32(ERROR_NOT_FOUND);
    CHECK(code(lgtk_wasapi_lean_open(8000, 2, 16, 32, 8), "no sound device") == EIO && !fake.alive);
    fake.fail[INITIALIZE] = AUDCLNT_E_UNSUPPORTED_FORMAT;
    CHECK(code(lgtk_wasapi_lean_open(8000, 2, 16, 32, 8), "open: HRESULT 0x88890008") == EIO && !fake.alive);

    lean_object *q = value(lgtk_wasapi_lean_open(8000, 2, 16, 32, 8));
    lean_object *n = value(lgtk_wasapi_lean_write(q, data));
    CHECK(lean_unbox_uint32(n) == 32);
    lean_dec(n);
    CHECK(code(lgtk_wasapi_lean_write(q, odd), NULL) == EINVAL);
    lean_object *bytes = value(lgtk_wasapi_lean_status(q));
    lgtk_wasapi_status_t s;
    CHECK(lean_sarray_size(bytes) == sizeof s);
    memcpy(&s, lean_sarray_cptr(bytes), sizeof s);
    lean_dec(bytes);
    CHECK(s.version == LGTK_WASAPI_ABI && s.capacity == 32 && s.written == 32 && !s.error);
    CHECK(ok(lgtk_wasapi_lean_pause(q, 1)) && ok(lgtk_wasapi_lean_pause(q, 0)));
    CHECK(ok(lgtk_wasapi_lean_flush(q)));
    fake.fail[STOP] = E_FAIL;
    CHECK(code(lgtk_wasapi_lean_pause(q, 1), "pause: HRESULT 0x80004005") == EIO);
    CHECK(code(lgtk_wasapi_lean_flush(q), "flush: HRESULT 0x80004005") == EIO);
    CHECK(ok(lgtk_wasapi_lean_close(q)) && !fake.alive && ok(lgtk_wasapi_lean_close(q))); /* twice is once */
    CHECK(code(lgtk_wasapi_lean_write(q, data), NULL) == EINVAL);
    CHECK(code(lgtk_wasapi_lean_status(q), NULL) == EINVAL);
    lean_dec(q);
}
#else
static void streams(lean_object *data, lean_object *odd) {
    CHECK(!ok(lgtk_wasapi_lean_open(8000, 2, 16, 32, 8)) && !ok(lgtk_wasapi_lean_write(data, odd)));
    CHECK(!ok(lgtk_wasapi_lean_status(data)) && !ok(lgtk_wasapi_lean_pause(data, 1)));
    CHECK(!ok(lgtk_wasapi_lean_flush(data)) && !ok(lgtk_wasapi_lean_close(data)));
}
#endif

int main(void) {
    lean_initialize_runtime_module();
#ifdef LGTK_WIN_NATIVE
    InitializeCriticalSection(&fake.lock);
#endif
    lean_object *data = lean_alloc_sarray(1, 160, 160), *odd = lean_alloc_sarray(1, 3, 3);
    for (int i = 0; i < 160; ++i) lean_sarray_cptr(data)[i] = 7;
    for (int i = 0; i < 3; ++i) lean_sarray_cptr(odd)[i] = 7;
    bells(data);
    streams(data, odd);
    lean_dec(data);
    lean_dec(odd);
#ifdef LGTK_WIN_NATIVE
    puts("win-sound-lean: ok, on the stand-in device");
#else
    puts("win-sound-lean: ok, streams refused, bells work");
#endif
    return 0;
}
