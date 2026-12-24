/* Plan.md §3.4, §4.15. The Lean binding c/macos/lgtk_audio_lean.c over the real shim and the
   fake AudioToolbox of MacAudio.c: handles, results, refusals and release. Built by
   scripts/sanitize.sh; with LGTK_FAULTS also the allocations of both (Linux). */
#define main shim_replay
#include "MacAudio.c"
#undef main
#include <lean/lean.h>

extern void lean_initialize_runtime_module(void);
extern lean_obj_res lgtk_audio_lean_open(uint32_t, uint32_t, uint32_t, uint32_t, uint32_t);
extern lean_obj_res lgtk_audio_lean_write(b_lean_obj_arg, b_lean_obj_arg);
extern lean_obj_res lgtk_audio_lean_status(b_lean_obj_arg);
extern lean_obj_res lgtk_audio_lean_pause(b_lean_obj_arg, uint8_t);
extern lean_obj_res lgtk_audio_lean_flush(b_lean_obj_arg);
extern lean_obj_res lgtk_audio_lean_close(b_lean_obj_arg);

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

static lean_object *queue(void) {
    lean_object *r = lgtk_audio_lean_open(8000, 2, 16, 32, 8);
    CHECK(lean_io_result_is_ok(r));
    lean_object *q = lean_io_result_get_value(r);
    lean_inc(q);
    lean_dec(r);
    return q;
}

static lgtk_audio *inside(lean_object *q) { return *(lgtk_audio **)lean_get_external_data(q); }

int main(void) {
    lean_initialize_runtime_module();
    alarm(20);
    lean_object *data = lean_alloc_sarray(1, 4 * 40, 4 * 40), *odd = lean_alloc_sarray(1, 3, 3);
    memset(lean_sarray_cptr(data), 7, 4 * 40);
    memset(lean_sarray_cptr(odd), 7, 3);

    /* Nothing is a queue before the first one, and these never are. */
    lean_object *wrong[] = { lean_box(0), data };
    for (int pass = 0; pass < 2; pass++) {
        for (int i = 0; i < 2; i++) {
            CHECK(code(lgtk_audio_lean_write(wrong[i], data), NULL) == EINVAL);
            CHECK(code(lgtk_audio_lean_status(wrong[i]), NULL) == EINVAL);
            CHECK(code(lgtk_audio_lean_pause(wrong[i], 1), NULL) == EINVAL);
            CHECK(code(lgtk_audio_lean_flush(wrong[i]), NULL) == EINVAL);
            CHECK(code(lgtk_audio_lean_close(wrong[i]), NULL) == EINVAL);
        }
        lean_dec(queue()); /* the finalizer closes */
        CHECK(queues == 0);
    }

    CHECK(code(lgtk_audio_lean_open(0, 2, 16, 32, 8), NULL) == EINVAL);
    atomic_store(&fail_at[NEW], 1);
    CHECK(code(lgtk_audio_lean_open(8000, 2, 16, 32, 8), "open: OSStatus -50") == EIO && !queues);
#ifdef LGTK_FAULTS
    extern void lgtk_fault(const char *, int, int);
    extern int lgtk_faults_left(void);
    for (int nth = 1; nth <= 3; nth++) { /* the cell, the stream, the ring */
        lgtk_fault("calloc", nth, ENOMEM);
        CHECK(code(lgtk_audio_lean_open(8000, 2, 16, 32, 8), NULL) == ENOMEM);
        CHECK(!lgtk_faults_left() && !queues);
    }
#endif

    lean_object *q = queue(), *r = lgtk_audio_lean_write(q, data);
    CHECK(lean_io_result_is_ok(r) && lean_unbox_uint32(lean_io_result_get_value(r)) == 32);
    lean_dec(r);
    CHECK(code(lgtk_audio_lean_write(q, odd), NULL) == EINVAL);
    r = lgtk_audio_lean_status(q);
    CHECK(lean_io_result_is_ok(r));
    lgtk_audio_status_t s;
    lean_object *bytes = lean_io_result_get_value(r);
    CHECK(lean_sarray_size(bytes) == sizeof s);
    memcpy(&s, lean_sarray_cptr(bytes), sizeof s);
    lean_dec(r);
    CHECK(s.version == LGTK_AUDIO_ABI && s.capacity == 32 && s.written == 32 && !s.error);
    CHECK(!code(lgtk_audio_lean_pause(q, 1), NULL) && !code(lgtk_audio_lean_pause(q, 0), NULL));
    CHECK(!code(lgtk_audio_lean_flush(q), NULL));
    atomic_store(&fail_at[PAUSE], 1);
    CHECK(code(lgtk_audio_lean_pause(q, 1), "pause: OSStatus -50") == EIO);
    inside(q)->error = 0x666d743f; /* a status made of four letters */
    atomic_store(&fail_at[RESET], 1);
    CHECK(code(lgtk_audio_lean_flush(q), "flush: OSStatus 1718449215 'fmt?'") == EIO);
    CHECK(!code(lgtk_audio_lean_close(q), NULL) && !queues);
    CHECK(!code(lgtk_audio_lean_close(q), NULL)); /* twice is once */
    CHECK(code(lgtk_audio_lean_write(q, data), NULL) == EINVAL);
    CHECK(code(lgtk_audio_lean_status(q), NULL) == EINVAL);
    lean_dec(q);

    /* A queue that AudioToolbox keeps is given up, once. The test frees it. */
    q = queue();
    lost = inside(q);
    atomic_store(&fail_at[DISPOSE], 1);
    CHECK(code(lgtk_audio_lean_close(q), "sound queue close") == EIO);
    CHECK(!code(lgtk_audio_lean_close(q), NULL));
    lean_dec(q);
    CHECK(queues == 1 && lgtk_audio_close(lost) == 0 && !queues);
    lean_dec(data);
    lean_dec(odd);
    puts("sound binding for Lean on the fake OK");
    return 0;
}
