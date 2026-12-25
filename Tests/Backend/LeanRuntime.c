/* Plan.md §3.4. A stand-in for the few functions of the Lean runtime that the C
   shims link against, for scripts/sanitize.sh only. Lean's own allocator is
   invisible to the address sanitizer: a write past the end of a ByteArray, a use
   after the last reference and a lost object all go unseen there. Here every
   object is its own exact malloc block, and the process fails if one is left.

   The object layout is that of the pinned <lean/lean.h>, whose inline functions
   are the real ones. What is not needed ends the test. Single-threaded. The same
   tests also run on the real runtime: scripts/test-{posix,shm,wayland-lean,
   macos-driver}.sh. */
#include <lean/lean.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

static long live;

static LEAN_NORETURN void stop(const char *what) {
    fprintf(stderr, "stand-in Lean runtime: %s\n", what);
    abort();
}

/* An object that the shim or the test never released. */
__attribute__((destructor)) static void balance(void) {
    if (!live) return;
    fprintf(stderr, "stand-in Lean runtime: %ld objects left at the exit\n", live);
    _exit(1);
}

static void *take(size_t size) {
    void *p = malloc(size);
    if (!p) lean_internal_panic_out_of_memory();
    live++;
    return p;
}

lean_object *lean_alloc_object(size_t size) { return take(size); }
lean_object *lean_alloc_small_object_core(unsigned size) {
    lean_object *o = take(size);
    o->m_cs_sz = (uint16_t)size;
    return o;
}
void *mi_malloc(size_t size) { return take(size); }
void mi_free(void *p) { live--; free(p); }
void lean_free_object(lean_object *o) { mi_free(o); }
void lean_inc_heartbeat(void) {}
void lean_initialize_runtime_module(void) {}

/* Called with the last reference, or for an object shared between threads. */
void lean_dec_ref_cold(lean_object *o) {
    if (o->m_rc != 1) stop("reference count that is not of one thread");
    if (lean_is_ctor(o)) {
        for (unsigned i = 0; i < lean_ctor_num_objs(o); i++) lean_dec(lean_ctor_get(o, i));
    } else if (lean_is_array(o)) {
        for (size_t i = 0; i < lean_array_size(o); i++) lean_dec(lean_array_get_core(o, i));
    } else if (lean_is_external(o)) {
        lean_get_external_class(o)->m_finalize(lean_get_external_data(o));
    } else if (!lean_is_sarray(o) && !lean_is_string(o)) stop("object of an unexpected kind");
    lean_free_object(o);
}

/* The real runtime keeps the classes too. */
lean_external_class *lean_register_external_class(lean_external_finalize_proc finalize,
                                                  lean_external_foreach_proc visit) {
    static lean_external_class classes[8];
    static unsigned used;
    if (used == 8) stop("too many external classes");
    classes[used] = (lean_external_class){ finalize, visit };
    return &classes[used++];
}

lean_object *lean_mk_string(const char *s) {
    size_t size = strlen(s) + 1, length = 0;
    for (const char *p = s; *p; p++) length += (*p & 0xc0) != 0x80;
    lean_object *o = lean_alloc_string(size, size, length);
    memcpy((char *)lean_string_cstr(o), s, size);
    return o;
}

/* Takes the first string and borrows the second. Always moves. */
lean_object *lean_string_append(lean_object *a, b_lean_obj_arg b) {
    size_t m = lean_string_size(a) - 1, n = lean_string_size(b);
    lean_object *o = lean_alloc_string(m + n, m + n, lean_string_len(a) + lean_string_len(b));
    memcpy((char *)lean_string_cstr(o), lean_string_cstr(a), m);
    memcpy((char *)lean_string_cstr(o) + m, lean_string_cstr(b), n);
    lean_dec(a);
    return o;
}

/* IO.Error with an errno and a text, laid out as in Lean. */
static lean_object *io_error(uint32_t code, lean_object *text) {
    lean_object *e = lean_alloc_ctor(1, 1, 4);
    lean_ctor_set(e, 0, text);
    lean_ctor_set_uint32(e, sizeof(void *), code);
    return e;
}
lean_object *lean_mk_io_error_other_error(uint32_t code, lean_object *text) { return io_error(code, text); }
lean_object *lean_mk_io_error_unsupported_operation(uint32_t code, lean_object *text) {
    return io_error(code, text);
}

/* Always moves, so that a stale pointer to the old array is caught. */
lean_object *lean_array_push(lean_object *a, lean_object *v) {
    if (!lean_is_exclusive(a)) stop("push to a shared array");
    size_t n = lean_array_size(a);
    lean_object *b = lean_alloc_array(n + 1, n + 1);
    for (size_t i = 0; i < n; i++) lean_array_set_core(b, i, lean_array_get_core(a, i));
    lean_array_set_core(b, n, v);
    lean_free_object(a);
    return b;
}

void lean_notify_assert(const char *file, int line, const char *condition) {
    fprintf(stderr, "%s:%d: ", file, line);
    stop(condition);
}
void lean_internal_panic(const char *what) { stop(what); }
void lean_internal_panic_out_of_memory(void) { stop("out of memory"); }
void lean_internal_panic_overflow(void) { stop("size overflow"); }
void lean_internal_panic_unreachable(void) { stop("unreachable"); }
void lean_internal_panic_rc_overflow(void) { stop("reference count overflow"); }
void lean_inc_ref_huge_n(lean_object *o, size_t n) { (void)o; (void)n; stop("huge reference count"); }
lean_object *lean_big_uint64_to_nat(uint64_t n) { (void)n; stop("number over 63 bits"); }
uint64_t lean_uint64_of_big_nat(b_lean_obj_arg n) { (void)n; stop("number over 63 bits"); }
