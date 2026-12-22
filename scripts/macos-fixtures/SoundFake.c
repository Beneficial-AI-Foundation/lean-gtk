/* docs/sound-plan.md §8; Plan.md §4.15 M-8, M-10. The device for Sound.lean:
   the real shim over the fake AudioToolbox of Tests/Backend/MacAudio.c, played
   at the real rate, with the sound it played, its faults and its call counts
   within reach of Lean. A close of a stream that is not open ends the test. */
#define _GNU_SOURCE
#define main shim_replay
#define lgtk_audio_open shim_open
#define lgtk_audio_close shim_close
#define lgtk_audio_status shim_status
#include "../../Tests/Backend/MacAudio.c"
#undef main
#undef lgtk_audio_open
#undef lgtk_audio_close
#undef lgtk_audio_status
#include <lean/lean.h>
#include <dirent.h>
#include <time.h>

enum { STREAMS = 64 };

typedef struct {
    lgtk_audio *a; /* NULL after the close */
    pthread_t pacer;
    atomic_int stop;
    uint8_t *bytes; /* what was played, after the close */
    size_t size;
} played;

static played streams[STREAMS];
static atomic_int opened, closed, looks, stalled;

/* The device and the pacer are not the driver: `switches` leaves them out. */
static void name(pthread_t t) {
#ifdef __linux__
    pthread_setname_np(t, "fake");
#else
    (void)t;
#endif
}

/* Let the device play as many buffers as the time allows. */
static void *pace(void *arg) {
    played *p = arg;
    AudioQueueRef q = p->a->queue;
    double due = 0, period = p->a->period / q->format.mSampleRate;
    struct timespec last, now, nap = { 0, 1000000 };
    clock_gettime(CLOCK_MONOTONIC, &last);
    while (!atomic_load(&p->stop)) {
        nanosleep(&nap, NULL);
        clock_gettime(CLOCK_MONOTONIC, &now);
        double d = (double)(now.tv_sec - last.tv_sec) + (double)(now.tv_nsec - last.tv_nsec) / 1e9;
        last = now;
        pthread_mutex_lock(&q->lock);
        if (q->running && !atomic_load(&stalled)) due += d;
        while (due >= period) { due -= period; q->plays++; }
        pthread_cond_broadcast(&q->changed);
        pthread_mutex_unlock(&q->lock);
    }
    return NULL;
}

int lgtk_audio_open(lgtk_audio **out, uint32_t rate, uint32_t channels, uint32_t bits,
                    uint32_t ring, uint32_t period, int32_t *detail) {
    int code = shim_open(out, rate, channels, bits, ring, period, detail);
    if (code) return code;
    int i = atomic_fetch_add(&opened, 1);
    CHECK(i < STREAMS);
    streams[i].a = *out;
    CHECK(!pthread_create(&streams[i].pacer, NULL, pace, &streams[i]));
    name((*out)->queue->thread);
    name(streams[i].pacer);
    return 0;
}

int lgtk_audio_close(lgtk_audio *a) {
    int i = 0;
    while (i < STREAMS && streams[i].a != a) i++;
    CHECK(a && i < STREAMS);
    played *p = &streams[i];
    atomic_store(&p->stop, 1);
    pthread_join(p->pacer, NULL);
    pthread_mutex_lock(&a->queue->lock);
    CHECK((p->bytes = malloc(a->queue->size + 1)));
    p->size = a->queue->size;
    memcpy(p->bytes, a->queue->heard, p->size);
    pthread_mutex_unlock(&a->queue->lock);
    p->a = NULL;
    atomic_fetch_add(&closed, 1);
    return shim_close(a);
}

int lgtk_audio_status(lgtk_audio *a, lgtk_audio_status_t *out) {
    atomic_fetch_add(&looks, 1);
    return shim_status(a, out);
}

/* ---- For Lean ---- */

/* The nth call of this kind from now fails. */
LEAN_EXPORT lean_obj_res lgtk_fake_fail(uint32_t call, uint32_t nth) {
    CHECK(call < CALLS);
    atomic_store(&fail_at[call], (int)nth);
    return lean_io_result_mk_ok(lean_box(0));
}

/* The device stops playing, or goes on. */
LEAN_EXPORT lean_obj_res lgtk_fake_stall(uint8_t on) {
    atomic_store(&stalled, on);
    return lean_io_result_mk_ok(lean_box(0));
}

/* 0: streams opened, 1: closed, 2: looks at the status, 3: queues of the fake alive. */
LEAN_EXPORT lean_obj_res lgtk_fake_count(uint32_t what) {
    int n = atomic_load(what == 0 ? &opened : what == 1 ? &closed : what == 2 ? &looks : &queues);
    return lean_io_result_mk_ok(lean_box((size_t)n));
}

/* What the nth stream played, once it is closed. */
LEAN_EXPORT lean_obj_res lgtk_fake_heard(uint32_t i) {
    CHECK(i < STREAMS && !streams[i].a && streams[i].bytes);
    lean_object *b = lean_alloc_sarray(1, streams[i].size, streams[i].size);
    memcpy(lean_sarray_cptr(b), streams[i].bytes, streams[i].size);
    return lean_io_result_mk_ok(b);
}

/* How often a thread of the driver has gone to sleep so far; `none` without /proc and under
   the thread sanitizer, which has a thread of its own that wakes up. */
#ifdef __SANITIZE_THREAD__
#define TASKS "/none"
#else
#define TASKS "/proc/self/task"
#endif
LEAN_EXPORT lean_obj_res lgtk_fake_switches(void) {
    DIR *tasks = opendir(TASKS);
    if (!tasks) return lean_io_result_mk_ok(lean_box(0));
    size_t sum = 0;
    for (struct dirent *d; (d = readdir(tasks));) {
        char path[320], line[128];
        int fake = 0;
        snprintf(path, sizeof path, "/proc/self/task/%s/status", d->d_name);
        FILE *f = d->d_name[0] == '.' ? NULL : fopen(path, "r");
        if (!f) continue;
        while (fgets(line, sizeof line, f)) {
            static const char key[] = "voluntary_ctxt_switches:\t";
            size_t n = 0; /* read by hand: scanf of a new libc does not link with leanc */
            if (!strcmp(line, "Name:\tfake\n")) fake = 1;
            if (fake || strncmp(line, key, sizeof key - 1)) continue;
            for (char *p = line + sizeof key - 1; *p >= '0' && *p <= '9'; p++) n = 10 * n + (size_t)(*p - '0');
            sum += n;
        }
        fclose(f);
    }
    closedir(tasks);
    lean_object *some = lean_alloc_ctor(1, 1, 0);
    lean_ctor_set(some, 0, lean_box(sum));
    return lean_io_result_mk_ok(some);
}
