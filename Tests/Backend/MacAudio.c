/* docs/sound-plan.md §8, §9; Plan.md §4.15 M-7, M-8. Portable replay of
   c/macos/lgtk_audio.c against a fake of the AudioToolbox functions it uses.
   The fake is declared here and is never installed as a system header. The
   declarations follow AudioQueue.h and CoreAudioBaseTypes.h of the macOS 11.3
   SDK; only a build on macOS checks the shim against the real framework.

   The fake plays from a thread of its own, one buffer at a time, either freely
   or one buffer for each `play`, and keeps every byte it played; when it plays
   freely it only counts the buffers that are all silence. While it resets or stops it refuses buffers, as the header says, and it returns the
   flushed ones on the caller's thread, beside a callback that may still run. */
#include <errno.h>
#include <pthread.h>
#include <sched.h>
#include <stdatomic.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

#define CHECK(x) do { if (!(x)) { \
    fprintf(stderr, "MacAudio.c:%d: %s\n", __LINE__, #x); exit(1); } } while (0)

/* ---- The declarations the shim needs ---- */

typedef int32_t OSStatus;
typedef uint32_t UInt32;
typedef unsigned char Boolean;
typedef struct {
    double mSampleRate;
    UInt32 mFormatID, mFormatFlags, mBytesPerPacket, mFramesPerPacket, mBytesPerFrame;
    UInt32 mChannelsPerFrame, mBitsPerChannel, mReserved;
} AudioStreamBasicDescription;
typedef struct { double mSampleTime; UInt32 mFlags; } AudioTimeStamp;
typedef struct { UInt32 mChannelLayoutTag; } AudioChannelLayout;
typedef struct AudioStreamPacketDescription AudioStreamPacketDescription;
typedef struct AudioQueueBuffer {
    const UInt32 mAudioDataBytesCapacity;
    void *const mAudioData;
    UInt32 mAudioDataByteSize;
    void *mUserData;
} AudioQueueBuffer, *AudioQueueBufferRef;
typedef struct OpaqueAudioQueue *AudioQueueRef;
typedef void (*AudioQueueOutputCallback)(void *, AudioQueueRef, AudioQueueBufferRef);
enum {
    kAudioFormatLinearPCM = 0x6c70636d, kAudioFormatFlagIsSignedInteger = 4,
    kAudioFormatFlagIsPacked = 8, kAudioTimeStampSampleTimeValid = 1,
    kAudioChannelLayoutTag_Mono = (100 << 16) | 1,
    kAudioChannelLayoutTag_Stereo = (101 << 16) | 2
};

/* ---- The fake ---- */

enum { NEW, FORMAT, ALLOCATE, ENQUEUE, START, PAUSE, RESET, STOP, DISPOSE, CALLS };
enum { REFUSED = -50, DURING_RESET = -66632, HELD = 8, KEPT = 1 << 22 };

static atomic_int fail_at[CALLS]; /* fail the nth call from now; 0 never */
static atomic_int queues;         /* alive */
static atomic_int hasty;          /* reset does not wait for a running callback */

struct OpaqueAudioQueue {
    pthread_mutex_t lock;
    pthread_cond_t changed;
    pthread_t thread;
    AudioQueueOutputCallback callback;
    void *user;
    AudioStreamBasicDescription format;
    AudioQueueBufferRef fifo[HELD], all[64];
    int count, buffers, running, resetting, calling, dead, offline;
    long plays;      /* buffers it may still play; -1 is no bound */
    size_t part;     /* offline: bytes used of the first buffer */
    uint8_t *heard;
    size_t size, skipped; /* bytes kept; bytes of silence not kept */
};

static int failing(int call) {
    int n = atomic_load(&fail_at[call]);
    return n > 0 && atomic_fetch_sub(&fail_at[call], 1) == 1;
}

static AudioQueueBufferRef pop(AudioQueueRef q) {
    AudioQueueBufferRef b = q->fifo[0];
    q->count--;
    memmove(q->fifo, q->fifo + 1, (size_t)q->count * sizeof b);
    return b;
}

static int silent(AudioQueueRef q, AudioQueueBufferRef b) {
    const uint8_t *p = b->mAudioData;
    for (UInt32 i = 0; i < b->mAudioDataByteSize; i++)
        if (p[i] != (q->format.mBitsPerChannel == 8 ? 0x80 : 0)) return 0;
    return 1;
}

static void *device(void *arg) {
    AudioQueueRef q = arg;
    pthread_mutex_lock(&q->lock);
    for (;;) {
        while (!q->dead && !(q->running && !q->resetting && !q->offline && q->count && q->plays))
            pthread_cond_wait(&q->changed, &q->lock);
        if (q->dead) break;
        AudioQueueBufferRef b = pop(q);
        if (q->plays < 0 && silent(q, b)) q->skipped += b->mAudioDataByteSize;
        else {
            CHECK(q->size + b->mAudioDataByteSize <= KEPT);
            memcpy(q->heard + q->size, b->mAudioData, b->mAudioDataByteSize);
            q->size += b->mAudioDataByteSize;
        }
        q->calling = 1;
        pthread_mutex_unlock(&q->lock);
        q->callback(q->user, q, b);
        pthread_mutex_lock(&q->lock);
        q->calling = 0;
        if (q->plays > 0) q->plays--;
        pthread_cond_broadcast(&q->changed);
    }
    pthread_mutex_unlock(&q->lock);
    return NULL;
}

static OSStatus AudioQueueNewOutput(const AudioStreamBasicDescription *format,
        AudioQueueOutputCallback callback, void *user, void *loop, const void *mode, UInt32 flags,
        AudioQueueRef *out) {
    CHECK(format && callback && !loop && !mode && !flags && out);
    CHECK(format->mFormatID == kAudioFormatLinearPCM && format->mFramesPerPacket == 1);
    CHECK(format->mBytesPerFrame == format->mChannelsPerFrame * format->mBitsPerChannel / 8);
    CHECK(format->mBytesPerPacket == format->mBytesPerFrame && !format->mReserved);
    CHECK(format->mFormatFlags == (format->mBitsPerChannel == 16 ? 12u : 8u));
    if (failing(NEW)) return REFUSED;
    AudioQueueRef q = calloc(1, sizeof *q);
    CHECK(q && (q->heard = malloc(KEPT)));
    pthread_mutex_init(&q->lock, NULL);
    pthread_cond_init(&q->changed, NULL);
    q->callback = callback;
    q->user = user;
    q->format = *format;
    CHECK(!pthread_create(&q->thread, NULL, device, q));
    atomic_fetch_add(&queues, 1);
    *out = q;
    return 0;
}

static OSStatus AudioQueueAllocateBuffer(AudioQueueRef q, UInt32 size, AudioQueueBufferRef *out) {
    if (failing(ALLOCATE)) return REFUSED;
    CHECK(size && q->buffers < 64);
    AudioQueueBuffer init = { size, malloc(size), 0, NULL };
    CHECK(init.mAudioData && (*out = malloc(sizeof init)));
    memcpy(*out, &init, sizeof init);
    q->all[q->buffers++] = *out;
    return 0;
}

static OSStatus AudioQueueEnqueueBuffer(AudioQueueRef q, AudioQueueBufferRef b, UInt32 packets,
        const AudioStreamPacketDescription *descriptions) {
    CHECK(!packets && !descriptions && b->mAudioDataByteSize == b->mAudioDataBytesCapacity);
    if (failing(ENQUEUE)) return REFUSED;
    pthread_mutex_lock(&q->lock);
    OSStatus result = q->resetting ? DURING_RESET : 0;
    if (!result) {
        for (int i = 0; i < q->count; i++) CHECK(q->fifo[i] != b);
        CHECK(q->count < HELD);
        q->fifo[q->count++] = b;
        pthread_cond_broadcast(&q->changed);
    }
    pthread_mutex_unlock(&q->lock);
    return result;
}

static void run(AudioQueueRef q, int running) {
    pthread_mutex_lock(&q->lock);
    q->running = running;
    pthread_cond_broadcast(&q->changed);
    pthread_mutex_unlock(&q->lock);
}

static OSStatus AudioQueueStart(AudioQueueRef q, const AudioTimeStamp *time) {
    CHECK(!time);
    if (failing(START)) return REFUSED;
    run(q, 1);
    return 0;
}

static OSStatus AudioQueuePause(AudioQueueRef q) {
    if (failing(PAUSE)) return REFUSED;
    run(q, 0);
    return 0;
}

static void reset(AudioQueueRef q, int wait) {
    AudioQueueBufferRef held[HELD];
    pthread_mutex_lock(&q->lock);
    q->resetting = 1;
    q->part = 0;
    int n = q->count;
    memcpy(held, q->fifo, sizeof held);
    q->count = 0;
    pthread_mutex_unlock(&q->lock);
    for (int i = 0; i < n; i++) q->callback(q->user, q, held[i]);
    pthread_mutex_lock(&q->lock);
    while (wait && q->calling) pthread_cond_wait(&q->changed, &q->lock);
    q->resetting = 0;
    pthread_cond_broadcast(&q->changed);
    pthread_mutex_unlock(&q->lock);
}

static OSStatus AudioQueueReset(AudioQueueRef q) {
    if (failing(RESET)) return REFUSED;
    reset(q, !atomic_load(&hasty));
    return 0;
}

static OSStatus AudioQueueStop(AudioQueueRef q, Boolean immediate) {
    CHECK(immediate == 1);
    if (failing(STOP)) return REFUSED;
    run(q, 0);
    reset(q, 1);
    return 0;
}

static OSStatus AudioQueueDispose(AudioQueueRef q, Boolean immediate) {
    CHECK(immediate == 1);
    if (failing(DISPOSE)) return REFUSED;
    pthread_mutex_lock(&q->lock);
    q->dead = 1;
    pthread_cond_broadcast(&q->changed);
    pthread_mutex_unlock(&q->lock);
    pthread_join(q->thread, NULL);
    for (int i = 0; i < q->buffers; i++) {
        free(q->all[i]->mAudioData);
        free(q->all[i]);
    }
    pthread_cond_destroy(&q->changed);
    pthread_mutex_destroy(&q->lock);
    free(q->heard);
    free(q);
    atomic_fetch_sub(&queues, 1);
    return 0;
}

#ifdef LGTK_AUDIO_OFFLINE
static OSStatus AudioQueueSetOfflineRenderFormat(AudioQueueRef q,
        const AudioStreamBasicDescription *format, const AudioChannelLayout *layout) {
    CHECK(!memcmp(format, &q->format, sizeof *format));
    CHECK((layout->mChannelLayoutTag & 0xffff) == format->mChannelsPerFrame);
    if (failing(FORMAT)) return REFUSED;
    q->offline = 1;
    return 0;
}

static OSStatus AudioQueueOfflineRender(AudioQueueRef q, const AudioTimeStamp *time,
        AudioQueueBufferRef into, UInt32 frames) {
    size_t want = (size_t)frames * q->format.mBytesPerFrame, got = 0;
    CHECK(time->mFlags == kAudioTimeStampSampleTimeValid && want <= into->mAudioDataBytesCapacity);
    while (got < want && q->count) {
        AudioQueueBufferRef b = q->fifo[0];
        size_t n = b->mAudioDataByteSize - q->part;
        if (n > want - got) n = want - got;
        memcpy((uint8_t *)into->mAudioData + got, (uint8_t *)b->mAudioData + q->part, n);
        got += n;
        q->part += n;
        if (q->part == b->mAudioDataByteSize) { q->part = 0; q->callback(q->user, q, pop(q)); }
    }
    into->mAudioDataByteSize = (UInt32)got;
    return 0;
}
#endif

#define LGTK_AUDIO_FAKE
#include "../../c/macos/lgtk_audio.c"

/* ---- Tools ---- */

static uint32_t seed = 20191;
static uint32_t dice(uint32_t n) {
    seed ^= seed << 13; seed ^= seed >> 17; seed ^= seed << 5;
    return seed % n;
}

/* Let the device play n buffers and wait for the last callback. */
static void play(lgtk_audio *a, long n) {
    AudioQueueRef q = a->queue;
    pthread_mutex_lock(&q->lock);
    q->plays = n;
    pthread_cond_broadcast(&q->changed);
    while (q->plays > 0) pthread_cond_wait(&q->changed, &q->lock);
    pthread_mutex_unlock(&q->lock);
}

static void release(lgtk_audio *a) {
    pthread_mutex_lock(&a->queue->lock);
    a->queue->plays = -1;
    pthread_cond_broadcast(&a->queue->changed);
    pthread_mutex_unlock(&a->queue->lock);
}

static size_t heard(lgtk_audio *a) {
    pthread_mutex_lock(&a->queue->lock);
    size_t n = a->queue->size;
    pthread_mutex_unlock(&a->queue->lock);
    return n;
}

static lgtk_audio *make(uint32_t channels, uint32_t bits, uint32_t ring, uint32_t period) {
    lgtk_audio *a = NULL;
    int32_t detail = 1;
    CHECK(lgtk_audio_open(&a, 48000, channels, bits, ring, period, &detail) == 0 && a && !detail);
    return a;
}

/* The contract of the header, against the status before. */
static lgtk_audio_status_t look(lgtk_audio *a, lgtk_audio_status_t *last) {
    lgtk_audio_status_t s;
    CHECK(lgtk_audio_status(a, &s) == 0);
    CHECK(s.version == 1 && s.flags <= 1 && s.capacity == a->capacity);
    CHECK(s.finished <= s.taken && s.taken <= s.written && s.flushed <= s.written);
    CHECK(s.written - s.taken <= s.capacity);
    if (last) {
        CHECK(s.finished >= last->finished && s.taken >= last->taken);
        CHECK(s.written >= last->written && s.flushed >= last->flushed);
        CHECK(s.underruns >= last->underruns && s.silence >= last->silence);
        *last = s;
    }
    return s;
}

static uint32_t put(lgtk_audio *a, const uint8_t *data, size_t size) {
    uint32_t n = UINT32_MAX;
    CHECK(lgtk_audio_write(a, data, size, &n) == 0 && n <= size / a->frame);
    return n;
}

/* A frame is never silence, so sound and silence can be told apart. */
static void pattern(uint8_t *out, uint32_t frame, uint32_t from, uint32_t n) {
    for (uint32_t i = 0; i < n; i++) {
        uint32_t x = from + i;
        if (frame == 1) out[i] = (uint8_t)(x % 127 + 1);
        else if (frame == 2) { uint16_t v = (uint16_t)(x % 32749 + 1); memcpy(out + 2 * i, &v, 2); }
        else { x++; memcpy(out + 4 * i, &x, 4); }
    }
}

/* What was played is the pattern from 0 to n in order, and `silence` frames. */
static void compare(lgtk_audio *a, uint32_t n, uint64_t silence) {
    uint8_t none[4], want[4];
    uint32_t frame = a->frame, next = 0;
    uint64_t quiet = 0;
    memset(none, a->queue->format.mBitsPerChannel == 8 ? 0x80 : 0, sizeof none);
    size_t size = heard(a);
    CHECK(size % frame == 0);
    for (size_t at = 0; at < size; at += frame) {
        if (!memcmp(a->queue->heard + at, none, frame)) { quiet++; continue; }
        pattern(want, frame, next++, 1);
        CHECK(!memcmp(a->queue->heard + at, want, frame));
    }
    CHECK(next == n && quiet + a->queue->skipped / frame == silence);
}

/* ---- Tests ---- */

static void refusals(void) {
    lgtk_audio *a = (lgtk_audio *)&seed;
    int32_t d = 0;
    uint32_t n;
    static const uint32_t bad[][5] = {
        {0, 1, 16, 8, 8}, {192001, 1, 16, 8, 8}, {UINT32_MAX, 1, 16, 8, 8}, {8000, 0, 16, 8, 8},
        {8000, 3, 16, 8, 8}, {8000, UINT32_MAX, 16, 8, 8}, {8000, 1, 0, 8, 8}, {8000, 1, 24, 8, 8},
        {8000, 1, UINT32_MAX, 8, 8}, {8000, 1, 16, 0, 8}, {8000, 1, 16, (1 << 20) + 1, 8},
        {8000, 1, 16, UINT32_MAX, 8}, {8000, 1, 16, 8, 0}, {8000, 1, 16, 8, 65537},
        {8000, 2, 16, UINT32_MAX, UINT32_MAX} };
    for (size_t i = 0; i < sizeof bad / sizeof *bad; i++) {
        const uint32_t *b = bad[i];
        a = (lgtk_audio *)&seed;
        CHECK(lgtk_audio_open(&a, b[0], b[1], b[2], b[3], b[4], &d) == EINVAL && !a);
    }
    CHECK(lgtk_audio_open(NULL, 8000, 1, 16, 8, 8, &d) == EINVAL);
    CHECK(lgtk_audio_open(&a, 8000, 1, 16, 8, 8, NULL) == EINVAL);
    CHECK(lgtk_audio_write(NULL, NULL, 0, &n) == EINVAL && lgtk_audio_status(NULL, NULL) == EINVAL);
    CHECK(lgtk_audio_pause(NULL, 1) == EINVAL && lgtk_audio_flush(NULL) == EINVAL);
    CHECK(lgtk_audio_close(NULL) == EINVAL);
    a = make(2, 16, 1 << 20, 1 << 16); /* the largest */
    uint8_t few[8] = {0};
    CHECK(lgtk_audio_write(a, few, 3, &n) == EINVAL && lgtk_audio_write(a, NULL, 4, &n) == EINVAL);
    CHECK(lgtk_audio_write(a, few, 4, NULL) == EINVAL && lgtk_audio_status(a, NULL) == EINVAL);
    CHECK(put(a, NULL, 0) == 0 && put(a, few, 8) == 2);
    CHECK(lgtk_audio_close(a) == 0 && queues == 0);
}

/* Step by step, so that every counter is known. */
static void steps(uint32_t channels, uint32_t bits) {
    enum { RING = 100, PERIOD = 16 };
    uint8_t data[4 * 256];
    lgtk_audio *a = make(channels, bits, RING, PERIOD);
    uint32_t frame = a->frame;
    lgtk_audio_status_t s = look(a, NULL);
    CHECK(!s.written && !s.taken && !s.finished && !s.underruns && !s.silence && !s.error);
    play(a, 3); /* what open queued */
    s = look(a, &s);
    CHECK(s.silence == 3 * PERIOD && !s.underruns); /* nothing yet to run out of */
    pattern(data, frame, 0, 256);
    CHECK(put(a, data, 130 * frame) == RING && put(a, data, frame) == 0); /* full */
    play(a, 3); /* three buffers of silence; 48 frames of sound taken */
    s = look(a, &s);
    CHECK(s.written == RING && s.taken == 48 && !s.finished);
    CHECK(put(a, data + RING * frame, 156 * frame) == 48); /* over the end of the ring */
    play(a, 9); /* 144 taken, then 4, then nothing */
    s = look(a, &s);
    CHECK(s.written == 148 && s.taken == 148 && s.finished == 144 && s.underruns == 1);
    CHECK(s.silence == 3 * PERIOD + 12 + 2 * PERIOD);
    play(a, 1);
    s = look(a, &s);
    CHECK(s.finished == 148 && s.underruns == 1); /* counted once */
    play(a, 3);
    s = look(a, &s);
    /* Heard: six silent buffers, 148 frames, the 12 missing, three more. */
    compare(a, 148, 9 * PERIOD + 12);
    CHECK(lgtk_audio_close(a) == 0 && queues == 0);
}

/* Known bytes in are the bytes out, with the device on its own thread. */
static void stream(uint32_t channels, uint32_t bits, uint32_t ring, uint32_t period) {
    enum { TOTAL = 60000 };
    static uint8_t data[4 * TOTAL];
    lgtk_audio *a = make(channels, bits, ring, period);
    lgtk_audio_status_t s = look(a, NULL);
    uint32_t sent = 0;
    pattern(data, a->frame, 0, TOTAL);
    release(a);
    while (sent < TOTAL) {
        uint32_t n = 1 + dice(2 * ring), room;
        if (n > TOTAL - sent) n = TOTAL - sent;
        s = look(a, &s);
        room = s.capacity - (uint32_t)(s.written - s.taken);
        uint32_t got = put(a, data + (size_t)sent * a->frame, (size_t)n * a->frame);
        CHECK(got >= (n < room ? n : room)); /* room only grows */
        sent += got;
        if (!got) sched_yield();
    }
    do { sched_yield(); s = look(a, &s); } while (s.finished < TOTAL);
    CHECK(lgtk_audio_pause(a, 1) == 0);
    pthread_mutex_lock(&a->queue->lock);
    while (a->queue->calling) pthread_cond_wait(&a->queue->changed, &a->queue->lock);
    pthread_mutex_unlock(&a->queue->lock);
    s = look(a, &s);
    /* The device began with three buffers of silence beside the counted ones,
       and holds three that it has not played. */
    CHECK(a->queue->count == 3);
    compare(a, TOTAL, s.silence);
    CHECK(s.written == TOTAL && s.taken == TOTAL && !s.error);
    CHECK(lgtk_audio_close(a) == 0 && queues == 0);
}

static void pauses(void) {
    uint8_t data[4 * 64];
    lgtk_audio *a = make(2, 16, 64, 8);
    lgtk_audio_status_t s = look(a, NULL);
    pattern(data, 4, 0, 64);
    CHECK(put(a, data, 4 * 40) == 40);
    play(a, 4);
    CHECK(lgtk_audio_pause(a, 1) == 0 && lgtk_audio_pause(a, 7) == 0);
    size_t before = heard(a);
    release(a);
    usleep(3000);
    s = look(a, &s);
    CHECK(heard(a) == before && s.flags == LGTK_AUDIO_PAUSED && s.taken == 32);
    CHECK(put(a, data + 160, 4 * 24) == 24); /* writing goes on */
    play(a, 0);
    CHECK(lgtk_audio_pause(a, 0) == 0 && lgtk_audio_pause(a, 0) == 0);
    play(a, 7);
    s = look(a, &s);
    CHECK(!s.flags && s.finished == 64 && s.underruns == 1);
    compare(a, 64, 24);
    CHECK(lgtk_audio_close(a) == 0);
}

/* After a flush nothing older is heard. While paused the room comes back late. */
static void flushes(void) {
    uint8_t data[4 * 64];
    lgtk_audio *a = make(2, 16, 32, 8);
    lgtk_audio_status_t s = look(a, NULL);
    pattern(data, 4, 0, 64);
    CHECK(put(a, data, 4 * 32) == 32);
    play(a, 3);
    CHECK(lgtk_audio_flush(a) == 0 && a->queue->count == 3);
    s = look(a, &s);
    CHECK(s.flushed == 32 && s.taken == 24 && s.finished == 24);
    size_t before = heard(a);
    CHECK(put(a, data + 128, 4 * 32) == 24);
    play(a, 7); /* three silent buffers, 24 frames, an empty one */
    s = look(a, &s);
    CHECK(s.finished == 56 && s.taken == 56 && s.underruns == 1);
    CHECK(heard(a) == before + 4 * 56);
    CHECK(!memcmp(a->queue->heard + before + 4 * 24, data + 128, 4 * 24));
    CHECK(put(a, data, 4 * 32) == 32);
    CHECK(lgtk_audio_pause(a, 1) == 0 && lgtk_audio_flush(a) == 0 && put(a, data, 4) == 0);
    CHECK(lgtk_audio_pause(a, 0) == 0);
    play(a, 4);
    s = look(a, &s);
    CHECK(s.finished == s.written && put(a, data, 4 * 32) == 32);
    play(a, 2);
    s = look(a, &s);
    CHECK(lgtk_audio_flush(a) == 0);
    play(a, 5);
    CHECK(look(a, NULL).underruns == s.underruns); /* silence after a flush is meant */
    CHECK(lgtk_audio_close(a) == 0 && queues == 0);
}

/* Flush, pause and close at any moment of a running callback. */
static void races(int late) {
    static uint8_t data[4 * 512];
    atomic_store(&hasty, late);
    for (int round = 0; round < 60; round++) {
        uint32_t next = 0;
        lgtk_audio *a = make(2, 16, 1 + dice(200), 1 + dice(40));
        lgtk_audio_status_t s = look(a, NULL);
        release(a);
        for (int i = 0; i < 60; i++) {
            uint32_t n = dice(512);
            size_t before = 0;
            pattern(data, 4, next, n);
            next += put(a, data, 4 * (size_t)n);
            for (uint32_t k = dice(200); k; k--) atomic_signal_fence(memory_order_seq_cst);
            switch (dice(6)) {
            case 0: case 1:
                CHECK(lgtk_audio_flush(a) == 0);
                before = heard(a);
                break;
            case 2: CHECK(lgtk_audio_pause(a, (int)dice(2)) == 0); break;
            default: break;
            }
            s = look(a, &s);
            if (before && !late) {
                /* Whatever comes after the flush is newer than the flush. */
                pthread_mutex_lock(&a->queue->lock);
                for (size_t at = before; at < a->queue->size; at += 4) {
                    uint32_t x;
                    memcpy(&x, a->queue->heard + at, 4);
                    CHECK(!x || x > s.flushed);
                }
                pthread_mutex_unlock(&a->queue->lock);
            }
        }
        if (round % 2) {
            CHECK(lgtk_audio_pause(a, 0) == 0);
            do { sched_yield(); s = look(a, &s); } while (s.finished < next); /* a drain ends */
            uint32_t last = 0;
            pthread_mutex_lock(&a->queue->lock);
            for (size_t at = 0; at < a->queue->size; at += 4) {
                uint32_t x;
                memcpy(&x, a->queue->heard + at, 4);
                CHECK(!x || (x > last && x <= next)); /* in order, none twice */
                if (x) last = x;
            }
            pthread_mutex_unlock(&a->queue->lock);
            CHECK(s.written == next && !s.error);
        }
        CHECK(lgtk_audio_close(a) == 0 && queues == 0);
    }
    atomic_store(&hasty, 0);
}

static lgtk_audio *lost; /* given up by a failed dispose; reachable, so no leak */

static void refused_opens(void) {
    static const int opening[][2] = { {NEW, 1}, {ALLOCATE, 1}, {ALLOCATE, 2}, {ALLOCATE, 3},
        {ENQUEUE, 1}, {ENQUEUE, 2}, {ENQUEUE, 3}, {START, 1},
#ifdef LGTK_AUDIO_OFFLINE
        {FORMAT, 1},
#endif
    };
    for (size_t i = 0; i < sizeof opening / sizeof *opening; i++) {
        int32_t detail = 0;
        atomic_store(&fail_at[opening[i][0]], opening[i][1]);
        lgtk_audio *a = (lgtk_audio *)&seed;
        CHECK(lgtk_audio_open(&a, 8000, 2, 16, 32, 8, &detail) == EIO);
        CHECK(!a && detail == REFUSED && queues == 0 && !fail_at[opening[i][0]]);
    }
}

static void failures(void) {
    uint8_t data[4 * 32];
    lgtk_audio_status_t s;
    pattern(data, 4, 0, 32);
    lgtk_audio *a = make(2, 16, 32, 8);
    CHECK(put(a, data, 4 * 32) == 32);
    atomic_store(&fail_at[ENQUEUE], 2); /* inside the callback */
    play(a, 2);
    s = look(a, NULL); /* the buffer is given back; its 8 frames are lost */
    CHECK(!s.error && s.taken == 16 && s.finished == 16 && a->queue->count == 3);
    atomic_store(&fail_at[ENQUEUE], 1);
    play(a, 1);
    atomic_store(&fail_at[ENQUEUE], 1); /* and again when it is given back */
    s = look(a, NULL);
    CHECK(s.error == REFUSED);
    s = look(a, NULL);
    CHECK(s.error == REFUSED && a->queue->count == 3); /* sticky, but it recovered */
    CHECK(lgtk_audio_close(a) == 0);
    static const int later[] = { PAUSE, START, RESET };
    for (int i = 0; i < 3; i++) {
        a = make(1, 8, 32, 8);
        if (i == 1) CHECK(lgtk_audio_pause(a, 1) == 0);
        atomic_store(&fail_at[later[i]], 1);
        CHECK((i == 2 ? lgtk_audio_flush(a) : lgtk_audio_pause(a, i == 0)) == EIO);
        s = look(a, NULL);
        CHECK(s.error == REFUSED && s.flags == (i == 1));
        atomic_store(&fail_at[STOP], 1); /* a failed stop still closes */
        CHECK(lgtk_audio_close(a) == 0 && queues == 0);
    }
    lost = make(1, 8, 32, 8);
    atomic_store(&fail_at[DISPOSE], 1);
    CHECK(lgtk_audio_close(lost) == EIO && queues == 1);
    CHECK(AudioQueueDispose(lost->queue, 1) == 0 && queues == 0);
}

/* The bytes that Tests/Backend/MacAudio.lean decodes. */
static void layout(void) {
    lgtk_audio_status_t s = { 1, 1, 100, -50, 0x0102030405060708, 0x0102030405060700,
        0x0102030405060701, 0x01020304050606f0, 3, 0x1122 };
    static const char want[] = "01000000" "01000000" "64000000" "ceffffff"
        "0807060504030201" "0007060504030201" "0107060504030201" "f006060504030201"
        "0300000000000000" "2211000000000000";
    char got[2 * sizeof s + 1];
    uint8_t raw[sizeof s];
    memcpy(raw, &s, sizeof s);
    for (size_t i = 0; i < sizeof s; i++) snprintf(got + 2 * i, 3, "%02x", raw[i]);
    CHECK(!strcmp(got, want));
}

#ifdef LGTK_AUDIO_OFFLINE
static void render(uint32_t channels, uint32_t bits) {
    uint8_t data[4 * 300], out[4 * 400];
    uint32_t n = 0, at = 0;
    lgtk_audio *a = make(channels, bits, 300, 32);
    pattern(data, a->frame, 0, 300);
    CHECK(put(a, data, 300 * a->frame) == 300);
    static const uint32_t cuts[] = { 0, 1, 95, 7, 200, 97 }; /* 400 in all */
    for (int i = 0; i < 6; at += n, i++)
        CHECK(lgtk_audio_render(a, out + at * a->frame, cuts[i], &n) == 0 && n == cuts[i]);
    for (uint32_t i = 0; i < 96 * a->frame; i++) CHECK(out[i] == (bits == 8 ? 0x80 : 0));
    CHECK(!memcmp(out + 96 * a->frame, data, 300 * a->frame));
    CHECK(lgtk_audio_render(a, out, 65537, &n) == EINVAL);
    CHECK(lgtk_audio_close(a) == 0 && queues == 0);
}
#endif

int main(void) {
    alarm(60);
    layout();
    refused_opens();
#ifdef LGTK_AUDIO_OFFLINE
    render(1, 8);
    render(2, 16);
    puts("AudioToolbox shim offline render on the fake OK");
    return 0;
#endif
    failures();
    refusals();
    steps(1, 8); steps(1, 16); steps(2, 8); steps(2, 16);
    stream(1, 8, 100, 16); stream(2, 16, 997, 128); stream(2, 8, 7, 13); stream(1, 16, 1, 1);
    pauses();
    flushes();
    races(0);
    races(1);
    puts("AudioToolbox shim replay on the fake OK");
    return 0;
}
