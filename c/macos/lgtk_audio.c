/* docs/sound-plan.md §4.4, §8; Plan.md §3.4. See lgtk_audio.h for the contract.

   The ring is a single-producer, single-consumer queue. The producer is the
   caller of the functions below; the consumer is the AudioToolbox callback.
   `written` and `flushed` are stored by the producer only, `taken` by the
   consumer only, each with release, and read by the other side with acquire,
   so the bytes of a frame are visible before the position that covers them,
   and room is reused only after the consumer has left it. A flush never moves
   `taken`: it leaves a mark that the consumer jumps to.

   AudioToolbox refuses buffers while it resets or stops a queue. A buffer that
   comes back then, or whose enqueue fails, is parked as idle; `revive` gives
   idle buffers back, with silence, from the producer's side. */
#include "lgtk_audio.h"
#include <errno.h>
#include <stdatomic.h>
#include <stdlib.h>
#include <string.h>
#ifndef LGTK_AUDIO_FAKE /* Tests/Backend/MacAudio.c declares its own */
#include <AudioToolbox/AudioToolbox.h>
#endif

_Static_assert(sizeof(lgtk_audio_status_t) == 64, "audio status ABI v1");
_Static_assert(offsetof(lgtk_audio_status_t, written) == 16, "audio status positions");
_Static_assert(ATOMIC_LLONG_LOCK_FREE == 2, "the callback must not lock");

typedef struct {
    AudioQueueBufferRef buffer;
    uint64_t end;     /* `taken` after this buffer was filled */
    atomic_int idle;  /* AudioToolbox does not hold it */
} slot;

struct lgtk_audio {
    AudioQueueRef queue;
    uint8_t *ring;
    uint32_t frame, capacity, period; /* bytes, frames, frames */
    int silence_byte, paused;
    int32_t error;
    int fed;                                  /* consumer only */
    atomic_int quiet;                         /* resetting or closing */
    _Atomic uint64_t written, flushed;        /* stored by the producer */
    _Atomic uint64_t taken, underruns, silence; /* stored by the consumer */
    _Atomic uint64_t finished;                /* either side, only upwards */
    slot slots[LGTK_AUDIO_BUFFERS];
#ifdef LGTK_AUDIO_OFFLINE
    uint64_t rendered;
#endif
};

static void finish(lgtk_audio *a, uint64_t end) {
    uint64_t old = atomic_load_explicit(&a->finished, memory_order_relaxed);
    while (old < end && !atomic_compare_exchange_weak_explicit(&a->finished, &old, end,
                            memory_order_release, memory_order_relaxed)) {}
}

/* Fill one buffer from the ring, then with silence. Consumer only. */
static void pull(lgtk_audio *a, slot *s) {
    uint8_t *out = s->buffer->mAudioData;
    uint64_t taken = atomic_load_explicit(&a->taken, memory_order_relaxed);
    uint64_t flushed = atomic_load_explicit(&a->flushed, memory_order_acquire);
    if (flushed > taken) { taken = flushed; a->fed = 0; }
    uint64_t there = atomic_load_explicit(&a->written, memory_order_acquire) - taken;
    uint32_t n = there < a->period ? (uint32_t)there : a->period;
    uint32_t at = (uint32_t)(taken % a->capacity);
    uint32_t first = n < a->capacity - at ? n : a->capacity - at;
    memcpy(out, a->ring + (size_t)at * a->frame, (size_t)first * a->frame);
    memcpy(out + (size_t)first * a->frame, a->ring, (size_t)(n - first) * a->frame);
    memset(out + (size_t)n * a->frame, a->silence_byte, (size_t)(a->period - n) * a->frame);
    s->end = taken + n;
    atomic_store_explicit(&a->taken, s->end, memory_order_release);
    if (n == a->period) { a->fed = 1; return; }
    atomic_fetch_add_explicit(&a->silence, a->period - n, memory_order_relaxed);
    if (a->fed || n) atomic_fetch_add_explicit(&a->underruns, 1, memory_order_relaxed);
    a->fed = 0;
}

/* AudioToolbox has finished with a buffer. */
static void refill(void *user, AudioQueueRef queue, AudioQueueBufferRef buffer) {
    lgtk_audio *a = user;
    slot *s = buffer->mUserData;
    finish(a, s->end);
    if (!atomic_load_explicit(&a->quiet, memory_order_acquire)) {
        pull(a, s);
        if (AudioQueueEnqueueBuffer(queue, buffer, 0, NULL) == 0) return;
    }
    atomic_store_explicit(&s->idle, 1, memory_order_release);
}

static int refused(lgtk_audio *a, OSStatus code) {
    if (!code) return 0;
    if (!a->error) a->error = code;
    return EIO;
}

/* Give idle buffers back to the queue, filled with silence. Producer only. */
static int revive(lgtk_audio *a) {
    int result = 0;
    for (int i = 0; i < LGTK_AUDIO_BUFFERS; i++) {
        slot *s = &a->slots[i];
        if (!atomic_exchange_explicit(&s->idle, 0, memory_order_acquire)) continue;
        finish(a, s->end);
        s->end = 0;
        memset(s->buffer->mAudioData, a->silence_byte, (size_t)a->period * a->frame);
        OSStatus code = AudioQueueEnqueueBuffer(a->queue, s->buffer, 0, NULL);
        if (code) {
            atomic_store_explicit(&s->idle, 1, memory_order_release);
            result = refused(a, code);
        }
    }
    return result;
}

#ifdef LGTK_AUDIO_OFFLINE
static OSStatus offline(AudioQueueRef queue, const AudioStreamBasicDescription *format) {
    AudioChannelLayout layout = {0};
    layout.mChannelLayoutTag = format->mChannelsPerFrame == 1 ? kAudioChannelLayoutTag_Mono
                                                              : kAudioChannelLayoutTag_Stereo;
    return AudioQueueSetOfflineRenderFormat(queue, format, &layout);
}
#endif

/* Everything that can fail after the queue exists. */
static OSStatus prepare(lgtk_audio *a, const AudioStreamBasicDescription *format) {
    OSStatus code = 0;
#ifdef LGTK_AUDIO_OFFLINE
    if ((code = offline(a->queue, format))) return code;
#else
    (void)format;
#endif
    uint32_t bytes = a->period * a->frame;
    for (int i = 0; i < LGTK_AUDIO_BUFFERS; i++) {
        slot *s = &a->slots[i];
        if ((code = AudioQueueAllocateBuffer(a->queue, bytes, &s->buffer))) return code;
        s->buffer->mUserData = s;
        s->buffer->mAudioDataByteSize = bytes;
        atomic_store_explicit(&s->idle, 1, memory_order_relaxed);
    }
    if (revive(a)) return a->error;
    return AudioQueueStart(a->queue, NULL);
}

int lgtk_audio_open(lgtk_audio **out, uint32_t rate, uint32_t channels, uint32_t bits,
                    uint32_t ring, uint32_t period, int32_t *detail) {
    if (!out || !detail) return EINVAL;
    *out = NULL;
    *detail = 0;
    if (!rate || rate > LGTK_AUDIO_MAX_RATE || channels < 1 || channels > 2 ||
        (bits != 8 && bits != 16) || !ring || ring > LGTK_AUDIO_MAX_RING ||
        !period || period > LGTK_AUDIO_MAX_PERIOD) return EINVAL;
    lgtk_audio *a = calloc(1, sizeof *a);
    if (!a) return ENOMEM;
    a->frame = channels * (bits / 8);
    a->capacity = ring;
    a->period = period;
    a->silence_byte = bits == 8 ? 0x80 : 0;
    a->ring = calloc(ring, a->frame);
    if (!a->ring) { free(a); return ENOMEM; }
    AudioStreamBasicDescription format = {0};
    format.mSampleRate = rate;
    format.mFormatID = kAudioFormatLinearPCM;
    format.mFormatFlags = kAudioFormatFlagIsPacked |
                          (bits == 16 ? kAudioFormatFlagIsSignedInteger : 0);
    format.mBytesPerPacket = format.mBytesPerFrame = a->frame;
    format.mFramesPerPacket = 1;
    format.mChannelsPerFrame = channels;
    format.mBitsPerChannel = bits;
    /* No run loop: callbacks come on one of the queue's own threads. */
    OSStatus code = AudioQueueNewOutput(&format, refill, a, NULL, NULL, 0, &a->queue);
    if (code) { *detail = code; free(a->ring); free(a); return EIO; }
    if ((code = prepare(a, &format))) {
        *detail = code;
        lgtk_audio_close(a);
        return EIO;
    }
    *out = a;
    return 0;
}

int lgtk_audio_write(lgtk_audio *a, const uint8_t *data, size_t size, uint32_t *accepted) {
    if (!a || !accepted || (!data && size) || size % a->frame) return EINVAL;
    uint64_t written = atomic_load_explicit(&a->written, memory_order_relaxed);
    uint64_t taken = atomic_load_explicit(&a->taken, memory_order_acquire);
    uint32_t room = a->capacity - (uint32_t)(written - taken);
    uint32_t n = size / a->frame < room ? (uint32_t)(size / a->frame) : room;
    uint32_t at = (uint32_t)(written % a->capacity);
    uint32_t first = n < a->capacity - at ? n : a->capacity - at;
    if (n) {
        memcpy(a->ring + (size_t)at * a->frame, data, (size_t)first * a->frame);
        memcpy(a->ring, data + (size_t)first * a->frame, (size_t)(n - first) * a->frame);
        atomic_store_explicit(&a->written, written + n, memory_order_release);
    }
    *accepted = n;
    return 0;
}

int lgtk_audio_status(lgtk_audio *a, lgtk_audio_status_t *out) {
    if (!a || !out) return EINVAL;
    (void)revive(a); /* a failure is in `error` */
    memset(out, 0, sizeof *out);
    out->version = LGTK_AUDIO_ABI;
    out->flags = a->paused ? LGTK_AUDIO_PAUSED : 0;
    out->capacity = a->capacity;
    out->error = a->error;
    /* The smallest position first: the others can only have grown since. */
    out->finished = atomic_load_explicit(&a->finished, memory_order_acquire);
    out->taken = atomic_load_explicit(&a->taken, memory_order_acquire);
    out->written = atomic_load_explicit(&a->written, memory_order_relaxed);
    out->flushed = atomic_load_explicit(&a->flushed, memory_order_relaxed);
    out->underruns = atomic_load_explicit(&a->underruns, memory_order_relaxed);
    out->silence = atomic_load_explicit(&a->silence, memory_order_relaxed);
    return 0;
}

int lgtk_audio_pause(lgtk_audio *a, int paused) {
    if (!a) return EINVAL;
    if (!paused == !a->paused) return 0;
    if (!paused && revive(a)) return EIO;
    int result = refused(a, paused ? AudioQueuePause(a->queue) : AudioQueueStart(a->queue, NULL));
    if (!result) a->paused = !!paused;
    return result;
}

int lgtk_audio_flush(lgtk_audio *a) {
    if (!a) return EINVAL;
    atomic_store_explicit(&a->flushed,
        atomic_load_explicit(&a->written, memory_order_relaxed), memory_order_release);
    atomic_store_explicit(&a->quiet, 1, memory_order_seq_cst);
    int result = refused(a, AudioQueueReset(a->queue));
    atomic_store_explicit(&a->quiet, 0, memory_order_seq_cst);
    int again = revive(a); /* one parked later waits for the next status */
    return result ? result : again;
}

int lgtk_audio_close(lgtk_audio *a) {
    if (!a) return EINVAL;
    atomic_store_explicit(&a->quiet, 1, memory_order_seq_cst);
    (void)AudioQueueStop(a->queue, 1);
    /* Synchronous: no callback after it. If it fails one may still come, so
       the memory is given up rather than freed under it. */
    if (AudioQueueDispose(a->queue, 1)) return EIO;
    free(a->ring);
    free(a);
    return 0;
}

#ifdef LGTK_AUDIO_OFFLINE
int lgtk_audio_render(lgtk_audio *a, uint8_t *out, uint32_t frames, uint32_t *rendered) {
    if (!a || !out || !rendered || frames > LGTK_AUDIO_MAX_PERIOD) return EINVAL;
    AudioTimeStamp time = {0};
    AudioQueueBufferRef into = NULL;
    time.mSampleTime = (double)a->rendered;
    time.mFlags = kAudioTimeStampSampleTimeValid;
    OSStatus code = AudioQueueAllocateBuffer(a->queue, frames ? frames * a->frame : 1, &into);
    if (!code) code = AudioQueueOfflineRender(a->queue, &time, into, frames);
    if (!code && into->mAudioDataByteSize > (size_t)frames * a->frame) code = -1;
    if (!code) {
        *rendered = into->mAudioDataByteSize / a->frame;
        a->rendered += *rendered;
        memcpy(out, into->mAudioData, into->mAudioDataByteSize);
    }
    return refused(a, code); /* `into` is freed with the queue */
}
#endif
