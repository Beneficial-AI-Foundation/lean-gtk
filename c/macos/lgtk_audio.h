/* docs/sound-plan.md §4.4, §8; Plan.md §3.4, §4.15 M-7, M-8, M-10. One output
   stream: a ring buffer that Lean fills and an AudioToolbox queue empties.
   No parsing and no policy: LeanGtk/Backend/Audio/Mac.lean decides the sizes,
   when to look at the status, what to write and when to close.

   Threads. The six functions for one stream are called by one thread at a time
   (the caller serialises them) and never from an AudioToolbox callback. The
   callback runs on AudioToolbox's own thread: it copies what is there, adds
   silence, and never waits, allocates or calls Lean.

   Positions count frames from the opening of the stream and only grow:
       finished <= taken <= written,   flushed <= written,
       written - taken <= capacity.
   The ring has room for capacity - (written - taken) frames.

   Results are 0 or a positive errno value. EIO means that AudioToolbox
   refused; its OSStatus is in *detail (open) or in the status (later). */
#ifndef LGTK_AUDIO_H
#define LGTK_AUDIO_H
#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

enum {
    LGTK_AUDIO_ABI = 1, LGTK_AUDIO_BUFFERS = 3, LGTK_AUDIO_MAX_RATE = 192000,
    LGTK_AUDIO_MAX_RING = 1 << 20, LGTK_AUDIO_MAX_PERIOD = 1 << 16
};
enum { LGTK_AUDIO_PAUSED = 1 };

/* ABI v1, 64 bytes, little endian on arm64 and x86_64 macOS. Untrusted in
   Lean: Mac.Report.decode validates every field. */
typedef struct {
    uint32_t version;   /* LGTK_AUDIO_ABI */
    uint32_t flags;     /* LGTK_AUDIO_PAUSED or 0 */
    uint32_t capacity;  /* frames the ring holds */
    int32_t error;      /* the first OSStatus since open that was a failure */
    uint64_t written;   /* frames accepted by write */
    uint64_t taken;     /* frames copied out of the ring, or flushed there */
    uint64_t flushed;   /* everything before this position was flushed */
    uint64_t finished;  /* everything before this is played or thrown away */
    uint64_t underruns; /* times that sound stopped for want of frames */
    uint64_t silence;   /* frames of silence the callback added */
} lgtk_audio_status_t;

typedef struct lgtk_audio lgtk_audio;

/* Open and start a stream of interleaved PCM: 1 or 2 channels, 8 bits
   (unsigned) or 16 bits (signed, little endian). It plays silence until the
   first write. The device holds LGTK_AUDIO_BUFFERS buffers of `period` frames
   beside the ring of `ring` frames. On failure *out is null and nothing is
   left open. */
int lgtk_audio_open(lgtk_audio **out, uint32_t rate, uint32_t channels, uint32_t bits,
                    uint32_t ring, uint32_t period, int32_t *detail);
/* Copy whole frames into the ring, as many as fit. Keeps no pointer. */
int lgtk_audio_write(lgtk_audio *a, const uint8_t *data, size_t size, uint32_t *accepted);
int lgtk_audio_status(lgtk_audio *a, lgtk_audio_status_t *out);
/* Hold the device (paused != 0) or let it go on. Twice is once. */
int lgtk_audio_pause(lgtk_audio *a, int paused);
/* Drop what is in the ring and in the device's buffers. The room comes back
   at the next callback, so not before a pause ends. */
int lgtk_audio_flush(lgtk_audio *a);
/* Stop at once and release everything. No callback runs after it returns. */
int lgtk_audio_close(lgtk_audio *a);

#ifdef LGTK_AUDIO_OFFLINE
/* Test builds only: streams have no device, and this pulls up to `frames`
   frames (at most LGTK_AUDIO_MAX_PERIOD) through the real callback. */
int lgtk_audio_render(lgtk_audio *a, uint8_t *out, uint32_t frames, uint32_t *rendered);
#endif

#ifdef __cplusplus
}
#endif
#endif
