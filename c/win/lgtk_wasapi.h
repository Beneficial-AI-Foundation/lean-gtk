/* Plan.md §3.4, §4.15 M-7, M-8, M-10; docs/windows.md. One output stream: a ring buffer that Lean
   fills and WASAPI empties. The contract is the one of c/macos/lgtk_audio.h, so that the machine of
   LeanGtk/Backend/Audio/Mac.lean decides here too: the sizes, when to look at the status, what to
   write and when to close. No parsing and no policy here.

   Threads. The functions for one stream are called by one thread at a time. Each stream has a
   thread of its own, which alone touches the device. It never calls Lean, and copies what is there
   and adds silence. Pause, flush and close wait for it.

   Positions count frames from the opening of the stream and only grow:
       finished <= taken <= written,   flushed <= written,   written - taken <= capacity.

   Results are 0 or a positive errno value. EIO means that Windows refused; its HRESULT is in
   *detail (open) or in the status (later). */
#ifndef LGTK_WASAPI_H
#define LGTK_WASAPI_H
#include <stddef.h>
#include <stdint.h>

enum {
    LGTK_WASAPI_ABI = 1, LGTK_WASAPI_PERIODS = 3, LGTK_WASAPI_MAX_RATE = 192000,
    LGTK_WASAPI_MAX_RING = 1 << 20, LGTK_WASAPI_MAX_PERIOD = 1 << 16, LGTK_WASAPI_PAUSED = 1
};

/* 64 bytes, the same as lgtk_audio_status_t. Untrusted in Lean: Mac.Report.decode checks it. */
typedef struct {
    uint32_t version;   /* LGTK_WASAPI_ABI */
    uint32_t flags;     /* LGTK_WASAPI_PAUSED or 0 */
    uint32_t capacity;  /* frames the ring holds */
    int32_t error;      /* the HRESULT that ended the sound */
    uint64_t written;   /* frames accepted by write */
    uint64_t taken;     /* frames copied out of the ring, or flushed there */
    uint64_t flushed;   /* everything before this position was flushed */
    uint64_t finished;  /* everything before this has left the device's buffer or was thrown away */
    uint64_t underruns; /* times that sound stopped for want of frames */
    uint64_t silence;   /* frames of silence added */
} lgtk_wasapi_status_t;

typedef struct lgtk_wasapi lgtk_wasapi;

/* Open and start a stream on the default device, in shared mode: interleaved PCM, 1 or 2 channels,
   8 bits (unsigned) or 16 bits (signed). Windows converts the rate. It plays silence until the first
   write. The device holds at least LGTK_WASAPI_PERIODS times `period` frames beside the ring of
   `ring` frames. On failure *out is null and nothing is left open. */
int lgtk_wasapi_open(lgtk_wasapi **out, uint32_t rate, uint32_t channels, uint32_t bits,
                     uint32_t ring, uint32_t period, int32_t *detail);
/* Copy whole frames into the ring, as many as fit. Keeps no pointer. */
int lgtk_wasapi_write(lgtk_wasapi *a, const uint8_t *data, size_t size, uint32_t *accepted);
int lgtk_wasapi_status(lgtk_wasapi *a, lgtk_wasapi_status_t *out);
/* Hold the device (paused != 0) or let it go on. Twice is once. */
int lgtk_wasapi_pause(lgtk_wasapi *a, int paused);
/* Drop what is in the ring and in the device's buffer. */
int lgtk_wasapi_flush(lgtk_wasapi *a);
/* Stop at once, end the thread and release everything. */
int lgtk_wasapi_close(lgtk_wasapi *a);
#endif
