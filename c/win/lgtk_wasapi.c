/* docs/windows.md; Plan.md §3.4. See lgtk_wasapi.h for the contract.

   The ring is a single-producer, single-consumer queue, as in c/macos/lgtk_audio.c. The producer
   stores `written`, the stream's thread everything else, each with release, and the other side
   reads with acquire. During a command the producer waits, so the thread may then change all.

   When the device goes away (unplugged, or its format changed) the thread opens the default device
   of that moment and goes on. What the old device had not played is lost. If that fails, the HRESULT
   goes into the status and the thread only answers commands. */
#include "lgtk_wasapi.h"
#ifndef LGTK_WIN_NONE
#define INITGUID
#define COBJMACROS
#define WIN32_LEAN_AND_MEAN
#include <windows.h>
#include <objbase.h>
#include <mmdeviceapi.h>
#include <audioclient.h>
#include <errno.h>
#include <stdatomic.h>
#include <stdlib.h>
#include <string.h>

_Static_assert(sizeof(lgtk_wasapi_status_t) == 64, "sound status ABI v1");
_Static_assert(offsetof(lgtk_wasapi_status_t, written) == 16, "sound status positions");

enum { SPANS = 64 };
enum { NOTHING, PAUSE, RESUME, FLUSH, CLOSE };

/* Frames of one kind that follow each other in the device's buffer. */
typedef struct {
    uint64_t end;  /* in frames given to the device */
    uint64_t ring; /* the position in the ring at that place */
    int sound;
} span;

struct lgtk_wasapi {
    HANDLE thread, ready, go, did, tick;
    WAVEFORMATEX format;
    uint8_t *ring;
    uint32_t frame, capacity, period; /* bytes, frames, frames */
    int silence_byte;
    int command;
    HRESULT answer;
    int paused; /* changed by the producer after the thread has obeyed */
    _Atomic int32_t error;
    _Atomic uint64_t written, taken, flushed, finished, underruns, silence;
    /* Of the thread only. */
    IAudioClient *client;
    IAudioRenderClient *out;
    UINT32 buffer;  /* frames the device holds */
    uint64_t given; /* frames given to this device */
    span spans[SPANS];
    int count, fed, held;
};

static uint64_t get(_Atomic uint64_t *x) { return atomic_load_explicit(x, memory_order_acquire); }
static void put(_Atomic uint64_t *x, uint64_t n) { atomic_store_explicit(x, n, memory_order_release); }

/* ---- The stream's thread ---------------------------------------------------------------- */

static void disconnect(lgtk_wasapi *a) {
    if (a->client) IAudioClient_Stop(a->client);
    if (a->out) IAudioRenderClient_Release(a->out);
    if (a->client) IAudioClient_Release(a->client);
    a->out = NULL;
    a->client = NULL;
    a->given = 0;
    a->count = 0;
    put(&a->finished, get(&a->taken));
}

static HRESULT connect(lgtk_wasapi *a) {
    IMMDeviceEnumerator *all = NULL;
    IMMDevice *device = NULL;
    REFERENCE_TIME time = (REFERENCE_TIME)LGTK_WASAPI_PERIODS * a->period * 10000000 / a->format.nSamplesPerSec;
    HRESULT r = CoCreateInstance(&CLSID_MMDeviceEnumerator, NULL, CLSCTX_ALL, &IID_IMMDeviceEnumerator,
                                 (void **)&all);
    if (SUCCEEDED(r)) r = IMMDeviceEnumerator_GetDefaultAudioEndpoint(all, eRender, eConsole, &device);
    if (SUCCEEDED(r)) r = IMMDevice_Activate(device, &IID_IAudioClient, CLSCTX_ALL, NULL, (void **)&a->client);
    if (device) IMMDevice_Release(device);
    if (all) IMMDeviceEnumerator_Release(all);
    if (SUCCEEDED(r))
        r = IAudioClient_Initialize(a->client, AUDCLNT_SHAREMODE_SHARED,
                                    AUDCLNT_STREAMFLAGS_EVENTCALLBACK | AUDCLNT_STREAMFLAGS_AUTOCONVERTPCM |
                                        AUDCLNT_STREAMFLAGS_SRC_DEFAULT_QUALITY,
                                    time, 0, &a->format, NULL);
    if (SUCCEEDED(r)) r = IAudioClient_SetEventHandle(a->client, a->tick);
    if (SUCCEEDED(r)) r = IAudioClient_GetBufferSize(a->client, &a->buffer);
    if (SUCCEEDED(r)) r = IAudioClient_GetService(a->client, &IID_IAudioRenderClient, (void **)&a->out);
    if (FAILED(r)) disconnect(a);
    return r;
}

/* The device has played so many of the frames it was given. */
static void played(lgtk_wasapi *a, uint64_t n) {
    int gone = 0;
    uint64_t end = get(&a->finished);
    while (gone < a->count && a->spans[gone].end <= n) end = a->spans[gone++].ring;
    a->count -= gone;
    memmove(a->spans, a->spans + gone, (size_t)a->count * sizeof(span));
    if (a->count && a->spans[0].sound) {
        uint64_t left = a->spans[0].end - n;
        if (a->spans[0].ring > end + left) end = a->spans[0].ring - left;
    }
    put(&a->finished, end);
}

static void note(lgtk_wasapi *a, uint32_t n, int sound) {
    if (!n) return;
    if (!a->count || a->spans[a->count - 1].sound != sound) a->count++;
    a->given += n;
    a->spans[a->count - 1] = (span){a->given, get(&a->taken), sound};
}

/* Copy n frames out of the ring, then add silence up to `room`. */
static void pull(lgtk_wasapi *a, uint8_t *out, uint32_t room) {
    uint64_t taken = get(&a->taken), there = get(&a->written) - taken;
    uint32_t n = there < room ? (uint32_t)there : room, at = (uint32_t)(taken % a->capacity);
    uint32_t first = n < a->capacity - at ? n : a->capacity - at;
    memcpy(out, a->ring + (size_t)at * a->frame, (size_t)first * a->frame);
    memcpy(out + (size_t)first * a->frame, a->ring, (size_t)(n - first) * a->frame);
    memset(out + (size_t)n * a->frame, a->silence_byte, (size_t)(room - n) * a->frame);
    put(&a->taken, taken + n);
    note(a, n, 1);
    note(a, room - n, 0);
    if (n == room) { a->fed = 1; return; }
    put(&a->silence, get(&a->silence) + room - n);
    if (a->fed || n) put(&a->underruns, get(&a->underruns) + 1);
    a->fed = 0;
}

/* Fill the device's buffer. */
static HRESULT feed(lgtk_wasapi *a) {
    UINT32 waiting;
    BYTE *out;
    HRESULT r = IAudioClient_GetCurrentPadding(a->client, &waiting);
    if (FAILED(r)) return r;
    if (waiting > a->buffer || waiting > a->given) return E_UNEXPECTED;
    played(a, a->given - waiting);
    uint32_t room = a->buffer - waiting;
    if (!room || a->count > SPANS - 2) return S_OK;
    if (FAILED(r = IAudioRenderClient_GetBuffer(a->out, room, &out))) return r;
    pull(a, out, room);
    return IAudioRenderClient_ReleaseBuffer(a->out, room, 0);
}

static HRESULT start(lgtk_wasapi *a) {
    HRESULT r = feed(a);
    return FAILED(r) ? r : IAudioClient_Start(a->client);
}

/* After a failure: another device, or the end of the sound. */
static HRESULT recover(lgtk_wasapi *a, HRESULT r) {
    if (SUCCEEDED(r)) return r;
    disconnect(a);
    if (r == AUDCLNT_E_DEVICE_INVALIDATED || r == AUDCLNT_E_RESOURCES_INVALIDATED ||
        r == AUDCLNT_E_SERVICE_NOT_RUNNING) {
        r = connect(a);
        if (SUCCEEDED(r) && !a->held) r = start(a);
        if (SUCCEEDED(r)) return r;
        disconnect(a);
    }
    atomic_store_explicit(&a->error, r, memory_order_release);
    return r;
}

static HRESULT flush(lgtk_wasapi *a) {
    HRESULT r = IAudioClient_Stop(a->client);
    if (SUCCEEDED(r)) r = IAudioClient_Reset(a->client);
    uint64_t end = get(&a->written);
    put(&a->taken, end);
    put(&a->flushed, end);
    put(&a->finished, end);
    a->given = 0;
    a->count = 0;
    a->fed = 0;
    return FAILED(r) || a->held ? r : start(a);
}

static HRESULT obey(lgtk_wasapi *a) {
    if (!a->client) return a->error;
    switch (a->command) {
    case PAUSE:
        a->held = 1;
        return recover(a, IAudioClient_Stop(a->client));
    case RESUME:
        a->held = 0;
        return recover(a, start(a));
    case FLUSH:
        return recover(a, flush(a));
    }
    return S_OK;
}

static DWORD WINAPI stream_thread(void *argument) {
    lgtk_wasapi *a = argument;
    HRESULT com = CoInitializeEx(NULL, COINIT_MULTITHREADED), r = com;
    SetThreadPriority(GetCurrentThread(), THREAD_PRIORITY_TIME_CRITICAL);
    if (SUCCEEDED(r)) r = connect(a);
    if (SUCCEEDED(r)) r = start(a);
    a->answer = r;
    int alive = SUCCEEDED(r);
    SetEvent(a->ready);
    while (alive) {
        HANDLE either[2] = {a->go, a->tick};
        int plays = a->client && !a->held;
        /* A device that went away sends no ticks, so look at it once a second anyway. */
        DWORD w = WaitForMultipleObjects(plays ? 2 : 1, either, FALSE, plays ? 1000 : INFINITE);
        if (w == WAIT_OBJECT_0) {
            alive = a->command != CLOSE;
            a->answer = alive ? obey(a) : S_OK;
            if (alive) SetEvent(a->did);
        } else if (plays) recover(a, w == WAIT_FAILED ? HRESULT_FROM_WIN32(GetLastError()) : feed(a));
    }
    disconnect(a);
    if (SUCCEEDED(com)) CoUninitialize();
    return 0;
}

/* ---- The caller ------------------------------------------------------------------------- */

static void discard(lgtk_wasapi *a) {
    HANDLE handles[] = {a->thread, a->ready, a->go, a->did, a->tick};
    for (int i = 0; i < 5; ++i)
        if (handles[i]) CloseHandle(handles[i]);
    free(a->ring);
    free(a);
}

int lgtk_wasapi_open(lgtk_wasapi **out, uint32_t rate, uint32_t channels, uint32_t bits,
                     uint32_t ring, uint32_t period, int32_t *detail) {
    if (!out || !detail) return EINVAL;
    *out = NULL;
    *detail = 0;
    if (!rate || rate > LGTK_WASAPI_MAX_RATE || channels < 1 || channels > 2 ||
        (bits != 8 && bits != 16) || !ring || ring > LGTK_WASAPI_MAX_RING ||
        !period || period > LGTK_WASAPI_MAX_PERIOD) return EINVAL;
    lgtk_wasapi *a = calloc(1, sizeof *a);
    if (!a) return ENOMEM;
    a->frame = channels * (bits / 8);
    a->capacity = ring;
    a->period = period;
    a->silence_byte = bits == 8 ? 0x80 : 0;
    a->format = (WAVEFORMATEX){.wFormatTag = WAVE_FORMAT_PCM, .nChannels = (WORD)channels,
        .nSamplesPerSec = rate, .nAvgBytesPerSec = rate * a->frame, .nBlockAlign = (WORD)a->frame,
        .wBitsPerSample = (WORD)bits};
    a->ring = calloc(ring, a->frame);
    a->ready = CreateEventW(NULL, TRUE, FALSE, NULL);
    a->go = CreateEventW(NULL, FALSE, FALSE, NULL);
    a->did = CreateEventW(NULL, FALSE, FALSE, NULL);
    a->tick = CreateEventW(NULL, FALSE, FALSE, NULL);
    if (a->ring && a->ready && a->go && a->did && a->tick)
        a->thread = CreateThread(NULL, 0, stream_thread, a, 0, NULL);
    if (!a->thread) { discard(a); return ENOMEM; }
    WaitForSingleObject(a->ready, INFINITE);
    if (FAILED(a->answer)) {
        *detail = a->answer;
        WaitForSingleObject(a->thread, INFINITE);
        discard(a);
        return EIO;
    }
    *out = a;
    return 0;
}

int lgtk_wasapi_write(lgtk_wasapi *a, const uint8_t *data, size_t size, uint32_t *accepted) {
    if (!a || !accepted || (!data && size) || size % a->frame) return EINVAL;
    uint64_t written = get(&a->written);
    uint32_t room = a->capacity - (uint32_t)(written - get(&a->taken));
    uint32_t n = size / a->frame < room ? (uint32_t)(size / a->frame) : room;
    uint32_t at = (uint32_t)(written % a->capacity);
    uint32_t first = n < a->capacity - at ? n : a->capacity - at;
    if (n) {
        memcpy(a->ring + (size_t)at * a->frame, data, (size_t)first * a->frame);
        memcpy(a->ring, data + (size_t)first * a->frame, (size_t)(n - first) * a->frame);
        put(&a->written, written + n);
    }
    *accepted = n;
    return 0;
}

int lgtk_wasapi_status(lgtk_wasapi *a, lgtk_wasapi_status_t *out) {
    if (!a || !out) return EINVAL;
    /* The smallest position first: the others can only have grown since. */
    uint64_t finished = get(&a->finished), taken = get(&a->taken);
    *out = (lgtk_wasapi_status_t){.version = LGTK_WASAPI_ABI, .flags = a->paused ? LGTK_WASAPI_PAUSED : 0,
        .capacity = a->capacity, .error = atomic_load_explicit(&a->error, memory_order_acquire),
        .written = get(&a->written), .taken = taken, .flushed = get(&a->flushed), .finished = finished,
        .underruns = get(&a->underruns), .silence = get(&a->silence)};
    return 0;
}

static int tell(lgtk_wasapi *a, int command) {
    a->command = command;
    SetEvent(a->go);
    WaitForSingleObject(a->did, INFINITE);
    return FAILED(a->answer) ? EIO : 0;
}

int lgtk_wasapi_pause(lgtk_wasapi *a, int paused) {
    if (!a) return EINVAL;
    if (!paused == !a->paused) return 0;
    int result = tell(a, paused ? PAUSE : RESUME);
    if (!result) a->paused = !!paused;
    return result;
}

int lgtk_wasapi_flush(lgtk_wasapi *a) { return a ? tell(a, FLUSH) : EINVAL; }

int lgtk_wasapi_close(lgtk_wasapi *a) {
    if (!a) return EINVAL;
    a->command = CLOSE;
    SetEvent(a->go);
    WaitForSingleObject(a->thread, INFINITE);
    discard(a);
    return 0;
}
#endif
