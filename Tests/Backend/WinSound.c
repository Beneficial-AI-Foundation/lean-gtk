/* docs/windows.md (22.10); Plan.md §4.15 M-7, M-8. c/win/lgtk_wasapi.c, compiled into this file.

   Without an argument the device is a stand-in for the four interfaces that the shim uses: it plays
   as many frames as the test says, keeps every byte, and fails on demand. With `device` the shim
   plays one second on the real default device, so quietly that nobody hears it, or finds that there
   is none. */
#define INITGUID
#define COBJMACROS
#define WIN32_LEAN_AND_MEAN
#include <windows.h>
#include <objbase.h>
#include <mmdeviceapi.h>
#include <audioclient.h>

static int real; /* use the real device */
static HRESULT fake_create(REFCLSID, LPUNKNOWN, DWORD, REFIID, LPVOID *);
#define CoCreateInstance fake_create
#include "../../c/win/lgtk_wasapi.c"
#undef CoCreateInstance
#include <stdio.h>

#define CHECK(x) do { checks++; if (!(x)) { \
    printf("win-sound: line %d: %s\n", __LINE__, #x); exit(1); } } while (0)
static int checks;

/* ---- The stand-in ---- */

enum { CREATE, ENDPOINT, ACTIVATE, INITIALIZE, EVENT, ROOM, SERVICE, START, STOP, RESET, PADDING, TAKE,
       GIVE, CALLS };
enum { KEPT = 1 << 22, EXTRA = 7 };

static struct {
    CRITICAL_SECTION lock;
    int alive;              /* interfaces not released */
    int clients;            /* opened so far */
    HRESULT fail[CALLS];    /* what the next call answers; 0 is success, and it happens once */
    int always;             /* or every time */
    WAVEFORMATEX format;
    HANDLE tick;
    int running;
    volatile int looks;     /* at the padding */
    UINT32 size, waiting, lent;
    uint8_t *buffer;        /* waiting frames, oldest first */
    uint8_t *heard;
    size_t length;
} fake;

static HRESULT failing(int call) {
    EnterCriticalSection(&fake.lock);
    HRESULT r = fake.fail[call];
    if (!fake.always) fake.fail[call] = 0;
    LeaveCriticalSection(&fake.lock);
    return r;
}
#define MAY_FAIL(call) do { HRESULT r = failing(call); if (r) return r; } while (0)

static ULONG STDMETHODCALLTYPE let_go(void *this) {
    (void)this;
    return (ULONG)InterlockedDecrement((LONG *)&fake.alive);
}
static void made(void) { InterlockedIncrement((LONG *)&fake.alive); }

static HRESULT STDMETHODCALLTYPE take(IAudioRenderClient *this, UINT32 n, BYTE **out) {
    (void)this;
    MAY_FAIL(TAKE);
    CHECK(n && !fake.lent && n + fake.waiting <= fake.size);
    fake.lent = n;
    *out = fake.buffer + (size_t)fake.waiting * fake.format.nBlockAlign;
    return S_OK;
}
static HRESULT STDMETHODCALLTYPE give(IAudioRenderClient *this, UINT32 n, DWORD flags) {
    (void)this;
    CHECK(n == fake.lent && !flags);
    fake.lent = 0;
    MAY_FAIL(GIVE);
    EnterCriticalSection(&fake.lock);
    fake.waiting += n;
    LeaveCriticalSection(&fake.lock);
    return S_OK;
}
static IAudioRenderClientVtbl out_table = {.Release = (void *)let_go, .GetBuffer = take, .ReleaseBuffer = give};
static IAudioRenderClient out_object = {&out_table};

static HRESULT STDMETHODCALLTYPE initialize(IAudioClient *this, AUDCLNT_SHAREMODE mode, DWORD flags,
        REFERENCE_TIME time, REFERENCE_TIME period, const WAVEFORMATEX *format, LPCGUID session) {
    (void)this;
    MAY_FAIL(INITIALIZE);
    CHECK(mode == AUDCLNT_SHAREMODE_SHARED && flags == 0x88040000u && !period && !session);
    CHECK(format->wFormatTag == 1 && !format->cbSize);
    CHECK(format->nBlockAlign == format->nChannels * format->wBitsPerSample / 8);
    CHECK(format->nAvgBytesPerSec == format->nSamplesPerSec * format->nBlockAlign);
    fake.format = *format;
    /* Windows may give more than was asked for. */
    fake.size = (UINT32)(time * format->nSamplesPerSec / 10000000) + EXTRA;
    fake.waiting = fake.lent = 0;
    fake.running = 0;
    fake.clients++;
    free(fake.buffer);
    CHECK((fake.buffer = malloc((size_t)fake.size * format->nBlockAlign)));
    return S_OK;
}
static HRESULT STDMETHODCALLTYPE set_event(IAudioClient *this, HANDLE event) {
    (void)this;
    MAY_FAIL(EVENT);
    fake.tick = event;
    return S_OK;
}
static HRESULT STDMETHODCALLTYPE get_size(IAudioClient *this, UINT32 *n) {
    (void)this;
    MAY_FAIL(ROOM);
    *n = fake.size;
    return S_OK;
}
static HRESULT STDMETHODCALLTYPE get_service(IAudioClient *this, REFIID id, void **out) {
    (void)this;
    MAY_FAIL(SERVICE);
    CHECK(IsEqualGUID(id, &IID_IAudioRenderClient));
    made();
    *out = &out_object;
    return S_OK;
}
static HRESULT STDMETHODCALLTYPE get_padding(IAudioClient *this, UINT32 *n) {
    (void)this;
    EnterCriticalSection(&fake.lock);
    *n = fake.waiting;
    fake.looks++;
    LeaveCriticalSection(&fake.lock);
    MAY_FAIL(PADDING);
    return S_OK;
}
static HRESULT STDMETHODCALLTYPE start_client(IAudioClient *this) {
    (void)this;
    MAY_FAIL(START);
    CHECK(!fake.running && fake.waiting); /* never started empty, or twice */
    fake.running = 1;
    return S_OK;
}
static HRESULT STDMETHODCALLTYPE stop_client(IAudioClient *this) {
    (void)this;
    MAY_FAIL(STOP);
    fake.running = 0;
    return S_OK;
}
static HRESULT STDMETHODCALLTYPE reset_client(IAudioClient *this) {
    (void)this;
    MAY_FAIL(RESET);
    CHECK(!fake.running);
    fake.waiting = 0;
    return S_OK;
}
static IAudioClientVtbl client_table = {.Release = (void *)let_go, .Initialize = initialize,
    .GetBufferSize = get_size, .GetCurrentPadding = get_padding, .Start = start_client,
    .Stop = stop_client, .Reset = reset_client, .SetEventHandle = set_event, .GetService = get_service};
static IAudioClient client_object = {&client_table};

static HRESULT STDMETHODCALLTYPE activate(IMMDevice *this, REFIID id, DWORD context, PROPVARIANT *p, void **out) {
    (void)this; (void)context;
    MAY_FAIL(ACTIVATE);
    CHECK(IsEqualGUID(id, &IID_IAudioClient) && !p);
    made();
    *out = &client_object;
    return S_OK;
}
static IMMDeviceVtbl device_table = {.Release = (void *)let_go, .Activate = activate};
static IMMDevice device_object = {&device_table};

static HRESULT STDMETHODCALLTYPE endpoint(IMMDeviceEnumerator *this, EDataFlow flow, ERole role, IMMDevice **out) {
    (void)this;
    MAY_FAIL(ENDPOINT);
    CHECK(flow == eRender && role == eConsole); /* never a microphone */
    made();
    *out = &device_object;
    return S_OK;
}
static IMMDeviceEnumeratorVtbl all_table = {.Release = (void *)let_go, .GetDefaultAudioEndpoint = endpoint};
static IMMDeviceEnumerator all_object = {&all_table};

static HRESULT fake_create(REFCLSID class, LPUNKNOWN outer, DWORD context, REFIID id, LPVOID *out) {
    if (real) return CoCreateInstance(class, outer, context, id, out);
    MAY_FAIL(CREATE);
    CHECK(IsEqualGUID(class, &CLSID_MMDeviceEnumerator) && !outer && IsEqualGUID(id, &IID_IMMDeviceEnumerator));
    made();
    *out = &all_object;
    return S_OK;
}

/* ---- Tools ---- */

static lgtk_wasapi *make(uint32_t channels, uint32_t bits, uint32_t ring, uint32_t period) {
    lgtk_wasapi *a = NULL;
    int32_t detail = 1;
    fake.length = 0;
    CHECK(!lgtk_wasapi_open(&a, 48000, channels, bits, ring, period, &detail) && a && !detail);
    return a;
}

/* Tell the shim, and wait until it has looked `n` times more. */
static void tick(int n) {
    int before = fake.looks;
    SetEvent(fake.tick);
    for (ULONGLONG end = GetTickCount64() + 5000; fake.looks < before + n; SwitchToThread())
        if (GetTickCount64() > end) CHECK(!"the shim looks at the device");
}

/* The device plays n frames. The second look proves that the first has been served. */
static void play(uint32_t n) {
    size_t frame = fake.format.nBlockAlign;
    EnterCriticalSection(&fake.lock);
    CHECK(fake.running && n <= fake.waiting && fake.length + n * frame <= KEPT);
    memcpy(fake.heard + fake.length, fake.buffer, n * frame);
    fake.length += n * frame;
    fake.waiting -= n;
    memmove(fake.buffer, fake.buffer + n * frame, fake.waiting * frame);
    LeaveCriticalSection(&fake.lock);
    tick(1);
    tick(1);
}

static lgtk_wasapi_status_t look(lgtk_wasapi *a, lgtk_wasapi_status_t *last) {
    lgtk_wasapi_status_t s;
    CHECK(!lgtk_wasapi_status(a, &s));
    CHECK(s.version == 1 && s.flags <= 1 && s.capacity == a->capacity);
    CHECK(s.finished <= s.taken && s.taken <= s.written && s.flushed <= s.written);
    CHECK(s.written - s.taken <= s.capacity);
    if (last) {
        CHECK(s.finished >= last->finished && s.taken >= last->taken && s.written >= last->written);
        CHECK(s.flushed >= last->flushed && s.underruns >= last->underruns && s.silence >= last->silence);
        *last = s;
    }
    return s;
}

/* A frame of the pattern is never silence. */
static void pattern(uint8_t *out, uint32_t frame, uint32_t from, uint32_t n) {
    for (uint32_t i = 0; i < n; i++) {
        uint32_t x = from + i;
        if (frame == 1) out[i] = (uint8_t)(x % 127 + 1);
        else if (frame == 2) { uint16_t v = (uint16_t)(x % 32749 + 1); memcpy(out + 2 * i, &v, 2); }
        else { x++; memcpy(out + 4 * i, &x, 4); }
    }
}

static uint32_t put_pattern(lgtk_wasapi *a, uint32_t from, uint32_t n) {
    uint8_t *data = malloc((size_t)n * a->frame);
    uint32_t took = UINT32_MAX;
    CHECK(data);
    pattern(data, a->frame, from, n);
    CHECK(!lgtk_wasapi_write(a, data, (size_t)n * a->frame, &took) && took <= n);
    free(data);
    return took;
}

/* What was played is the pattern from `from` to `to` in order, with silence between. */
static void compare(lgtk_wasapi *a, uint32_t from, uint32_t to) {
    uint8_t none[4], want[4];
    memset(none, a->silence_byte, sizeof none);
    for (size_t at = 0; at < fake.length; at += a->frame) {
        if (!memcmp(fake.heard + at, none, a->frame)) continue;
        pattern(want, a->frame, from++, 1);
        CHECK(!memcmp(fake.heard + at, want, a->frame));
    }
    CHECK(from == to);
}

static void drop(lgtk_wasapi *a) {
    CHECK(!lgtk_wasapi_close(a));
    CHECK(!fake.alive);
}

/* ---- Tests ---- */

static void refusals(void) {
    static const uint32_t bad[][5] = {{0, 1, 16, 8, 8}, {192001, 1, 16, 8, 8}, {8000, 0, 16, 8, 8},
        {8000, 3, 16, 8, 8}, {8000, 1, 24, 8, 8}, {8000, 1, 16, 0, 8}, {8000, 1, 16, (1 << 20) + 1, 8},
        {8000, 1, 16, 8, 0}, {8000, 1, 16, 8, 65537}, {8000, 2, 16, UINT32_MAX, UINT32_MAX}};
    lgtk_wasapi *a;
    int32_t d;
    uint32_t n;
    for (size_t i = 0; i < sizeof bad / sizeof *bad; ++i) {
        a = (lgtk_wasapi *)&n;
        CHECK(lgtk_wasapi_open(&a, bad[i][0], bad[i][1], bad[i][2], bad[i][3], bad[i][4], &d) == EINVAL && !a);
    }
    CHECK(lgtk_wasapi_open(NULL, 8000, 1, 16, 8, 8, &d) == EINVAL);
    CHECK(lgtk_wasapi_open(&a, 8000, 1, 16, 8, 8, NULL) == EINVAL);
    CHECK(lgtk_wasapi_write(NULL, NULL, 0, &n) == EINVAL && lgtk_wasapi_status(NULL, NULL) == EINVAL);
    CHECK(lgtk_wasapi_pause(NULL, 1) == EINVAL && lgtk_wasapi_flush(NULL) == EINVAL);
    CHECK(lgtk_wasapi_close(NULL) == EINVAL);
    a = make(2, 16, 1 << 20, 1 << 16); /* the largest */
    uint8_t few[8] = {0};
    CHECK(lgtk_wasapi_write(a, few, 3, &n) == EINVAL && lgtk_wasapi_write(a, NULL, 4, &n) == EINVAL);
    CHECK(lgtk_wasapi_write(a, few, 4, NULL) == EINVAL && lgtk_wasapi_status(a, NULL) == EINVAL);
    CHECK(!lgtk_wasapi_write(a, NULL, 0, &n) && !n && !lgtk_wasapi_write(a, few, 8, &n) && n == 2);
    drop(a);
    /* Every step of opening can fail, and leaves nothing open. */
    for (int call = 0; call < CALLS; ++call) {
        if (call == STOP || call == RESET) continue;
        fake.fail[call] = E_FAIL;
        a = (lgtk_wasapi *)&n;
        CHECK(lgtk_wasapi_open(&a, 8000, 1, 16, 8, 8, &d) == EIO && !a && d == E_FAIL && !fake.alive);
        CHECK(!fake.fail[call]);
    }
}

/* Step by step, so that every counter is known. The device holds 3 * 16 + 7 = 55 frames. */
static void steps(uint32_t channels, uint32_t bits) {
    lgtk_wasapi *a = make(channels, bits, 100, 16);
    lgtk_wasapi_status_t s = look(a, NULL);
    CHECK(fake.size == 55 && s.silence == 55 && !s.underruns && !s.written && !s.error);
    CHECK(put_pattern(a, 0, 130) == 100 && !put_pattern(a, 100, 1)); /* full */
    play(20);
    s = look(a, &s);
    CHECK(s.taken == 20 && !s.finished && !s.underruns);
    play(35); /* the silence is over */
    s = look(a, &s);
    CHECK(s.taken == 55 && s.finished == 0);
    play(10);
    s = look(a, &s);
    CHECK(s.finished == 10 && s.taken == 65);
    CHECK(put_pattern(a, 100, 100) == 65); /* over the end of the ring */
    play(55);
    play(55);
    s = look(a, &s);
    CHECK(s.finished == 120 && s.taken == 165 && s.underruns == 1 && s.silence == 65);
    play(55); /* 45 frames of sound, 10 of silence */
    s = look(a, &s);
    CHECK(s.finished == 165 && s.underruns == 1 && s.silence == 120);
    compare(a, 0, 165);
    /* Hold: nothing is asked for, and what the device has stays there. */
    CHECK(put_pattern(a, 165, 30) == 30);
    play(55);
    CHECK(!lgtk_wasapi_pause(a, 1) && !lgtk_wasapi_pause(a, 1) && !fake.running);
    s = look(a, &s);
    CHECK(s.flags == 1 && s.taken == 195 && s.finished == 165);
    int looks = fake.looks;
    Sleep(30);
    CHECK(looks == fake.looks);
    CHECK(!lgtk_wasapi_pause(a, 0) && !lgtk_wasapi_pause(a, 0) && fake.running);
    play(30);
    s = look(a, &s);
    CHECK(!s.flags && s.finished == 195);
    compare(a, 0, 195);
    /* A flush throws away the ring and the device's buffer, also while held. */
    CHECK(put_pattern(a, 195, 80) == 80);
    play(40);
    CHECK(!lgtk_wasapi_flush(a) && fake.running);
    s = look(a, &s);
    CHECK(s.flushed == 275 && s.finished == 275 && s.taken == 275);
    fake.length = 0;
    CHECK(put_pattern(a, 275, 5) == 5 && !lgtk_wasapi_pause(a, 1) && !lgtk_wasapi_flush(a) && !fake.running);
    CHECK(put_pattern(a, 280, 100) == 100 && !lgtk_wasapi_pause(a, 0));
    play(55);
    play(55);
    s = look(a, &s);
    CHECK(s.flushed == 280 && s.finished == 380);
    compare(a, 280, 380);
    drop(a);
}

/* Many small pieces of sound and silence, more than the shim keeps apart. Then it waits until the
   device has played some of them; the ring is full for a while, and nothing is lost. */
static void crumbs(void) {
    lgtk_wasapi *a = make(1, 16, 64, 200);
    lgtk_wasapi_status_t s = look(a, NULL);
    uint32_t sent = 0;
    for (int i = 0; i < 400; ++i) {
        sent += put_pattern(a, sent, 1);
        play(fake.waiting < 3 ? fake.waiting : 3);
        look(a, &s);
    }
    for (int i = 0; i < 4; ++i) play(fake.waiting);
    look(a, &s);
    CHECK(sent > 100 && s.finished == sent);
    compare(a, 0, sent);
    drop(a);
}

static void failures(void) {
    static const HRESULT gone[] = {AUDCLNT_E_DEVICE_INVALIDATED, AUDCLNT_E_RESOURCES_INVALIDATED,
                                   AUDCLNT_E_SERVICE_NOT_RUNNING};
    /* The device goes away and another one takes over. The ring is played to its end. */
    for (int i = 0; i < 3; ++i) {
        lgtk_wasapi *a = make(2, 16, 100, 16);
        lgtk_wasapi_status_t s = look(a, NULL);
        int clients = fake.clients;
        CHECK(put_pattern(a, 0, 100) == 100);
        play(55);
        fake.length = 0;
        fake.fail[i == 1 ? TAKE : PADDING] = gone[i];
        if (i == 1) fake.waiting = 0;
        tick(2); /* the failure, and the first look at the new device */
        tick(1); /* once this is served, the new device has been started */
        s = look(a, &s);
        CHECK(fake.clients == clients + 1 && fake.running && !s.error && s.finished >= 55);
        play(45);
        play(1);
        s = look(a, &s);
        CHECK(s.finished == 100 && !s.error);
        compare(a, 55, 100);
        /* Also while it is held. */
        CHECK(!lgtk_wasapi_pause(a, 1));
        fake.fail[PADDING] = gone[i];
        CHECK(!lgtk_wasapi_pause(a, 0) && fake.running && fake.clients == clients + 2);
        fake.fail[STOP] = gone[i];
        CHECK(!lgtk_wasapi_pause(a, 1) && !fake.running && fake.clients == clients + 3);
        drop(a);
    }
    /* No other device, and other failures: the sound ends, commands are answered, nothing leaks. */
    for (int call = START; call < CALLS; ++call) {
        lgtk_wasapi *a = make(1, 8, 100, 16);
        lgtk_wasapi_status_t s = look(a, NULL);
        CHECK(put_pattern(a, 0, 100) == 100);
        play(20);
        HRESULT wanted = call == PADDING ? HRESULT_FROM_WIN32(ERROR_NOT_FOUND) : E_FAIL;
        fake.fail[call] = call == PADDING ? gone[0] : E_FAIL;
        if (call == PADDING) fake.fail[ENDPOINT] = wanted;
        int result = call == START || call == RESET ? lgtk_wasapi_flush(a)
            : call == STOP ? lgtk_wasapi_pause(a, 1) : EIO;
        if (call >= PADDING) {
            fake.waiting = 0;
            SetEvent(fake.tick);
            for (int i = 0; !look(a, &s).error; ++i) { CHECK(i < 5000); Sleep(1); }
        }
        s = look(a, &s);
        CHECK(result == EIO && s.error == wanted && s.finished == s.taken && !fake.alive);
        CHECK(lgtk_wasapi_pause(a, 1) == EIO && lgtk_wasapi_flush(a) == EIO);
        put_pattern(a, 0, 10);
        CHECK(look(a, &s).error == wanted);
        drop(a);
    }
}

/* Writes, pauses, flushes and a device that plays, all at once. */
static volatile LONG over;
static DWORD WINAPI player(void *argument) {
    (void)argument;
    while (!over) {
        EnterCriticalSection(&fake.lock);
        if (fake.running && !fake.lent) {
            fake.waiting -= fake.waiting < 30 ? fake.waiting : 30;
            SetEvent(fake.tick);
        }
        LeaveCriticalSection(&fake.lock);
        SwitchToThread();
    }
    return 0;
}
static void crowd(void) {
    lgtk_wasapi *a = make(2, 16, 500, 64);
    lgtk_wasapi_status_t s = look(a, NULL);
    HANDLE thread = CreateThread(NULL, 0, player, NULL, 0, NULL);
    CHECK(thread);
    ULONGLONG end = GetTickCount64() + 1500;
    uint32_t sent = 0, n = 0;
    while (GetTickCount64() < end) {
        sent += put_pattern(a, sent, ++n % 97);
        look(a, &s);
        if (n % 211 == 0) CHECK(!lgtk_wasapi_flush(a));
        if (n % 307 == 0) CHECK(!lgtk_wasapi_pause(a, 1) && !lgtk_wasapi_pause(a, 0));
    }
    for (int i = 0; look(a, &s).finished < sent; ++i) { CHECK(i < 5000); Sleep(1); }
    CHECK(s.written == sent && !s.error);
    over = 1;
    WaitForSingleObject(thread, INFINITE);
    CloseHandle(thread);
    drop(a);
}

static int device(void) {
    lgtk_wasapi *a = NULL;
    int32_t detail = 0;
    real = 1;
    int code = lgtk_wasapi_open(&a, 48000, 2, 16, 48000, 480, &detail);
    if (code) {
        CHECK(code == EIO && !a);
        printf("win-sound: no sound device here (0x%08X); the real one is SKIPPED\n", (unsigned)detail);
        return detail == HRESULT_FROM_WIN32(ERROR_NOT_FOUND) || detail == AUDCLNT_E_SERVICE_NOT_RUNNING ? 0 : 1;
    }
    lgtk_wasapi_status_t s = look(a, NULL);
    int16_t *tone = calloc(48000, 4);
    uint32_t n = 0;
    CHECK(tone);
    for (int i = 0; i < 96000; ++i) tone[i] = (int16_t)(i / 96 % 2 ? 1 : -1); /* the least there is */
    CHECK(!lgtk_wasapi_write(a, (const uint8_t *)tone, 48000 * 4, &n) && n == 48000);
    ULONGLONG begin = GetTickCount64();
    while (look(a, &s).finished < 48000 && GetTickCount64() < begin + 5000) Sleep(5);
    unsigned ms = (unsigned)(GetTickCount64() - begin);
    CHECK(s.finished == 48000 && !s.error);
    CHECK(ms > 900 && ms < 1500); /* the device sets the pace */
    CHECK(!lgtk_wasapi_pause(a, 1) && !lgtk_wasapi_flush(a) && !lgtk_wasapi_pause(a, 0));
    look(a, &s);
    CHECK(!lgtk_wasapi_close(a));
    free(tone);
    printf("win-sound: the real device played one second in %u ms\n", ms);
    return 0;
}

int main(int argc, char **argv) {
    if (argc > 1 && !strcmp(argv[1], "device")) return device();
    InitializeCriticalSection(&fake.lock);
    CHECK((fake.heard = malloc(KEPT)));
    refusals();
    steps(1, 8);
    steps(1, 16);
    steps(2, 8);
    steps(2, 16);
    crumbs();
    failures();
    crowd();
    free(fake.heard);
    free(fake.buffer);
    printf("win-sound: ok, %d checks\n", checks);
    return 0;
}
