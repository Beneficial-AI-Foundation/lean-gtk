/* docs/sound-plan.md §8; Plan.md §4.15 M-8. The offline render: known sound goes
   through the ring, the real callback and an output queue without a device, and
   has to come out byte for byte. Built by scripts/macos-sound.sh against the real
   AudioToolbox, and with LGTK_FAKE against that of Tests/Backend/MacAudio.c, which
   only checks this program. Every case runs, and says what it found. */
#ifdef LGTK_FAKE
#define _DEFAULT_SOURCE
#define main shim_replay
#include "../../Tests/Backend/MacAudio.c"
#undef main
#else
#include "lgtk_audio.h"
#include <stdio.h>
#include <string.h>
#include <unistd.h>
#endif

enum { PERIOD = 512, LEAD = LGTK_AUDIO_BUFFERS * PERIOD, SOUND = 3000, TAIL = 700,
       TOTAL = LEAD + SOUND + TAIL };

static void status_code(const char *what, int32_t code) {
    char c[4];
    for (int i = 0; i < 4; i++) {
        c[i] = (char)((uint32_t)code >> (24 - 8 * i) & 0xff);
        if (c[i] < 0x20 || c[i] > 0x7e) c[i] = '.';
    }
    printf("    %s: OSStatus %d '%.4s' 0x%08x\n", what, (int)code, c, (unsigned)code);
}

static void bytes(const char *what, const uint8_t *p, size_t n) {
    printf("    %s", what);
    for (size_t i = 0; i < n; i++) printf(" %02x", p[i]);
    printf("\n");
}

static uint32_t least(uint32_t a, uint32_t b) { return a < b ? a : b; }

/* 0 if the sound came through. */
static int pass(uint32_t rate, uint32_t channels, uint32_t bits) {
    static uint8_t in[4 * SOUND], out[4 * (TOTAL + PERIOD)];
    const uint8_t quiet = bits == 8 ? 0x80 : 0;
    const uint32_t frame = channels * bits / 8;
    lgtk_audio *a = NULL;
    lgtk_audio_status_t s = {0};
    int32_t detail = 0;
    uint32_t n = 0, got = 0, lead = 0, bad = 0;
    printf("  %u Hz, %u channels, %u bits\n", rate, channels, bits);
    /* No byte is that of silence, and neighbours differ. */
    for (size_t i = 0; i < SOUND * frame; i++) in[i] = (uint8_t)(i * 37 % 127 + 1);
    memset(out, 0xee, sizeof out);
    int code = lgtk_audio_open(&a, rate, channels, bits, 4096, PERIOD, &detail);
    if (code) {
        printf("    open: errno %d (%s)\n", code, strerror(code));
        status_code("open", detail);
        return 1;
    }
    code = lgtk_audio_write(a, in, SOUND * frame, &n);
    if (code || n != SOUND) {
        printf("    write: errno %d, accepted %u of %u frames\n", code, n, (unsigned)SOUND);
        lgtk_audio_close(a);
        return 1;
    }
    /* The first call asks for nothing, as in Apple's example. */
    for (int empty = 0, first = 1; got < TOTAL && empty < 8; first = 0) {
        uint32_t want = first ? 0 : least(PERIOD - 100, TOTAL - got);
        code = lgtk_audio_render(a, out + (size_t)got * frame, want, &n);
        if (code) {
            printf("    render at frame %u: errno %d (%s)\n", got, code, strerror(code));
            lgtk_audio_status(a, &s);
            status_code("render", s.error);
            lgtk_audio_close(a);
            return 1;
        }
        empty = n || first ? 0 : empty + 1;
        got += n;
    }
    lgtk_audio_status(a, &s);
    printf("    rendered %u of %u frames; status: written %llu taken %llu finished %llu"
           " underruns %llu silence %llu\n", got, (unsigned)TOTAL,
           (unsigned long long)s.written, (unsigned long long)s.taken,
           (unsigned long long)s.finished, (unsigned long long)s.underruns,
           (unsigned long long)s.silence);
    if (s.error) { status_code("status", s.error); bad = 1; }
    code = lgtk_audio_close(a);
    if (code) { printf("    close: errno %d (%s)\n", code, strerror(code)); bad = 1; }
    while (lead < got * frame && out[lead] == quiet) lead++;
    if (lead == got * frame) { printf("    only silence came out\n"); return 1; }
    printf("    leading silence: %u bytes, %u frames, expected %u\n", lead, lead / frame, (unsigned)LEAD);
    if (lead != LEAD * frame) bad = 1;
    uint32_t have = least(got * frame - lead, SOUND * frame), same = 0, wrong = 0;
    while (same < have && out[lead + same] == in[same]) same++;
    for (uint32_t i = 0; i < have; i++) wrong += out[lead + i] != in[i];
    if (same < SOUND * frame) {
        uint32_t show = least(12, SOUND * frame - same);
        printf("    first difference at byte %u of the sound (frame %u); %u of %u bytes differ\n",
               same, same / frame, wrong + SOUND * frame - have, SOUND * frame);
        bytes("expected", in + same, show);
        bytes("got     ", out + lead + same, show);
        return 1;
    }
    for (uint32_t i = lead + SOUND * frame; i < got * frame; i++)
        if (out[i] != quiet) {
            printf("    byte %u after the sound is %02x and not silence\n",
                   i - lead - SOUND * frame, out[i]);
            return 1;
        }
    printf("    %u bytes of sound are the same%s\n", SOUND * frame, bad ? ", but see above" : "");
    return (int)bad;
}

int main(void) {
    setvbuf(stdout, NULL, _IOLBF, 0);
    alarm(60);
    int bad = pass(48000, 2, 16) + pass(44100, 1, 16) + pass(48000, 1, 8) + pass(22050, 2, 8);
    printf("offline render: %d of 4 cases failed\n", bad);
    return bad != 0;
}
