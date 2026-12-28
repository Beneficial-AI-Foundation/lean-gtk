/* A block of input for Bursts.lean, from any thread but the main one (docs/macos-frames-plan.md §5.5).
   BurstInput.m makes it with AppKit and BurstFake.c with the stand-in. */
#ifndef LGTK_BURST_INPUT_H
#define LGTK_BURST_INPUT_H
#include <stddef.h>
#include <stdint.h>
/* Bursts.lean has the same numbers. */
enum {
    LGTK_BURST_ENTER, LGTK_BURST_MOVE, LGTK_BURST_DRAG, LGTK_BURST_DOWN, LGTK_BURST_UP,
    LGTK_BURST_KEY_DOWN, LGTK_BURST_KEY_UP,
    LGTK_BURST_SCROLL, /* precise, as from a trackpad: a and b are the distances in pixels */
    LGTK_BURST_WHEEL,  /* not precise, a click of a wheel: a and b are the distances in lines */
    LGTK_BURST_PINCH,  /* a is the NSEventPhase, b the magnification in 1/65536 */
    LGTK_BURST_KINDS
};
/* One event at x, y in whole points from the top left of the content. For a key a is its code and b an ASCII
   character. */
typedef struct { int32_t kind, x, y, a, b; } lgtk_burst_step;
/* Whether the window is one of AppKit. */
int lgtk_burst_real(void);
/* Bring the window to the front. 1 if it has the keyboard. */
int lgtk_burst_front(void);
/* Make these events and hand them to the content of the window, one after the other in one block on the main
   thread. The caller waits, so if it is the worker, all records are in the ring before it reads one. 0, or an
   errno: ENOENT without the window, EPROTO if AppKit made an event of another kind than asked, ERANGE if an event
   cannot be put at its place, EDEADLK on the main thread. A full ring is no error here: the shim keeps that fault. */
int lgtk_burst_send(const lgtk_burst_step *steps, size_t count);
/* The sum of the vertical distances of the last block in 1/64 points, as the events say it and not as asked. */
int32_t lgtk_burst_distance(void);
/* The first event of each kind since the last call, as the event describes itself. Of the pinches the first one
   that changes something. */
void lgtk_burst_said(char *out, size_t size);
/* One line about the window, for the log. */
void lgtk_burst_state(char *out, size_t size);
#endif
