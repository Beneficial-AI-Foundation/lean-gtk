/* Made key events for Field.lean, from any thread but the main one. FieldKeys.m has them for AppKit and
   FieldFake.c for the stand-in. */
#ifndef LGTK_FIELD_KEYS_H
#define LGTK_FIELD_KEYS_H
#include <stddef.h>
#include <stdint.h>
/* A press and a release. 0, or 1 if they did not go through NSApplication, or -1 without a window. */
int lgtk_field_key(uint16_t code, uint32_t flags, const char *text);
/* Bring the window to the front. 1 if it has the keyboard. */
int lgtk_field_front(void);
/* One line about the application, for the log. */
void lgtk_field_state(char *out, size_t size);
#endif
