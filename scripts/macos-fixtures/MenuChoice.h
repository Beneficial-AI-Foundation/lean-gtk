/* A choice in the menu bar for Menus.lean, from any thread but the main one (docs/menu-choice-plan.md §5.5).
   MenuChoice.m makes it with AppKit and MenuChoiceFake.c with the stand-in. */
#ifndef LGTK_MENU_CHOICE_H
#define LGTK_MENU_CHOICE_H
#include <stddef.h>
/* Whether the menu bar is that of AppKit. */
int lgtk_menu_real(void);
/* Choose the row with this title in a menu of the program. 0, or ENOENT without such a row, EACCES if it is
   disabled, or EDEADLK on the main thread. The record of the choice is in the queue of the shim afterwards. */
int lgtk_menu_choose(const char *title);
/* One line about the menu bar, for the log. */
void lgtk_menu_state(char *out, size_t size);
#endif
