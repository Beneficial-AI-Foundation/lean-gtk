/* Choices in the installed menu bar for Menus.lean, made in this process (docs/menu-choice-plan.md §5.5). They need
   no permission and touch neither the clipboard nor the pointer. The caller waits for the main thread, which never
   waits for a worker (c/macos/lgtk_appkit.m), so this cannot be a deadlock. */
#import <AppKit/AppKit.h>
#import <dispatch/dispatch.h>
#include "MenuChoice.h"
#include <errno.h>
#include <pthread.h>
#include <stdio.h>

int lgtk_menu_real(void) { return 1; }

int lgtk_menu_choose(const char *title) {
    if (pthread_main_np()) return EDEADLK;
    __block int code = ENOENT;
    dispatch_sync(dispatch_get_main_queue(), ^{
        @autoreleasepool {
            NSString *wanted = [NSString stringWithUTF8String:title];
            NSMenu *bar = NSApp.mainMenu;
            /* The first menu is that of the application, with rows of its own. */
            for (NSInteger i = 1; wanted && i < bar.numberOfItems; ++i) {
                NSMenu *menu = [bar itemAtIndex:i].submenu;
                for (NSInteger j = 0; j < menu.numberOfItems; ++j) {
                    NSMenuItem *row = [menu itemAtIndex:j];
                    if (![row.title isEqualToString:wanted]) continue;
                    code = row.enabled ? 0 : EACCES;
                    if (!code) [menu performActionForItemAtIndex:j];
                    return;
                }
            }
        }
    });
    return code;
}

void lgtk_menu_state(char *out, size_t size) {
    if (pthread_main_np()) { snprintf(out, size, "AppKit: asked on the main thread"); return; }
    dispatch_sync(dispatch_get_main_queue(), ^{
        @autoreleasepool {
            NSMutableString *rows = [NSMutableString new];
            NSMenu *bar = NSApp.mainMenu;
            for (NSInteger i = 1; i < bar.numberOfItems; ++i) {
                NSMenu *menu = [bar itemAtIndex:i].submenu;
                [rows appendFormat:@" [%@]", menu.title];
                for (NSInteger j = 0; j < menu.numberOfItems; ++j) {
                    NSMenuItem *row = [menu itemAtIndex:j];
                    [rows appendFormat:@" %@%s", row.title, row.enabled ? "" : " (disabled)"];
                }
            }
            snprintf(out, size, "AppKit: active %d, menu bar %d, its menus:%s", NSApp.active, bar != nil,
                     rows.UTF8String);
        }
    });
}
