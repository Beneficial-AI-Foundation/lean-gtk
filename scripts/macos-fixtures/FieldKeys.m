/* Key events for Field.lean, made in this process. They need no permission, unlike CGEventPost, and take the way
   of a real key from the queue of NSApplication on: the menu bar is asked first about a key with Command. */
#import <AppKit/AppKit.h>
#include "FieldKeys.h"
#include <stdio.h>

static int downs, ups; /* What NSApplication took from its queue. Main thread only. */
static id monitor;

static NSWindow *fieldWindow(void) {
    for (NSWindow *w in NSApp.windows)
        if (w.visible && [w.title isEqualToString:@"LeanGtk field"]) return w;
    return nil;
}

static void onMain(void (^work)(void)) {
    dispatch_sync(dispatch_get_main_queue(), ^{ @autoreleasepool { work(); } });
}

int lgtk_field_front(void) {
    __block int key = 0;
    onMain(^{
        if (!monitor)
            monitor = [NSEvent addLocalMonitorForEventsMatchingMask:NSEventMaskKeyDown | NSEventMaskKeyUp
                handler:^NSEvent *(NSEvent *e) {
                    if (e.type == NSEventTypeKeyDown) ++downs; else ++ups;
                    return e;
                }];
        NSWindow *w = fieldWindow();
        if (!w) return;
        if (!w.keyWindow) {
#pragma clang diagnostic push
#pragma clang diagnostic ignored "-Wdeprecated-declarations"
            [NSApp activateIgnoringOtherApps:YES];
#pragma clang diagnostic pop
            [w makeKeyAndOrderFront:nil];
        }
        key = w.keyWindow;
    });
    return key;
}

int lgtk_field_key(uint16_t code, uint32_t flags, const char *text) {
    __block int way = -1;
    onMain(^{
        NSWindow *w = fieldWindow();
        NSString *s = [NSString stringWithUTF8String:text];
        if (!w || !s) return;
        way = w.keyWindow ? 0 : 1;
        for (int up = 0; up < 2; ++up) {
            NSEvent *e = [NSEvent keyEventWithType:up ? NSEventTypeKeyUp : NSEventTypeKeyDown location:NSZeroPoint
                modifierFlags:flags timestamp:NSProcessInfo.processInfo.systemUptime windowNumber:w.windowNumber
                context:nil characters:s charactersIgnoringModifiers:s isARepeat:NO keyCode:code];
            if (!e) { way = -1; return; }
            if (!way) [NSApp postEvent:e atStart:NO];
            else if (up || !(flags & NSEventModifierFlagCommand) || ![NSApp.mainMenu performKeyEquivalent:e])
                [w sendEvent:e];
        }
    });
    return way;
}

void lgtk_field_state(char *out, size_t size) {
    onMain(^{
        NSWindow *w = fieldWindow();
        NSMutableString *keys = [NSMutableString new];
        for (NSMenuItem *top in NSApp.mainMenu.itemArray)
            for (NSMenuItem *row in top.submenu.itemArray)
                if (row.keyEquivalent.length) [keys appendFormat:@" %@=%@", row.title, row.keyEquivalent];
        snprintf(out, size, "AppKit: active %d, window %d, key window %d, first responder %s, "
                 "key events taken %d down %d up, keys of menu rows:%s", NSApp.active, w != nil, w.keyWindow,
                 w.firstResponder ? NSStringFromClass([w.firstResponder class]).UTF8String : "none",
                 downs, ups, keys.UTF8String);
    });
}
