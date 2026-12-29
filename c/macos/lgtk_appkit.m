/* Plan.md §3.4, §4.10 B-9, R-NES-6. Compile with ARC.
   The process main thread runs AppKit. The original executable main may
   block inside lean_run_main. No AppKit callback enters Lean or waits on
   the client, and no caller waits on the main queue holding the ring lock. */
#import <AppKit/AppKit.h>
#import <IOSurface/IOSurface.h>
#import <QuartzCore/QuartzCore.h>
#import <dispatch/dispatch.h>
#include <errno.h>
#include <float.h>
#include <limits.h>
#include <math.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdbool.h>
#ifdef LGTK_TEST
#include <stdio.h>
#endif
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include "lgtk_appkit.h"

_Static_assert(sizeof(lgtk_mac_event) == 128, "unexpected event layout");

static atomic_bool lgtkRunning;
static NSWindow *lgtkWindow;
static CALayer *lgtkSurface;
static IOSurfaceRef lgtkSurfaces[LGTK_MAC_SURFACES]; /* Main thread only, each owned once. */
static pthread_mutex_t lgtkLock = PTHREAD_MUTEX_INITIALIZER;
static pthread_cond_t lgtkChanged = PTHREAD_COND_INITIALIZER;
static lgtk_mac_event lgtkRing[LGTK_MAC_EVENTS];
static uint8_t *lgtkActions[LGTK_MAC_EVENTS];
static size_t lgtkActionSizes[LGTK_MAC_EVENTS], lgtkActionBytes;
static size_t lgtkHead, lgtkUsed;
static int lgtkFault = ENOTCONN;
static BOOL lgtkRung; /* lgtk_mac_wake was called, and no wait has ended for it yet. */

/* lgtk_drop.inc */
static BOOL lgtkNotice(lgtk_mac_event *event);
static void lgtkForgetNotices(void);

/* lgtk_ime.inc */
static uint32_t lgtkEditor;    /* As lgtk_mac_ime set it, 0 for none. */
static uint32_t lgtkKeyEditor; /* The same, or what it was when the present key came. */
static void lgtkCancelText(void);
static void lgtkAcceptText(void);
static void lgtkForgetTyped(void);
static void lgtkSetEditor(uint32_t editor);

/* lgtk_pointer.inc */
static void lgtkShowCursor(void);
static void lgtkDropCursor(void);

/* lgtk_pinch.inc */
static void lgtkBreakPinch(void);

static void lgtkResetEvents(int error) {
    pthread_mutex_lock(&lgtkLock);
    for (size_t i = 0; i < LGTK_MAC_EVENTS; ++i) {
        free(lgtkActions[i]);
        lgtkActions[i] = NULL;
        lgtkActionSizes[i] = 0;
    }
    lgtkActionBytes = lgtkHead = lgtkUsed = 0;
    lgtkForgetNotices();
    lgtkFault = error;
    pthread_cond_broadcast(&lgtkChanged);
    pthread_mutex_unlock(&lgtkLock);
}

static BOOL lgtkPush(lgtk_mac_event e, int error, uint8_t *action, size_t size) {
    BOOL ok = NO;
    pthread_mutex_lock(&lgtkLock);
    if (!lgtkFault) {
        if (error) lgtkFault = error;
        else if (lgtkUsed == LGTK_MAC_EVENTS || size > LGTK_TRANSFER_CAP - lgtkActionBytes) lgtkFault = ENOBUFS;
        else {
            size_t i = (lgtkHead + lgtkUsed) % LGTK_MAC_EVENTS;
            lgtkRing[i] = e;
            lgtkActions[i] = action;
            lgtkActionSizes[i] = size;
            lgtkActionBytes += size;
            ok = YES;
            ++lgtkUsed;
        }
        pthread_cond_signal(&lgtkChanged);
    }
    pthread_mutex_unlock(&lgtkLock);
    if (!ok) free(action);
    return ok;
}

static void lgtkEnqueue(lgtk_mac_event e, int error) {
    lgtkPush(e, error, NULL, 0);
}

static void lgtkNotify(uint32_t tag) {
    lgtkEnqueue((lgtk_mac_event){.tag = tag}, 0);
}

void lgtk_mac_wake(void) {
    pthread_mutex_lock(&lgtkLock);
    lgtkRung = YES;
    pthread_cond_signal(&lgtkChanged);
    pthread_mutex_unlock(&lgtkLock);
}

int lgtk_mac_record(lgtk_mac_event *event, uint32_t ms, uint8_t **action, size_t *size) {
    if (!event || !action || !size) return EINVAL;
    *action = NULL;
    *size = 0;
    if (pthread_main_np()) return EDEADLK;
    pthread_mutex_lock(&lgtkLock);
    int err = 0;
    if (!lgtkUsed && !lgtkFault && !lgtkNotice(NULL) && !lgtkRung && ms) {
        struct timespec delay = {ms / 1000, (long)(ms % 1000) * 1000000};
        err = pthread_cond_timedwait_relative_np(&lgtkChanged, &lgtkLock, &delay);
    }
    if (lgtkFault) err = lgtkFault;
    else if (lgtkUsed) {
        *event = lgtkRing[lgtkHead];
        *action = lgtkActions[lgtkHead];
        *size = lgtkActionSizes[lgtkHead];
        lgtkActionBytes -= *size;
        lgtkActions[lgtkHead] = NULL;
        lgtkActionSizes[lgtkHead] = 0;
        lgtkHead = (lgtkHead + 1) % LGTK_MAC_EVENTS;
        --lgtkUsed;
        err = 0;
    } else if (lgtkNotice(event)) err = 0;
    else {
        if (!err || err == ETIMEDOUT) err = EAGAIN;
        lgtkRung = NO;
    }
    pthread_mutex_unlock(&lgtkLock);
    return err;
}

int lgtk_mac_next(lgtk_mac_event *event, uint32_t ms) {
    uint8_t *action = NULL;
    size_t size = 0;
    int code = lgtk_mac_record(event, ms, &action, &size);
    if (action) { free(action); return EPROTO; }
    return code;
}

/* Bound conversion before narrowing. Policy and stream repair belong to Lean. */
static BOOL lgtkFixed64(CGFloat n, int32_t *out) {
    double value = round(n * 64.0);
    if (!isfinite(value) || value < INT32_MIN || value > INT32_MAX) return NO;
    *out = (int32_t)value;
    return YES;
}

static void lgtkGeometry(void) {
    NSSize size = lgtkWindow.contentView.bounds.size;
    lgtk_mac_event e = {.tag = LGTK_MAC_GEOMETRY};
    int32_t scale = 0;
    BOOL ok = lgtkFixed64(size.width, &e.x) && lgtkFixed64(size.height, &e.y) &&
              lgtkFixed64(lgtkWindow.backingScaleFactor, &scale) && scale > 0;
    e.scale64 = (uint32_t)scale;
    lgtkEnqueue(e, ok ? 0 : ERANGE);
}

static int lgtkOnMain(int (^operation)(void));
#include "lgtk_ax.inc"

@interface LGTKSurfaceView : NSView <NSWindowDelegate>
- (void)keyboard:(NSEvent *)event tag:(uint32_t)tag;
@end
/* Keys that go down or up are here too. */
@interface LGTKSurfaceView (Input) <NSTextInputClient>
@end

@implementation LGTKSurfaceView
- (BOOL)acceptsFirstResponder { return YES; }
- (BOOL)isFlipped { return YES; }
- (id)accessibilityHitTest:(NSPoint)point {
    return lgtkHit(point) ?: [super accessibilityHitTest:point];
}
- (id)accessibilityFocusedUIElement {
    return lgtkFocused ?: [super accessibilityFocusedUIElement];
}

- (void)pointer:(NSEvent *)event tag:(uint32_t)tag {
    if (!lgtkWindow || lgtkWindow.contentView != self) return;
    if (event.modifierFlags > UINT32_MAX) { lgtkEnqueue((lgtk_mac_event){0}, ERANGE); return; }
    if (tag == LGTK_MAC_DOWN) lgtkAcceptText();
    NSPoint p = [self convertPoint:event.locationInWindow fromView:nil];
    lgtk_mac_event e = {.tag = tag, .modifiers = (uint32_t)event.modifierFlags};
    BOOL ok = lgtkFixed64(p.x, &e.x) && lgtkFixed64(p.y, &e.y);
    if (tag == LGTK_MAC_DOWN || tag == LGTK_MAC_UP) {
        NSInteger button = event.buttonNumber;
        if (button < 0 || button > UINT32_MAX) ok = NO;
        else e.code = (uint32_t)button;
    }
    if (tag == LGTK_MAC_SCROLL) {
        ok = ok && lgtkFixed64(event.scrollingDeltaX, &e.dx) && lgtkFixed64(event.scrollingDeltaY, &e.dy);
        e.precise = event.hasPreciseScrollingDeltas;
    }
    lgtk_mac_stamp(event.timestamp, &e);
    lgtkEnqueue(e, ok ? 0 : ERANGE);
}

- (void)mouseEntered:(NSEvent *)e { lgtkShowCursor(); [self pointer:e tag:LGTK_MAC_ENTER]; }
- (void)mouseExited:(NSEvent *)e { lgtkDropCursor(); [self pointer:e tag:LGTK_MAC_LEAVE]; }
- (void)mouseMoved:(NSEvent *)e { [self pointer:e tag:LGTK_MAC_MOVE]; }
- (void)mouseDragged:(NSEvent *)e { [self mouseMoved:e]; }
- (void)rightMouseDragged:(NSEvent *)e { [self mouseMoved:e]; }
- (void)otherMouseDragged:(NSEvent *)e { [self mouseMoved:e]; }
- (void)mouseDown:(NSEvent *)e { [self pointer:e tag:LGTK_MAC_DOWN]; }
- (void)rightMouseDown:(NSEvent *)e { [self mouseDown:e]; }
- (void)otherMouseDown:(NSEvent *)e { [self mouseDown:e]; }
- (void)mouseUp:(NSEvent *)e { [self pointer:e tag:LGTK_MAC_UP]; }
- (void)rightMouseUp:(NSEvent *)e { [self mouseUp:e]; }
- (void)otherMouseUp:(NSEvent *)e { [self mouseUp:e]; }
- (void)scrollWheel:(NSEvent *)e { [self pointer:e tag:LGTK_MAC_SCROLL]; }

- (void)keyboard:(NSEvent *)event tag:(uint32_t)tag {
    if (!lgtkWindow || lgtkWindow.contentView != self) return;
    if (event.modifierFlags > UINT32_MAX) { lgtkEnqueue((lgtk_mac_event){0}, ERANGE); return; }
    lgtk_mac_event e = {.tag = tag, .code = event.keyCode,
                        .modifiers = (uint32_t)event.modifierFlags,
                        .editor = tag == LGTK_MAC_KEY_DOWN ? lgtkKeyEditor : 0};
    if (tag != LGTK_MAC_FLAGS) {
        e.repeat = event.isARepeat;
        NSString *s = event.characters;
        if (s.length > sizeof(e.text)) { lgtkEnqueue(e, EMSGSIZE); return; }
        if (s.length) {
            NSData *data = [s dataUsingEncoding:NSUTF8StringEncoding];
            if (!data) { lgtkEnqueue(e, EILSEQ); return; }
            if (data.length > sizeof(e.text)) { lgtkEnqueue(e, EMSGSIZE); return; }
            e.text_size = (uint32_t)data.length;
            [data getBytes:e.text length:e.text_size];
        }
    }
    lgtkEnqueue(e, 0);
}

/* 54 to 63 are the modifier keys. When a program sends a shortcut, as osascript does, macOS may report the
   flags with key 0. The key that follows carries the same flags, so nothing is lost. */
- (void)flagsChanged:(NSEvent *)e {
    if (e.keyCode >= 54 && e.keyCode <= 63) [self keyboard:e tag:LGTK_MAC_FLAGS];
}

- (BOOL)windowShouldClose:(NSWindow *)sender {
    if (sender == lgtkWindow) lgtkNotify(LGTK_MAC_CLOSE_REQUEST);
    return NO;
}
- (void)windowDidResize:(NSNotification *)n { if (n.object == lgtkWindow) lgtkGeometry(); }
- (void)windowDidChangeBackingProperties:(NSNotification *)n { if (n.object == lgtkWindow) lgtkGeometry(); }
- (void)windowDidBecomeKey:(NSNotification *)n { if (n.object == lgtkWindow) lgtkNotify(LGTK_MAC_FOCUS); }
- (void)windowDidResignKey:(NSNotification *)n {
    if (n.object != lgtkWindow) return;
    lgtkCancelText();
    lgtkDropCursor();
    lgtkNotify(LGTK_MAC_BLUR);
}
- (void)windowDidMiniaturize:(NSNotification *)n {
    if (n.object != lgtkWindow) return;
    lgtkDropCursor();
    lgtkNotify(LGTK_MAC_UNMAPPED);
}
- (void)windowDidDeminiaturize:(NSNotification *)n { if (n.object == lgtkWindow) lgtkNotify(LGTK_MAC_MAPPED); }
- (void)windowDidExpose:(NSNotification *)n { if (n.object == lgtkWindow) lgtkNotify(LGTK_MAC_EXPOSE); }
@end

static int lgtkOnMain(int (^operation)(void)) {
    if (pthread_main_np()) return EDEADLK;
    if (!atomic_load(&lgtkRunning)) return ENOTCONN;
    __block int result;
    dispatch_sync(dispatch_get_main_queue(), ^{
        @autoreleasepool { result = operation(); }
    });
    return result;
}

#ifdef LGTK_TEST
/* Stand in for the last input of the user while a test chooses a row. Without them there was none, so that
   the person at the machine does not change a result. */
static int lgtkMadeType;
static double lgtkMadeAge;
#endif

/* Seconds since the session last had an event of this type. */
static double lgtkSince(CGEventType type) {
#ifdef LGTK_TEST
    return lgtkMadeType == (int)type ? lgtkMadeAge : INFINITY;
#else
    return CGEventSourceSecondsSinceLastEventType(kCGEventSourceStateCombinedSessionState, type);
#endif
}

/* What a row was chosen with. NSApp.currentEvent does not say it: on macOS 27 a click on a row leaves the press
   of a button there and not the release. So ask for the last release of a button and the last press of a key.
   A click on a trackpad was seen to take 0.8 s to get here, so 2 s count. A script or VoiceOver can choose a row
   without any input. */
static int32_t lgtkCause(void) {
    double mouse = fmin(lgtkSince(kCGEventLeftMouseUp), lgtkSince(kCGEventRightMouseUp));
    double key = lgtkSince(kCGEventKeyDown);
    if (!(fmin(mouse, key) <= 2)) return LGTK_CAUSE_OTHER;
    return mouse <= key ? LGTK_CAUSE_MOUSE : LGTK_CAUSE_KEY;
}

/* Every callback is scoped to the current window. Old items may outlive a
   replacement while AppKit tracks the menu, so retain their own revision. It names the rows that the
   user saw, not a frame: Lean looks for the same row in the menu of now. */
static NSTimer *lgtkMonitor;
static lgtk_mac_event lgtkLast;

@interface LGTKCommand : NSMenuItem
@property(nonatomic) uint64_t revision;
@property(nonatomic, weak) NSWindow *owner;
- (void)choose:(id)sender;
@end
@implementation LGTKCommand
- (void)choose:(id)sender {
    if (sender != self || !lgtkWindow || self.owner != lgtkWindow || !self.enabled) return;
    lgtkForgetTyped();
    lgtkEnqueue((lgtk_mac_event){.tag = LGTK_MAC_MENU, .code = (uint32_t)self.tag,
        .modifiers = (uint32_t)self.revision, .repeat = (uint32_t)(self.revision >> 32),
        .x = lgtkCause()}, 0);
}
@end
#include "lgtk_menu.inc"

static void lgtkSampleAppearance(void) {
    NSWorkspace *ws = NSWorkspace.sharedWorkspace;
    NSString *match = [lgtkWindow.effectiveAppearance bestMatchFromAppearancesWithNames:
        @[NSAppearanceNameAqua, NSAppearanceNameDarkAqua]];
    uint32_t flags = ([match isEqualToString:NSAppearanceNameDarkAqua] ? 1 : 0) |
        (ws.accessibilityDisplayShouldIncreaseContrast ? 2 : 0) |
        (ws.accessibilityDisplayShouldReduceMotion ? 4 : 0);
    CGFloat body = NSFont.systemFontSize;
    if (@available(macOS 11.0, *)) {
        body = [NSFont preferredFontForTextStyle:NSFontTextStyleBody options:@{}].pointSize;
    }
    int32_t scale;
    if (!lgtkFixed64(body / NSFont.systemFontSize, &scale) || scale <= 0) {
        lgtkEnqueue((lgtk_mac_event){0}, ERANGE);
        return;
    }
    if (flags == lgtkLast.code && (uint32_t)scale == lgtkLast.modifiers) return;
    lgtkLast = (lgtk_mac_event){.tag = LGTK_MAC_APPEARANCE,
                               .code = flags, .modifiers = (uint32_t)scale};
    lgtkEnqueue(lgtkLast, 0);
}

int lgtk_mac_service(uint64_t revision, const lgtk_mac_group *groups, size_t count) {
    if (count && (!groups || !revision)) return EINVAL;
    return lgtkOnMain(^int{
        if (!lgtkWindow) return ENOTCONN;
        if (!revision) {
            if (lgtkMonitor) return EALREADY;
            /* Sample together, including preferred font changes which have
               no matching workspace accessibility notification. */
            lgtkMonitor = [NSTimer scheduledTimerWithTimeInterval:0.5 repeats:YES
                block:^(NSTimer *timer) {
                    if (timer == lgtkMonitor && lgtkWindow) lgtkSampleAppearance();
                }];
            if (!lgtkMonitor) return ENOMEM;
            lgtkSampleAppearance();
            return 0;
        }
        NSMutableArray *rows = [NSMutableArray new], *commands = [NSMutableArray new];
        NSMenu *bar = [[NSMenu alloc] initWithTitle:@""];
        for (size_t i = 0; i < count; ++i) {
            NSString *heading = [NSString stringWithUTF8String:groups[i].title];
            if (!heading) return EILSEQ;
            NSMenu *menu = [[NSMenu alloc] initWithTitle:heading];
            menu.autoenablesItems = NO;
            [rows addObject:heading];
            [bar addItemWithTitle:heading action:NULL keyEquivalent:@""].submenu = menu;
            for (size_t j = 0; j < groups[i].count; ++j) {
                const lgtk_mac_item *row = &groups[i].items[j];
                NSString *label = [NSString stringWithUTF8String:row->title];
                if (!label) return EILSEQ;
                LGTKCommand *item = [[LGTKCommand alloc] initWithTitle:label
                    action:row->enabled ? @selector(choose:) : NULL keyEquivalent:@""];
                item.owner = lgtkWindow;
                item.revision = revision;
                item.tag = row->tag;
                item.enabled = row->enabled;
                if (row->enabled) item.target = item;
                [menu addItem:item];
                [commands addObject:item];
                [rows addObject:@[label, @(row->tag), @(row->enabled != 0)]];
            }
        }
        /* macOS closes an open menu when the bar is replaced, and the worker asks for one only
           when a row changed. Some changes cannot be seen here, such as the key of a row, so a menu that looks
           the same stays. A choice that was made before keeps its old revision, and Lean finds its row. */
        if (lgtkInstalled && NSApp.mainMenu == lgtkInstalled && [rows isEqualToArray:lgtkRows]) {
            for (LGTKCommand *item in lgtkCommands) item.revision = revision;
            return 0;
        }
        lgtkInstallMenu(bar, rows, commands);
        return 0;
    });
}

#ifdef LGTK_TEST
const void *lgtk_test_menu(void) {
    __block const void *menu = NULL;
    (void)lgtkOnMain(^int{ menu = (__bridge const void *)NSApp.mainMenu; return 0; });
    return menu;
}

int lgtk_test_flags(uint16_t key) {
    return lgtkOnMain(^int{
        NSEvent *e = [NSEvent keyEventWithType:NSEventTypeFlagsChanged location:NSZeroPoint
            modifierFlags:NSEventModifierFlagCommand timestamp:0 windowNumber:lgtkWindow.windowNumber context:nil
            characters:@"" charactersIgnoringModifiers:@"" isARepeat:NO keyCode:key];
        if (!e) return EINVAL;
        [lgtkWindow.contentView flagsChanged:e];
        return 0;
    });
}

/* Reach through the installed menu rather than manufacturing a click. */
int lgtk_test_select(void) {
    return lgtkOnMain(^int{
        if (!lgtkInstalled || NSApp.mainMenu != lgtkInstalled || lgtkInstalled.numberOfItems < 2) return ENOENT;
        NSMenu *menu = [lgtkInstalled itemAtIndex:1].submenu;
        if (menu.numberOfItems != 2 || [menu itemAtIndex:1].enabled ||
            ![[menu itemAtIndex:0].title isEqualToString:@"Run"]) return EINVAL;
        [menu performActionForItemAtIndex:0];
        return 0;
    });
}

/* The same choice when the last input of the user had this type and was `age` seconds ago. It does not show what
   macOS counts when a person, a script or VoiceOver chooses a row. */
int lgtk_test_select_with(int type, double age) {
    (void)lgtkOnMain(^int{ lgtkMadeType = type; lgtkMadeAge = age; return 0; });
    int code = lgtk_test_select();
    (void)lgtkOnMain(^int{ lgtkMadeType = 0; return 0; });
    return code;
}
#endif

int lgtk_mac_room(uint32_t *w, uint32_t *h) {
    if (!w || !h) return EINVAL;
    return lgtkOnMain(^int{
        NSScreen *screen = NSScreen.mainScreen;
        if (!screen) return ENODEV;
        NSSize room = [NSWindow contentRectForFrameRect:screen.visibleFrame
                                              styleMask:NSWindowStyleMaskTitled].size;
        if (!(room.width >= 1 && room.height >= 1)) return ERANGE;
        *w = (uint32_t)fmin(room.width, LGTK_MAC_SIDE);
        *h = (uint32_t)fmin(room.height, LGTK_MAC_SIDE);
        return 0;
    });
}

/* The worker and main thread share one clock, including across sleep. */
uint64_t lgtk_mac_now(void) {
    return clock_gettime_nsec_np(CLOCK_MONOTONIC);
}

_Static_assert(sizeof(lgtk_mac_reply) == 32, "LPB1/LPN1 header size");
static int lgtkReply(uint32_t op, uint64_t serial, uint32_t status, NSString *value,
                     uint32_t cap, uint8_t **out, size_t *size) {
    NSUInteger n = [value lengthOfBytesUsingEncoding:NSUTF8StringEncoding];
    if (n > cap - 32 || (value.length && !n)) { n = 0; status = 4; }
    BOOL files = op == LGTK_FILES;
    lgtk_mac_reply header = {files ? 0x3146504c : op < LGTK_OPEN ? 0x3142504c : 0x314e504c,
        files ? 1 : op < LGTK_OPEN ? op : op - 2, status, (uint32_t)n, serial, 0};
    uint8_t *bytes = malloc(32 + n);
    if (!bytes) return ENOMEM;
    if (n) {
        NSUInteger used = 0;
        NSRange left = NSMakeRange(0, value.length);
        if (![value getBytes:bytes + 32 maxLength:n usedLength:&used encoding:NSUTF8StringEncoding
                     options:0 range:left remainingRange:&left] || used != n || left.length) {
            free(bytes);
            return EILSEQ;
        }
    }
    memcpy(bytes, &header, 32);
    *size = 32 + n;
    *out = bytes;
    return 0;
}

#ifdef LGTK_TEST
static NSPasteboard *lgtkPrivateBoard;
#endif
static NSPasteboard *lgtkBoard(void) {
#ifdef LGTK_TEST
    if (!lgtkPrivateBoard) lgtkPrivateBoard = [NSPasteboard pasteboardWithUniqueName];
    return lgtkPrivateBoard;
#else
    return NSPasteboard.generalPasteboard;
#endif
}

static NSSavePanel *lgtkPanel;
static NSObject *lgtkInvocation;
static uint64_t lgtkPanelSerial;
static uint32_t lgtkPanelOp, lgtkPanelStatus;
static NSString *lgtkPanelPath;

static void lgtkDismiss(void) {
    NSSavePanel *panel = lgtkPanel;
    lgtkInvocation = nil;
    lgtkPanel = nil;
    lgtkPanelPath = nil;
    lgtkPanelSerial = 0;
    if (!lgtkPanelStatus) [panel cancel:nil];
    lgtkPanelStatus = 0;
}

static void lgtkComplete(NSSavePanel *panel, NSModalResponse response) {
    if (!panel || panel != lgtkPanel || lgtkPanelStatus) return;
    if (response != NSModalResponseOK) {
        lgtkPanelStatus = response == NSModalResponseCancel ? 3 : 4;
        return;
    }
    NSURL *url = panel.URL;
    if (url.isFileURL && (!url.host.length || [url.host isEqualToString:@"localhost"]))
        lgtkPanelPath = url.path;
    lgtkPanelStatus = lgtkPanelPath ? 2 : 4;
}

#include "lgtk_drop.inc"
#include "lgtk_screen.inc"
#include "lgtk_ime.inc"
#include "lgtk_pointer.inc"
#include "lgtk_pinch.inc"

int lgtk_mac_transfer(uint32_t op, uint64_t serial, uint64_t expiry,
                      const uint8_t *data, size_t length, uint32_t cap,
                      uint8_t **out, size_t *size) {
    if (!serial || !out || !size || (length && !data) || op < LGTK_READ || op > LGTK_FILES ||
        cap > LGTK_TRANSFER_CAP || length > LGTK_TRANSFER_CAP - 32 ||
        (op == LGTK_REVOKE ? cap != 0 : cap < 32)) return EINVAL;
    *out = NULL;
    *size = 0;
    return lgtkOnMain(^int{
        if (!lgtkWindow) return ENOTCONN;
        if (op == LGTK_REVOKE || op == LGTK_POLL) {
            if (!lgtkPanel || serial != lgtkPanelSerial) return ENOENT;
            if (op == LGTK_REVOKE) { lgtkDismiss(); return 0; }
            if (!lgtkPanelStatus) return 0;
            int err = lgtkReply(lgtkPanelOp, serial, lgtkPanelStatus, lgtkPanelPath, cap, out, size);
            lgtkDismiss();
            return err;
        }
        if (op == LGTK_FILES) return lgtkGiveFiles(serial, cap, out, size);
        if (op == LGTK_READ) {
            NSString *text = [lgtkBoard() stringForType:NSPasteboardTypeString];
            return lgtkReply(op, serial, text ? 2 : 4, text, cap, out, size);
        }
        NSString *value = length ? [[NSString alloc] initWithBytes:data length:length
                                                    encoding:NSUTF8StringEncoding] : @"";
        if (!value) return EILSEQ;
        if (op == LGTK_WRITE) {
            NSPasteboard *board = lgtkBoard();
            BOOL ok = NO;
            if (board && lgtk_mac_now() <= expiry) {
                [board clearContents];
                if (lgtk_mac_now() <= expiry) ok = [board setString:value forType:NSPasteboardTypeString];
            }
            return lgtkReply(op, serial, ok ? 2 : 4, nil, cap, out, size);
        }
        /* The title, then each file type after a zero character: Transfer.panelText. */
        NSArray<NSString *> *parts = [value componentsSeparatedByCharactersInSet:
            [NSCharacterSet characterSetWithRange:NSMakeRange(0, 1)]];
        if (parts.count > 1 + LGTK_PANEL_TYPES) return EINVAL;
        for (NSUInteger i = 1; i < parts.count; ++i)
            if (!parts[i].length || parts[i].length > LGTK_PANEL_TYPES) return EINVAL;
        if (lgtkPanel || lgtk_mac_now() > expiry)
            return lgtkReply(op, serial, 4, nil, cap, out, size);
        NSSavePanel *panel;
        if (op == LGTK_SAVE) panel = [NSSavePanel savePanel];
        else {
            NSOpenPanel *open = [NSOpenPanel openPanel];
            open.canChooseFiles = op == LGTK_OPEN;
            open.canChooseDirectories = op == LGTK_DIRECTORY;
            open.allowsMultipleSelection = NO;
            open.resolvesAliases = NO;
            panel = open;
        }
        panel.title = parts[0];
        /* Deprecated since macOS 12, but it takes a bare extension also if the system does not know it,
           and needs no other framework. Without types nil offers every file. */
#pragma clang diagnostic push
#pragma clang diagnostic ignored "-Wdeprecated-declarations"
        panel.allowedFileTypes = parts.count > 1 ? [parts subarrayWithRange:NSMakeRange(1, parts.count-1)] : nil;
#pragma clang diagnostic pop
        panel.allowsOtherFileTypes = NO;
        NSObject *invocation = [NSObject new];
        if (!panel || lgtk_mac_now() > expiry)
            return lgtkReply(op, serial, 4, nil, cap, out, size);
        lgtkInvocation = invocation;
        lgtkPanel = panel;
        lgtkPanelSerial = serial;
        lgtkPanelOp = op;
        __weak NSSavePanel *origin = panel;
        [panel beginSheetModalForWindow:lgtkWindow completionHandler:^(NSModalResponse result) {
            if (invocation == lgtkInvocation) lgtkComplete(origin, result);
        }];
        return 0;
    });
}

#ifdef LGTK_TEST
/* The types that the open panel allows, joined with '/', or "*" for every file. */
int lgtk_test_types(char *out, size_t size) {
    return lgtkOnMain(^int{
        if (!lgtkPanel || lgtkPanel.allowsOtherFileTypes) return EINVAL;
#pragma clang diagnostic push
#pragma clang diagnostic ignored "-Wdeprecated-declarations"
        NSArray<NSString *> *types = lgtkPanel.allowedFileTypes;
#pragma clang diagnostic pop
        NSString *all = types.count ? [types componentsJoinedByString:@"/"] : @"*";
        return [all getCString:out maxLength:size encoding:NSUTF8StringEncoding] ? 0 : EINVAL;
    });
}

int lgtk_test_cancel(uint32_t op) {
    return lgtkOnMain(^int{
        if (!lgtkPanel || lgtkPanelOp != op || lgtkPanelStatus) return EINVAL;
        if (op != LGTK_SAVE) {
            NSOpenPanel *open = (NSOpenPanel *)lgtkPanel;
            if (open.canChooseFiles != (op == LGTK_OPEN) ||
                open.canChooseDirectories != (op == LGTK_DIRECTORY) ||
                open.allowsMultipleSelection) return EINVAL;
        }
        NSSavePanel *panel = lgtkPanel;
        dispatch_after(dispatch_time(DISPATCH_TIME_NOW, 250*NSEC_PER_MSEC),
                       dispatch_get_main_queue(), ^{
            if (panel == lgtkPanel && !lgtkPanelStatus) [panel cancel:nil];
        });
        return 0;
    });
}
#endif

static void lgtkClearSurfaces(void) {
    for (size_t i = 0; i < LGTK_MAC_SURFACES; ++i) {
        if (lgtkSurfaces[i]) CFRelease(lgtkSurfaces[i]);
        lgtkSurfaces[i] = NULL;
    }
}

static void lgtkCloseWindow(void) {
    lgtkSetEditor(0);
    lgtkClearAX();
    lgtkDismiss();
    lgtkFiles = nil;
#ifdef LGTK_TEST
    [lgtkPrivateBoard releaseGlobally];
    lgtkPrivateBoard = nil;
#endif
    [lgtkMonitor invalidate];
    lgtkMonitor = nil;
    lgtkLast = (lgtk_mac_event){0};
    lgtkRemoveMenu();
    lgtkFull = lgtkMoving = NO;
    lgtkShape = 0;
    lgtkPinch = (lgtk_mac_event){0};
    lgtkDropCursor();
    NSWindow *old = lgtkWindow;
    lgtkWindow = nil;
    old.delegate = nil;
    lgtkSurface.contents = nil;
    lgtkSurface = nil;
    lgtkClearSurfaces();
    [old close];
    lgtkResetEvents(ENOTCONN);
}

int lgtk_mac_close(void) {
    return lgtkOnMain(^int{
        if (!lgtkWindow) return ENOTCONN;
        lgtkCloseWindow();
        return 0;
    });
}

int lgtk_mac_open(uint32_t w, uint32_t h, const uint8_t *title, size_t size, int about) {
    if (!lgtk_mac_frame_size(w, h) || size > LGTK_MAC_TITLE_BYTES || (size && !title))
        return EINVAL;
    return lgtkOnMain(^int{
        if (lgtkWindow) return EBUSY;
        NSString *name = size ? [[NSString alloc] initWithBytes:title length:size
                                                      encoding:NSUTF8StringEncoding] : @"";
        if (!name) return EILSEQ;
        NSRect bounds = NSMakeRect(0, 0, w, h);
        NSWindowStyleMask style = NSWindowStyleMaskTitled | NSWindowStyleMaskClosable |
            NSWindowStyleMaskMiniaturizable | NSWindowStyleMaskResizable;
        NSWindow *win = [[NSWindow alloc] initWithContentRect:bounds styleMask:style
                                                      backing:NSBackingStoreBuffered defer:NO];
        if (!win) return ENOMEM;
        win.releasedWhenClosed = NO;
        win.title = name;
        win.acceptsMouseMovedEvents = YES;
        LGTKSurfaceView *view = [[LGTKSurfaceView alloc] initWithFrame:bounds];
        NSTrackingArea *tracking = [[NSTrackingArea alloc] initWithRect:NSZeroRect
            options:NSTrackingMouseEnteredAndExited | NSTrackingMouseMoved |
                    NSTrackingCursorUpdate | NSTrackingActiveInKeyWindow | NSTrackingInVisibleRect
            owner:view userInfo:nil];
        CALayer *root = [CALayer layer];
        CALayer *image = [CALayer layer];
        if (!view || !tracking || !root || !image) { [win close]; return ENOMEM; }
        [view addTrackingArea:tracking];
        [view registerForDraggedTypes:@[NSPasteboardTypeFileURL]];
        /* Layer-hosting order matters. AppKit owns the view, we own the
           layer tree and set contents on its image sublayer only. */
        root.frame = bounds;
        image.frame = bounds;
        image.autoresizingMask = kCALayerWidthSizable | kCALayerHeightSizable;
        image.contentsGravity = kCAGravityResize;
        [root addSublayer:image];
        view.layer = root;
        view.wantsLayer = YES;
        win.contentView = view;
        [win center];
        lgtkWindow = win;
        lgtkSurface = image;
        lgtkAboutMessage = about != 0;
        lgtkInstallMenu([[NSMenu alloc] initWithTitle:@""], @[], @[]);
        lgtkResetEvents(0);
        lgtkGeometry();
        lgtkOpenedSerial = 0;
        lgtkTellOpened();
        win.delegate = view;
        [win makeFirstResponder:view];
        [win makeKeyAndOrderFront:nil];
        lgtkNotify(LGTK_MAC_MAPPED);
        return 0;
    });
}

static CGFloat lgtkClamp(CGFloat n, CGFloat least, CGFloat most) {
    return n < least ? least : n > most ? most : n;
}

int lgtk_mac_configure(const uint8_t *title, size_t size, uint32_t min_w, uint32_t min_h,
                       uint32_t max_w, uint32_t max_h) {
    if (size > LGTK_MAC_TITLE_BYTES || (size && !title) || min_w > LGTK_MAC_SIDE || min_h > LGTK_MAC_SIDE ||
        max_w > LGTK_MAC_SIDE || max_h > LGTK_MAC_SIDE || (max_w && min_w > max_w) || (max_h && min_h > max_h))
        return EINVAL;
    return lgtkOnMain(^int{
        NSWindow *win = lgtkWindow;
        if (!win) return ENOTCONN;
        NSString *name = size ? [[NSString alloc] initWithBytes:title length:size
                                                      encoding:NSUTF8StringEncoding] : @"";
        if (!name) return EILSEQ;
        win.title = name;
        BOOL full = lgtkMoving || (win.styleMask & NSWindowStyleMaskFullScreen);
        BOOL fixed = min_w && min_h && min_w == max_w && min_h == max_h;
        NSWindowStyleMask style = fixed ? win.styleMask & ~NSWindowStyleMaskResizable
                                        : win.styleMask | NSWindowStyleMaskResizable;
        if (style != win.styleMask) {
            NSResponder *focus = win.firstResponder;
            win.styleMask = style;
            if (win.firstResponder != focus) [win makeFirstResponder:focus];
        }
        win.collectionBehavior = max_w || max_h ? NSWindowCollectionBehaviorFullScreenNone
                                                : NSWindowCollectionBehaviorFullScreenPrimary;
        NSSize least = NSMakeSize(min_w, min_h);
        NSSize most = NSMakeSize(max_w ? max_w : FLT_MAX, max_h ? max_h : FLT_MAX);
        win.contentMinSize = least;
        win.contentMaxSize = most;
        NSSize now = win.contentView.bounds.size;
        NSSize fit = NSMakeSize(lgtkClamp(now.width, least.width, most.width),
                                lgtkClamp(now.height, least.height, most.height));
        if (!full && !NSEqualSizes(now, fit)) [win setContentSize:fit];
        return 0;
    });
}

#ifdef LGTK_TEST
/* Ask AppKit for the largest and the smallest window, as the zoom button and a drag do. Both
   answers are sizes of the content in points, width and height. */
int lgtk_test_bounds(uint32_t *out, int *resizable, const char *title) {
    return lgtkOnMain(^int{
        NSWindow *win = lgtkWindow;
        if (!win || ![win.title isEqualToString:[NSString stringWithUTF8String:title]]) return EINVAL;
        if (win.firstResponder != win.contentView) return EINVAL;
        *resizable = (win.styleMask & NSWindowStyleMaskResizable) != 0;
        const CGFloat tries[] = {10000, 1};
        for (int i = 0; i < 2; ++i) {
            NSSize content = NSMakeSize(lgtkClamp(tries[i], win.contentMinSize.width, win.contentMaxSize.width),
                                        lgtkClamp(tries[i], win.contentMinSize.height, win.contentMaxSize.height));
            out[2 * i] = (uint32_t)content.width;
            out[2 * i + 1] = (uint32_t)content.height;
        }
        return 0;
    });
}

/* What the green button does without full screen. */
int lgtk_test_zoom(void) {
    return lgtkOnMain(^int{
        if (!lgtkWindow) return ENOTCONN;
        [lgtkWindow zoom:nil];
        return 0;
    });
}
#endif

/* Copy once into immutable CFData. The provider owns that copy for as
   long as the image is retained, including outstanding CA transactions. */
static CGImageRef lgtkCopyFrame(uint32_t w, uint32_t h, const uint8_t *pixels, size_t size) {
    CFDataRef bytes = CFDataCreate(NULL, pixels, (CFIndex)size);
    if (!bytes) return NULL;
    CGDataProviderRef provider = CGDataProviderCreateWithCFData(bytes);
    CFRelease(bytes);
    if (!provider) return NULL;
    CGColorSpaceRef rgb = CGColorSpaceCreateWithName(kCGColorSpaceSRGB);
    CGImageRef frame = NULL;
    if (rgb) {
        CGBitmapInfo format = (CGBitmapInfo)kCGImageAlphaPremultipliedLast |
                              (CGBitmapInfo)kCGBitmapByteOrder32Big;
        frame = CGImageCreate(w, h, 8, 32, (size_t)w * 4, rgb, format, provider,
                              NULL, false, kCGRenderingIntentDefault);
        CGColorSpaceRelease(rgb);
    }
    CGDataProviderRelease(provider);
    return frame;
}

/* The layer retains its contents. */
static void lgtkAssign(id contents) {
    [CATransaction begin];
    [CATransaction setDisableActions:YES];
    lgtkSurface.contentsScale = lgtkWindow.backingScaleFactor;
    lgtkSurface.contents = contents;
    [CATransaction commit];
}

int lgtk_mac_present(uint32_t w, uint32_t h, const uint8_t *pixels, size_t size) {
    if (!pixels || !size || lgtk_mac_frame_size(w, h) != size) return EINVAL;
    return lgtkOnMain(^int{
        if (!lgtkWindow) return ENOTCONN;
        CGImageRef frame = lgtkCopyFrame(w, h, pixels, size);
        if (!frame) return ENOMEM;
        lgtkAssign((__bridge id)frame);
        CGImageRelease(frame);
        return 0;
    });
}

int lgtk_mac_surface_busy(uint32_t *mask) {
    if (!mask) return EINVAL;
    return lgtkOnMain(^int{
        if (!lgtkWindow) return ENOTCONN;
        uint32_t bits = 0;
        for (uint32_t i = 0; i < LGTK_MAC_SURFACES; ++i)
            if (!lgtkSurfaces[i] || IOSurfaceIsInUse(lgtkSurfaces[i])) bits |= 1u << i;
        *mask = bits;
        return 0;
    });
}

enum { LGTK_BGRA = 0x42475241 }; /* 'BGRA', kCVPixelFormatType_32BGRA */

int lgtk_mac_surface_create(uint32_t slot, uint32_t w, uint32_t h) {
    if (slot >= LGTK_MAC_SURFACES || !lgtk_mac_frame_size(w, h)) return EINVAL;
    return lgtkOnMain(^int{
        if (!lgtkWindow) return ENOTCONN;
        if (lgtkSurfaces[slot]) return EEXIST;
        /* The system chooses the padding of each row. */
        NSDictionary *fields = @{
            (__bridge NSString *)kIOSurfaceWidth: @(w),
            (__bridge NSString *)kIOSurfaceHeight: @(h),
            (__bridge NSString *)kIOSurfaceBytesPerElement: @4,
            (__bridge NSString *)kIOSurfacePixelFormat: @(LGTK_BGRA)
        };
        IOSurfaceRef surface = IOSurfaceCreate((__bridge CFDictionaryRef)fields);
        if (!surface) return ENOMEM;
        CGColorSpaceRef rgb = CGColorSpaceCreateWithName(kCGColorSpaceSRGB);
        CFTypeRef tag = rgb ? CGColorSpaceCopyPropertyList(rgb) : NULL;
        CGColorSpaceRelease(rgb);
        size_t stride = IOSurfaceGetBytesPerRow(surface);
        if (!tag || IOSurfaceGetWidth(surface) != w || IOSurfaceGetHeight(surface) != h ||
            IOSurfaceGetPixelFormat(surface) != LGTK_BGRA || stride < (size_t)w * 4 ||
            IOSurfaceGetAllocSize(surface) / stride < h) {
            if (tag) CFRelease(tag);
            CFRelease(surface);
            return EIO;
        }
        IOSurfaceSetValue(surface, kIOSurfaceColorSpace, tag);
        CFRelease(tag);
        lgtkSurfaces[slot] = surface;
        return 0;
    });
}

int lgtk_mac_surface_write(uint32_t slot, uint32_t row, const uint8_t *rows, size_t size) {
    if (slot >= LGTK_MAC_SURFACES || !rows || !size) return EINVAL;
    return lgtkOnMain(^int{
        IOSurfaceRef surface = lgtkSurfaces[slot];
        if (!surface) return ENOENT;
        size_t line = IOSurfaceGetWidth(surface) * 4, h = IOSurfaceGetHeight(surface);
        size_t count = size / line;
        if (size % line || count > h || row > h - count) return EINVAL;
        if (IOSurfaceLock(surface, 0, NULL)) return EIO;
        uint8_t *base = IOSurfaceGetBaseAddress(surface);
        size_t stride = IOSurfaceGetBytesPerRow(surface);
        for (size_t i = 0; base && i < count; ++i)
            memcpy(base + (row + i) * stride, rows + i * line, line);
        return IOSurfaceUnlock(surface, 0, NULL) || !base ? EIO : 0;
    });
}

int lgtk_mac_surface_show(uint32_t slot) {
    if (slot >= LGTK_MAC_SURFACES) return EINVAL;
    return lgtkOnMain(^int{
        if (!lgtkWindow) return ENOTCONN;
        if (!lgtkSurfaces[slot]) return ENOENT;
        lgtkAssign((__bridge id)lgtkSurfaces[slot]);
        return 0;
    });
}

int lgtk_mac_surface_clear(void) {
    return lgtkOnMain(^int{ lgtkClearSurfaces(); return 0; });
}

static int lgtkReadSurface(IOSurfaceRef surface, uint32_t w, uint32_t h, uint8_t *out) {
    if (IOSurfaceGetWidth(surface) != w || IOSurfaceGetHeight(surface) != h) return EMSGSIZE;
    if (IOSurfaceLock(surface, kIOSurfaceLockReadOnly, NULL)) return EIO;
    const uint8_t *base = IOSurfaceGetBaseAddress(surface);
    size_t stride = IOSurfaceGetBytesPerRow(surface), line = (size_t)w * 4;
    for (size_t i = 0; base && i < h; ++i) memcpy(out + i * line, base + i * stride, line);
    return IOSurfaceUnlock(surface, kIOSurfaceLockReadOnly, NULL) || !base ? EIO : 0;
}

int lgtk_mac_readback(uint32_t w, uint32_t h, uint8_t *out, size_t size) {
    if (!out || !size || lgtk_mac_frame_size(w, h) != size) return EINVAL;
    return lgtkOnMain(^int{
        if (!lgtkWindow) return ENOTCONN;
        /* Ask the layer itself. Only lgtkAssign sets non-nil contents. */
        id contents = lgtkSurface.contents;
        if (!contents) return ENOENT;
        CFTypeID kind = CFGetTypeID((__bridge CFTypeRef)contents);
        if (kind == IOSurfaceGetTypeID())
            return lgtkReadSurface((__bridge IOSurfaceRef)contents, w, h, out);
        if (kind != CGImageGetTypeID()) return EPROTO;
        CGImageRef frame = (__bridge CGImageRef)contents;
        if (CGImageGetWidth(frame) != w || CGImageGetHeight(frame) != h ||
            CGImageGetBytesPerRow(frame) != (size_t)w * 4) return EMSGSIZE;
        CGDataProviderRef provider = CGImageGetDataProvider(frame);
        if (!provider) return EIO;
        CFDataRef data = CGDataProviderCopyData(provider);
        if (!data) return ENOMEM;
        int err = CFDataGetLength(data) == (CFIndex)size ? 0 : EIO;
        if (!err) memcpy(out, CFDataGetBytePtr(data), size);
        CFRelease(data);
        return err;
    });
}

/* Only the executable root is compiled with -Dmain=lgtk_appkit_client_main.
   This avoids a custom Mach-O entry or changes to generated Lean source. */
extern int lgtk_appkit_client_main(int argc, char **argv);
static int lgtkClientArgc, lgtkStatus = EXIT_FAILURE;
static char **lgtkClientArgv;
static pthread_t lgtkClient;
static BOOL lgtkStarted;

static void lgtkStopLoop(void) {
    [NSApp stop:nil];
    /* stop: checks its flag after dispatching an actual event. */
    NSEvent *wake = [NSEvent otherEventWithType:NSEventTypeApplicationDefined
        location:NSZeroPoint modifierFlags:0 timestamp:0 windowNumber:0
        context:nil subtype:0 data1:0 data2:0];
    [NSApp postEvent:wake atStart:YES];
}

static void *lgtkRunClient(void *unused) {
    (void)unused;
    @autoreleasepool {
        /* The client draws the frames. In the default class macOS wakes its timed waits
           milliseconds late (docs/perf/pacing.md). A failure only keeps that class. */
        (void)pthread_set_qos_class_self_np(QOS_CLASS_USER_INTERACTIVE, 0);
        int result = lgtk_appkit_client_main(lgtkClientArgc, lgtkClientArgv);
        dispatch_async(dispatch_get_main_queue(), ^{
            atomic_store(&lgtkRunning, false);
            lgtkCloseWindow();
            lgtkStatus = result;
            lgtkStopLoop();
#ifdef LGTK_TEST
            /* If the program is still there after 5 s, say what the main thread is in. */
            dispatch_after(dispatch_time(DISPATCH_TIME_NOW, 5 * NSEC_PER_SEC),
                dispatch_get_global_queue(QOS_CLASS_DEFAULT, 0), ^{
                    NSString *mode = CFBridgingRelease(CFRunLoopCopyCurrentMode(CFRunLoopGetMain()));
                    fprintf(stderr, "AppKit exit: 5 s after the end the main loop runs in %s\n",
                            mode.UTF8String ?: "no mode");
                });
#endif
        });
    }
    return NULL;
}

@interface LGTKApplicationDelegate : NSObject <NSApplicationDelegate>
@end

@implementation LGTKApplicationDelegate
/* If the files start the program, this comes before applicationDidFinishLaunching. */
- (void)application:(NSApplication *)app openURLs:(NSArray<NSURL *> *)urls {
    (void)app;
    lgtkOpenFiles(urls);
}
- (void)applicationDidFinishLaunching:(NSNotification *)note {
    (void)note;
    pthread_attr_t attr;
    int err = pthread_attr_init(&attr);
    if (!err) {
        err = pthread_attr_setstacksize(&attr, 64u << 20);
        if (!err) {
            atomic_store(&lgtkRunning, true);
            err = pthread_create(&lgtkClient, &attr, lgtkRunClient, NULL);
            lgtkStarted = err == 0;
        }
        pthread_attr_destroy(&attr);
    }
    if (err) {
        atomic_store(&lgtkRunning, false);
        dispatch_async(dispatch_get_main_queue(), ^{ lgtkStopLoop(); });
    }
}
- (NSApplicationTerminateReply)applicationShouldTerminate:(NSApplication *)sender {
    (void)sender;
    if (lgtkWindow) lgtkNotify(LGTK_MAC_CLOSE_REQUEST);
    return NSTerminateCancel;
}
@end

int main(int argc, char **argv) {
    @autoreleasepool {
        lgtkClientArgc = argc;
        lgtkClientArgv = argv;
        /* Else AppKit also opens what is on the command line. That belongs to the client's own main.
           And a held key repeats as long as no editor has the focus: lgtkHoldMenu in lgtk_ime.inc. */
        [NSUserDefaults.standardUserDefaults registerDefaults:
            @{@"NSTreatUnknownArgumentsAsOpen": @"NO", @"ApplePressAndHoldEnabled": @NO}];
        NSApplication *app = [NSApplication sharedApplication];
        /* A program in an app bundle has this policy already, and asking for it again answers NO. */
        const NSApplicationActivationPolicy regular = NSApplicationActivationPolicyRegular;
        if (!app || (app.activationPolicy != regular && ![app setActivationPolicy:regular]))
            return EXIT_FAILURE;
        __attribute__((objc_precise_lifetime)) LGTKApplicationDelegate *delegate =
            [LGTKApplicationDelegate new];
        if (!delegate) return EXIT_FAILURE;
        app.delegate = delegate;
        [app run];
        app.delegate = nil;
        /* Never join a client that might still need the event loop. */
        if (atomic_load(&lgtkRunning)) return EXIT_FAILURE;
        if (lgtkStarted && pthread_join(lgtkClient, NULL)) return EXIT_FAILURE;
        return lgtkStatus;
    }
}
