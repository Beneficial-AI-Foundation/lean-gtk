/* Blocks of input for Bursts.lean, made in this process (docs/macos-frames-plan.md §5.5). They need no permission,
   unlike CGEventPost, and touch neither the clipboard nor the pointer. The events are given to the content view as
   AppKit gives them to it: which view gets an event of the user is not checked here. The caller waits for the main
   thread, which never waits for a worker (c/macos/lgtk_appkit.m), so this cannot be a deadlock.

   NSEvent has a constructor for moves, buttons and keys. A scroll is made as a CGEvent: with pixels AppKit calls it
   precise, with lines not. There is no public way to make a pinch, so an object with what the shim asks an event for
   stands in, as in lgtk_test_pinch (c/macos/lgtk_pinch.inc). */
#import <AppKit/AppKit.h>
#import <dispatch/dispatch.h>
#include "BurstInput.h"
#include <errno.h>
#include <math.h>
#include <pthread.h>
#include <stdbool.h>
#include <stdio.h>

/* Main thread only. */
static NSMutableString *said;
static uint32_t saidKinds;
static int32_t distance;

@interface LGTKBurstPinch : NSObject
@property(nonatomic) NSPoint locationInWindow;
@property(nonatomic) NSEventPhase phase;
@property(nonatomic) CGFloat magnification;
@end
@implementation LGTKBurstPinch
@end

static NSWindow *burstWindow(void) {
    for (NSWindow *w in NSApp.windows)
        if (w.visible && [w.title isEqualToString:@"LeanGtk bursts"]) return w;
    return nil;
}

static int onMain(int (^work)(void)) {
    if (pthread_main_np()) return EDEADLK;
    __block int result = 0;
    dispatch_sync(dispatch_get_main_queue(), ^{ @autoreleasepool { result = work(); } });
    return result;
}

int lgtk_burst_real(void) { return 1; }

int lgtk_burst_front(void) {
    return onMain(^int{
        NSWindow *w = burstWindow();
        if (!w) return 0;
        if (!w.keyWindow) {
#pragma clang diagnostic push
#pragma clang diagnostic ignored "-Wdeprecated-declarations"
            [NSApp activateIgnoringOtherApps:YES];
#pragma clang diagnostic pop
            [w makeKeyAndOrderFront:nil];
        }
        return w.keyWindow ? 1 : 0;
    });
}

/* Note the first event of a kind. */
static void tell(int32_t kind, NSString *text) {
    if (saidKinds & (1u << kind)) return;
    saidKinds |= 1u << kind;
    if (!said) said = [NSMutableString new];
    [said appendFormat:@"%s%@", said.length ? "\n" : "", text];
}

/* A scroll made from a CGEvent belongs to no window, so its place is one of the screen. The shim reads it as a place
   in the window. `at` is corrected until that is the place that was asked for, and kept for the next event. */
static int sendScroll(NSView *view, const lgtk_burst_step *s, CGPoint *at) {
    const bool precise = s->kind == LGTK_BURST_SCROLL;
    for (int tries = 0; tries < 4; ++tries) {
        CGEventRef made = CGEventCreateScrollWheelEvent(NULL,
            precise ? kCGScrollEventUnitPixel : kCGScrollEventUnitLine, 2, s->b, s->a);
        if (!made) return ENOMEM;
        CGEventSetFlags(made, (CGEventFlags)0); /* Not the keys that somebody holds now. */
        CGEventSetLocation(made, *at);
        NSEvent *e = [NSEvent eventWithCGEvent:made];
        CFRelease(made);
        if (!e) return ENOMEM;
        const NSPoint p = [view convertPoint:e.locationInWindow fromView:nil];
        if (fabs(p.x - s->x) >= 0.5 || fabs(p.y - s->y) >= 0.5) {
            at->x += s->x - p.x;
            at->y += s->y - p.y;
            continue;
        }
        tell(s->kind, [NSString stringWithFormat:@"%s: asked %d %d; NSEvent says %g %g, precise %d, phase %lu, "
            "momentum %lu, at %g %g", precise ? "scroll" : "wheel", s->a, s->b, e.scrollingDeltaX, e.scrollingDeltaY,
            e.hasPreciseScrollingDeltas, (unsigned long)e.phase, (unsigned long)e.momentumPhase, p.x, p.y]);
        if (e.type != NSEventTypeScrollWheel || (bool)e.hasPreciseScrollingDeltas != precise) return EPROTO;
        distance += (int32_t)round(e.scrollingDeltaY * 64);
        [view scrollWheel:e];
        return 0;
    }
    return ERANGE;
}

static int sendMouse(NSWindow *w, NSView *view, const lgtk_burst_step *s) {
    const NSPoint p = [view convertPoint:NSMakePoint(s->x, s->y) toView:nil];
    const NSTimeInterval now = NSProcessInfo.processInfo.systemUptime;
    if (s->kind == LGTK_BURST_ENTER) {
        NSEvent *e = [NSEvent enterExitEventWithType:NSEventTypeMouseEntered location:p modifierFlags:0 timestamp:now
            windowNumber:w.windowNumber context:nil eventNumber:0 trackingNumber:0 userData:NULL];
        if (!e) return ENOMEM;
        [view mouseEntered:e];
        return 0;
    }
    const NSEventType type = s->kind == LGTK_BURST_MOVE ? NSEventTypeMouseMoved :
        s->kind == LGTK_BURST_DRAG ? NSEventTypeLeftMouseDragged :
        s->kind == LGTK_BURST_DOWN ? NSEventTypeLeftMouseDown : NSEventTypeLeftMouseUp;
    const bool held = s->kind == LGTK_BURST_DRAG || s->kind == LGTK_BURST_DOWN;
    NSEvent *e = [NSEvent mouseEventWithType:type location:p modifierFlags:0 timestamp:now
        windowNumber:w.windowNumber context:nil eventNumber:0 clickCount:s->kind == LGTK_BURST_MOVE ? 0 : 1
        pressure:held ? 1 : 0];
    if (!e) return ENOMEM;
    const NSPoint q = [view convertPoint:e.locationInWindow fromView:nil];
    tell(s->kind, [NSString stringWithFormat:@"%s: NSEvent says type %lu, button %ld, at %g %g",
        s->kind == LGTK_BURST_MOVE ? "move" : s->kind == LGTK_BURST_DRAG ? "drag" :
        s->kind == LGTK_BURST_DOWN ? "press" : "release", (unsigned long)e.type,
        type == NSEventTypeLeftMouseDown || type == NSEventTypeLeftMouseUp ? (long)e.buttonNumber : -1L,
        q.x, q.y]); /* Only a press and a release are asked for their button, as the shim does. */
    if (type == NSEventTypeMouseMoved) [view mouseMoved:e];
    else if (type == NSEventTypeLeftMouseDragged) [view mouseDragged:e];
    else if (type == NSEventTypeLeftMouseDown) [view mouseDown:e];
    else [view mouseUp:e];
    return 0;
}

static int sendKey(NSWindow *w, NSView *view, const lgtk_burst_step *s) {
    const bool up = s->kind == LGTK_BURST_KEY_UP;
    NSString *text = [NSString stringWithFormat:@"%c", (char)s->b];
    NSEvent *e = [NSEvent keyEventWithType:up ? NSEventTypeKeyUp : NSEventTypeKeyDown location:NSZeroPoint
        modifierFlags:0 timestamp:NSProcessInfo.processInfo.systemUptime windowNumber:w.windowNumber context:nil
        characters:text charactersIgnoringModifiers:text isARepeat:NO keyCode:(unsigned short)s->a];
    if (!e) return ENOMEM;
    if (up) [view keyUp:e];
    else [view keyDown:e];
    return 0;
}

static int sendPinch(NSView *view, const lgtk_burst_step *s) {
    LGTKBurstPinch *pinch = [LGTKBurstPinch new];
    pinch.locationInWindow = [view convertPoint:NSMakePoint(s->x, s->y) toView:nil];
    pinch.phase = (NSEventPhase)s->a;
    pinch.magnification = s->b / 65536.0;
    if (s->b) tell(s->kind, [NSString stringWithFormat:@"pinch: a made object says phase %lu, magnification %g",
        (unsigned long)pinch.phase, pinch.magnification]);
    [view magnifyWithEvent:(NSEvent *)(id)pinch];
    return 0;
}

int lgtk_burst_send(const lgtk_burst_step *steps, size_t count) {
    return onMain(^int{
        NSWindow *w = burstWindow();
        NSView *view = w.contentView;
        distance = 0;
        if (!view) return ENOENT;
        CGPoint at = CGPointZero;
        int code = 0;
        for (size_t i = 0; i < count && !code; ++i) {
            const lgtk_burst_step *s = &steps[i];
            switch (s->kind) {
            case LGTK_BURST_ENTER: case LGTK_BURST_MOVE: case LGTK_BURST_DRAG: case LGTK_BURST_DOWN:
            case LGTK_BURST_UP: code = sendMouse(w, view, s); break;
            case LGTK_BURST_KEY_DOWN: case LGTK_BURST_KEY_UP: code = sendKey(w, view, s); break;
            case LGTK_BURST_SCROLL: case LGTK_BURST_WHEEL: code = sendScroll(view, s, &at); break;
            case LGTK_BURST_PINCH: code = sendPinch(view, s); break;
            default: code = EINVAL;
            }
        }
        return code;
    });
}

int32_t lgtk_burst_distance(void) {
    __block int32_t sum = 0;
    (void)onMain(^int{ sum = distance; return 0; });
    return sum;
}

void lgtk_burst_said(char *out, size_t size) {
    (void)onMain(^int{
        snprintf(out, size, "%s", said.length ? said.UTF8String : "");
        said = nil;
        saidKinds = 0;
        return 0;
    });
}

void lgtk_burst_state(char *out, size_t size) {
    (void)onMain(^int{
        NSWindow *w = burstWindow();
        snprintf(out, size, "AppKit: active %d, window %d, key window %d, content %g x %g", NSApp.active, w != nil,
                 w.keyWindow, w.contentView.bounds.size.width, w.contentView.bounds.size.height);
        return 0;
    });
}
