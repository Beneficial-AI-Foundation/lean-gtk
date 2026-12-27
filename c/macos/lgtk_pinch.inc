/* Plan.md §3.4, §4.6 H-3, docs/requests-plan.md §5.5. The pinch of a trackpad. Mac.Magnify has the layout of the
   record and the meaning of the phases. Which events belong together is decided in Lean.
   Included by lgtk_appkit.m after lgtk_pointer.inc. Main thread only. */

static lgtk_mac_event lgtkPinch; /* The record that was sent last for this window. Without a tag there is none. */

/* The nearest whole number that fits, and 0 for no number. A bad value must not cost the end of a gesture. */
static int32_t lgtkNearest(double value) {
    if (isnan(value)) return 0;
    value = round(value);
    return value <= INT32_MIN ? INT32_MIN : value >= INT32_MAX ? INT32_MAX : (int32_t)value;
}

@interface LGTKSurfaceView (Pinch)
@end
@implementation LGTKSurfaceView (Pinch)
- (void)magnifyWithEvent:(NSEvent *)event {
    if (!lgtkWindow || lgtkWindow.contentView != self) return;
    const NSPoint p = [self convertPoint:event.locationInWindow fromView:nil];
    lgtkPinch = (lgtk_mac_event){.tag = LGTK_MAC_MAGNIFY, .code = (uint32_t)event.phase,
        .x = lgtkNearest(p.x * 64), .y = lgtkNearest(p.y * 64), .dx = lgtkNearest(event.magnification * 65536)};
    lgtkEnqueue(lgtkPinch, 0);
}
@end

/* The window begins to change to or from full screen. If no gesture is open, Lean drops the record. */
static void lgtkBreakPinch(void) {
    if (!lgtkPinch.tag) return;
    lgtkPinch.code = NSEventPhaseCancelled;
    lgtkPinch.dx = 0;
    lgtkEnqueue(lgtkPinch, 0);
    lgtkPinch = (lgtk_mac_event){0};
}

#ifdef LGTK_TEST
/* AppKit has no public way to make an event of a pinch. This object has what the shim asks one for. */
@interface LGTKTestPinch : NSObject
@property(nonatomic) NSPoint locationInWindow;
@property(nonatomic) NSEventPhase phase;
@property(nonatomic) CGFloat magnification;
@end
@implementation LGTKTestPinch
@end

/* One call of magnifyWithEvent: at a place in points from the top left corner of the content. */
int lgtk_test_pinch(uint32_t phase, double x, double y, double magnification) {
    return lgtkOnMain(^int{
        NSView *view = lgtkWindow.contentView;
        if (!view) return ENOTCONN;
        LGTKTestPinch *pinch = [LGTKTestPinch new];
        pinch.locationInWindow = [view convertPoint:NSMakePoint(x, y) toView:nil];
        pinch.phase = phase;
        pinch.magnification = magnification;
        [view magnifyWithEvent:(NSEvent *)(id)pinch];
        return 0;
    });
}
#endif
