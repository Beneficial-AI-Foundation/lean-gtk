/* Plan.md §4.6 H-1, docs/requests-plan.md §5.4. The shape of the mouse pointer over the content. The numbers are those
   of Mac.Pointer, which has the table with the versions of macOS. When a shape changes is decided in Lean.
   Included by lgtk_appkit.m after lgtk_screen.inc. Main thread only. */

static uint32_t lgtkShape;  /* As lgtk_mac_pointer set it. A new window has the arrow. */
static NSCursor *lgtkWorn;  /* The cursor that was set for a shape and not taken back, nil for none. */
#ifdef LGTK_TEST
static char lgtkPlace;      /* 'o' stands for a pointer over the content, 'x' for one elsewhere, 0 asks AppKit. */
#endif

/* Never nil: a shape that this macOS has no public cursor for is the arrow. */
static NSCursor *lgtkCursor(uint32_t shape) {
#pragma clang diagnostic push
#pragma clang diagnostic ignored "-Wdeprecated-declarations" /* The two for resizing, from macOS 15 on. */
    switch (shape) {
    case 1: return NSCursor.pointingHandCursor;
    case 2: return NSCursor.IBeamCursor;
    case 3: return NSCursor.crosshairCursor;
    case 4: return NSCursor.openHandCursor;
    case 7: return NSCursor.resizeLeftRightCursor;
    case 8: return NSCursor.resizeUpDownCursor;
    default: break;
    }
#pragma clang diagnostic pop
#if __MAC_OS_X_VERSION_MAX_ALLOWED >= 150000
    if (@available(macOS 15.0, *)) {
        static const NSCursorFrameResizePosition corners[] = {
            NSCursorFrameResizePositionTopLeft, NSCursorFrameResizePositionTopRight,
            NSCursorFrameResizePositionBottomLeft, NSCursorFrameResizePositionBottomRight
        };
        if (shape >= 9 && shape < LGTK_MAC_SHAPES)
            return [NSCursor frameResizeCursorFromPosition:corners[shape - 9]
                                              inDirections:NSCursorFrameResizeDirectionsAll];
    }
#endif
    return NSCursor.arrowCursor;
}

/* Over the content of the key window, with no other window in front, a menu or a panel for example. */
static BOOL lgtkOver(void) {
    NSWindow *win = lgtkWindow;
    if (!win || lgtkMoving || win.miniaturized) return NO;
#ifdef LGTK_TEST
    if (lgtkPlace) return lgtkPlace == 'o';
#endif
    NSView *view = win.contentView;
    return win.keyWindow && win.visible &&
        NSPointInRect([view convertPoint:win.mouseLocationOutsideOfEventStream fromView:nil], view.bounds) &&
        [NSWindow windowNumberAtPoint:NSEvent.mouseLocation belowWindowWithWindowNumber:0] == win.windowNumber;
}

static void lgtkShowCursor(void) {
    if (!lgtkOver()) return;
    NSCursor *cursor = lgtkCursor(lgtkShape);
    lgtkWorn = lgtkShape ? cursor : nil;
    [cursor set];
}

/* Outside of the content the cursor belongs to others. Only one that was set here is taken back. */
static void lgtkDropCursor(void) {
    if (!lgtkWorn) return;
    lgtkWorn = nil;
    [NSCursor.arrowCursor set];
}

@interface LGTKSurfaceView (Pointer)
@end
@implementation LGTKSurfaceView (Pointer)
/* AppKit asks when the pointer comes to the content of the key window. */
- (void)cursorUpdate:(NSEvent *)event {
    if (lgtkOver()) { lgtkShowCursor(); return; }
    lgtkDropCursor();
    [super cursorUpdate:event];
}
@end

int lgtk_mac_pointer(uint32_t shape) {
    if (shape >= LGTK_MAC_SHAPES) return EINVAL;
    return lgtkOnMain(^int{
        if (!lgtkWindow) return ENOTCONN;
        lgtkShape = shape;
        if (lgtkOver()) lgtkShowCursor();
        else if (!shape) lgtkDropCursor(); /* A drag ended outside. */
        return 0;
    });
}

#ifdef LGTK_TEST
/* 'o', 'x' and 's' put the pointer over the content, elsewhere, or where the system says. 'u'pdate, 'e'nter,
   'l'eave and 'm'inimize are what AppKit sends to the view. 'f' sets a foreign cursor. */
int lgtk_test_pointer(char step) {
    return lgtkOnMain(^int{
        LGTKSurfaceView *view = (LGTKSurfaceView *)lgtkWindow.contentView;
        NSEventType type = NSEventTypeCursorUpdate;
        switch (step) {
        case 'o': case 'x': lgtkPlace = step; return 0;
        case 's': lgtkPlace = 0; return 0;
        case 'f': [NSCursor.closedHandCursor set]; return 0;
        case 'm':
            [view windowDidMiniaturize:[NSNotification notificationWithName:NSWindowDidMiniaturizeNotification
                                                                     object:lgtkWindow]];
            return view ? 0 : ENOTCONN;
        case 'e': type = NSEventTypeMouseEntered; break;
        case 'l': type = NSEventTypeMouseExited; break;
        case 'u': break;
        default: return EINVAL;
        }
        if (!view) return ENOTCONN;
        NSEvent *e = [NSEvent enterExitEventWithType:type location:NSMakePoint(4, 4) modifierFlags:0
            timestamp:NSProcessInfo.processInfo.systemUptime windowNumber:lgtkWindow.windowNumber context:nil
            eventNumber:0 trackingNumber:0 userData:NULL];
        if (!e) return EINVAL;
        if (step == 'u') [view cursorUpdate:e];
        else if (step == 'e') [view mouseEntered:e];
        else [view mouseExited:e];
        return 0;
    });
}

/* The clock of NSEvent.timestamp. */
double lgtk_test_uptime(void) { return NSProcessInfo.processInfo.systemUptime; }

/* The shape whose cursor NSCursor.currentCursor is, the first one if several share it. 98 for the foreign one,
   99 for any other. Works without a window. `own` has a bit for each shape that has a cursor
   other than the arrow here, and the first bit. */
int lgtk_test_shape(uint32_t *shape, uint32_t *own) {
    return lgtkOnMain(^int{
        NSCursor *now = NSCursor.currentCursor;
        *own = 0;
        for (uint32_t i = 0; i < LGTK_MAC_SHAPES; ++i)
            if (!i || ![lgtkCursor(i) isEqual:NSCursor.arrowCursor]) *own |= 1u << i;
        *shape = [now isEqual:NSCursor.closedHandCursor] ? 98 : 99;
        for (uint32_t i = 0; i < 9 && *shape == 99; ++i) if ([now isEqual:lgtkCursor(i)]) *shape = i;
        /* A corner may be a new object each time, so it is compared with the one that was set. */
        if (*shape == 99 && lgtkShape >= 9 && [now isEqual:lgtkWorn]) *shape = lgtkShape;
        return 0;
    });
}

/* Move the real pointer to a place in points from the top left corner of the content. No event is made up. */
int lgtk_test_warp(double x, double y) {
    return lgtkOnMain(^int{
        NSView *view = lgtkWindow.contentView;
        if (!view) return ENOTCONN;
        const NSPoint p = [lgtkWindow convertPointToScreen:[view convertPoint:NSMakePoint(x, y) toView:nil]];
        const CGFloat height = CGDisplayBounds(CGMainDisplayID()).size.height;
        return CGWarpMouseCursorPosition(CGPointMake(p.x, height - p.y)) == kCGErrorSuccess ? 0 : EIO;
    });
}

/* Whether the pointer is over the content, for the shim. `real` is 0 if that says nothing: the window is not the
   key window, or the pointer is not at this place. */
int lgtk_test_over(double x, double y, int *over, int *real) {
    return lgtkOnMain(^int{
        NSView *view = lgtkWindow.contentView;
        if (!view) return ENOTCONN;
        const NSPoint p = [view convertPoint:lgtkWindow.mouseLocationOutsideOfEventStream fromView:nil];
        *over = lgtkOver();
        *real = !lgtkPlace && lgtkWindow.keyWindow && fabs(p.x - x) < 2 && fabs(p.y - y) < 2;
        return 0;
    });
}

/* The window in front at the pointer: 0 for that of the shim, 1 for one of another program, 2 for another of this
   program, 3 for none that the system names. `name` is the name of its program, cut to `size` bytes with the zero. */
int lgtk_test_front(int *whose, char *name, size_t size) {
    if (!size) return EINVAL;
    return lgtkOnMain(^int{
        const NSInteger front = [NSWindow windowNumberAtPoint:NSEvent.mouseLocation belowWindowWithWindowNumber:0];
        *name = 0;
        *whose = 3;
        if (!lgtkWindow) return ENOTCONN;
        if (front == lgtkWindow.windowNumber) { *whose = 0; return 0; }
        if (front <= 0) return 0;
        NSArray *rows = CFBridgingRelease(
            CGWindowListCopyWindowInfo(kCGWindowListOptionIncludingWindow, (CGWindowID)front));
        NSDictionary *row = rows.firstObject;
        NSNumber *pid = row[(__bridge NSString *)kCGWindowOwnerPID];
        if (!pid) return 0;
        *whose = pid.intValue == NSProcessInfo.processInfo.processIdentifier ? 2 : 1;
        NSString *owner = row[(__bridge NSString *)kCGWindowOwnerName];
        (void)strlcpy(name, owner.UTF8String ?: "", size);
        return 0;
    });
}
#endif
