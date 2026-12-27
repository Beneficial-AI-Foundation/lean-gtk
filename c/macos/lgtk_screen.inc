/* Plan.md §3.4, docs/requests-plan.md §5.10. Full screen: carry out a request and report every change that
   is over, whoever began it. When to ask is decided in Mac.Screen.
   Included by lgtk_appkit.m before lgtk_mac_configure. Main thread only. */

static BOOL lgtkFull;   /* As reported last. */
static BOOL lgtkMoving; /* Between AppKit's "will" and its "did" or "failed". */

/* After the GEOMETRY of the new size, which AppKit sets before. */
static void lgtkArrived(NSWindow *window, BOOL full) {
    if (!window || window != lgtkWindow) return;
    lgtkFull = full;
    lgtkMoving = NO;
    lgtkEnqueue((lgtk_mac_event){.tag = LGTK_MAC_FULLSCREEN, .code = full}, 0);
    lgtkShowCursor();
}

@interface LGTKSurfaceView (Screen)
@end
@implementation LGTKSurfaceView (Screen)
- (void)windowWillEnterFullScreen:(NSNotification *)n {
    if (n.object != lgtkWindow) return;
    lgtkMoving = YES;
    lgtkBreakPinch();
}
- (void)windowWillExitFullScreen:(NSNotification *)n { [self windowWillEnterFullScreen:n]; }
- (void)windowDidEnterFullScreen:(NSNotification *)n { lgtkArrived(n.object, YES); }
- (void)windowDidExitFullScreen:(NSNotification *)n { lgtkArrived(n.object, NO); }
- (void)windowDidFailToEnterFullScreen:(NSWindow *)window { lgtkArrived(window, NO); }
- (void)windowDidFailToExitFullScreen:(NSWindow *)window { lgtkArrived(window, YES); }
@end

int lgtk_mac_fullscreen(int on) {
    return lgtkOnMain(^int{
        NSWindow *win = lgtkWindow;
        if (!win) return ENOTCONN;
        if (lgtkMoving || lgtkFull == (on != 0)) return EALREADY;
        /* From the run loop, not from this block: the main queue would stand still while AppKit runs a loop
           of its own for the animation. The user may be faster, and then the window goes the same way. */
        CFRunLoopPerformBlock(CFRunLoopGetMain(), kCFRunLoopDefaultMode, ^{
            if (win == lgtkWindow && !lgtkMoving && lgtkFull != (on != 0)) [win toggleFullScreen:nil];
        });
        CFRunLoopWakeUp(CFRunLoopGetMain());
        return 0;
    });
}

#ifdef LGTK_TEST
/* One call of AppKit to the delegate: 'e'nters, 'E'ntered, 'l'eaves, 'L'eft, 'f'ailed to enter, 'F'ailed to
   leave. 'o' stands for another window that entered. */
int lgtk_test_screen(char step) {
    return lgtkOnMain(^int{
        id<NSWindowDelegate> view = lgtkWindow.delegate;
        if (!view) return ENOTCONN;
        NSNotification *n = [NSNotification notificationWithName:NSWindowDidEnterFullScreenNotification
                                                          object:step == 'o' ? nil : lgtkWindow];
        switch (step) {
        case 'e': [view windowWillEnterFullScreen:n]; break;
        case 'o':
        case 'E': [view windowDidEnterFullScreen:n]; break;
        case 'l': [view windowWillExitFullScreen:n]; break;
        case 'L': [view windowDidExitFullScreen:n]; break;
        case 'f': [view windowDidFailToEnterFullScreen:lgtkWindow]; break;
        case 'F': [view windowDidFailToExitFullScreen:lgtkWindow]; break;
        default: return EINVAL;
        }
        return 0;
    });
}

/* What AppKit itself says: whether the window has full screen, whether it may have it, and its frame. */
int lgtk_test_frame(int *full, int *able, double frame[4]) {
    return lgtkOnMain(^int{
        NSWindow *win = lgtkWindow;
        if (!win) return ENOTCONN;
        *full = (win.styleMask & NSWindowStyleMaskFullScreen) != 0;
        *able = (win.collectionBehavior & NSWindowCollectionBehaviorFullScreenPrimary) != 0;
        const NSRect r = win.frame;
        frame[0] = r.origin.x;
        frame[1] = r.origin.y;
        frame[2] = r.size.width;
        frame[3] = r.size.height;
        return 0;
    });
}
#endif
