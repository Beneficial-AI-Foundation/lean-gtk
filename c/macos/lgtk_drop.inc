/* Plan.md §4.11 C-4, docs/requests-plan.md §5.9. Files that are dragged over the window and dropped on it,
   and files that are opened with the app.
   Included by lgtk_appkit.m before lgtk_mac_transfer. AppKit calls the view on the main thread, which never
   waits for Lean: the pointer shows the last answer that Lean gave during this drag, and nothing is taken
   before the first one. AppKit asks again and again, also while the pointer rests, so a late answer shows
   soon after. Only file URLs count. A file that its source only promises has none. */

enum { LGTK_DROP, LGTK_OPENED, LGTK_OVER, LGTK_NOTICES };
enum { LGTK_OPENED_COUNT = 64 };
#ifdef LGTK_TEST
enum { LGTK_DROP_COUNT = 64, LGTK_DROP_BYTES = 4096 };
#else
enum { LGTK_DROP_COUNT = 1 << 20 /* Limits.default.children */, LGTK_DROP_BYTES = LGTK_TRANSFER_CAP - 32 };
#endif

/* Under lgtkLock. The newest record of each kind waits beside the ring, so a drag cannot fill the ring, and
   neither a drop nor a leave is lost when the ring is full of other events. */
static lgtk_mac_event lgtkNotices[LGTK_NOTICES];
static uint32_t lgtkDrag;  /* Changes when a drag begins or ends. */
static uint32_t lgtkAsked; /* lgtkDrag when the client took the last place, and another number after a leave. */
static BOOL lgtkTakes;

/* Main thread only. At most one drop is kept, as URLs with a line feed after each. */
static NSString *lgtkFiles;
static uint32_t lgtkFilesSerial, lgtkSerials;

/* Main thread only. Files opened with the app that the client has not fetched, in batches as AppKit gave
   them, the oldest first. They belong to the app, so they wait for a window and outlive one. All together
   are at most LGTK_OPENED_COUNT URLs and LGTK_DROP_BYTES bytes. An empty batch stands for files after
   these. Two never follow each other, so the number of batches is bounded too. */
static NSMutableArray<NSArray<NSString *> *> *lgtkOpened;
static uint32_t lgtkOpenedSerial; /* Of the oldest batch. 0 before this window was told of it. */

static uint32_t lgtkNextSerial(void) {
    if (!++lgtkSerials) lgtkSerials = 1;
    return lgtkSerials;
}

/* With lgtkLock. Whether a record waits. It is moved to *event unless that is NULL. */
static BOOL lgtkNotice(lgtk_mac_event *event) {
    for (int i = 0; i < LGTK_NOTICES; ++i) {
        if (!lgtkNotices[i].tag) continue;
        if (event) {
            *event = lgtkNotices[i];
            lgtkNotices[i].tag = 0;
            if (i == LGTK_OVER) lgtkAsked = event->code ? lgtkDrag : lgtkDrag - 1;
        }
        return YES;
    }
    return NO;
}

/* With lgtkLock. No earlier place and no answer to one counts any more. */
static void lgtkNextDrag(void) {
    ++lgtkDrag;
    lgtkTakes = NO;
    lgtkNotices[LGTK_OVER].tag = 0;
}

/* With lgtkLock. */
static void lgtkForgetNotices(void) {
    lgtkNextDrag();
    lgtkNotices[LGTK_DROP].tag = lgtkNotices[LGTK_OPENED].tag = 0;
}

/* Leave a record for the client, after the end of the drag if `last`. Returns the answer that counts. */
static BOOL lgtkReport(int kind, lgtk_mac_event e, BOOL last) {
    pthread_mutex_lock(&lgtkLock);
    if (last) lgtkNextDrag();
    if (!lgtkFault) lgtkNotices[kind] = e;
    BOOL takes = lgtkTakes;
    pthread_cond_signal(&lgtkChanged);
    pthread_mutex_unlock(&lgtkLock);
    return takes;
}

static BOOL lgtkAnswer(void) {
    pthread_mutex_lock(&lgtkLock);
    BOOL takes = lgtkTakes;
    pthread_mutex_unlock(&lgtkLock);
    return takes;
}

int lgtk_mac_drag_answer(int takes) {
    if (pthread_main_np()) return EDEADLK;
    pthread_mutex_lock(&lgtkLock);
    int err = lgtkFault;
    if (!err && lgtkAsked == lgtkDrag) lgtkTakes = takes != 0;
    pthread_mutex_unlock(&lgtkLock);
    return err;
}

/* All URLs or nil. The path form, because a reference URL hides the name. */
static NSString *lgtkFileNames(NSPasteboard *board) {
    if (board.pasteboardItems.count > LGTK_DROP_COUNT) return nil;
    NSArray<NSURL *> *urls = [board readObjectsForClasses:@[[NSURL class]]
                                                  options:@{NSPasteboardURLReadingFileURLsOnlyKey: @YES}];
    NSMutableString *names = [NSMutableString new];
    NSUInteger used = 0;
    for (NSURL *url in urls) {
        NSString *name = url.filePathURL.absoluteString;
        NSUInteger n = [name lengthOfBytesUsingEncoding:NSUTF8StringEncoding];
        if (!n || n >= LGTK_DROP_BYTES - used) return nil;
        used += n + 1;
        [names appendString:name];
        [names appendString:@"\n"];
    }
    return used ? names : nil;
}

@interface LGTKSurfaceView (Drop)
- (BOOL)place:(id<NSDraggingInfo>)info into:(lgtk_mac_event *)e;
@end
@implementation LGTKSurfaceView (Drop)
/* The units and the origin of pointer events. */
- (BOOL)place:(id<NSDraggingInfo>)info into:(lgtk_mac_event *)e {
    if (!lgtkWindow || lgtkWindow.contentView != self) return NO;
    NSPoint p = [self convertPoint:info.draggingLocation fromView:nil];
    return lgtkFixed64(p.x, &e->x) && lgtkFixed64(p.y, &e->y);
}
- (NSDragOperation)draggingEntered:(id<NSDraggingInfo>)info {
    pthread_mutex_lock(&lgtkLock);
    lgtkNextDrag();
    pthread_mutex_unlock(&lgtkLock);
    return [self draggingUpdated:info];
}
/* Copy, or nothing if the source does not allow it. Never move, which could make the source delete the file. */
- (NSDragOperation)draggingUpdated:(id<NSDraggingInfo>)info {
    lgtk_mac_event e = {.tag = LGTK_MAC_DRAG, .code = 1};
    if (![self place:info into:&e] || !lgtkReport(LGTK_OVER, e, NO)) return NSDragOperationNone;
    return info.draggingSourceOperationMask & NSDragOperationCopy;
}
- (void)draggingExited:(id<NSDraggingInfo>)info {
    (void)info;
    if (lgtkWindow && lgtkWindow.contentView == self)
        lgtkReport(LGTK_OVER, (lgtk_mac_event){.tag = LGTK_MAC_DRAG}, YES);
}
- (BOOL)prepareForDragOperation:(id<NSDraggingInfo>)info {
    (void)info;
    return lgtkAnswer();
}
/* Names that are too many are reported too, and then lgtk_mac_transfer says so. */
- (BOOL)performDragOperation:(id<NSDraggingInfo>)info {
    lgtk_mac_event e = {.tag = LGTK_MAC_FILES, .repeat = 1};
    if (!lgtkAnswer() || ![self place:info into:&e]) return NO;
    lgtkFiles = lgtkFileNames(info.draggingPasteboard);
    e.code = lgtkFilesSerial = lgtkNextSerial();
    lgtkReport(LGTK_DROP, e, YES);
    return lgtkFiles != nil;
}
@end

/* One batch at a time: the next one is told when this one is fetched. */
static void lgtkTellOpened(void) {
    if (!lgtkWindow || lgtkOpenedSerial || !lgtkOpened.count) return;
    lgtkOpenedSerial = lgtkNextSerial();
    lgtkReport(LGTK_OPENED, (lgtk_mac_event){.tag = LGTK_MAC_FILES, .code = lgtkOpenedSerial, .repeat = 2}, NO);
}

/* Keep what fits. A URL that names no file goes to the client as it is, which refuses it. */
static void lgtkOpenFiles(NSArray<NSURL *> *urls) {
    if (!lgtkOpened) lgtkOpened = [NSMutableArray new];
    NSUInteger count = 0, used = 0;
    for (NSArray<NSString *> *batch in lgtkOpened)
        for (NSString *name in batch) {
            ++count;
            used += [name lengthOfBytesUsingEncoding:NSUTF8StringEncoding];
        }
    NSMutableArray<NSString *> *batch = [NSMutableArray new];
    for (NSURL *url in urls) {
        NSString *name = [NSString stringWithFormat:@"%@\n", (url.filePathURL ?: url).absoluteString];
        NSUInteger n = [name lengthOfBytesUsingEncoding:NSUTF8StringEncoding];
        if (!n || count == LGTK_OPENED_COUNT || n > LGTK_DROP_BYTES - used) break;
        ++count;
        used += n;
        [batch addObject:name];
    }
    if (batch.count) [lgtkOpened addObject:batch];
    if (batch.count < urls.count && ![lgtkOpened.lastObject isEqualToArray:@[]]) [lgtkOpened addObject:@[]];
    lgtkTellOpened();
}

/* The names of this drop or of the oldest opened batch, once. */
static int lgtkGiveFiles(uint64_t serial, uint32_t cap, uint8_t **out, size_t *size) {
    NSString *names = nil;
    if (serial == lgtkOpenedSerial) {
        names = [lgtkOpened.firstObject componentsJoinedByString:@""];
        [lgtkOpened removeObjectAtIndex:0];
        lgtkOpenedSerial = 0;
        lgtkTellOpened();
    } else if (serial == lgtkFilesSerial) {
        names = lgtkFiles;
        lgtkFiles = nil;
    }
    return lgtkReply(LGTK_FILES, serial, names.length ? 2 : 4, names, cap, out, size);
}

#ifdef LGTK_TEST
/* Stands in for what AppKit hands to the view, with only what the view reads. */
@interface LGTKTestDrag : NSObject
@property(nonatomic) NSPasteboard *draggingPasteboard;
@property(nonatomic) NSPoint draggingLocation;
@property(nonatomic) NSDragOperation draggingSourceOperationMask;
@end
@implementation LGTKTestDrag
@end

/* Each name is a path, a path after "ref:", which becomes a reference URL, or another URL. */
static NSArray<NSURL *> *lgtkTestURLs(const char *const *names, size_t count) {
    NSMutableArray<NSURL *> *urls = [NSMutableArray new];
    for (size_t i = 0; i < count; ++i) {
        NSString *name = [NSString stringWithUTF8String:names[i]];
        BOOL ref = [name hasPrefix:@"ref:"];
        NSURL *url = ref ? [[NSURL fileURLWithPath:[name substringFromIndex:4]] fileReferenceURL]
            : [name hasPrefix:@"/"] ? [NSURL fileURLWithPath:name] : [NSURL URLWithString:name];
        if (!url) return nil;
        [urls addObject:url];
    }
    return urls;
}

/* What AppKit calls when files are opened with the app. */
int lgtk_test_opened(const char *const *names, size_t count) {
    return lgtkOnMain(^int{
        NSArray<NSURL *> *urls = lgtkTestURLs(names, count);
        if (!urls) return EINVAL;
        [NSApp.delegate application:NSApp openURLs:urls];
        return 0;
    });
}

/* One call of AppKit during a drag, at a place in points from the top left: 'e'ntered, 'u'pdated, e'x'ited,
   'd'ropped, which is prepare and, if that agrees, perform, or only 'p'erform. Returns the operation or
   whether the drop was taken, and -1 if the test itself went wrong. */
int lgtk_test_drag(char step, double x, double y, uint32_t mask, const char *const *names, size_t count) {
    return lgtkOnMain(^int{
        LGTKSurfaceView *view = (LGTKSurfaceView *)lgtkWindow.contentView;
        NSPasteboard *board = count ? [NSPasteboard pasteboardWithUniqueName] : nil;
        NSArray<NSURL *> *urls = lgtkTestURLs(names, count);
        [board clearContents];
        if (!view || !urls || (count && ![board writeObjects:urls])) return -1;
        LGTKTestDrag *drag = [LGTKTestDrag new];
        drag.draggingPasteboard = board;
        drag.draggingLocation = [view convertPoint:NSMakePoint(x, y) toView:nil];
        drag.draggingSourceOperationMask = mask;
        id<NSDraggingInfo> info = (id<NSDraggingInfo>)(id)drag;
        int result = 0;
        switch (step) {
        case 'e': result = (int)[view draggingEntered:info]; break;
        case 'u': result = (int)[view draggingUpdated:info]; break;
        case 'x': [view draggingExited:info]; break;
        case 'd': result = [view prepareForDragOperation:info] && [view performDragOperation:info]; break;
        case 'p': result = [view performDragOperation:info]; break;
        default: result = -1;
        }
        [board releaseGlobally];
        return result;
    });
}

/* Whether the view is registered for file URLs. */
int lgtk_test_drag_types(void) {
    return lgtkOnMain(^int{
        return [lgtkWindow.contentView.registeredDraggedTypes containsObject:NSPasteboardTypeFileURL] ? 0 : EINVAL;
    });
}
#endif
