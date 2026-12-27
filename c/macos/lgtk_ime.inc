/* Plan.md §3.4, §4.6 H-10, docs/requests-plan.md §5.11. Input methods: with a number set by lgtk_mac_ime a key
   goes to the input context of the view, and its answers become LTX1 records (Mac.Ime) and key records. Which
   editor may have a number, and what follows from a record, is decided in Lean.
   Included by lgtk_appkit.m before lgtk_mac_transfer. Main thread only. */

static int32_t lgtkCaret[4];      /* 1/64 point from the top left corner of the content. */
static NSString *lgtkMarked;      /* The unfinished text, nil for none. */
static NSRange lgtkMarkedPart;    /* The selection in it. */
static NSString *lgtkTyped = @""; /* What AppKit may know as the text before the caret: Mac.Ime says why. */
static NSRange lgtkOldPart;       /* The part of it that lgtkMarked shall replace. The program is not told yet. */
static NSEvent *lgtkTyping;       /* The key press that the input context has now. */
static BOOL lgtkTold;             /* Its key record was sent. */
static bool lgtkEaten[128];       /* Keys whose last press was used up, so that the release is not told either. */

static uint32_t lgtkUnits(NSUInteger n) { return n < UINT32_MAX ? (uint32_t)n : UINT32_MAX; }

/* Text never fills the queue up. A text that is too long, no Unicode, or without room is replaced by a header
   that promises one byte and has none: Lean refuses and counts it, and ends the composition. */
static BOOL lgtkSendText(uint32_t kind, NSString *text, NSRange part) {
    if (!lgtkKeyEditor) return NO;
    size_t n = 0;
    BOOL good = text.length <= LGTK_TEXT_CAP;
    if (good && text.length) {
        n = [text lengthOfBytesUsingEncoding:NSUTF8StringEncoding];
        good = n && n <= LGTK_TEXT_CAP;
    }
    pthread_mutex_lock(&lgtkLock);
    size_t used = lgtkUsed, bytes = lgtkActionBytes;
    pthread_mutex_unlock(&lgtkLock);
    if (used >= LGTK_MAC_EVENTS / 4 * 3 || bytes >= LGTK_TRANSFER_CAP / 4 * 3) return NO;
    good = good && used < LGTK_MAC_EVENTS / 2 && bytes < LGTK_TRANSFER_CAP / 2;
    uint8_t *record = malloc(24 + (good ? n : 0));
    if (!record) return NO;
    if (good && n) {
        NSUInteger wrote = 0;
        NSRange left = NSMakeRange(0, text.length);
        good = [text getBytes:record + 24 maxLength:n usedLength:&wrote encoding:NSUTF8StringEncoding
                      options:0 range:left remainingRange:&left] && wrote == n && !left.length;
    }
    const BOOL marked = kind == LGTK_TEXT_PREEDIT || kind == LGTK_TEXT_REPLACE;
    const uint32_t head[6] = {0x3158544c, lgtkKeyEditor, kind, marked ? lgtkUnits(part.location) : 0,
                              marked ? lgtkUnits(part.length) : 0, good ? (uint32_t)n : 1};
    memcpy(record, head, 24);
    return lgtkPush((lgtk_mac_event){0}, 0, record, 24 + (good ? n : 0)) && good;
}

/* The caret may be somewhere else now. */
static void lgtkForgetTyped(void) {
    lgtkTyped = @"";
    if (!lgtkOldPart.length) return;
    lgtkOldPart = NSMakeRange(0, 0);
    lgtkMarked = nil;
    [lgtkWindow.contentView.inputContext discardMarkedText];
}

static void lgtkCommit(NSString *text) {
    lgtkMarked = nil;
    const BOOL sent = lgtkSendText(LGTK_TEXT_COMMIT, text, NSMakeRange(0, 0));
    if (lgtkKeyEditor != lgtkEditor) return;
    if (!sent || text.length > 256) lgtkTyped = @"";
    else lgtkTyped = lgtkTyped.length + text.length > 256 ? [text copy] : [lgtkTyped stringByAppendingString:text];
}

static BOOL lgtkKnows(NSRange r) {
    const NSUInteger n = lgtkTyped.length;
    return lgtkKeyEditor == lgtkEditor && r.length && r.location <= n && r.length <= n - r.location;
}

/* Put text in the place of a part of lgtkTyped. The record has everything from there to the caret, old and new,
   so the editor can see whether it is still there. */
static void lgtkExchange(NSRange r, NSString *text) {
    lgtkMarked = nil;
    lgtkOldPart = NSMakeRange(0, 0);
    if (!lgtkKnows(r)) return;
    NSString *old = [lgtkTyped substringFromIndex:r.location];
    NSString *now = [text stringByAppendingString:[lgtkTyped substringFromIndex:NSMaxRange(r)]];
    const BOOL sent = lgtkSendText(LGTK_TEXT_REPLACE, [old stringByAppendingString:now], NSMakeRange(old.length, 0));
    lgtkTyped = sent ? [[lgtkTyped substringToIndex:r.location] stringByAppendingString:now] : @"";
}

/* Drop the unfinished text, here, in the input method and in the program. */
static void lgtkCancelText(void) {
    if (!lgtkEditor) return;
    lgtkForgetTyped();
    if (lgtkMarked) {
        lgtkMarked = nil;
        lgtkSendText(LGTK_TEXT_CANCEL, nil, NSMakeRange(0, 0));
    }
    [lgtkWindow.contentView.inputContext discardMarkedText];
}

/* A click ends the composition as typing on does: the text stays. */
static void lgtkAcceptText(void) {
    if (lgtkMarked) {
        [(LGTKSurfaceView *)lgtkWindow.contentView unmarkText];
        [lgtkWindow.contentView.inputContext discardMarkedText];
    }
    lgtkForgetTyped();
}

/* Whether a held key shall bring the accent menu. Without an editor it repeats, as games need it. This is only
   the default: what the user has set for the program or for all programs wins. It is not documented when AppKit
   reads it. If that is once at the start, it finds the NO of main and every key repeats. To have that always,
   take the call in lgtkSetEditor away. */
static void lgtkHoldMenu(BOOL on) {
    [NSUserDefaults.standardUserDefaults registerDefaults:@{@"ApplePressAndHoldEnabled": @(on)}];
}

static void lgtkSetEditor(uint32_t editor) {
    if (editor == lgtkEditor) return;
    lgtkCancelText();
    if (!editor != !lgtkEditor) lgtkHoldMenu(editor != 0);
    lgtkEditor = editor;
    /* A key that is still with the input context keeps its number, so its text stays with its editor. */
    if (!lgtkTyping) lgtkKeyEditor = editor;
}

static NSRange lgtkMarkedRange(void) {
    if (!lgtkMarked) return NSMakeRange(NSNotFound, 0);
    return NSMakeRange(lgtkOldPart.length ? lgtkOldPart.location : lgtkTyped.length, lgtkMarked.length);
}

/* Whether a call is about finished text, as from the accent menu, and not about the unfinished one. */
static BOOL lgtkReplaces(NSRange r) {
    return r.location != NSNotFound && r.length && !NSEqualRanges(r, lgtkMarkedRange());
}

static NSString *lgtkPlain(id string) {
    return [string isKindOfClass:NSAttributedString.class] ? [(NSAttributedString *)string string] : string;
}

#ifdef LGTK_TEST
static NSArray<NSString *> *lgtkScript; /* What a stand-in for the input method does with the key. */
static BOOL lgtkPlay(LGTKSurfaceView *view);
#endif

@implementation LGTKSurfaceView (Input)
/* Without an editor there is no input context, so no input method sees a key of a secure field. */
- (NSTextInputContext *)inputContext { return lgtkEditor ? [super inputContext] : nil; }

- (void)tellKey {
    if (!lgtkTyping || lgtkTold) return;
    lgtkTold = YES;
    [self keyboard:lgtkTyping tag:LGTK_MAC_KEY_DOWN];
}

- (void)keyDown:(NSEvent *)event {
    const unsigned short key = event.keyCode;
    NSEvent *const outer = lgtkTyping;
    const BOOL outerTold = lgtkTold;
    if (event == outer) return; /* The input context sent back the key that it has. */
    if (key < 128 && !event.isARepeat) lgtkEaten[key] = false;
    NSTextInputContext *context = self.inputContext;
    /* A shortcut that no menu row took is not text. */
    if (!context || (!lgtkMarked && (event.modifierFlags & NSEventModifierFlagCommand))) {
        lgtkForgetTyped();
        [self keyboard:event tag:LGTK_MAC_KEY_DOWN];
        return;
    }
    lgtkTyping = event;
    lgtkTold = NO;
#ifdef LGTK_TEST
    const BOOL used = lgtkScript ? lgtkPlay(self) : [context handleEvent:event];
#else
    const BOOL used = [context handleEvent:event];
#endif
    if (!used) {
        lgtkForgetTyped();
        [self tellKey];
    }
    if (key < 128) {
        if (lgtkTold) lgtkEaten[key] = false;
        else if (!event.isARepeat) lgtkEaten[key] = true;
    }
    lgtkTyping = outer;
    lgtkTold = outerTold;
    if (!outer) lgtkKeyEditor = lgtkEditor;
}

- (void)keyUp:(NSEvent *)event {
    const unsigned short key = event.keyCode;
    if (key < 128 && lgtkEaten[key]) lgtkEaten[key] = false;
    else [self keyboard:event tag:LGTK_MAC_KEY_UP];
}

/* The input method did not use the key. What the command means is the program's to decide. */
- (void)doCommandBySelector:(SEL)command {
    (void)command;
    lgtkForgetTyped();
    [self tellKey];
}

- (void)insertText:(id)string replacementRange:(NSRange)range {
    NSString *text = lgtkPlain(string);
    const BOOL other = lgtkReplaces(range);
    if (other || lgtkOldPart.length) {
        /* If the place is not known, the call is ignored: the old text stays, and nothing comes beside it. */
        if (!lgtkMarked || lgtkOldPart.length) lgtkExchange(other ? range : lgtkOldPart, text);
        return;
    }
    /* A key that just types its own letter was not used by an input method. It is told as well, before its
       text, as on the other systems. */
    if (!lgtkMarked && [text isEqualToString:lgtkTyping.characters]) [self tellKey];
    lgtkCommit(text);
}

- (void)setMarkedText:(id)string selectedRange:(NSRange)part replacementRange:(NSRange)range {
    NSString *text = lgtkPlain(string);
    if (!text.length && !lgtkMarked) return;
    if (lgtkReplaces(range) && !lgtkOldPart.length) {
        if (lgtkMarked || !lgtkKnows(range)) return;
        lgtkOldPart = range; /* A choice that is not final yet. The old letter stays until it is. */
    }
    const BOOL sent = lgtkOldPart.length || lgtkSendText(text.length ? LGTK_TEXT_PREEDIT : LGTK_TEXT_CANCEL, text, part);
    /* What a key still makes for the last editor is not unfinished text of the present one. */
    lgtkMarked = sent && text.length && lgtkKeyEditor == lgtkEditor ? [text copy] : nil;
    if (!lgtkMarked) lgtkOldPart = NSMakeRange(0, 0);
    const NSUInteger n = lgtkMarked.length, at = part.location < n ? part.location : n;
    lgtkMarkedPart = NSMakeRange(at, part.length < n - at ? part.length : n - at);
}

- (void)unmarkText {
    NSString *text = lgtkMarked;
    if (lgtkOldPart.length) lgtkExchange(lgtkOldPart, text);
    else if (text) lgtkCommit(text);
}

/* Only the unfinished text and lgtkTyped are known here, and both came from the input context itself. */
- (BOOL)hasMarkedText { return lgtkMarked != nil; }
- (NSRange)markedRange { return lgtkMarkedRange(); }
- (NSRange)selectedRange {
    if (!lgtkEditor) return NSMakeRange(NSNotFound, 0);
    if (!lgtkMarked) return NSMakeRange(lgtkTyped.length, 0);
    return NSMakeRange(lgtkMarkedRange().location + lgtkMarkedPart.location, lgtkMarkedPart.length);
}
- (NSArray<NSAttributedStringKey> *)validAttributesForMarkedText { return @[]; }
- (NSAttributedString *)attributedSubstringForProposedRange:(NSRange)range actualRange:(NSRangePointer)actual {
    const NSUInteger n = lgtkTyped.length;
    const BOOL some = range.length && range.location < n;
    if (some && range.length > n - range.location) range.length = n - range.location;
    if (actual) *actual = some ? range : NSMakeRange(NSNotFound, 0);
    return some ? [[NSAttributedString alloc] initWithString:[lgtkTyped substringWithRange:range]] : nil;
}
- (NSUInteger)characterIndexForPoint:(NSPoint)point { (void)point; return NSNotFound; }

/* The caret stands for every place that is asked for. */
- (NSRect)firstRectForCharacterRange:(NSRange)range actualRange:(NSRangePointer)actual {
    if (actual) *actual = range;
    const NSRect caret = NSMakeRect(lgtkCaret[0] / 64.0, lgtkCaret[1] / 64.0,
        fmax(0, ((double)lgtkCaret[2] - lgtkCaret[0]) / 64), fmax(0, ((double)lgtkCaret[3] - lgtkCaret[1]) / 64));
    return self.window ? [self.window convertRectToScreen:[self convertRect:caret toView:nil]] : NSZeroRect;
}
@end

int lgtk_mac_ime(uint32_t editor, int32_t x0, int32_t y0, int32_t x1, int32_t y1) {
    return lgtkOnMain(^int{
        if (!lgtkWindow) return ENOTCONN;
        const BOOL other = editor != lgtkEditor;
        const int32_t caret[4] = {x0, y0, x1, y1};
        const BOOL moved = memcmp(caret, lgtkCaret, sizeof(caret)) != 0;
        memcpy(lgtkCaret, caret, sizeof(caret));
        lgtkSetEditor(editor);
        /* AppKit keeps the input context of the first responder until it looks again. */
        if (other) [NSApp updateWindows];
        if (moved) [lgtkWindow.contentView.inputContext invalidateCharacterCoordinates];
        return 0;
    });
}

#ifdef LGTK_TEST
/* One call for each line: 'i'nsert this text, 'r'eplace the letter before the caret by it, as the accent menu
   does, 'w' the one before that, 'q' one behind the caret and 'Q' a range that has no end, 'm'ark it with the
   caret at its end, 'h' the same in place of the letter before the caret, 'M' as attributed text, 'u'nmark, 'c'ommand, '0' to '9' set this editor. With 'n' the key
   was not used. */
static BOOL lgtkPlay(LGTKSurfaceView *view) {
    const NSRange here = NSMakeRange(NSNotFound, 0);
    BOOL used = YES;
    for (NSString *line in lgtkScript) {
        if (!line.length) continue;
        NSString *text = [line substringFromIndex:1];
        const unichar step = [line characterAtIndex:0];
        const NSUInteger at = view.selectedRange.location;
        switch (step) {
        case 'i': [view insertText:text replacementRange:here]; break;
        case 'r': [view insertText:text replacementRange:NSMakeRange(at - 1, 1)]; break;
        case 'w': [view insertText:text replacementRange:NSMakeRange(at - 2, 1)]; break;
        case 'q': [view insertText:text replacementRange:NSMakeRange(at, 1)]; break;
        case 'Q': [view insertText:text replacementRange:NSMakeRange(1, NSUIntegerMax)]; break;
        case 'h': [view setMarkedText:text selectedRange:NSMakeRange(text.length, 0)
                        replacementRange:NSMakeRange(at - 1, 1)]; break;
        case 'm': [view setMarkedText:text selectedRange:NSMakeRange(text.length, 0) replacementRange:here]; break;
        case 'M': [view setMarkedText:[[NSAttributedString alloc] initWithString:text]
                        selectedRange:NSMakeRange(0, 1) replacementRange:view.markedRange]; break;
        case 'u': [view unmarkText]; break;
        case 'c': [view doCommandBySelector:@selector(insertNewline:)]; break;
        case 'n': used = NO; break;
        default: lgtkSetEditor(step - '0'); break;
        }
    }
    return used;
}

/* A key press with these characters and flags. The script stands in for the input method, NULL for none. With
   no characters the script runs outside of a key. */
int lgtk_test_type(uint16_t key, const char *chars, uint32_t flags, int repeat, const char *script) {
    return lgtkOnMain(^int{
        if (!lgtkWindow) return ENOTCONN;
        LGTKSurfaceView *view = (LGTKSurfaceView *)lgtkWindow.contentView;
        lgtkScript = script ? [[NSString stringWithUTF8String:script] componentsSeparatedByString:@"\n"] : nil;
        if (chars) {
            NSString *s = [NSString stringWithUTF8String:chars];
            NSEvent *e = [NSEvent keyEventWithType:NSEventTypeKeyDown location:NSZeroPoint modifierFlags:flags
                timestamp:NSProcessInfo.processInfo.systemUptime windowNumber:lgtkWindow.windowNumber context:nil
                characters:s charactersIgnoringModifiers:s isARepeat:repeat != 0 keyCode:key];
            if (e) [view keyDown:e];
        } else if (lgtkScript) lgtkPlay(view);
        lgtkScript = nil;
        return 0;
    });
}

int lgtk_test_release(uint16_t key) {
    return lgtkOnMain(^int{
        NSEvent *e = [NSEvent keyEventWithType:NSEventTypeKeyUp location:NSZeroPoint modifierFlags:0
            timestamp:NSProcessInfo.processInfo.systemUptime windowNumber:lgtkWindow.windowNumber context:nil
            characters:@"" charactersIgnoringModifiers:@"" isARepeat:NO keyCode:key];
        if (!e) return EINVAL;
        [lgtkWindow.contentView keyUp:e];
        return 0;
    });
}

/* 'b'lur the window as AppKit tells it, or 'p'ress the left mouse button. */
int lgtk_test_leave(char step) {
    return lgtkOnMain(^int{
        LGTKSurfaceView *view = (LGTKSurfaceView *)lgtkWindow.contentView;
        if (!view) return ENOTCONN;
        if (step == 'b') {
            [view windowDidResignKey:[NSNotification notificationWithName:NSWindowDidResignKeyNotification
                                                                   object:lgtkWindow]];
            return 0;
        }
        NSEvent *e = [NSEvent mouseEventWithType:NSEventTypeLeftMouseDown location:NSMakePoint(4, 4)
            modifierFlags:0 timestamp:0 windowNumber:lgtkWindow.windowNumber context:nil eventNumber:0
            clickCount:1 pressure:1];
        if (!e) return EINVAL;
        [view mouseDown:e];
        return 0;
    });
}

/* What the view answers: whether there is a context, the marked and the selected range (-1 for no place), and
   the place of the caret from the top left corner of the content, in points. EINVAL if it tells anything of
   the program, or if the default for a held key does not fit the editor. */
int lgtk_test_client(int *context, long ranges[4], double caret[4]) {
    return lgtkOnMain(^int{
        LGTKSurfaceView *view = (LGTKSurfaceView *)lgtkWindow.contentView;
        if (!view) return ENOTCONN;
        NSRange actual = NSMakeRange(0, 0);
        NSDictionary *defaults = [NSUserDefaults.standardUserDefaults volatileDomainForName:NSRegistrationDomain];
        if ([defaults[@"ApplePressAndHoldEnabled"] boolValue] != (lgtkEditor != 0)) return EINVAL;
        if (![view conformsToProtocol:@protocol(NSTextInputClient)] || view.validAttributesForMarkedText.count ||
            [view attributedSubstringForProposedRange:NSMakeRange(lgtkTyped.length, 9) actualRange:&actual] ||
            actual.location != NSNotFound || [view characterIndexForPoint:NSZeroPoint] != NSNotFound ||
            view.hasMarkedText != (view.markedRange.location != NSNotFound)) return EINVAL;
        *context = view.inputContext != nil;
        const NSRange marked = view.markedRange, part = view.selectedRange;
        ranges[0] = marked.location == NSNotFound ? -1 : (long)marked.location;
        ranges[1] = (long)marked.length;
        ranges[2] = part.location == NSNotFound ? -1 : (long)part.location;
        ranges[3] = (long)part.length;
        const NSRect r = [view firstRectForCharacterRange:marked actualRange:&actual];
        const NSRect all = [lgtkWindow convertRectToScreen:[view convertRect:view.bounds toView:nil]];
        caret[0] = NSMinX(r) - NSMinX(all);
        caret[1] = NSMaxY(all) - NSMaxY(r); /* The screen counts from below. */
        caret[2] = r.size.width;
        caret[3] = r.size.height;
        return NSEqualRanges(actual, marked) ? 0 : EINVAL;
    });
}

/* All the text that the view would tell AppKit, in UTF-8. */
int lgtk_test_typed(char *out, size_t size) {
    return lgtkOnMain(^int{
        LGTKSurfaceView *view = (LGTKSurfaceView *)lgtkWindow.contentView;
        if (!view || !size) return ENOTCONN;
        NSRange actual = NSMakeRange(0, 0);
        NSString *s = [view attributedSubstringForProposedRange:NSMakeRange(0, NSUIntegerMax) actualRange:&actual].string;
        if (s.length != actual.length || (s && actual.location)) return EINVAL;
        out[0] = 0;
        return !s || [s getCString:out maxLength:size encoding:NSUTF8StringEncoding] ? 0 : EMSGSIZE;
    });
}
#endif
