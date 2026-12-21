/* Plan §3.4 and §4.9. Included by lgtk_appkit.m under ARC. No callback
   enters Lean. The native tree owns copied labels, public values, geometry
   and action addresses for one installed presentation. */
@interface LGTKAXNode : NSAccessibilityElement
@property(nonatomic) lgtk_ax_fields fields;
@property(nonatomic) uint64_t revision;
@property(nonatomic, weak) NSView *surface;
@property(nonatomic, copy) NSString *publicValue;
@property(nonatomic, strong) NSMutableArray<LGTKAXNode *> *descendants;
- (BOOL)sendAction:(uint32_t)bit text:(NSString *)value;
- (NSRect)screenBounds:(BOOL)clipped;
@end

static NSArray<LGTKAXNode *> *lgtkNodes;
static LGTKAXNode *lgtkFocused;
static uint64_t lgtkRevision;

static NSString *lgtkRole(uint32_t role) {
    static NSString *const names[] = {
        @"AXUnknown", @"AXGroup", @"AXStaticText", @"AXImage", @"AXButton", @"AXLink",
        @"AXTextField", @"AXTextField", @"AXCheckBox", @"AXRadioButton", @"AXCheckBox",
        @"AXSlider", @"AXProgressIndicator", @"AXSplitter", @"AXScrollArea", @"AXList",
        @"AXRow", @"AXDisclosureTriangle", @"AXRadioButton", @"AXTabGroup", @"AXMenu",
        @"AXMenuItem", @"AXComboBox", @"AXIncrementor", @"AXToolbar", @"AXHeading", @"AXGroup"
    };
    return names[role < sizeof(names)/sizeof(names[0]) ? role : 0];
}

@implementation LGTKAXNode
- (BOOL)current {
    return self.surface && self.surface == lgtkWindow.contentView && self.revision == lgtkRevision;
}
- (BOOL)isAccessibilityElement { return [self current] && !(_fields.flags & 1); }
- (BOOL)isAccessibilityHidden { return ![self isAccessibilityElement]; }
- (BOOL)isAccessibilityEnabled { return [self isAccessibilityElement] && !(_fields.flags & 2); }
- (BOOL)isAccessibilityFocused { return [self current] && (_fields.flags & 4); }
- (BOOL)isAccessibilityExpanded { return [self current] && (_fields.flags & 64); }
- (id)accessibilityValue {
    if (![self current]) return nil;
    if (_fields.flags & 8) return @((_fields.flags & 16) != 0);
    return self.publicValue;
}
- (NSArray *)accessibilityChildren {
    return [self current] ? [self.descendants copy] : @[];
}
- (NSRect)screenBounds:(BOOL)clipped {
    if (![self current]) return NSZeroRect;
    const int32_t *b = clipped ? _fields.visible : _fields.bounds;
    NSRect r = NSMakeRect(b[0]/64., b[1]/64., ((double)b[2]-b[0])/64., ((double)b[3]-b[1])/64.);
    return [self.surface.window convertRectToScreen:[self.surface convertRect:r toView:nil]];
}
- (NSRect)accessibilityFrame { return [self screenBounds:NO]; }
- (BOOL)sendAction:(uint32_t)bit text:(NSString *)value {
    if (![self isAccessibilityEnabled] || !(_fields.mask & bit)) return NO;
    struct { uint32_t magic, kind; uint64_t revision, handle; } header =
        {0x3141414c, bit, self.revision, _fields.handle};
    _Static_assert(sizeof(header) == 24, "LAA1 header");
    size_t n = sizeof(header);
    NSUInteger length = 0;
    if (bit == 4) {
        if (![value isKindOfClass:NSString.class] || _fields.role == 7) return NO;
        length = [value lengthOfBytesUsingEncoding:NSUTF8StringEncoding];
        if (length > LGTK_TRANSFER_CAP - 28 || (value.length && !length)) return NO;
        n = 28 + length;
    }
    uint8_t *bytes = malloc(n);
    if (!bytes) return NO;
    memcpy(bytes, &header, sizeof(header));
    if (bit == 4) {
        uint32_t len = (uint32_t)length;
        memcpy(bytes+24, &len, 4);
        NSUInteger used = 0;
        if (len && (![value getBytes:bytes+28 maxLength:len usedLength:&used encoding:NSUTF8StringEncoding
                          options:0 range:NSMakeRange(0,value.length) remainingRange:NULL] ||
                    used != len || memchr(bytes+28, 0, len))) {
            free(bytes);
            return NO;
        }
    }
    return lgtkPush((lgtk_mac_event){0}, 0, bytes, n);
}
- (BOOL)accessibilityPerformPress { return [self sendAction:1 text:nil]; }
- (void)setAccessibilityFocused:(BOOL)value { if (value) [self sendAction:2 text:nil]; }
- (void)setAccessibilityValue:(id)value { [self sendAction:4 text:value]; }
- (BOOL)accessibilityPerformIncrement { return [self sendAction:8 text:nil]; }
- (BOOL)accessibilityPerformDecrement { return [self sendAction:16 text:nil]; }
- (BOOL)isAccessibilitySelectorAllowed:(SEL)selector {
    if (selector == @selector(isAccessibilityExpanded)) return (_fields.flags & 32) != 0;
    uint32_t bit = selector == @selector(accessibilityPerformPress) ? 1 :
        selector == @selector(setAccessibilityFocused:) ? 2 :
        selector == @selector(setAccessibilityValue:) ? 4 :
        selector == @selector(accessibilityPerformIncrement) ? 8 :
        selector == @selector(accessibilityPerformDecrement) ? 16 : 0;
    if (bit) return [self isAccessibilityEnabled] && (_fields.mask & bit);
    return [super isAccessibilitySelectorAllowed:selector];
}
- (NSArray<NSAccessibilityCustomAction *> *)accessibilityCustomActions {
    if (![self isAccessibilityEnabled]) return @[];
    NSArray *names = @[@"Minimum", @"Maximum", @"Page up", @"Page down"];
    NSMutableArray *actions = [NSMutableArray array];
    __weak LGTKAXNode *origin = self;
    for (unsigned i = 0; i < names.count; ++i) {
        uint32_t bit = 32u << i;
        if (_fields.mask & bit)
            [actions addObject:[[NSAccessibilityCustomAction alloc] initWithName:names[i]
                handler:^BOOL{ return [origin sendAction:bit text:nil]; }]];
    }
    return actions;
}
@end

static id lgtkHit(NSPoint point) {
    for (LGTKAXNode *node in lgtkNodes.reverseObjectEnumerator)
        if (node.isAccessibilityElement && NSPointInRect(point, [node screenBounds:YES])) return node;
    return nil;
}

static void lgtkClearAX(void) {
    if (lgtkNodes) lgtkWindow.contentView.accessibilityChildren = nil;
    lgtkNodes = nil;
    lgtkFocused = nil;
    lgtkRevision = 0;
}

/* Attach the checked preorder iteratively. Never expose a partial replacement. */
int lgtk_mac_ax(uint64_t revision, const lgtk_ax_row *rows, size_t count) {
    if (!revision || (count && !rows) || count > (LGTK_TRANSFER_CAP-16)/64) return EINVAL;
    return lgtkOnMain(^int{
        if (!lgtkWindow) return ENOTCONN;
        if (revision <= lgtkRevision) return EINVAL;
        NSView *view = lgtkWindow.contentView;
        NSMutableArray<LGTKAXNode *> *nodes = [NSMutableArray arrayWithCapacity:count];
        NSMutableArray<LGTKAXNode *> *stack = [NSMutableArray array];
        LGTKAXNode *focused = nil;
        for (size_t i = 0; i < count; ++i) {
            LGTKAXNode *parent = stack.lastObject;
            if (i && !parent) return EINVAL;
            lgtk_ax_fields fields = rows[i].fields;
            if (!fields.handle || fields.children > count-i-1) return EINVAL;
            LGTKAXNode *node = [LGTKAXNode new];
            node.fields = fields;
            node.surface = view;
            node.revision = revision;
            node.accessibilityParent = parent ? (id)parent : view;
            node.accessibilityRole = lgtkRole(fields.role);
            if (fields.role == 7) node.accessibilitySubrole = @"AXSecureTextField";
            NSString *name = [NSString stringWithUTF8String:rows[i].label];
            node.accessibilityLabel = name;
            if (fields.flags & 128) node.publicValue = [NSString stringWithUTF8String:rows[i].value];
            if (!name || ((fields.flags & 128) && !node.publicValue)) return EILSEQ;
            if (fields.flags & 4) focused = node;
            node.descendants = [NSMutableArray array];
            [nodes addObject:node];
            [parent.descendants addObject:node];
            if (parent && parent.descendants.count == parent.fields.children) [stack removeLastObject];
            if (fields.children) [stack addObject:node];
        }
        if (stack.count) return EINVAL;
        uint64_t previous = lgtkFocused ? lgtkFocused.fields.handle : 0;
        lgtkNodes = nodes;
        lgtkFocused = focused;
        lgtkRevision = revision;
        view.accessibilityChildren = count ? @[nodes.firstObject] : @[];
        NSAccessibilityPostNotification(view, NSAccessibilityLayoutChangedNotification);
        if (focused && previous != focused.fields.handle)
            NSAccessibilityPostNotification(focused, NSAccessibilityFocusedUIElementChangedNotification);
        return 0;
    });
}

#ifdef LGTK_TEST
static LGTKAXNode *lgtkRetired;
int lgtk_test_ax(int installed) {
    return lgtkOnMain(^int{
        if (!installed) {
            BOOL ok = !lgtkNodes.count && !lgtkFocused && ![lgtkRetired accessibilityPerformPress];
            lgtkRetired = nil;
            return ok ? 0 : EPROTO;
        }
        LGTKAXNode *root = lgtkWindow.contentView.accessibilityChildren.firstObject;
        if (root.accessibilityChildren.count != 3) return EINVAL;
        LGTKAXNode *button = root.accessibilityChildren[0];
        LGTKAXNode *field = root.accessibilityChildren[1];
        LGTKAXNode *secret = root.accessibilityChildren[2];
        if (![button.accessibilityLabel isEqualToString:@"Go"] ||
            ![button.accessibilityRole isEqualToString:@"AXButton"] ||
            button.accessibilityFrame.size.width != 40 || button.accessibilityParent != root ||
            ![secret.accessibilityValue isEqual:@"•••"] ||
            [secret isAccessibilitySelectorAllowed:@selector(setAccessibilityValue:)] ||
            ![button accessibilityPerformPress]) return EPROTO;
        lgtkRetired = button;
        [field setAccessibilityFocused:YES];
        [field setAccessibilityValue:@"λ"];
        [secret setAccessibilityValue:@"must not arrive"];
        return 0;
    });
}
#endif
