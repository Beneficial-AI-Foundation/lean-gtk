/* Plan.md §3.4, docs/requests-plan.md §5.7. The menu bar and its first menu, which macOS names after the
   application: About, Hide, Hide Others, Show All, Quit. Included by lgtk_appkit.m after LGTKCommand.
   Main thread only. */

static BOOL lgtkAboutMessage; /* The program answers About itself. */

@interface LGTKCommand (Application)
- (void)tellAbout:(id)sender;
- (void)requestClose:(id)sender;
@end
@implementation LGTKCommand (Application)
- (void)tellAbout:(id)sender {
    if (sender == self && lgtkWindow && self.owner == lgtkWindow) lgtkNotify(LGTK_MAC_ABOUT);
}
/* The record of the red button. The program decides, so this never calls terminate:. */
- (void)requestClose:(id)sender {
    if (sender == self && lgtkWindow && self.owner == lgtkWindow) lgtkNotify(LGTK_MAC_CLOSE_REQUEST);
}
@end

/* A row that acts on itself. Items hold their targets weakly. */
static void lgtkAddOwn(NSMenu *menu, NSString *title, SEL action, NSString *key) {
    LGTKCommand *item = [[LGTKCommand alloc] initWithTitle:title action:action keyEquivalent:key];
    item.owner = lgtkWindow;
    item.target = item;
    [menu addItem:item];
}

static NSMenuItem *lgtkAddSystem(NSMenu *menu, NSString *title, SEL action, NSString *key) {
    NSMenuItem *item = [menu addItemWithTitle:title action:action keyEquivalent:key];
    item.target = NSApp;
    return item;
}

static NSMenu *lgtkApplicationMenu(void) {
    NSString *name = [NSBundle.mainBundle objectForInfoDictionaryKey:@"CFBundleName"];
    if (![name isKindOfClass:[NSString class]] || !name.length) name = NSProcessInfo.processInfo.processName;
    NSMenu *menu = [[NSMenu alloc] initWithTitle:name];
    NSString *about = [@"About " stringByAppendingString:name];
    if (lgtkAboutMessage) lgtkAddOwn(menu, about, @selector(tellAbout:), @"");
    else lgtkAddSystem(menu, about, @selector(orderFrontStandardAboutPanel:), @"");
    [menu addItem:[NSMenuItem separatorItem]];
    lgtkAddSystem(menu, [@"Hide " stringByAppendingString:name], @selector(hide:), @"h");
    lgtkAddSystem(menu, @"Hide Others", @selector(hideOtherApplications:), @"h").keyEquivalentModifierMask =
        NSEventModifierFlagCommand | NSEventModifierFlagOption;
    lgtkAddSystem(menu, @"Show All", @selector(unhideAllApplications:), @"");
    [menu addItem:[NSMenuItem separatorItem]];
    lgtkAddOwn(menu, [@"Quit " stringByAppendingString:name], @selector(requestClose:), @"q");
    return menu;
}

/* The program's menus as headings and rows, and their commands. */
static NSMenu *lgtkInstalled, *lgtkPrevious;
static NSArray *lgtkRows;
static NSArray<LGTKCommand *> *lgtkCommands;

/* Put the application menu in front of the program's menus and show the bar. */
static void lgtkInstallMenu(NSMenu *bar, NSArray *rows, NSArray<LGTKCommand *> *commands) {
    /* macOS reserves the first submenu for the application title. */
    NSMenuItem *app = [[NSMenuItem alloc] initWithTitle:@"" action:NULL keyEquivalent:@""];
    app.submenu = lgtkApplicationMenu();
    [bar insertItem:app atIndex:0];
    if (!lgtkInstalled) lgtkPrevious = NSApp.mainMenu;
    lgtkInstalled = bar;
    NSApp.mainMenu = bar;
    lgtkRows = rows;
    lgtkCommands = commands;
}

static void lgtkRemoveMenu(void) {
    if (lgtkInstalled && NSApp.mainMenu == lgtkInstalled) NSApp.mainMenu = lgtkPrevious;
    lgtkInstalled = lgtkPrevious = nil;
    lgtkRows = lgtkCommands = nil;
}

#ifdef LGTK_TEST
/* A row of the first menu as "title|key|modifiers|action|target", or "-" for a separator. */
int lgtk_test_app_row(int i, char *out, size_t size) {
    return lgtkOnMain(^int{
        if (!lgtkInstalled || NSApp.mainMenu != lgtkInstalled) return EINVAL;
        NSMenu *menu = [lgtkInstalled itemAtIndex:0].submenu;
        if (i < 0 || i >= menu.numberOfItems) return ENOENT;
        NSMenuItem *item = [menu itemAtIndex:i];
        if (item.separatorItem) { snprintf(out, size, "-"); return 0; }
        snprintf(out, size, "%s|%s|%lx|%s|%s", item.title.UTF8String, item.keyEquivalent.UTF8String,
                 item.keyEquivalent.length ? (unsigned long)item.keyEquivalentModifierMask : 0ul,
                 NSStringFromSelector(item.action).UTF8String,
                 item.target == NSApp ? "app" : item.target == item ? "item" : "other");
        return 0;
    });
}

int lgtk_test_app_choose(int i) {
    return lgtkOnMain(^int{
        if (!lgtkInstalled || NSApp.mainMenu != lgtkInstalled) return EINVAL;
        [[lgtkInstalled itemAtIndex:0].submenu performActionForItemAtIndex:i];
        return 0;
    });
}

/* Command-Q as NSApplication offers it to the menu bar. */
int lgtk_test_command_q(void) {
    return lgtkOnMain(^int{
        NSEvent *e = [NSEvent keyEventWithType:NSEventTypeKeyDown location:NSZeroPoint
            modifierFlags:NSEventModifierFlagCommand timestamp:0 windowNumber:lgtkWindow.windowNumber context:nil
            characters:@"q" charactersIgnoringModifiers:@"q" isARepeat:NO keyCode:12];
        return e && [NSApp.mainMenu performKeyEquivalent:e] ? 0 : ENOENT;
    });
}
#endif
