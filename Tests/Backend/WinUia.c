/* Screen readers (docs/windows.md, 22.12b). c/win/lgtk_uia.c behind the window of c/win/lgtk_win.c. Run
   by scripts/test-win.sh.

   The test plays both ends: the loop, which gives trees and fetches requests, and a program that
   reads the window through the UI Automation of Windows. */
#define INITGUID
#define COBJMACROS
#define UNICODE
#include <windows.h>
#include <ole2.h>
#include <uiautomationclient.h>
#include <uiautomationcoreapi.h>
#include <stdio.h>
#include "lgtk_win.h"

static int checks;
#define CHECK(c) do { ++checks; if (!(c)) { \
    fprintf(stderr, "win-uia: line %d: %s\n", __LINE__, #c); exit(1); } } while (0)
#define OK(c) CHECK((c) == S_OK)

enum { ACTIVATE = 1, FOCUS = 2, SET_VALUE = 4 };
enum { HIDDEN = 1, DISABLED = 2, FOCUSED = 4, CHECKABLE = 8, CHECKED = 16, EXPANDABLE = 32, EXPANDED = 64, VALUED = 128 };
static const HRESULT gone = (HRESULT)0x80040201, off = (HRESULT)0x80040200;

static IUIAutomation *uia;
static IUIAutomationElement *root;
static HWND window;
static uint64_t revision;

/* ---- The loop's side ---- */

#define ROW(h, r, f, m, c, x0, y0, x1, y1, l, v) \
    {{h, r, f, m, c, {(x0) * 64, (y0) * 64, (x1) * 64, (y1) * 64}, {(x0) * 64, (y0) * 64, (x1) * 64, (y1) * 64}}, l, v}
enum { WINDOW, GO, NAME, PIN, ON, GROUP, TEXT, SECRET, MORE, RADIO, DEAD_BUTTON, ROWS };
static lgtk_uia_row rows[ROWS] = {
    ROW(100, 26, 0, 0, 9, 0, 0, 320, 240, "", ""),
    ROW(101, 4, 0, ACTIVATE | FOCUS, 0, 10, 10, 60, 30, "Go", ""),
    ROW(102, 6, VALUED | FOCUSED, FOCUS | SET_VALUE, 0, 10, 40, 200, 60, "Name", "Ada"),
    ROW(103, 7, VALUED, FOCUS, 0, 10, 70, 200, 90, "Pin", "\xE2\x80\xA2\xE2\x80\xA2"),
    ROW(104, 8, CHECKABLE, ACTIVATE | FOCUS, 0, 10, 100, 60, 120, "On", ""),
    ROW(105, 1, 0, 0, 1, 10, 130, 200, 150, "Group", ""),
    ROW((7ull << 32) | 106, 2, VALUED, 0, 0, 10, 130, 200, 150, "Gr\xC3\xBC\xC3\x9F \xF0\x9F\x99\x82", "Gr\xC3\xBC\xC3\x9F \xF0\x9F\x99\x82"),
    ROW(107, 2, HIDDEN, 0, 0, 10, 10, 60, 30, "Hidden", ""),
    ROW(108, 17, EXPANDABLE, ACTIVATE, 0, 10, 160, 60, 180, "More", ""),
    ROW(109, 9, CHECKABLE, ACTIVATE, 0, 70, 160, 120, 180, "Radio", ""),
    ROW(110, 4, DISABLED, ACTIVATE, 0, 130, 160, 180, 180, "Off", ""),
};

static void publish(void) { CHECK(lgtk_win_publish(++revision, rows, ROWS) == 0); }

/* Wait for a record of accessibility with this code. */
static int record(uint32_t code, uint64_t ms) {
    for (uint64_t end = lgtk_win_now() + ms * 1000000; ; ) {
        lgtk_win_event e;
        int found;
        uint64_t now = lgtk_win_now();
        CHECK(lgtk_win_next(&e, now < end ? end - now : 0, &found) == 0);
        if (!found) return 0;
        if (e.tag == 20) {
            CHECK(!e.x && !e.y && !e.size && !e.lines && !e.modifiers && !e.repeat);
            return e.code == code;
        }
    }
}

/* The next request is this one, or there is none if `kind` is 0. */
static void request(uint32_t kind, uint64_t handle, const char *text) {
    uint8_t *b;
    size_t n;
    CHECK(lgtk_win_request(&b, &n) == 0);
    if (!kind) {
        if (b) fprintf(stderr, "win-uia: a request of kind %u for %u that nobody expects\n", b[4], b[16]);
        CHECK(!b);
        return;
    }
    CHECK(b && n == 24 + (text ? 4 + strlen(text) : 0));
    CHECK(!memcmp(b, "LAA1", 4) && !memcmp(b + 4, &kind, 4) && !memcmp(b + 8, &revision, 8) && !memcmp(b + 16, &handle, 8));
    if (text) {
        uint32_t length = (uint32_t)strlen(text);
        CHECK(!memcmp(b + 24, &length, 4) && !memcmp(b + 28, text, length));
    }
    free(b);
}

/* What a client does with a control that can have the focus. */
static void pressed(uint32_t kind, uint64_t handle, const char *text) {
    request(FOCUS, handle, NULL);
    request(kind, handle, text);
}

/* ---- The reader's side ---- */

static IUIAutomationElement *named(const wchar_t *name) {
    VARIANT v = {.vt = VT_BSTR, .bstrVal = SysAllocString(name)};
    IUIAutomationCondition *c;
    IUIAutomationElement *e = NULL;
    OK(IUIAutomation_CreatePropertyCondition(uia, UIA_NamePropertyId, v, &c));
    OK(IUIAutomationElement_FindFirst(root, TreeScope_Descendants, c, &e));
    IUIAutomationCondition_Release(c);
    VariantClear(&v);
    return e;
}

static int type(IUIAutomationElement *e) {
    CONTROLTYPEID t = 0;
    OK(IUIAutomationElement_get_CurrentControlType(e, &t));
    return t;
}

static int is(HRESULT r, BSTR s, const wchar_t *want) {
    int same = r == S_OK && s && !wcscmp(s, want);
    SysFreeString(s);
    return same;
}

static void *pattern(IUIAutomationElement *e, PATTERNID id, REFIID iid) {
    void *p = NULL;
    HRESULT r = IUIAutomationElement_GetCurrentPatternAs(e, id, iid, &p);
    CHECK(r == S_OK || !p);
    return p;
}

/* Two listeners in one. Windows calls them on threads of its own. */
static HANDLE heard_focus, heard_toggle, heard_shape;
static volatile LONG toggled = -1;
static HRESULT STDMETHODCALLTYPE any_query(void *p, REFIID id, void **out) {
    *out = IsEqualIID(id, &IID_IUnknown) || IsEqualIID(id, &IID_IUIAutomationFocusChangedEventHandler) ||
        IsEqualIID(id, &IID_IUIAutomationPropertyChangedEventHandler) ||
        IsEqualIID(id, &IID_IUIAutomationStructureChangedEventHandler) ? p : NULL;
    return *out ? S_OK : E_NOINTERFACE;
}
static ULONG STDMETHODCALLTYPE any_ref(void *p) { (void)p; return 2; }
static HRESULT STDMETHODCALLTYPE on_focus(IUIAutomationFocusChangedEventHandler *p, IUIAutomationElement *e) {
    BSTR s = NULL;
    (void)p;
    if (is(IUIAutomationElement_get_CurrentName(e, &s), s, L"Go")) SetEvent(heard_focus);
    return S_OK;
}
static HRESULT STDMETHODCALLTYPE on_toggle(IUIAutomationPropertyChangedEventHandler *p, IUIAutomationElement *e,
                                           PROPERTYID id, VARIANT v) {
    (void)p, (void)e;
    if (id == UIA_ToggleToggleStatePropertyId && v.vt == VT_I4) { toggled = v.lVal; SetEvent(heard_toggle); }
    return S_OK;
}
static HRESULT STDMETHODCALLTYPE on_shape(IUIAutomationStructureChangedEventHandler *p, IUIAutomationElement *e,
                                          enum StructureChangeType t, SAFEARRAY *a) {
    (void)p, (void)e, (void)t, (void)a;
    SetEvent(heard_shape);
    return S_OK;
}
static IUIAutomationFocusChangedEventHandlerVtbl focus_table = {(void *)any_query, (void *)any_ref, (void *)any_ref, on_focus};
static IUIAutomationPropertyChangedEventHandlerVtbl toggle_table = {(void *)any_query, (void *)any_ref, (void *)any_ref, on_toggle};
static IUIAutomationStructureChangedEventHandlerVtbl shape_table = {(void *)any_query, (void *)any_ref, (void *)any_ref, on_shape};
static IUIAutomationFocusChangedEventHandler focus_handler = {&focus_table};
static IUIAutomationPropertyChangedEventHandler toggle_handler = {&toggle_table};
static IUIAutomationStructureChangedEventHandler shape_handler = {&shape_table};

static void reads(void) {
    BSTR s = NULL;
    BOOL b;
    IUIAutomationElement *e, *f;
    IUIAutomationTreeWalker *walk;
    OK(IUIAutomationElement_get_CurrentName(root, &s));
    CHECK(is(S_OK, s, L"Access"));
    CHECK(type(root) == UIA_WindowControlTypeId);
    /* The order of the tree. The views come beside what Windows adds for the title bar. */
    static const struct { const wchar_t *name; int type; } order[] = {
        {L"Go", UIA_ButtonControlTypeId}, {L"Name", UIA_EditControlTypeId}, {L"Pin", UIA_EditControlTypeId},
        {L"On", UIA_CheckBoxControlTypeId}, {L"Group", UIA_GroupControlTypeId}, {L"More", UIA_ButtonControlTypeId},
        {L"Radio", UIA_RadioButtonControlTypeId}, {L"Off", UIA_ButtonControlTypeId}};
    OK(IUIAutomation_get_ControlViewWalker(uia, &walk));
    CHECK((e = named(L"Go")));
    for (int i = 0; i < 8; ++i) {
        CHECK(e && type(e) == order[i].type);
        s = NULL;
        CHECK(is(IUIAutomationElement_get_CurrentName(e, &s), s, order[i].name));
        f = NULL;
        OK(IUIAutomationTreeWalker_GetNextSiblingElement(walk, e, &f));
        if (i) {
            IUIAutomationElement *back = NULL;
            OK(IUIAutomationTreeWalker_GetPreviousSiblingElement(walk, e, &back));
            s = NULL;
            CHECK(back && is(IUIAutomationElement_get_CurrentName(back, &s), s, order[i - 1].name));
            IUIAutomationElement_Release(back);
        }
        IUIAutomationElement_Release(e);
        e = f;
    }
    if (e) IUIAutomationElement_Release(e);
    /* A child, with a handle of more than 32 bits, and its parent. */
    CHECK((e = named(L"Gr\u00FC\u00DF \U0001F642")) && type(e) == UIA_TextControlTypeId);
    CHECK(!pattern(e, UIA_ValuePatternId, &IID_IUIAutomationValuePattern)); /* The name says it. */
    OK(IUIAutomationTreeWalker_GetParentElement(walk, e, &f));
    CHECK(f && type(f) == UIA_GroupControlTypeId);
    IUIAutomationElement_Release(e);
    IUIAutomationElement_Release(f);
    IUIAutomationTreeWalker_Release(walk);
    CHECK(!named(L"Hidden"));
    /* States. */
    CHECK((e = named(L"Off")));
    OK(IUIAutomationElement_get_CurrentIsEnabled(e, &b));
    CHECK(!b);
    IUIAutomationElement_Release(e);
    CHECK((e = named(L"Go")));
    OK(IUIAutomationElement_get_CurrentIsEnabled(e, &b));
    CHECK(b);
    OK(IUIAutomationElement_get_CurrentIsKeyboardFocusable(e, &b));
    CHECK(b);
    /* The place, and what is there. */
    RECT r;
    POINT o = {0, 0};
    int dpi = (int)GetDpiForWindow(window);
    ClientToScreen(window, &o);
    OK(IUIAutomationElement_get_CurrentBoundingRectangle(e, &r));
    CHECK(r.left == o.x + 10 * dpi / 96 && r.top == o.y + 10 * dpi / 96);
    CHECK(r.right == o.x + (60 * dpi + 95) / 96 && r.bottom == o.y + (30 * dpi + 95) / 96);
    IUIAutomationElement_Release(e);
    /* The secret: a password field, with the dots that the tree has, and it cannot be set. */
    CHECK((e = named(L"Pin")));
    OK(IUIAutomationElement_get_CurrentIsPassword(e, &b));
    CHECK(b);
    IUIAutomationValuePattern *v = pattern(e, UIA_ValuePatternId, &IID_IUIAutomationValuePattern);
    CHECK(v);
    OK(IUIAutomationValuePattern_get_CurrentIsReadOnly(v, &b));
    CHECK(b);
    s = SysAllocString(L"9");
    CHECK(FAILED(IUIAutomationValuePattern_SetValue(v, s)));
    SysFreeString(s);
    IUIAutomationValuePattern_Release(v);
    IUIAutomationElement_Release(e);
    CHECK(!record(2, 50));
    request(0, 0, NULL);
}

static void acts(void) {
    BSTR s = NULL;
    IUIAutomationElement *e;
    CHECK((e = named(L"Go")));
    IUIAutomationInvokePattern *i = pattern(e, UIA_InvokePatternId, &IID_IUIAutomationInvokePattern);
    CHECK(i && !pattern(e, UIA_TogglePatternId, &IID_IUIAutomationTogglePattern));
    CHECK(!pattern(e, UIA_ValuePatternId, &IID_IUIAutomationValuePattern));
    /* Windows moves the focus to a control before it presses it. All that before the loop looks is one
       record, and the requests are in order. */
    OK(IUIAutomationInvokePattern_Invoke(i));
    OK(IUIAutomationElement_SetFocus(e));
    CHECK(record(2, 2000) && !record(2, 50));
    pressed(ACTIVATE, 101, NULL);
    request(FOCUS, 101, NULL);
    request(0, 0, NULL);
    IUIAutomationInvokePattern_Release(i);
    IUIAutomationElement_Release(e);

    CHECK((e = named(L"Name")));
    IUIAutomationValuePattern *v = pattern(e, UIA_ValuePatternId, &IID_IUIAutomationValuePattern);
    CHECK(v && is(IUIAutomationValuePattern_get_CurrentValue(v, &s), s, L"Ada"));
    s = SysAllocString(L"J\u00FCrgen \U0001F642");
    OK(IUIAutomationValuePattern_SetValue(v, s));
    SysFreeString(s);
    CHECK(record(2, 2000));
    pressed(SET_VALUE, 102, "J\xC3\xBCrgen \xF0\x9F\x99\x82");
    s = SysAllocString(L"");
    OK(IUIAutomationValuePattern_SetValue(v, s));
    SysFreeString(s);
    pressed(SET_VALUE, 102, "");
    s = SysAllocString(L"\xD800"); /* Half a character is no text. */
    CHECK(FAILED(IUIAutomationValuePattern_SetValue(v, s)));
    SysFreeString(s);
    request(FOCUS, 102, NULL);
    request(0, 0, NULL);
    IUIAutomationValuePattern_Release(v);
    IUIAutomationElement_Release(e);

    CHECK((e = named(L"On")));
    IUIAutomationTogglePattern *t = pattern(e, UIA_TogglePatternId, &IID_IUIAutomationTogglePattern);
    enum ToggleState state;
    CHECK(t && !pattern(e, UIA_InvokePatternId, &IID_IUIAutomationInvokePattern));
    OK(IUIAutomationTogglePattern_get_CurrentToggleState(t, &state));
    CHECK(state == ToggleState_Off);
    OK(IUIAutomationTogglePattern_Toggle(t));
    pressed(ACTIVATE, 104, NULL);
    rows[ON].fields.flags |= CHECKED;
    publish();
    OK(IUIAutomationTogglePattern_get_CurrentToggleState(t, &state)); /* The same element, the new state. */
    CHECK(state == ToggleState_On);
    IUIAutomationTogglePattern_Release(t);
    IUIAutomationElement_Release(e);

    CHECK((e = named(L"More")));
    IUIAutomationExpandCollapsePattern *x = pattern(e, UIA_ExpandCollapsePatternId, &IID_IUIAutomationExpandCollapsePattern);
    enum ExpandCollapseState open;
    CHECK(x);
    OK(IUIAutomationExpandCollapsePattern_get_CurrentExpandCollapseState(x, &open));
    CHECK(open == ExpandCollapseState_Collapsed);
    OK(IUIAutomationExpandCollapsePattern_Collapse(x)); /* It is. */
    request(0, 0, NULL);
    OK(IUIAutomationExpandCollapsePattern_Expand(x));
    request(ACTIVATE, 108, NULL);
    IUIAutomationExpandCollapsePattern_Release(x);
    IUIAutomationElement_Release(e);

    CHECK((e = named(L"Radio")));
    IUIAutomationSelectionItemPattern *c = pattern(e, UIA_SelectionItemPatternId, &IID_IUIAutomationSelectionItemPattern);
    BOOL b;
    CHECK(c && !pattern(e, UIA_TogglePatternId, &IID_IUIAutomationTogglePattern));
    OK(IUIAutomationSelectionItemPattern_get_CurrentIsSelected(c, &b));
    CHECK(!b);
    OK(IUIAutomationSelectionItemPattern_Select(c));
    request(ACTIVATE, 109, NULL);
    IUIAutomationSelectionItemPattern_Release(c);
    IUIAutomationElement_Release(e);

    CHECK((e = named(L"Off")));
    i = pattern(e, UIA_InvokePatternId, &IID_IUIAutomationInvokePattern);
    CHECK(i && IUIAutomationInvokePattern_Invoke(i) == off);
    IUIAutomationInvokePattern_Release(i);
    IUIAutomationElement_Release(e);
    request(0, 0, NULL);
    while (record(2, 0)) { }
}

/* A flood ends in refusals. The window goes on and the loop still gets the first ones. */
static void floods(void) {
    IUIAutomationElement *e = named(L"Go");
    IUIAutomationInvokePattern *i = pattern(e, UIA_InvokePatternId, &IID_IUIAutomationInvokePattern);
    int taken = 0;
    for (int k = 0; k < 300; ++k) taken += IUIAutomationInvokePattern_Invoke(i) == S_OK;
    CHECK(taken == 128); /* 256 requests, for each press one for the focus. */
    CHECK(record(2, 2000) && !record(2, 0));
    for (int k = 0; k < 128; ++k) pressed(ACTIVATE, 101, NULL);
    request(0, 0, NULL);
    OK(IUIAutomationInvokePattern_Invoke(i)); /* The refusals have not hurt the element. */
    CHECK(record(2, 2000));
    pressed(ACTIVATE, 101, NULL);
    IUIAutomationInvokePattern_Release(i);
    IUIAutomationElement_Release(e);
}

static void listens(void) {
    PROPERTYID which[1] = {UIA_ToggleToggleStatePropertyId};
    OK(IUIAutomation_AddFocusChangedEventHandler(uia, NULL, &focus_handler));
    OK(IUIAutomation_AddPropertyChangedEventHandlerNativeArray(uia, root, TreeScope_Subtree, NULL, &toggle_handler, which, 1));
    OK(IUIAutomation_AddStructureChangedEventHandler(uia, root, TreeScope_Subtree, NULL, &shape_handler));
    rows[ON].fields.flags &= ~(uint32_t)CHECKED;
    publish();
    CHECK(WaitForSingleObject(heard_toggle, 5000) == WAIT_OBJECT_0 && toggled == ToggleState_Off);
    rows[NAME].fields.flags &= ~(uint32_t)FOCUSED;
    rows[GO].fields.flags |= FOCUSED;
    publish();
    CHECK(WaitForSingleObject(heard_focus, 5000) == WAIT_OBJECT_0);
    CHECK(WaitForSingleObject(heard_shape, 0) == WAIT_TIMEOUT); /* The same views so far. */
    rows[DEAD_BUTTON].fields.handle = 111;
    publish();
    CHECK(WaitForSingleObject(heard_shape, 5000) == WAIT_OBJECT_0);
    OK(IUIAutomation_RemoveAllEventHandlers(uia));
}

/* A view that is gone says so. An element that stays works on. */
static void leaves(void) {
    IUIAutomationElement *old = named(L"Off"), *go = named(L"Go");
    BSTR s = NULL;
    CHECK(old && go);
    rows[DEAD_BUTTON].fields.handle = 112;
    rows[GO].label = "Went";
    publish();
    CHECK(IUIAutomationElement_get_CurrentName(old, &s) == gone);
    CHECK(is(IUIAutomationElement_get_CurrentName(go, &s), s, L"Went"));
    /* The empty tree leaves the window. */
    CHECK(lgtk_win_publish(++revision, NULL, 0) == 0);
    CHECK(IUIAutomationElement_get_CurrentName(go, &s) == gone);
    CHECK(!named(L"Went"));
    CHECK(is(IUIAutomationElement_get_CurrentName(root, &s), s, L"Access"));
    publish();
    CHECK(is(IUIAutomationElement_get_CurrentName(go, &s), s, L"Went"));
    IUIAutomationElement_Release(old);
    IUIAutomationElement_Release(go);
}

/* Wrong trees change nothing. */
static void refuses(void) {
    lgtk_uia_row bad[ROWS];
#define BAD(change) do { memcpy(bad, rows, sizeof(rows)); change; \
    CHECK(lgtk_win_publish(revision + 1, bad, ROWS) != 0); } while (0)
    BAD(bad[0].fields.children = 8);
    BAD(bad[0].fields.children = 10);
    BAD(bad[GROUP].fields.children = 0xFFFFFFFF);
    BAD(bad[0].fields.children = 0);
    BAD(bad[GO].fields.handle = 0);
    BAD(bad[GO].fields.handle = bad[NAME].fields.handle);
    BAD(bad[GO].label = "\xFF");
    BAD(bad[NAME].value = "\xC3");
    CHECK(lgtk_win_publish(revision, rows, ROWS) != 0 && lgtk_win_publish(0, rows, ROWS) != 0);
    CHECK(lgtk_win_publish(revision + 1, NULL, 1) != 0);
    IUIAutomationElement *e = named(L"Went");
    CHECK(e);
    IUIAutomationElement_Release(e);
}

static void never(void) { CHECK(!"asked without a window"); }
static int no_request(const uint8_t *b, size_t n) { (void)b, (void)n; CHECK(!"a request without a window"); return 0; }

/* The provider alone, without a window: trees are checked and kept, and nobody is answered or told. */
static void alone(void) {
    int done = 1;
    lgtk_uia_start(NULL, never, no_request);
    CHECK(lgtk_uia_answer(0, UiaRootObjectId, &done) == 0 && !done);
    CHECK(lgtk_uia_replace(1, rows, ROWS) == 0);
    CHECK(lgtk_uia_replace(1, rows, ROWS) != 0); /* The same number. */
    CHECK(lgtk_uia_replace(2, rows, ROWS - 1) != 0); /* A child is missing. */
    lgtk_uia_news();
    CHECK(lgtk_uia_replace(2, NULL, 0) == 0);
    lgtk_uia_end();
    CHECK(lgtk_uia_replace(1, rows, ROWS) == 0); /* All is forgotten, the number too. */
    lgtk_uia_end();
}

static void begin(void) {
    lgtk_win_event e;
    int found;
    CHECK(lgtk_win_open(320, 240, "Access", 6) == 0);
    CHECK((window = FindWindowW(L"LeanGtkWindow", L"Access")));
    do {
        CHECK(lgtk_win_next(&e, 100000000, &found) == 0);
        CHECK(!found || e.tag != 20 || e.code == 1);
    } while (found);
}

int main(void) {
    uint8_t *none;
    size_t length;
    heard_focus = CreateEventW(NULL, FALSE, FALSE, NULL);
    heard_toggle = CreateEventW(NULL, FALSE, FALSE, NULL);
    heard_shape = CreateEventW(NULL, FALSE, FALSE, NULL);
    SetThreadDpiAwarenessContext(DPI_AWARENESS_CONTEXT_PER_MONITOR_AWARE_V2);
    alone();
    CHECK(lgtk_win_publish(1, NULL, 0) != 0 && lgtk_win_request(&none, &length) != 0);
    OK(CoInitializeEx(NULL, COINIT_MULTITHREADED));
    OK(CoCreateInstance(&CLSID_CUIAutomation, NULL, CLSCTX_INPROC_SERVER, &IID_IUIAutomation, (void **)&uia));

    CHECK(lgtk_win_open(320, 240, "Access", 6) == 0);
    CHECK((window = FindWindowW(L"LeanGtkWindow", L"Access")));
    OK(IUIAutomation_ElementFromHandle(uia, window, &root));
    /* Before there is a tree. Some program of the user may have asked first. */
    CHECK(!named(L"Go"));
    CHECK(record(1, 5000));
    publish();
    reads();
    acts();
    floods();
    listens();
    leaves();
    refuses();
    /* A request that nobody fetched, and elements that outlive the window. */
    IUIAutomationElement *late = named(L"On");
    BSTR s = NULL;
    OK(IUIAutomationElement_SetFocus(late));
    CHECK(lgtk_win_close() == 0);
    CHECK(FAILED(IUIAutomationElement_get_CurrentName(late, &s)));
    CHECK(FAILED(IUIAutomationElement_SetFocus(late)));
    IUIAutomationElement_Release(late);
    IUIAutomationElement_Release(root);
    /* The next window starts anew: its own question, and numbers from one. */
    begin();
    OK(IUIAutomation_ElementFromHandle(uia, window, &root));
    revision = 0;
    publish();
    request(0, 0, NULL);
    late = named(L"Went");
    CHECK(late);
    IUIAutomationElement_Release(late);
    IUIAutomationElement_Release(root);
    CHECK(lgtk_win_close() == 0);
    IUIAutomation_Release(uia);
    CoUninitialize();
    printf("win-uia: ok, %d checks\n", checks);
    return 0;
}
