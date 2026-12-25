/* See lgtk_uia.h. An element that a program holds is only a handle. Every call looks it up in the
   tree of now, so an element of a view that is gone says so, and one that is still there is current. */
#ifndef LGTK_WIN_NONE
#define INITGUID
#define COBJMACROS
#define UNICODE
#define WIN32_LEAN_AND_MEAN
#include <windows.h>
#include <ole2.h>
#include <uiautomationcore.h>
#include <uiautomationclient.h>
#include <uiautomationcoreapi.h>
#include <stdlib.h>
#include <string.h>
#include "lgtk_uia.h"

enum { NONE = -1, HIDDEN = 1, DISABLED = 2, FOCUSED = 4, CHECKABLE = 8, CHECKED = 16, EXPANDABLE = 32,
       EXPANDED = 64, VALUED = 128 };
enum { ACTIVATE = 1, FOCUS = 2, SET_VALUE = 4 };
enum { TEXT_FIELD = 6, SECURE_FIELD = 7, RADIO = 9, LIST_ITEM = 16, TAB = 18, ROLES = 27 };
enum { NEW_NAME = 1, NEW_VALUE = 2, NEW_CHECK = 4, NEW_EXPANSION = 8 };
#define GONE ((HRESULT)UIA_E_ELEMENTNOTAVAILABLE)
#define OFF ((HRESULT)UIA_E_ELEMENTNOTENABLED)
#define REFUSED ((HRESULT)UIA_E_INVALIDOPERATION)

typedef struct {
    lgtk_uia_fields f;
    WCHAR *label, *value;
    int parent, first, last, previous, next;
    unsigned news;
} node;

typedef struct { uint64_t handle; int index; } entry;

static struct {
    HWND window;
    void (*asked)(void);
    int (*request)(const uint8_t *, size_t);
    int told; /* `asked` was called. */
    uint64_t revision;
    node *nodes;
    entry *sorted;
    int count;
    int shape, focus; /* Not told yet. */
} tree;

/* Lean's linker has no import libraries for these two. */
static struct {
    LRESULT (WINAPI *answer)(HWND, WPARAM, LPARAM, IRawElementProviderSimple *);
    HRESULT (WINAPI *host)(HWND, IRawElementProviderSimple **);
    HRESULT (WINAPI *raise)(IRawElementProviderSimple *, EVENTID);
    HRESULT (WINAPI *changed)(IRawElementProviderSimple *, PROPERTYID, VARIANT, VARIANT);
    HRESULT (WINAPI *structure)(IRawElementProviderSimple *, enum StructureChangeType, int *, int);
    BOOL (WINAPI *listening)(void);
    BSTR (WINAPI *string)(const OLECHAR *);
    SAFEARRAY *(WINAPI *vector)(VARTYPE, LONG, ULONG);
    HRESULT (WINAPI *put)(SAFEARRAY *, LONG *, void *);
    int found;
} api;

static void find_api(void) {
    HMODULE core = LoadLibraryExW(L"UIAutomationCore.dll", NULL, LOAD_LIBRARY_SEARCH_SYSTEM32);
    HMODULE ole = LoadLibraryExW(L"oleaut32.dll", NULL, LOAD_LIBRARY_SEARCH_SYSTEM32);
    if (api.found || !core || !ole) return;
    api.answer = (void *)GetProcAddress(core, "UiaReturnRawElementProvider");
    api.host = (void *)GetProcAddress(core, "UiaHostProviderFromHwnd");
    api.raise = (void *)GetProcAddress(core, "UiaRaiseAutomationEvent");
    api.changed = (void *)GetProcAddress(core, "UiaRaiseAutomationPropertyChangedEvent");
    api.structure = (void *)GetProcAddress(core, "UiaRaiseStructureChangedEvent");
    api.listening = (void *)GetProcAddress(core, "UiaClientsAreListening");
    api.string = (void *)GetProcAddress(ole, "SysAllocString");
    api.vector = (void *)GetProcAddress(ole, "SafeArrayCreateVector");
    api.put = (void *)GetProcAddress(ole, "SafeArrayPutElement");
    api.found = api.answer && api.host && api.raise && api.changed && api.structure && api.listening &&
        api.string && api.vector && api.put;
}

/* ---- The tree --------------------------------------------------------------------------- */

static int by_handle(const void *a, const void *b) {
    uint64_t x = ((const entry *)a)->handle, y = ((const entry *)b)->handle;
    return (x > y) - (x < y);
}

static int find(const entry *sorted, int count, uint64_t handle) {
    entry key = {handle, 0};
    const entry *e = count ? bsearch(&key, sorted, (size_t)count, sizeof(key), by_handle) : NULL;
    return e ? e->index : NONE;
}

/* Handle 0 is the window itself, which has the first row. */
static node *at(uint64_t handle) {
    int i = handle ? find(tree.sorted, tree.count, handle) : tree.count ? 0 : NONE;
    return i < 0 ? NULL : &tree.nodes[i];
}

static void drop(node *nodes, entry *sorted, int count) {
    for (int i = 0; i < count; ++i) {
        free(nodes[i].label);
        free(nodes[i].value);
    }
    free(nodes);
    free(sorted);
}

static WCHAR *wide(const char *text) {
    int n = MultiByteToWideChar(CP_UTF8, MB_ERR_INVALID_CHARS, text, -1, NULL, 0);
    WCHAR *out = n > 0 ? malloc((size_t)n * sizeof(WCHAR)) : NULL;
    if (out) MultiByteToWideChar(CP_UTF8, 0, text, -1, out, n);
    return out;
}

/* Link the rows, whose counts of children say where each branch ends. */
static int link_rows(node *nodes, int count) {
    int open = NONE; /* The branch that still gets children. `last` counts them down first. */
    for (int i = 0; i < count; ++i) {
        node *n = &nodes[i];
        n->parent = open;
        n->first = n->last = n->previous = n->next = NONE;
        if (i && open == NONE) return 0;
        if (n->f.children > (uint32_t)(count - i - 1)) return 0;
        if (open != NONE) {
            node *p = &nodes[open];
            if (p->first == NONE) p->first = i;
            else { n->previous = p->last; nodes[p->last].next = i; }
            p->last = i;
            --p->f.children;
        }
        open = i;
        while (open != NONE && !nodes[open].f.children) open = nodes[open].parent;
    }
    return open == NONE;
}

static int same(const WCHAR *a, const WCHAR *b) { return a == b || (a && b && !wcscmp(a, b)); }

int lgtk_uia_replace(uint64_t revision, const lgtk_uia_row *rows, size_t count) {
    if (revision <= tree.revision || (count && !rows) || count > 1u << 24) return ERROR_INVALID_PARAMETER;
    int n = (int)count, bad = 0;
    node *nodes = n ? calloc(count, sizeof(*nodes)) : NULL;
    entry *sorted = n ? calloc(count, sizeof(*sorted)) : NULL;
    if (n && (!nodes || !sorted)) bad = ERROR_NOT_ENOUGH_MEMORY;
    for (int i = 0; i < n && !bad; ++i) {
        nodes[i].f = rows[i].fields;
        nodes[i].label = wide(rows[i].label);
        nodes[i].value = nodes[i].f.flags & VALUED ? wide(rows[i].value) : NULL;
        if (!nodes[i].label || (nodes[i].f.flags & VALUED && !nodes[i].value)) bad = ERROR_NO_UNICODE_TRANSLATION;
        sorted[i] = (entry){rows[i].fields.handle, i};
        if (!sorted[i].handle) bad = ERROR_INVALID_PARAMETER;
    }
    if (!bad && !link_rows(nodes, n)) bad = ERROR_INVALID_PARAMETER;
    if (!bad && n) qsort(sorted, count, sizeof(*sorted), by_handle);
    for (int i = 1; i < n && !bad; ++i)
        if (sorted[i - 1].handle == sorted[i].handle) bad = ERROR_INVALID_PARAMETER;
    if (bad) {
        drop(nodes, sorted, nodes && sorted ? n : 0);
        return bad;
    }
    uint64_t before = 0, after = 0;
    int shape = n != tree.count;
    for (int i = 0; i < tree.count; ++i) if (tree.nodes[i].f.flags & FOCUSED) before = tree.nodes[i].f.handle;
    for (int i = 0; i < n; ++i) {
        node *now = &nodes[i];
        int j = find(tree.sorted, tree.count, now->f.handle);
        if (now->f.flags & FOCUSED) after = now->f.handle;
        if (!shape && (tree.nodes[i].f.handle != now->f.handle || tree.nodes[i].parent != now->parent)) shape = 1;
        if (j == NONE) continue;
        const node *old = &tree.nodes[j];
        now->news = old->news;
        if (!same(old->label, now->label)) now->news |= NEW_NAME;
        if (!same(old->value, now->value)) now->news |= NEW_VALUE;
        if ((old->f.flags ^ now->f.flags) & CHECKED) now->news |= NEW_CHECK;
        if ((old->f.flags ^ now->f.flags) & EXPANDED) now->news |= NEW_EXPANSION;
    }
    drop(tree.nodes, tree.sorted, tree.count);
    tree.nodes = nodes;
    tree.sorted = sorted;
    tree.count = n;
    tree.revision = revision;
    tree.shape |= shape;
    tree.focus |= after && after != before;
    return 0;
}

/* ---- Elements --------------------------------------------------------------------------- */

typedef struct {
    IRawElementProviderSimple simple;
    IRawElementProviderFragment fragment;
    IRawElementProviderFragmentRoot root;
    IInvokeProvider invoke;
    IValueProvider value;
    IToggleProvider toggle;
    IExpandCollapseProvider expand;
    ISelectionItemProvider selection;
    LONG refs;
    uint64_t handle;
} element;

static element *make(uint64_t handle);
#define FROM(field, p) ((element *)((char *)(p) - offsetof(element, field)))

static ULONG retain(element *e) { return (ULONG)InterlockedIncrement(&e->refs); }
static ULONG release(element *e) {
    LONG n = InterlockedDecrement(&e->refs);
    if (!n) free(e);
    return (ULONG)n;
}

static int has_toggle(const node *n) {
    return (n->f.flags & CHECKABLE) && n->f.role != RADIO && n->f.role != TAB && n->f.role != LIST_ITEM;
}
static int has_selection(const node *n) {
    return n->f.role == RADIO || n->f.role == TAB || (n->f.role == LIST_ITEM && (n->f.flags & CHECKABLE));
}
/* Plain text has its text as the name and the value. Said once is enough. */
static int has_value(const node *n) {
    return ((n->f.flags & VALUED) && wcscmp(n->value, n->label)) || (n->f.mask & SET_VALUE) || n->f.role == TEXT_FIELD || n->f.role == SECURE_FIELD;
}
static int has_invoke(const node *n) {
    return (n->f.mask & ACTIVATE) && !has_toggle(n) && !has_selection(n) && !(n->f.flags & EXPANDABLE);
}

static HRESULT query(element *e, REFIID id, void **out) {
    if (!out) return E_POINTER;
    *out = NULL;
    if (IsEqualIID(id, &IID_IUnknown) || IsEqualIID(id, &IID_IRawElementProviderSimple)) *out = &e->simple;
    else if (IsEqualIID(id, &IID_IRawElementProviderFragment)) *out = &e->fragment;
    else if (IsEqualIID(id, &IID_IRawElementProviderFragmentRoot) && !e->handle) *out = &e->root;
    else if (IsEqualIID(id, &IID_IInvokeProvider)) *out = &e->invoke;
    else if (IsEqualIID(id, &IID_IValueProvider)) *out = &e->value;
    else if (IsEqualIID(id, &IID_IToggleProvider)) *out = &e->toggle;
    else if (IsEqualIID(id, &IID_IExpandCollapseProvider)) *out = &e->expand;
    else if (IsEqualIID(id, &IID_ISelectionItemProvider)) *out = &e->selection;
    else return E_NOINTERFACE;
    retain(e);
    return S_OK;
}

/* An action for the loop. It answers later, with a new tree. */
static HRESULT act(element *e, uint32_t bit, const WCHAR *text) {
    const node *n = at(e->handle);
    if (!n || !tree.request) return GONE;
    if (n->f.flags & (DISABLED | HIDDEN)) return OFF;
    if (!(n->f.mask & bit)) return REFUSED;
    struct { uint32_t magic, kind; uint64_t revision, handle; } head = {0x3141414C, bit, tree.revision, n->f.handle};
    _Static_assert(sizeof(head) == 24, "LAA1 header");
    size_t size = sizeof(head);
    int length = 0;
    if (text) {
        length = WideCharToMultiByte(CP_UTF8, WC_ERR_INVALID_CHARS, text, -1, NULL, 0, NULL, NULL);
        if (length <= 0) return E_INVALIDARG;
        size += 4 + (size_t)length - 1;
    }
    uint8_t *bytes = malloc(size + 1);
    if (!bytes) return E_OUTOFMEMORY;
    memcpy(bytes, &head, sizeof(head));
    if (text) {
        uint32_t count = (uint32_t)length - 1;
        memcpy(bytes + 24, &count, 4);
        WideCharToMultiByte(CP_UTF8, 0, text, -1, (char *)bytes + 28, length, NULL, NULL);
    }
    int taken = tree.request(bytes, size);
    free(bytes);
    /* Not E_OUTOFMEMORY: after that Windows takes the element for dead and never asks it again. */
    return taken ? S_OK : REFUSED;
}

#define UNKNOWN(Interface, field) \
    static HRESULT STDMETHODCALLTYPE field##_query(Interface *p, REFIID id, void **out) { return query(FROM(field, p), id, out); } \
    static ULONG STDMETHODCALLTYPE field##_retain(Interface *p) { return retain(FROM(field, p)); } \
    static ULONG STDMETHODCALLTYPE field##_release(Interface *p) { return release(FROM(field, p)); }

/* IRawElementProviderSimple */
UNKNOWN(IRawElementProviderSimple, simple)

static HRESULT STDMETHODCALLTYPE simple_options(IRawElementProviderSimple *p, enum ProviderOptions *out) {
    (void)p;
    *out = ProviderOptions_ServerSideProvider | ProviderOptions_UseComThreading;
    return S_OK;
}

static HRESULT STDMETHODCALLTYPE simple_pattern(IRawElementProviderSimple *p, PATTERNID id, IUnknown **out) {
    element *e = FROM(simple, p);
    const node *n = at(e->handle);
    *out = NULL;
    if (!n) return e->handle ? GONE : S_OK;
    if (id == UIA_InvokePatternId && has_invoke(n)) *out = (IUnknown *)&e->invoke;
    else if (id == UIA_ValuePatternId && has_value(n)) *out = (IUnknown *)&e->value;
    else if (id == UIA_TogglePatternId && has_toggle(n)) *out = (IUnknown *)&e->toggle;
    else if (id == UIA_ExpandCollapsePatternId && (n->f.flags & EXPANDABLE)) *out = (IUnknown *)&e->expand;
    else if (id == UIA_SelectionItemPatternId && has_selection(n)) *out = (IUnknown *)&e->selection;
    if (*out) retain(e);
    return S_OK;
}

static LONG control_type(uint32_t role) {
    static const LONG types[ROLES] = {
        UIA_CustomControlTypeId, UIA_GroupControlTypeId, UIA_TextControlTypeId, UIA_ImageControlTypeId,
        UIA_ButtonControlTypeId, UIA_HyperlinkControlTypeId, UIA_EditControlTypeId, UIA_EditControlTypeId,
        UIA_CheckBoxControlTypeId, UIA_RadioButtonControlTypeId, UIA_ButtonControlTypeId,
        UIA_SliderControlTypeId, UIA_ProgressBarControlTypeId, UIA_SeparatorControlTypeId,
        UIA_PaneControlTypeId, UIA_ListControlTypeId, UIA_ListItemControlTypeId, UIA_ButtonControlTypeId,
        UIA_TabItemControlTypeId, UIA_TabControlTypeId, UIA_MenuControlTypeId, UIA_MenuItemControlTypeId,
        UIA_ComboBoxControlTypeId, UIA_SpinnerControlTypeId, UIA_ToolBarControlTypeId, UIA_TextControlTypeId,
        UIA_PaneControlTypeId};
    return types[role < ROLES ? role : 0];
}

static void set_bool(VARIANT *v, int b) { v->vt = VT_BOOL; v->boolVal = b ? VARIANT_TRUE : VARIANT_FALSE; }
static HRESULT set_text(VARIANT *v, const WCHAR *text) {
    BSTR s = api.string(text ? text : L"");
    if (!s) return E_OUTOFMEMORY;
    v->vt = VT_BSTR;
    v->bstrVal = s;
    return S_OK;
}

/* An empty answer lets Windows give its own. For the window that is the title and the type. */
static HRESULT STDMETHODCALLTYPE simple_property(IRawElementProviderSimple *p, PROPERTYID id, VARIANT *out) {
    element *e = FROM(simple, p);
    const node *n = at(e->handle);
    memset(out, 0, sizeof(*out));
    out->vt = VT_EMPTY;
    if (!e->handle) return S_OK;
    if (!n) return GONE;
    switch (id) {
    case UIA_ControlTypePropertyId: out->vt = VT_I4; out->lVal = control_type(n->f.role); break;
    case UIA_NamePropertyId: return set_text(out, n->label);
    case UIA_IsEnabledPropertyId: set_bool(out, !(n->f.flags & DISABLED)); break;
    case UIA_IsKeyboardFocusablePropertyId: set_bool(out, n->f.mask & FOCUS); break;
    case UIA_HasKeyboardFocusPropertyId:
        set_bool(out, (n->f.flags & FOCUSED) && GetFocus() == tree.window); break;
    case UIA_IsPasswordPropertyId: set_bool(out, n->f.role == SECURE_FIELD); break;
    case UIA_IsControlElementPropertyId:
    case UIA_IsContentElementPropertyId: set_bool(out, !(n->f.flags & HIDDEN)); break;
    case UIA_IsOffscreenPropertyId:
        set_bool(out, (n->f.flags & HIDDEN) || n->f.visible[0] >= n->f.visible[2] || n->f.visible[1] >= n->f.visible[3]);
        break;
    default: break;
    }
    return S_OK;
}

static HRESULT STDMETHODCALLTYPE simple_host(IRawElementProviderSimple *p, IRawElementProviderSimple **out) {
    *out = NULL;
    if (FROM(simple, p)->handle) return S_OK;
    return tree.window ? api.host(tree.window, out) : GONE;
}

static IRawElementProviderSimpleVtbl simple_table = {
    simple_query, simple_retain, simple_release, simple_options, simple_pattern, simple_property, simple_host};

/* IRawElementProviderFragment */
UNKNOWN(IRawElementProviderFragment, fragment)

static HRESULT give(uint64_t handle, IRawElementProviderFragment **out) {
    element *e = make(handle);
    *out = e ? &e->fragment : NULL;
    return e ? S_OK : E_OUTOFMEMORY;
}

/* Hidden views and what is in them are passed over. */
static int shown(int i, int back) {
    while (i != NONE && (tree.nodes[i].f.flags & HIDDEN)) i = back ? tree.nodes[i].previous : tree.nodes[i].next;
    return i;
}

static HRESULT STDMETHODCALLTYPE fragment_navigate(IRawElementProviderFragment *p, enum NavigateDirection way,
                                                   IRawElementProviderFragment **out) {
    element *e = FROM(fragment, p);
    const node *n = at(e->handle);
    int i = NONE;
    *out = NULL;
    if (!n) return e->handle ? GONE : S_OK;
    switch (way) {
    case NavigateDirection_FirstChild: i = shown(n->first, 0); break;
    case NavigateDirection_LastChild: i = shown(n->last, 1); break;
    case NavigateDirection_Parent: if (e->handle) i = n->parent; break;
    case NavigateDirection_NextSibling: if (e->handle) i = shown(n->next, 0); break;
    case NavigateDirection_PreviousSibling: if (e->handle) i = shown(n->previous, 1); break;
    }
    return i == NONE ? S_OK : give(i ? tree.nodes[i].f.handle : 0, out);
}

static HRESULT STDMETHODCALLTYPE fragment_id(IRawElementProviderFragment *p, SAFEARRAY **out) {
    uint64_t h = FROM(fragment, p)->handle;
    int parts[3] = {UiaAppendRuntimeId, (int)(uint32_t)h, (int)(uint32_t)(h >> 32)};
    *out = NULL;
    if (!h) return S_OK; /* Windows has one for the window. */
    SAFEARRAY *a = api.vector(VT_I4, 0, 3);
    if (!a) return E_OUTOFMEMORY;
    for (LONG i = 0; i < 3; ++i) api.put(a, &i, &parts[i]);
    *out = a;
    return S_OK;
}

/* Screen pixels, rounded outwards. */
static void place(const int32_t *b, RECT *r) {
    int64_t dpi = GetDpiForWindow(tree.window), unit = 96 * 64;
    POINT o = {0, 0};
    ClientToScreen(tree.window, &o);
    int64_t v[4] = {b[0] * dpi, b[1] * dpi, b[2] * dpi + unit - 1, b[3] * dpi + unit - 1};
    for (int i = 0; i < 4; ++i) v[i] = v[i] >= 0 ? v[i] / unit : -((-v[i] + unit - 1) / unit);
    r->left = o.x + (LONG)v[0];
    r->top = o.y + (LONG)v[1];
    r->right = o.x + (LONG)v[2];
    r->bottom = o.y + (LONG)v[3];
}

static HRESULT STDMETHODCALLTYPE fragment_bounds(IRawElementProviderFragment *p, struct UiaRect *out) {
    element *e = FROM(fragment, p);
    const node *n = at(e->handle);
    RECT r;
    memset(out, 0, sizeof(*out));
    if (!e->handle) return S_OK;
    if (!n) return GONE;
    place(n->f.bounds, &r);
    out->left = r.left;
    out->top = r.top;
    out->width = r.right - r.left;
    out->height = r.bottom - r.top;
    return S_OK;
}

static HRESULT STDMETHODCALLTYPE fragment_embedded(IRawElementProviderFragment *p, SAFEARRAY **out) {
    (void)p;
    *out = NULL;
    return S_OK;
}

static HRESULT STDMETHODCALLTYPE fragment_focus(IRawElementProviderFragment *p) {
    element *e = FROM(fragment, p);
    return e->handle ? act(e, FOCUS, NULL) : S_OK;
}

static HRESULT STDMETHODCALLTYPE fragment_root(IRawElementProviderFragment *p, IRawElementProviderFragmentRoot **out) {
    element *e = make(0);
    (void)p;
    *out = e ? &e->root : NULL;
    return e ? S_OK : E_OUTOFMEMORY;
}

static IRawElementProviderFragmentVtbl fragment_table = {
    fragment_query, fragment_retain, fragment_release, fragment_navigate, fragment_id, fragment_bounds,
    fragment_embedded, fragment_focus, fragment_root};

/* IRawElementProviderFragmentRoot */
UNKNOWN(IRawElementProviderFragmentRoot, root)

static int hidden_inside(int i) {
    for (; i != NONE; i = tree.nodes[i].parent) if (tree.nodes[i].f.flags & HIDDEN) return 1;
    return 0;
}

static HRESULT STDMETHODCALLTYPE root_point(IRawElementProviderFragmentRoot *p, double x, double y,
                                            IRawElementProviderFragment **out) {
    (void)p;
    for (int i = tree.count - 1; i > 0; --i) { /* What is drawn last is in front. */
        RECT r;
        place(tree.nodes[i].f.visible, &r);
        if (x >= r.left && x < r.right && y >= r.top && y < r.bottom && !hidden_inside(i))
            return give(tree.nodes[i].f.handle, out);
    }
    return give(0, out);
}

static HRESULT STDMETHODCALLTYPE root_focus(IRawElementProviderFragmentRoot *p, IRawElementProviderFragment **out) {
    (void)p;
    *out = NULL;
    for (int i = 1; i < tree.count; ++i)
        if (tree.nodes[i].f.flags & FOCUSED) return give(tree.nodes[i].f.handle, out);
    return S_OK;
}

static IRawElementProviderFragmentRootVtbl root_table = {
    root_query, root_retain, root_release, root_point, root_focus};

/* IInvokeProvider */
UNKNOWN(IInvokeProvider, invoke)
static HRESULT STDMETHODCALLTYPE invoke_invoke(IInvokeProvider *p) { return act(FROM(invoke, p), ACTIVATE, NULL); }
static IInvokeProviderVtbl invoke_table = {invoke_query, invoke_retain, invoke_release, invoke_invoke};

/* IValueProvider */
UNKNOWN(IValueProvider, value)
static HRESULT STDMETHODCALLTYPE value_set(IValueProvider *p, LPCWSTR text) {
    return text ? act(FROM(value, p), SET_VALUE, text) : E_INVALIDARG;
}
static HRESULT STDMETHODCALLTYPE value_get(IValueProvider *p, BSTR *out) {
    const node *n = at(FROM(value, p)->handle);
    *out = NULL;
    if (!n) return GONE;
    *out = api.string(n->value ? n->value : L"");
    return *out ? S_OK : E_OUTOFMEMORY;
}
static HRESULT STDMETHODCALLTYPE value_fixed(IValueProvider *p, BOOL *out) {
    const node *n = at(FROM(value, p)->handle);
    *out = !n || !(n->f.mask & SET_VALUE);
    return n ? S_OK : GONE;
}
static IValueProviderVtbl value_table = {value_query, value_retain, value_release, value_set, value_get, value_fixed};

/* IToggleProvider */
UNKNOWN(IToggleProvider, toggle)
static HRESULT STDMETHODCALLTYPE toggle_toggle(IToggleProvider *p) { return act(FROM(toggle, p), ACTIVATE, NULL); }
static HRESULT STDMETHODCALLTYPE toggle_state(IToggleProvider *p, enum ToggleState *out) {
    const node *n = at(FROM(toggle, p)->handle);
    *out = n && (n->f.flags & CHECKED) ? ToggleState_On : ToggleState_Off;
    return n ? S_OK : GONE;
}
static IToggleProviderVtbl toggle_table = {toggle_query, toggle_retain, toggle_release, toggle_toggle, toggle_state};

/* IExpandCollapseProvider */
UNKNOWN(IExpandCollapseProvider, expand)
static HRESULT turn(IExpandCollapseProvider *p, int open) {
    element *e = FROM(expand, p);
    const node *n = at(e->handle);
    if (!n) return GONE;
    return !(n->f.flags & EXPANDED) == !open ? S_OK : act(e, ACTIVATE, NULL);
}
static HRESULT STDMETHODCALLTYPE expand_expand(IExpandCollapseProvider *p) { return turn(p, 1); }
static HRESULT STDMETHODCALLTYPE expand_collapse(IExpandCollapseProvider *p) { return turn(p, 0); }
static HRESULT STDMETHODCALLTYPE expand_state(IExpandCollapseProvider *p, enum ExpandCollapseState *out) {
    const node *n = at(FROM(expand, p)->handle);
    *out = n && (n->f.flags & EXPANDED) ? ExpandCollapseState_Expanded : ExpandCollapseState_Collapsed;
    return n ? S_OK : GONE;
}
static IExpandCollapseProviderVtbl expand_table = {
    expand_query, expand_retain, expand_release, expand_expand, expand_collapse, expand_state};

/* ISelectionItemProvider */
UNKNOWN(ISelectionItemProvider, selection)
static HRESULT STDMETHODCALLTYPE selection_select(ISelectionItemProvider *p) {
    return act(FROM(selection, p), ACTIVATE, NULL);
}
static HRESULT STDMETHODCALLTYPE selection_remove(ISelectionItemProvider *p) { (void)p; return REFUSED; }
static HRESULT STDMETHODCALLTYPE selection_state(ISelectionItemProvider *p, BOOL *out) {
    const node *n = at(FROM(selection, p)->handle);
    *out = n && (n->f.flags & CHECKED);
    return n ? S_OK : GONE;
}
static HRESULT STDMETHODCALLTYPE selection_container(ISelectionItemProvider *p, IRawElementProviderSimple **out) {
    (void)p;
    *out = NULL;
    return S_OK;
}
static ISelectionItemProviderVtbl selection_table = {
    selection_query, selection_retain, selection_release, selection_select, selection_select, selection_remove,
    selection_state, selection_container};

static element *make(uint64_t handle) {
    element *e = calloc(1, sizeof(*e));
    if (!e) return NULL;
    e->simple.lpVtbl = &simple_table;
    e->fragment.lpVtbl = &fragment_table;
    e->root.lpVtbl = &root_table;
    e->invoke.lpVtbl = &invoke_table;
    e->value.lpVtbl = &value_table;
    e->toggle.lpVtbl = &toggle_table;
    e->expand.lpVtbl = &expand_table;
    e->selection.lpVtbl = &selection_table;
    e->refs = 1;
    e->handle = handle;
    return e;
}

/* ---- The window ------------------------------------------------------------------------- */

void lgtk_uia_start(HWND window, void (*asked)(void), int (*request)(const uint8_t *, size_t)) {
    find_api();
    memset(&tree, 0, sizeof(tree));
    tree.window = window;
    tree.asked = asked;
    tree.request = request;
}

LRESULT lgtk_uia_answer(WPARAM a, LPARAM b, int *done) {
    *done = api.found && tree.window && (LONG)b == UiaRootObjectId;
    if (!*done) return 0;
    element *e = make(0);
    if (!e) return 0;
    if (!tree.told) tree.asked();
    tree.told = 1;
    LRESULT r = api.answer(tree.window, a, b, &e->simple);
    release(e);
    return r;
}

static void tell_property(element *e, PROPERTYID id, VARIANT now) {
    VARIANT before;
    memset(&before, 0, sizeof(before));
    api.changed(&e->simple, id, before, now);
}

void lgtk_uia_news(void) {
    int listening = api.found && tree.window && tree.told && api.listening();
    int shape = tree.shape, focus = tree.focus;
    tree.shape = tree.focus = 0;
    if (listening && shape) {
        element *e = make(0);
        if (e) {
            api.structure(&e->simple, StructureChangeType_ChildrenInvalidated, NULL, 0);
            release(e);
        }
    }
    /* A call to another program may let a new tree in, so look at the count every time. */
    for (int i = 1; i < tree.count; ++i) {
        unsigned news = tree.nodes[i].news;
        int focused = focus && (tree.nodes[i].f.flags & FOCUSED);
        tree.nodes[i].news = 0;
        if (!listening || (!news && !focused)) continue;
        element *e = make(tree.nodes[i].f.handle);
        if (!e) return;
        uint32_t flags = tree.nodes[i].f.flags;
        int selects = has_selection(&tree.nodes[i]);
        VARIANT v;
        memset(&v, 0, sizeof(v));
        if (news & NEW_NAME) tell_property(e, UIA_NamePropertyId, v);
        if (news & NEW_VALUE) tell_property(e, UIA_ValueValuePropertyId, v);
        if ((news & NEW_CHECK) && selects) {
            if (flags & CHECKED) api.raise(&e->simple, UIA_SelectionItem_ElementSelectedEventId);
        } else if (news & NEW_CHECK) {
            v.vt = VT_I4;
            v.lVal = flags & CHECKED ? ToggleState_On : ToggleState_Off;
            tell_property(e, UIA_ToggleToggleStatePropertyId, v);
        }
        if (news & NEW_EXPANSION) {
            v.vt = VT_I4;
            v.lVal = flags & EXPANDED ? ExpandCollapseState_Expanded : ExpandCollapseState_Collapsed;
            tell_property(e, UIA_ExpandCollapseExpandCollapseStatePropertyId, v);
        }
        if (focused) api.raise(&e->simple, UIA_AutomationFocusChangedEventId);
        release(e);
    }
}

void lgtk_uia_end(void) {
    if (api.found && tree.told) api.answer(tree.window, 0, 0, NULL); /* Windows lets go of its elements. */
    drop(tree.nodes, tree.sorted, tree.count);
    memset(&tree, 0, sizeof(tree));
}
#endif
