/* Screen readers without Windows between (docs/windows.md, 22.14). c/win/lgtk_uia.c with a stand-in for
   UIAutomationCore. Run by scripts/sanitize-win.sh: the address sanitizer cannot run beside the real one.

   A client with no manners: it keeps elements of trees that are gone, asks everything of all of them, and
   new trees come in the middle of its calls. The test knows the tree of now and checks the answers.
   Allocations are counted, because the sanitizer finds no leaks on Windows, and fail on demand. */
#define INITGUID
#define COBJMACROS
#define UNICODE
#define WIN32_LEAN_AND_MEAN
#include <windows.h>
#include <ole2.h>
#include <oleauto.h>
#include <uiautomationcore.h>
#include <uiautomationclient.h>
#include <uiautomationcoreapi.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static int checks;
#define CHECK(c) do { ++checks; if (!(c)) { \
    fprintf(stderr, "win-uia-alone: line %d: %s\n", __LINE__, #c); exit(1); } } while (0)

static long live, fail_in; /* The allocation after `fail_in - 1` others fails. 0: none does. */
static void *count_calloc(size_t n, size_t size) {
    if (fail_in && !--fail_in) return NULL;
    void *p = calloc(n, size);
    CHECK(p);
    ++live;
    return p;
}
static void *count_malloc(size_t size) { return count_calloc(1, size); }
static void count_free(void *p) { if (p) --live; free(p); }
#define calloc count_calloc
#define malloc count_malloc
#define free count_free
#undef INITGUID
#undef COBJMACROS
#undef UNICODE
#undef WIN32_LEAN_AND_MEAN
#include "../../c/win/lgtk_uia.c"
#undef calloc
#undef malloc
#undef free

/* ---- Chance, the same in every run ---- */

static uint64_t seed = 0x22140000 | 1;
static unsigned chance(unsigned n) {
    seed ^= seed << 13; seed ^= seed >> 7; seed ^= seed << 17;
    return (unsigned)((seed >> 11) % n);
}

/* ---- The tree of now ---- */

enum { MOST = 40, HANDLES = 60 };
static const char *const texts[] = {"", "Go", "Ada", "Gr\xC3\xBC\xC3\x9F", "\xF0\x9F\x99\x82", "a longer name of a view, for a block of another size"};
static lgtk_uia_row model[MOST];
static int size;
static uint64_t revision;

/* Rows in preorder: `open` more rows go below this one or beside it. */
static int grow(lgtk_uia_row *rows, int i, int below) {
    int me = i++, rest = below;
    while (rest) {
        int branch = 1 + (int)chance((unsigned)rest);
        ++rows[me].fields.children;
        i = grow(rows, i, branch - 1);
        rest -= branch;
    }
    return i;
}

static int invent(lgtk_uia_row *rows) {
    uint64_t handles[HANDLES];
    int n = 1 + (int)chance(MOST);
    memset(rows, 0, MOST * sizeof(*rows));
    for (int i = 0; i < HANDLES; ++i) handles[i] = (uint64_t)(i + 1) | (i & 1 ? 5ull << 32 : 0);
    for (int i = 0; i < n; ++i) {
        int j = i + (int)chance((unsigned)(HANDLES - i));
        uint64_t h = handles[j];
        handles[j] = handles[i];
        lgtk_uia_fields *f = &rows[i].fields;
        f->handle = h;
        f->role = chance(ROLES + 2);
        f->flags = chance(256) & (chance(4) ? ~(unsigned)HIDDEN : ~0u);
        f->mask = chance(8);
        for (int k = 0; k < 4; ++k) f->bounds[k] = f->visible[k] = (int32_t)chance(40000) - 9000;
        if (!chance(20)) f->bounds[2] = INT32_MAX, f->bounds[1] = INT32_MIN;
        rows[i].label = texts[chance(6)];
        rows[i].value = f->flags & VALUED ? texts[chance(6)] : NULL;
    }
    CHECK(grow(rows, 0, n - 1) == n);
    return n;
}

static const lgtk_uia_row *row(uint64_t handle) {
    for (int i = 0; i < size; ++i) if (model[i].fields.handle == handle) return &model[i];
    return !handle && size ? &model[0] : NULL;
}

/* A new tree, or a wrong one that changes nothing. */
static void publish(void) {
    lgtk_uia_row next[MOST];
    int n = chance(12) ? invent(next) : 0, wrong = n ? (int)chance(16) : 0;
    uint64_t number = revision + 1 + chance(3);
    if (wrong == 1) next[chance((unsigned)n)].label = "\xFF";
    else if (wrong == 2) next[n - 1].fields.children = 1;
    else if (wrong == 3 && n > 1) next[n - 1].fields.handle = next[0].fields.handle;
    else if (wrong == 4) next[chance((unsigned)n)].fields.handle = 0;
    else if (wrong == 5) number = revision;
    else if (wrong == 6) next[0].fields.children = UINT32_MAX;
    else if (wrong == 7) fail_in = 1 + (long)chance(4);
    else wrong = 0;
    if (wrong == 3 && n == 1) wrong = 0;
    int bad = lgtk_uia_replace(number, next, (size_t)n);
    if (wrong == 7) wrong = fail_in == 0; /* A small tree may need fewer blocks. */
    fail_in = 0;
    CHECK(!bad == !wrong);
    if (bad) return;
    memcpy(model, next, sizeof(model));
    size = n;
    revision = number;
}

/* ---- The stand-in for Windows ---- */

enum { HELD = 64 };
static IRawElementProviderSimple *held[HELD];
static int asked_count, requests, told, inside;

static void hold(IRawElementProviderSimple *p) {
    unsigned i = chance(HELD);
    if (held[i]) IRawElementProviderSimple_Release(held[i]);
    held[i] = p;
}
static void let_go(void) {
    for (int i = 0; i < HELD; ++i) if (held[i]) { IRawElementProviderSimple_Release(held[i]); held[i] = NULL; }
}
/* While Windows talks to another program, a new tree may come. */
static void meanwhile(IRawElementProviderSimple *p) {
    CHECK(p);
    ++told;
    IRawElementProviderSimple_AddRef(p);
    hold(p);
    if (!inside && !chance(4)) { inside = 1; publish(); inside = 0; }
}
static LRESULT WINAPI answer(HWND w, WPARAM a, LPARAM b, IRawElementProviderSimple *p) {
    (void)w; (void)a; (void)b;
    if (!p) return 0;
    IRawElementProviderSimple_AddRef(p);
    hold(p);
    return 42;
}
static HRESULT WINAPI host(HWND w, IRawElementProviderSimple **out) { *out = NULL; return w ? S_OK : E_FAIL; }
static HRESULT WINAPI raise_event(IRawElementProviderSimple *p, EVENTID id) { CHECK(id); meanwhile(p); return S_OK; }
static HRESULT WINAPI changed(IRawElementProviderSimple *p, PROPERTYID id, VARIANT a, VARIANT b) {
    CHECK(id && a.vt == VT_EMPTY && (b.vt == VT_EMPTY || b.vt == VT_I4));
    meanwhile(p);
    return S_OK;
}
static HRESULT WINAPI structure(IRawElementProviderSimple *p, enum StructureChangeType t, int *ids, int n) {
    CHECK(t == StructureChangeType_ChildrenInvalidated && !ids && !n);
    meanwhile(p);
    return S_OK;
}
static BOOL WINAPI listening(void) { return chance(8) != 0; }

static void asked(void) { ++asked_count; }
static int request(const uint8_t *bytes, size_t n) {
    uint64_t r, h;
    uint32_t kind, length;
    CHECK(n >= 24 && !memcmp(bytes, "LAA1", 4));
    memcpy(&kind, bytes + 4, 4);
    memcpy(&r, bytes + 8, 8);
    memcpy(&h, bytes + 16, 8);
    CHECK(r == revision && row(h) && row(h)->fields.mask & kind && !(row(h)->fields.flags & (DISABLED | HIDDEN)));
    if (kind == SET_VALUE) {
        memcpy(&length, bytes + 24, 4);
        CHECK(n == 28 + (size_t)length);
    } else CHECK(n == 24);
    ++requests;
    return chance(8) != 0;
}

/* ---- The client ---- */

static void ask(IRawElementProviderSimple *p) {
    static const PROPERTYID properties[] = {UIA_NamePropertyId, UIA_ControlTypePropertyId, UIA_IsEnabledPropertyId,
        UIA_IsKeyboardFocusablePropertyId, UIA_HasKeyboardFocusPropertyId, UIA_IsPasswordPropertyId,
        UIA_IsControlElementPropertyId, UIA_IsContentElementPropertyId, UIA_IsOffscreenPropertyId, UIA_HelpTextPropertyId};
    static const PATTERNID patterns[] = {UIA_InvokePatternId, UIA_ValuePatternId, UIA_TogglePatternId,
        UIA_ExpandCollapsePatternId, UIA_SelectionItemPatternId, UIA_TextPatternId};
    static const IID *const kinds[] = {&IID_IUnknown, &IID_IRawElementProviderFragment, &IID_IRawElementProviderFragmentRoot,
        &IID_IInvokeProvider, &IID_IValueProvider, &IID_IToggleProvider, &IID_IExpandCollapseProvider,
        &IID_ISelectionItemProvider, &IID_IDispatch};
    uint64_t h = FROM(simple, p)->handle;
    const lgtk_uia_row *now = row(h);
    IRawElementProviderFragment *f, *g = NULL;
    IRawElementProviderFragmentRoot *top;
    IRawElementProviderSimple *s;
    IUnknown *u;
    SAFEARRAY *ids;
    struct UiaRect box;
    enum ProviderOptions options;
    VARIANT v;
    for (size_t i = 0; i < sizeof(kinds) / sizeof(*kinds); ++i) {
        HRESULT r = IRawElementProviderSimple_QueryInterface(p, kinds[i], (void **)&u);
        CHECK((r == S_OK) == (u != NULL) && (r == S_OK) == (i != 8 && (i != 2 || !h)));
        if (u) IUnknown_Release(u);
    }
    CHECK(IRawElementProviderSimple_QueryInterface(p, &IID_IUnknown, NULL) == E_POINTER);
    CHECK(IRawElementProviderSimple_get_ProviderOptions(p, &options) == S_OK);
    CHECK(IRawElementProviderSimple_get_HostRawElementProvider(p, &s) == S_OK || !h);
    for (size_t i = 0; i < sizeof(properties) / sizeof(*properties); ++i) {
        HRESULT r = IRawElementProviderSimple_GetPropertyValue(p, properties[i], &v);
        CHECK(r == (h && !now ? GONE : S_OK) && (h || v.vt == VT_EMPTY));
        if (h && now && !i) {
            WCHAR want[80];
            MultiByteToWideChar(CP_UTF8, 0, now->label, -1, want, 80);
            CHECK(v.vt == VT_BSTR && !wcscmp(v.bstrVal, want));
        }
        VariantClear(&v);
    }
    CHECK(IRawElementProviderSimple_QueryInterface(p, &IID_IRawElementProviderFragment, (void **)&f) == S_OK);
    CHECK(IRawElementProviderFragment_get_BoundingRectangle(f, &box) == (h && !now ? GONE : S_OK) && box.width >= -90000);
    CHECK(IRawElementProviderFragment_GetRuntimeId(f, &ids) == S_OK && !ids == !h);
    if (ids) SafeArrayDestroy(ids);
    CHECK(IRawElementProviderFragment_GetEmbeddedFragmentRoots(f, &ids) == S_OK && !ids);
    IRawElementProviderFragment_SetFocus(f);
    CHECK(IRawElementProviderFragment_get_FragmentRoot(f, &top) == S_OK);
    CHECK(IRawElementProviderFragmentRoot_ElementProviderFromPoint(top, chance(700), chance(700), &g) == S_OK && g);
    IRawElementProviderFragment_Release(g);
    CHECK(IRawElementProviderFragmentRoot_GetFocus(top, &g) == S_OK);
    if (g) IRawElementProviderFragment_Release(g);
    IRawElementProviderFragmentRoot_Release(top);
    for (int way = NavigateDirection_Parent; way <= NavigateDirection_LastChild; ++way) {
        if (!chance(10)) fail_in = 1;
        HRESULT r = IRawElementProviderFragment_Navigate(f, (enum NavigateDirection)way, &g);
        CHECK(r == (h && !now ? GONE : S_OK) || (r == E_OUTOFMEMORY && !fail_in));
        fail_in = 0;
        if (!g) continue;
        CHECK(IRawElementProviderFragment_QueryInterface(g, &IID_IRawElementProviderSimple, (void **)&s) == S_OK);
        IRawElementProviderFragment_Release(g);
        CHECK(!FROM(simple, s)->handle || row(FROM(simple, s)->handle));
        hold(s);
        /* `hold` may have let go of p, but not of f, which is the same block. */
    }
    for (size_t i = 0; i < sizeof(patterns) / sizeof(*patterns); ++i) {
        HRESULT r = IRawElementProviderSimple_GetPatternProvider(p, patterns[i], &u);
        CHECK(r == (h && !now ? GONE : S_OK));
        if (u && !chance(3)) publish(); /* The element may be gone when its pattern is used. */
        if (!u) continue;
        BSTR text = NULL;
        BOOL yes;
        enum ToggleState toggled;
        enum ExpandCollapseState open;
        switch (i) {
        case 0: IInvokeProvider_Invoke((IInvokeProvider *)u); break;
        case 1:
            IValueProvider_SetValue((IValueProvider *)u, chance(2) ? L"Gr\u00FC\u00DF" : L"");
            CHECK(IValueProvider_SetValue((IValueProvider *)u, NULL) == E_INVALIDARG);
            CHECK(IValueProvider_SetValue((IValueProvider *)u, L"\xD800") != S_OK);
            if (IValueProvider_get_Value((IValueProvider *)u, &text) == S_OK) SysFreeString(text);
            else CHECK(!text);
            IValueProvider_get_IsReadOnly((IValueProvider *)u, &yes);
            break;
        case 2:
            IToggleProvider_Toggle((IToggleProvider *)u);
            IToggleProvider_get_ToggleState((IToggleProvider *)u, &toggled);
            break;
        case 3:
            IExpandCollapseProvider_Expand((IExpandCollapseProvider *)u);
            IExpandCollapseProvider_Collapse((IExpandCollapseProvider *)u);
            IExpandCollapseProvider_get_ExpandCollapseState((IExpandCollapseProvider *)u, &open);
            break;
        case 4:
            ISelectionItemProvider_Select((ISelectionItemProvider *)u);
            ISelectionItemProvider_AddToSelection((ISelectionItemProvider *)u);
            CHECK(ISelectionItemProvider_RemoveFromSelection((ISelectionItemProvider *)u) != S_OK);
            ISelectionItemProvider_get_IsSelected((ISelectionItemProvider *)u, &yes);
            CHECK(ISelectionItemProvider_get_SelectionContainer((ISelectionItemProvider *)u, &s) == S_OK && !s);
            break;
        default: CHECK(!"a pattern that is not there");
        }
        IUnknown_Release(u);
        now = row(h);
    }
    IRawElementProviderFragment_Release(f);
}

int main(void) {
    HWND window = CreateWindowW(L"STATIC", L"", 0, 40, 40, 300, 200, NULL, NULL, NULL, NULL);
    CHECK(window);
    for (int life = 0; life < 40; ++life) {
        int done, before = asked_count;
        lgtk_uia_start(window, asked, request);
        CHECK(api.found);
        api.answer = answer; api.host = host; api.raise = raise_event;
        api.changed = changed; api.structure = structure; api.listening = listening;
        revision = 0;
        size = 0;
        for (int step = 0; step < 150; ++step) {
            if (!chance(3)) publish();
            if (!chance(4)) lgtk_uia_news();
            if (!chance(6)) CHECK(lgtk_uia_answer(0, UiaRootObjectId, &done) == 42 && done && asked_count == before + 1);
            CHECK(lgtk_uia_answer(0, 1, &done) == 0 && !done);
            IRawElementProviderSimple *p = held[chance(HELD)];
            if (p) ask(p);
        }
        lgtk_uia_end();
        size = 0;
        /* Elements outlive the window, some of them the next one too. */
        for (int i = 0; i < HELD; ++i) if (held[i] && !chance(4)) {
            IUnknown *u;
            CHECK(IRawElementProviderSimple_GetPatternProvider(held[i], UIA_InvokePatternId, &u) ==
                  (FROM(simple, held[i])->handle ? GONE : S_OK) && !u);
        }
        if (life % 3 == 2) {
            let_go();
            CHECK(!live);
        }
    }
    let_go();
    CHECK(!live && requests > 100 && told > 100);
    DestroyWindow(window);
    printf("win-uia-alone: ok, %d checks, %d requests, %d events\n", checks, requests, told);
    return 0;
}
