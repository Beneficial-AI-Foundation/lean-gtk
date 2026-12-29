# lean-gtk — Project Plan

A GUI toolkit written in Lean 4. It rebuilds the roles of the whole GTK stack (GLib/GObject,
GDK, GSK, Cairo, Pango, GTK) instead of binding to it, offers a declarative API in the spirit
of SwiftUI, and comes with machine-checked safety properties. The first implementation is
deliberately slow and obviously correct; the later phases optimise it heavily, and every fast
path is proved equal to the slow one it replaces.

This file is the design document. Progress, tasks, gotchas and decisions live in
[progress.md](progress.md) (the ledger, maintained by `/next-wave`). Working rules for agents
are in [CLAUDE.md](CLAUDE.md).

Contents: 1 Vision and scope · 2 Prior art · 3 Architecture · 4 The properties · 5 API design ·
6 Specification and proof strategy · 7 Phased roadmap · 8 Performance plan · 9 Testing ·
10 Decisions and open questions · 11 Risks · 12 Repository layout · 13 How to run the plan

---

## 1. Vision and scope

### 1.1 What we build

1. **A complete toolkit in Lean.** Geometry, 2D rasteriser, compositor, text (Unicode, fonts,
   shaping, line breaking, editing), layout, widget tree, input dispatch, focus, gestures,
   animation, theming, accessibility, windows, menus, dialogs, clipboard, sound output, and the
   display protocol client itself. On Linux the only C is a libc-only socket shim of about 150
   lines.
2. **A pure, total core.** The whole toolkit is one function
   `step : State → Input → State × Output` with no `IO` inside. A small driver loop feeds it
   bytes and clock readings and writes its output bytes. Everything we prove is a statement
   about `step` and the functions it is made of.
3. **A declarative API.** An app is a model, an `update` function and a `view` function.
   Views are written in `do` blocks with postfix modifiers, typed bindings, typed environment,
   animations, gestures and lawful custom layouts (section 5).
4. **Proved properties.** Section 4 is the catalogue: what is proved for all inputs, what holds
   by construction, what is decided on concrete data, and what is only tested.
5. **Speed, later and with proofs.** Phases 15–19 replace the reference pipeline with an
   incremental, cache-heavy, in-place, parallel one. No optimisation lands without a theorem
   that it computes the same result (section 8).

### 1.2 "Re-implementation" means roles, not API compatibility

We do not reproduce GTK's C API, GObject introspection, GtkBuilder XML or the CSS engine. We
rebuild what each layer is *for*.

| GTK stack layer | What it does there | lean-gtk module | How |
|---|---|---|---|
| GLib main loop, GObject (types, refcounts, signals, properties) | object model, event loop | `Tree/`, `App/` | values and a retained tree with identity paths; typed handlers that return messages; one pure `step` |
| GDK (displays, surfaces, events, frame clock, clipboard, DnD) | talks to X11 / Wayland / macOS | `Backend/`, `Event/`, `Driver/` | X11 and Wayland wire protocols written in Lean; AppKit through an Objective-C shim |
| GSK (render nodes, renderers) | scene graph and drawing | `Graphics/DisplayList`, `Render`, `Damage` | display lists with a denotational semantics; CPU renderer |
| Cairo / pixman | 2D rasterisation, compositing | `Graphics/` | scanline anti-aliased fill, stroker, gradients, images, clips |
| Pango, HarfBuzz, FreeType, fontconfig, FriBidi | text | `Text/` | UCD tables, OpenType parser, shaper, UAX #9/#14/#29, paragraph layout |
| gdk-pixbuf | image loading | `Graphics/Png`, `Inflate` | PNG first; JPEG and WebP from the sibling verified decoders later |
| GTK widgets, layout managers, CSS, event controllers, gestures | the toolkit proper | `Layout/`, `View/`, `Widgets/`, `Style/`, `Anim/` | declarative views, single-pass layout, typed themes |
| ATK / AT-SPI | accessibility | `A11y/`, `Backend/DBus` | a11y tree derived from the view tree; AT-SPI over a Lean D-Bus client |
| GIO (GApplication, GAction, GSettings, GFile, portals) | app plumbing | `App/` | `Program`, `Cmd`, `Sub`; file access only as explicit, host-interpreted requests |
| GtkMediaStream, `gdk_display_beep`; libcanberra, libpulse | sound output | `Audio/`, `Backend/Pulse` | PCM pipeline in Lean; sound-server protocol written in Lean; AudioToolbox through a C shim |

### 1.3 Tiers

* **Tier 1 (phases 0–14):** everything a desktop document app and a 60 Hz pixel app need, on
  X11, with macOS and Wayland backends, in the reference (slow) implementation. PCM sound
  output (phase 20) belongs to this tier.
* **Performance (phases 15–19):** the optimised pipeline.
* **Windows (phase 22, after 1.0):** a Win32 backend and sound through WASAPI.
* **Tier 2 (after 1.0, not scheduled):** complex-script shaping beyond the subset of phase 11,
  colour emoji, CSS-like theming files, SVG, printing, charts, GPU compositing, a web
  (WASM/canvas) backend, touch and tablet input, drag and drop *out* to other apps,
  video. For sound: compressed formats (FLAC, Ogg, MP3), device enumeration and selection,
  dynamic rate control for emulators, sounds from widgets, the system bell.
* **Out of scope:** C ABI or GObject compatibility, GtkBuilder, GL/Vulkan renderers as the
  default path, WebKit, media playback.

### 1.4 The two first consumers

`safe-pdf` (a verified PDF viewer, today on a Tcl/Tk shim on Linux and a Swift/AppKit shell on
macOS) and `nes-lean` (a verified NES emulator, today on 320 lines of C over SDL3) will move to
lean-gtk. Their needs are requirements of this plan. Phase 14 checks every row with evidence.

**safe-pdf** (surveyed at commit `c5e694d`)

| ID | Requirement | Where it lands |
|---|---|---|
| R-PDF-1 | Scrollable, zoomable page canvas showing RGBA8 page images that arrive asynchronously from a worker; placeholders; stale results dropped by generation | 14.4 |
| R-PDF-2 | Tiled deep zoom (512 px tiles), cache with a byte budget | 14.4, 17.3 |
| R-PDF-3 | Overlays in page coordinates: selection bands, search hits, highlights, ink, notes | 14.6 |
| R-PDF-4 | Sidebar with thumbnails (thousands of pages → virtualised), outline tree, attachments, layers | 8.10, 10.5, 14.5 |
| R-PDF-5 | Menu bar, context menus, toolbar with overflow, ~40 commands with platform-specific shortcuts, enablement computed from the model | 10.3, 10.5 |
| R-PDF-6 | Find bar, go-to-page field, status line, tooltips, pop-overs placed inside the window | 10.2, 11.9 |
| R-PDF-7 | Dialogs: open, save, three-way choice; the file chosen in a dialog is returned as a *grant value* | 10.4, 10.8 |
| R-PDF-8 | Clipboard copy only on user request; URIs never opened, only offered for copying | 10.6, C-1 |
| R-PDF-9 | Full screen with an identity strip that content cannot cover; HiDPI with exact rational scale | 10.1, 12.6 |
| R-PDF-10 | The app's effects stay Lean values: the toolkit must be embeddable in safe-pdf's `App`/`Op` effect layer so its capability theorems cover the GUI too | 6.8, 14.9, C-0 |
| R-PDF-11 | Linux and macOS from one code base (dark mode, native menu bar on macOS) | 13.2–13.5 |
| R-PDF-12 | Free-text and note editing inside the canvas; undo/redo | 11.1–11.3 |

**nes-lean** (surveyed at commit `359e024`)

| ID | Requirement | Where it lands |
|---|---|---|
| R-NES-1 | Show a 256×240 buffer (RGB24 or 6-bit palette indices + 64-entry LUT), nearest-neighbour, letterboxed or integer-scaled, at 60.0988 Hz | 8.14, 14.1 |
| R-NES-2 | Frame callback with monotonic nanosecond timestamps; fixed-timestep helper with a catch-up cap | 14.2 |
| R-NES-3 | Physical key state polled per frame, plus key-down/up edges with a repeat flag | 6.6, 14.2 |
| R-NES-4 | The model stays uniquely referenced across `update`, so in-place state updates survive; the toolkit keeps no reference to app-owned bulk buffers after a frame | 14.3 |
| R-NES-5 | File drop onto the window; open dialog; window title; clean quit | 10.1, 10.7, 10.8 |
| R-NES-6 | The toolkit owns the main-thread problem on macOS once, for all apps | 13.2 |
| R-NES-7 | A hook for app-defined effects, and PCM output through the sound module | 6.8, 14.8, 20.20 |
| R-NES-8 | Toolkit overhead per frame at 3× scale ≤ 2 ms | 16.4, 19.3 |

### 1.5 Stated non-goals

* **Recording, codecs and media playback.** The toolkit plays PCM that the app supplies
  (section 4.15). It cannot record, and it decodes only WAV.
* **Pixel parity with GTK or Cairo.** We compare against Cairo within a tolerance as a quality
  check only.
* **Floating point.** The verified tree contains no `Float`. Rendering is bit-identical on
  every platform.

---

## 2. Prior art and what we take from each

| Source | What we take |
|---|---|
| GTK 4 / GSK / GDK | the layer cake, render nodes, frame clock, event controllers and gesture vocabulary, the widget inventory |
| SwiftUI | declarative views, modifiers, bindings, environment, structural identity, transactions and springs, `Layout`, accessibility by default, previews |
| Flutter | single-pass box constraints ("constraints go down, sizes go up"), relayout and repaint boundaries, golden tests |
| Elm, Xilem | model / update / view; effects as data; typed message routing |
| WebRender, Skia | display lists, tiling, damage, layer caches, occlusion culling |
| FreeType, font-rs, stb_truetype | coverage rasterisation of outlines |
| sans-IO protocol libraries | the protocol client as a pure state machine over bytes |
| seL4, CompCert | refinement: a simple specification, an efficient implementation, a theorem between them |
| safe-pdf (same organisation, MIT) | **ported code**: ℚ geometry, Bézier flattening with error bound, scanline fill, stroker, inflate, TrueType parser; the effect and capability design; hygiene guards; proof patterns |
| nes-lean (same organisation, MIT) | guarantees as `def … : Prop` with one theorem each; `specs.csv`; in-place update discipline |
| lean-gtk4 bindings (same organisation) | the list of what goes wrong with bindings: skipped callbacks, stringly-typed names, closure lifetimes, linker friction, no thread story |

---

## 3. Architecture

### 3.1 Layers

```
            app:  Program σ μ ε  =  init, update, view, subscriptions
 ───────────────────────────────────────────────────────────────────────────────
  View/      do-block builder, modifiers, bindings, environment, previews
  Widgets/   controls and containers, written with View/
  Tree/      retained tree, identity, local state, reconcile, lifecycle
  Layout/    constraints → boxes (single pass), mirroring, snapping
  Event/     validation, hit test, dispatch, focus, gestures, shortcuts, text input
  Anim/      curves, springs, transactions, presentation values
  Style/     tokens, themes, typography, symbols, contrast
  A11y/      roles, derived accessibility tree
  Text/      Unicode, fonts, shaping, breaking, paragraphs, editing buffer
  Graphics/  surfaces, compositing, paths, fill, stroke, display lists, render, damage
  Audio/     formats, exact time, PCM, gain, mix, resample, WAV, queue, stream, voices
  Core/      lengths, geometry, colour, limits, errors, byte readers, storable values
  App/       Program, Cmd, Sub, Runtime.step, scheduler            ← pure composition
  Backend/   Headless · X11 wire client · Wayland wire client · D-Bus · AppKit event codec
             · sound-server wire client (Pulse) · null and capture sound devices
 ─────────────────────────────── everything above is pure and total ────────────
  Driver/    the IO loop: recv → step → send → wait            (the only Lean `IO`)
             · the sound session and its worker thread (Driver/Audio)
  c/         lgtk_posix.c (socket, poll, clock) · later shm, fd passing, AppKit shim,
             AudioToolbox shim
```

A module may import only modules on its own line or below (`App/` and `Backend/` may import
everything above them). `Audio/` stands beside `Graphics/` and imports only `Core/`
(section 4.15). `LeanGtk/Spec/` holds the statements of the guarantees and
`LeanGtk/Proofs/` their proofs (section 6.1).

### 3.2 One frame

```
input ─► validate ─► dispatch (hit test, focus, gestures) ─► messages
      ─► update (fold over the model) ─► view ─► reconcile ─► environment
      ─► layout ─► snap ─► paint (display list) ─► damage ─► render ─► present
                                               └► accessibility tree ─► bridge
```

Every arrow is a pure total function. In the reference pipeline each frame recomputes
everything from the model. The optimised pipeline caches every stage; each cache has a theorem
"cached = recomputed" (section 4.12).

### 3.3 The runtime is a pure state machine

```lean
inductive HostInput (μ ρ : Type)
  | display  (bytes : ByteArray)          -- bytes read from the display connection
  | native   (e : RawEvent)               -- an event from a non-wire backend (AppKit)
  | clock    (now : Instant)              -- a monotonic clock reading
  | taskDone (id : TaskId) (msg : μ)      -- a pure background task finished
  | effectDone (id : EffectId) (r : ρ)    -- the host finished an app-defined effect

structure HostOutput (μ ε : Type) where
  display : ByteArray                     -- bytes to write to the display connection
  present : Array PresentOp               -- for non-wire backends
  effects : Array (EffectId × ε)          -- app-defined effects, for the host to interpret
  tasks   : Array (TaskId × Task μ)       -- pure computations to run in the background
  wakeAt  : Option Instant                -- call again at this time if nothing arrives
  exit    : Option UInt32

def Runtime.step (p : Program σ μ ε ρ) :
    Runtime.State σ μ → HostInput μ ρ → Runtime.State σ μ × HostOutput μ ε
```

Consequences:

* A bug report is an input trace; replaying it reproduces the run bit for bit.
* Tests need no display: the headless backend calls `step` directly.
* A host with its own effect system (safe-pdf's `App` monad and reference monitor) runs
  `step` inside it and interprets `effects` itself (R-PDF-10).
* There is no shared mutable state, so there is no thread-affinity rule to break. Background
  work is a pure `Task` whose result comes back as a message.

### 3.4 Trust boundary

| Trusted (not proved) | Size | Mitigation |
|---|---|---|
| Lean kernel, compiler and runtime | — | pinned toolchain |
| `LeanGtk/Driver/` (the IO loop) | ≤ 300 lines of Lean | does nothing but move bytes; capability scan proves no other `IO` is reachable |
| `c/lgtk_posix.c` | ≤ 200 lines, libc only | ASan/UBSan in CI; no parsing in C |
| `c/lgtk_shm.c`, `c/lgtk_wl.c` (later) | small | same |
| `c/macos/lgtk_appkit.m` (later) | ≤ 1500 lines | events cross as flat structs and are validated in Lean |
| The display server, window manager, compositor, assistive technology | — | treated as **untrusted peers**: every byte they send goes through total, bounded decoders (B-1, B-6) |
| `LeanGtk/Driver/Audio.lean` (phase 20) | ≤ 150 lines of Lean | moves bytes, holds one mutex; the capability scan lists exactly what it may call |
| `c/lgtk_posix_common.h`: `lgtk_pair` (phase 20) | ≈ 15 lines, libc only | covered by `Tests/Backend/Posix.c` and the sanitiser build |
| `c/macos/lgtk_audio.c` (phase 20) | ≤ 300 lines | no parsing, no policy; status crosses as a flat struct and is validated in Lean; ABI replay test on Linux |
| The sound server | — | an **untrusted peer**: every byte it sends goes through total, bounded decoders (M-6, M-7) |

Everything else is in the verified tree and obeys the integrity rules of section 6.2.

### 3.5 Numbers

| Quantity | Representation | Notes |
|---|---|---|
| Logical length `Len` | `Int`, unit 1/64 logical pixel | exact; literals through `OfNat` and `OfScientific` (`.padding 12.5`) |
| Device scale | `Rat` | 1, 5/4, 3/2, 7/4, 2, … exact |
| Reference geometry (transforms, curve points) | `Rat` (core ℚ) | exact; ported from safe-pdf |
| Device stage | `Int` subpixels, 1/256 device pixel | as in safe-pdf's filler |
| Coverage | `0…255` (`UInt8`) with exact areas in subpixel units before rounding | |
| Colour | premultiplied RGBA, 8 bits per channel, sRGB-encoded | compositing in encoded space, like Cairo; linear-light is Tier 2 |
| Time | `Nat` nanoseconds (`Instant`, `Duration`) | monotone by validation (A-4) |
| Animation progress | fixed point, 1/65536 | integer arithmetic only |
| Sound sample | `Int` in `[−32768, 32767]` | signed 16-bit range; the mix saturates once (M-2) |
| Sound gain | fixed point, 1/65536 | 65536 is unity |
| Sample rate | `Nat` Hz | 8 000–192 000 |
| Stream position | `Nat` frames | one frame is one sample per channel |

The reference uses unbounded `Int`/`Nat`/`Rat`. Optimised code uses `Int32`/`Int64`/`UInt32`
with range lemmas derived from `Limits` and is proved equal to the reference (P-1).

### 3.6 Reference first, fast later

Every stage has a simple definition that serves as its specification. When a faster version
arrives it sits next to the slow one, a theorem states `fast = ref`, and `@[csimp]` swaps it
into compiled code. `implemented_by` and `extern` are forbidden in the verified tree. The slow
definition is never deleted.

### 3.7 Limits and errors

`Core/Limits.lean` holds one structure with defaults; apps may lower them.

| Limit | Default | Limit | Default |
|---|---|---|---|
| surface side (device px) | 16 384 | nodes per window | 2²⁰ |
| tree depth | 256 | children per node | 2²⁰ |
| paragraph bytes | 2²⁴ | undo steps | 1 000 |
| font file bytes | 64 MiB | glyph outline points | 65 535 |
| composite glyph depth | 8 | image side (px) | 16 384 |
| event queue | 4 096 | messages per frame | 1 024 |
| clipboard / drop payload | 16 MiB | display reply | 16 MiB |
| activation window | 5 s | secure-action delay | 500 ms |
| animation duration cap | 60 s | spring settle cap | 10 s |
| sound rate (Hz) | 192 000 | sound queue (frames) | 2¹⁸ |
| sound write | 1 MiB | sound-server reply | 64 KiB |
| sound clip | 64 MiB | sound streams | 8 |
| sound voices | 64 | | |

Exceeding a limit gives a value of `LeanGtk.Error` or a recorded diagnostic. It never gives a
crash, an unbounded loop or silent truncation.

---

## 4. The properties (what "verified" means here)

### 4.0 Reading this section

Each property has an ID that tasks, theorems and `specs.csv` cite.

**Kind** says how it is established:

* **P** — proved: a theorem quantified over all inputs, depending only on `propext`,
  `Classical.choice`, `Quot.sound`.
* **C** — by construction: a type or a guard makes a violation unrepresentable or
  unbuildable. The guard is named.
* **D** — decided: a kernel-checked computation on concrete data (`decide`, `rfl`), without
  `native_decide`.
* **T** — tested only. Listed for honesty; never described as proved.

Notation. `Px` is a device pixel `(x, y) : Int × Int`. A `Surface` is a finite pixel map;
`s[p]` is its colour at `p`. `Rgba` is a premultiplied 8-bit colour. `⟦d⟧ : Px → Rgba → Rgba`
is the denotation of a display list: the colour at a pixel given the colour under it.
`frame d := render d full (blank bg)`. `Lim` is the active `Limits`.

### 4.1 S — structural integrity

| ID | Property | Kind |
|---|---|---|
| S-1 | **Total and pure.** Every definition in the verified tree is a total function with no `IO`, `partial`, `unsafe`, `extern`, `implemented_by`, `panic!`, `!`-indexing, `sorry`, `Float`, clock or random access. | C (`check-hygiene.sh`: source scan + environment scan) |
| S-2 | **Axioms.** Every theorem under `LeanGtk.Proofs` depends on at most `propext`, `Classical.choice`, `Quot.sound`. | C (axiom gate) |
| S-3 | **No failing index.** Every array, byte-array and string access either carries a proof of its bound or returns `Option`. | C (S-1) |
| S-4 | **Bounded stack.** Every tree the pipeline accepts has `depth ≤ Lim.treeDepth`; each recursion that is not a tail call descends such a tree or a structure with its own depth limit. Loops over payloads (pixels, bytes, glyphs, children) are folds or tail calls. | P (depth invariants) + T (10⁷-element stress) |
| S-5 | **Determinism.** Outputs are a function of inputs alone; no result depends on hash-map iteration order. Frames are byte-identical on linux-x86_64, linux-aarch64 and macos-arm64. | C (S-1, no `Float`) + T (cross-platform golden hashes) |
| S-6 | **Bounded work.** Each stage has a step-counted twin and a theorem `steps ≤ bound`: fill ≤ `h·(S·E + w + 1)`; layout calls = number of nodes; reconcile ≤ `c·(\|old\| + \|new\|)`; hit test ≤ nodes; dispatch ≤ `2·depth + handlers`; protocol decode ≤ bytes. | P |
| S-7 | **Bounded size.** `surface.bytes = 4·w·h ≤ 4·Lim.side²`; every queue and cache has length ≤ its limit. Queue overflow coalesces pointer motion first and never drops a press, release or key event. | P |

### 4.2 G — geometry and numbers

| ID | Property | Kind |
|---|---|---|
| G-1 | **Rectangle algebra.** `(a ∩ b).contains p ↔ a.contains p ∧ b.contains p`; `∩` is commutative, associative, idempotent; `a ⊆ a ∪ b`; empty rectangles have one normal form. Regions (finite unions) satisfy the same membership laws for `∪`, `∩`, `\`. | P |
| G-2 | **Affine maps over ℚ.** `apply (t₁ ≫ t₂) p = apply t₂ (apply t₁ p)`; composition is associative with identity; `apply t⁻¹ (apply t p) = p` when `det t ≠ 0`. | P (ported) |
| G-3 | **Snapping.** `snap : Rat → Int` (logical to device edge) is monotone; `snap (x + n) = snap x + n` for whole device pixels `n`; two rectangles that share an edge share the snapped edge, so snapped siblings neither gap nor overlap. | P |
| G-4 | **Fixed point.** `Len` arithmetic is exact. Conversion to device units errs by at most ½ subpixel. Under `Lim`, no fixed-width operation in an optimised path overflows. | P |
| G-5 | **Flattening.** A flattened Bézier stays within the tolerance of the curve (distance ≤ `3M/(4n²)` ≤ tol) and has at most the stated number of segments. | P (ported) |

### 4.3 R — rendering

| ID | Property | Kind |
|---|---|---|
| R-0 | **The renderer equals the denotation.** `∀ d clip s p, (render d clip s)[p] = if p ∈ clip ∧ p ∈ s.bounds then ⟦d⟧ p s[p] else s[p]`. | P |
| R-1 | **Clip confinement** (corollary of R-0): no pixel outside the clip changes. A widget cannot draw outside the rectangle it was given. | P |
| R-2 | **Bounds are sound.** `p ∉ bounds d → ⟦d⟧ p c = c`. | P |
| R-3 | **Culling is sound.** `render (cull clip d) clip s = render d clip s`. | P |
| R-4 | **Damage is sound.** `p ∉ damage d₀ d₁ → ∀ c, ⟦d₀⟧ p c = ⟦d₁⟧ p c`. Hence the frame equation: `repaint d₁ (damage d₀ d₁) (frame d₀) = frame d₁`, where `repaint d r s := render d r (clear r bg s)`. | P |
| R-5 | **Occlusion is sound.** `p ∈ opaqueRegion d → ∀ c c', ⟦d⟧ p c = ⟦d⟧ p c'`; nodes painted before an opaque node may be skipped inside its opaque region. | P |
| R-6 | **Compositing.** (a) Source-over on 8-bit premultiplied colours is the correctly rounded rational operation: `over₈ s d = round (over_ℚ s d)` per channel. (b) It preserves the premultiplied invariant (`channel ≤ alpha ≤ 255`). (c) Transparent source gives the destination; opaque source gives the source. (d) An opacity group equals rendering the group to a clear layer and compositing the layer once. | P |
| R-7 | **Coverage.** The specification: for each pixel, the mean over `S` horizontal sample lines of the exact length of the inside set (non-zero or even-odd rule, half-open edges), in subpixel units, then rounded to `0…255`. The scanline filler equals it for every pixel. Corollaries on exact areas: a pixel-aligned rectangle covers exactly its pixels (255 inside, 0 outside); two shapes with disjoint interiors that share an edge have areas that add up, so tiled shapes show no seam and no double blend; translating a shape by whole pixels translates its coverage. | P |
| R-8 | **Image sampling.** Nearest-neighbour: `(scaleNearest k img)[x, y] = img[x / k, y / k]`, and the letterbox mapping sends every output pixel to exactly one source pixel or to the border colour. Bilinear weights sum to exactly 256, so each output channel lies between the minimum and maximum of its four taps. | P |
| R-9 | **Text paints inside its ink bounds**, and a cached glyph equals a freshly rasterised one. | P |
| R-10 | **Presentation format.** Converting a surface row to the server's format and back is the identity on opaque pixels; the bytes sent for a rectangle are exactly that rectangle's rows. | P |
| R-11 | **Box shadows.** The blurred mask equals three exact box filters of the shape's coverage; its values stay in `0…255`; it is zero outside the shape's bounds grown by the blur radius. | P |

### 4.4 T — text

| ID | Property | Kind |
|---|---|---|
| T-1 | **UTF-8.** Decoding untrusted bytes is total; ill-formed sequences become U+FFFD following the WHATWG rule; `decode (encode s) = s`. | P |
| T-2 | **Grapheme clusters** (UAX #29) partition the text: their concatenation is the text and none is empty. | P; conformance to `GraphemeBreakTest.txt`: D or T |
| T-3 | **Editing never breaks a character.** In every reachable buffer state the caret and both selection ends lie on grapheme boundaries inside `[0, length]`; each editing command preserves this. `undo (apply e b) = b`; `redo (undo b) = b`; history length ≤ `Lim.undo`. | P |
| T-4 | **Line breaking.** The lines partition the paragraph (nothing lost, nothing duplicated, order kept; trailing white space accounted for). Each line fits the width unless it is a single unbreakable segment. The greedy breaker puts on each line the longest prefix that fits. Breaks occur only at permitted opportunities. | P; UAX #14 conformance: T |
| T-5 | **Fonts are untrusted.** Parsing is total and bounded: every offset is checked, glyph ids are below `numGlyphs`, composite glyphs terminate by depth limit and visited set, outlines have at most `Lim.glyphPoints` points. A hostile font yields an error or a valid outline. | P |
| T-6 | **Shaping** (simple shaper). Every character belongs to exactly one cluster; clusters are contiguous and in order; the glyph count is at most `k·chars`. For left-to-right runs, caret position and character index convert back and forth without loss at cluster boundaries. | P |
| T-7 | **Measurement agrees with painting.** A run's measured advance is the sum of its glyph advances; its ink lies inside its reported ink bounds. | P |
| T-8 | **Bidirectional text** (UAX #9, phase 11). Reordering is a permutation of the run; levels are within the standard's bound. | P; conformance to `BidiTest.txt`, `BidiCharacterTest.txt`: T |
| T-9 | **Truncation.** A truncated line is a grapheme-boundary prefix followed by the ellipsis, and it fits. | P |

### 4.5 L — layout

The protocol: `layout : Node → Env → Constraints → Box`. Constraints (`minW ≤ maxW`,
`minH ≤ maxH`, maxima possibly unbounded) go down, sizes come up, the parent positions its
children. **A parent lays out each child exactly once per pass.** Intrinsic sizes (minimum and
natural, per axis) are separate pure functions that never call `layout`.

| ID | Property | Kind |
|---|---|---|
| L-1 | **Sizes obey constraints.** For well-formed `c`, `c.minW ≤ (layout n e c).w ≤ c.maxW`, and likewise for height. | P |
| L-2 | **Containment.** Each child's frame lies inside its parent's content box, unless the parent clips (then the excess is clipped, R-1) or the box is flagged `overflow`. Whenever a child does not fit, the flag is set and a diagnostic is recorded. Painted pixels of a node lie inside its visual bounds, which lie inside the nearest clipping ancestor. | P |
| L-3 | **Siblings do not overlap** in stacks and grids: frames are pairwise disjoint, in order along the axis, with exactly the requested spacing between neighbours (at least, when space is distributed). | P |
| L-4 | **No lost pixels.** In a stack, child main sizes plus spacing never exceed the available size when the minimums fit, and equal it when a child is flexible; remainders of integer division are handed out deterministically, so the sum is exact. | P |
| L-5 | **Idempotent and cached-equal.** Layout is a function; laying out again changes nothing; cached layout equals fresh layout. | C, P |
| L-6 | **Linear cost.** One pass makes exactly one `layout` call per node and at most two intrinsic queries per node per axis. No layout loop is expressible. | P |
| L-7 | **Mirroring.** For direction-aware trees, `layout (mirror n) e c = mirrorFrames (layout n e c)`: right-to-left layout is the exact mirror image. | P |
| L-8 | **Text scale.** L-1…L-4 hold for every text scale; a built-in control at its natural size never truncates its label. | P |
| L-9 | **Targets.** Built-in interactive controls in the built-in themes are at least 24×24 logical pixels (WCAG 2.5.8). | D |
| L-10 | **Scrolling.** The offset always lies in `[0, max 0 (content − viewport)]`, including after either size changes and during physics animations. The scroll bar thumb lies inside its track; thumb position and offset are monotone in each other. | P |
| L-11 | **Insets.** Padding, borders and safe areas are non-negative; content box ⊆ border box. | P |
| L-12 | **Grids.** Cells with different (row, column) spans are disjoint; a spanning cell covers exactly its tracks and gaps; track sizes sum to at most the available size. | P |
| L-13 | **Snapping keeps L-2 and L-3** (from G-3). | P |
| L-14 | **Custom layouts.** A user layout is either an instance of `LawfulLayout` (it proves L-1, L-2 and "each child once") or runs inside `Layout.clamped`, which enforces L-1 and L-2 on its output. Either way the global theorems hold. | P |

### 4.6 H — input, hit testing, focus, gestures

| ID | Property | Kind |
|---|---|---|
| H-1 | **What you see is what you click.** If `hitTest t p = some n` then `n` is hit-testable, enabled, not hidden, `p` lies in `n`'s frame and in every ancestor's clip, and no hit-testable node painted after `n` contains `p`. A hidden, disabled or fully clipped node receives no pointer event. This holds on the *presented* geometry at every frame, including during animations. | P |
| H-2 | **Routing.** An event travels root → target (capture), then target → root (bubble); each handler runs at most once per event; propagation stops when a handler consumes it; dispatch takes at most `2·depth` handler steps. | P |
| H-3 | **Well-formed streams.** Validation turns any raw event sequence into one in which, per button, press and release alternate; enter and leave alternate; motion occurs only inside the window or during a grab; coordinates are clamped. Missing releases and leaves are synthesised (on focus loss, unmap, disconnect). The core's invariants therefore hold for every input, however broken the display server. | P |
| H-4 | **Press–release pairing.** A node that received `pointerDown` receives exactly one `pointerUp` or `pointerCancel` before any further `pointerDown`, even if it is removed from the tree, hidden or disabled in between. Between them, pointer events go to that node (implicit grab). No control can stay visually pressed. | P |
| H-5 | **Focus.** At most one node per window has focus; it is in the tree, visible, enabled and focusable; removing or disabling it moves focus to a valid node or to none. `tabNext` is a cyclic permutation of the focusable nodes of the current focus scope, so every focusable node is reachable in at most `n` steps: there is no keyboard trap (WCAG 2.1.2). While a modal scope is open, focus does not leave it. | P |
| H-6 | **Gestures.** Each recogniser is a total Mealy machine over validated streams. Every sequence ends in `ended`, `cancelled` or `failed`. Tap fires at most once per press–release pair, and only when movement ≤ slop and duration ≤ limit; a click on a control (a node of kind `button`) is no gesture and has neither limit: it fires on every release over the control that was pressed; long press only after its threshold; the deltas of a drag sum to current − start; in an exclusive arena at most one recogniser wins a pointer sequence. | P |
| H-7 | **One consumer per key.** A key event is consumed by at most one of: text input, a shortcut, a widget handler. Shortcut lookup is deterministic; a scope with two bindings for the same chord is reported when the table is built. | P |
| H-8 | **Secure actions.** A `SecureAction` (and the default button of an alert) activates only if it has been continuously visible, enabled and the topmost node at the pointer for at least `Lim.secureDelay` before the press. | P (over traces) |
| H-9 | **Coalescing** (phase 17) preserves the final pointer position and the order of all presses, releases and keys. | P |
| H-10 | **Text input.** Committed text is inserted exactly once; pre-edit text never enters the committed buffer; cancelling a composition restores the buffer. | P |

### 4.7 V — views, state, runtime

| ID | Property | Kind |
|---|---|---|
| V-1 | **The retained tree is the view.** `shape (reconcile old v) = shape v`, and `reconcile empty v = build v`. | P |
| V-2 | **State follows identity.** A node present in old and new at the same identity (position path or key, same kind and state tag) keeps its local state unchanged. A removed identity's state is dropped and it gets exactly one `disappear`; a new identity gets its initial state and exactly one `appear`. Per identity, lifecycle events alternate `appear`, `disappear`. A message from a task is delivered only while its owner is alive: no callback after removal. | P |
| V-3 | **Keyed lists.** With duplicate-free keys, after any insertion, deletion or permutation each surviving key keeps its state. Duplicate keys give a deterministic fallback and a diagnostic. | P |
| V-4 | **Bindings are lawful lenses.** `get (set b v s) = v`; `set b (get b s) s = s`; `set b v (set b w s) = set b v s`; composition preserves the laws. | P |
| V-5 | **One snapshot per frame.** A frame is `present ∘ render ∘ paint ∘ layout ∘ reconcile ∘ view` of a single model value; all messages of one input are folded before the view is rebuilt. | C |
| V-6 | **Memoisation is sound.** Rebuilding with `memo` (keys compared by a lawful `BEq`) gives the same retained tree as rebuilding everything. | P |
| V-7 | **Environment.** The value a node reads for a key is the one set by its nearest enclosing override, else the key's default. | P |
| V-8 | **Message mapping.** `View.map id = id` and `View.map (g ∘ f) = View.map g ∘ View.map f` (up to `shape` and handler behaviour). | P |
| V-9 | **Progress and quiescence.** Each `step` handles at most `Lim.msgsPerFrame` messages; the rest stay queued in order; none is dropped or reordered. If no input is pending, no animation is running and nothing is dirty, `step` requests no frame and no wake-up: an idle app does no work. | P |
| V-10 | **Effects are data.** `update` is pure. `step` outputs exactly the commands `update` returned, in order. | P |
| V-11 | **Lazy containers** (phase 14). For rows of known height, a virtualised list paints the same pixels inside the viewport as the eager list. | P |

### 4.8 A — animation

| ID | Property | Kind |
|---|---|---|
| A-1 | **Interpolation stays in range.** `lerp a b t` lies between `a` and `b` for `t ∈ [0, 1]`; non-overshooting curves map `[0, 1]` into `[0, 1]` with `curve 0 = 0`, `curve 1 = 1`. | P |
| A-2 | **Every animation ends.** At `t ≤ start` the value is `from`; at `t ≥ start + duration` it is exactly `to`. A spring has a deadline computed at start, at most `Lim.springSettle`, after which it is exactly at its target. Repeating animations are a separate type. | P |
| A-3 | **Retargeting is continuous** in value, and in velocity for springs. | P |
| A-4 | **Time is monotone.** Clock readings are clamped so animations never run backwards or jump by more than one cap interval. | P |
| A-5 | **Frames are requested iff needed:** something is dirty, or an animation is running, or messages are pending (with V-9). | P |
| A-6 | **Transactions.** `withAnimation a f` animates exactly the animatable attributes that differ between the trees before and after `f`. | P |
| A-7 | **Animated frames are ordinary frames.** R-1, L-10 and H-1 hold for presented values at every instant. | P |
| A-8 | **Removal transitions.** A leaving node is not hit-testable or focusable, and is gone by the transition's end. | P |

### 4.9 X — accessibility

| ID | Property | Kind |
|---|---|---|
| X-1 | **Derived, never stale.** The accessibility tree is a total function of the retained tree and layout; accessible nodes correspond one-to-one with its nodes, in focus order. | P |
| X-2 | **Every control has a name.** For any view built from the public constructors, each node with an interactive role has a non-empty accessible name. Image-only controls cannot be constructed without a label. | P |
| X-3 | **Same geometry.** An accessible node's bounds are its presented frame in window coordinates. | P |
| X-4 | **Same state.** Checked, expanded, disabled, focused and value come from the same node the painter reads. | C |
| X-5 | **Contrast.** In each built-in theme (light, dark, high-contrast) every declared foreground/background pair reaches a WCAG ratio of at least 4.5 for text and 3 for large text and control boundaries, by a conservative rational lower bound on relative luminance. | D |
| X-6 | **Secret fields do not leak.** The display list, accessibility value and debug dump of a `SecureField` depend only on the number of graphemes of its content; copying from it issues no command. | P (non-interference) |
| X-7 | **Reduce motion.** With the setting on, every animation has duration zero (A-2 gives the final value at once). | P |
| X-8 | **Keyboard and assistive parity.** For each built-in control, pointer activation, keyboard activation and the accessibility action produce the same messages. | P |

### 4.10 B — display protocols and backends

Stated for X11; the Wayland and D-Bus codecs get the same four codec properties.

| ID | Property | Kind |
|---|---|---|
| B-1 | **Decoding is total and bounded.** Every decoder returns a value or a protocol error, never reads past its input, consumes at least one unit on success (so stream parsing terminates), and allocates at most `Lim.displayReply`. | P |
| B-2 | **Requests are well formed.** Each encoded request has the correct opcode, a length field equal to its real length in 4-byte units, and correct padding. `decodeRequest (encode r) = r` against our own model decoder. | P |
| B-3 | **Replies match requests.** Each reply and error is attributed to the request with its sequence number; the number of outstanding requests stays below 2¹⁶ by forced synchronisation. | P |
| B-4 | **Resource ids.** Every id we send lies in the range the server granted, ids of live resources are distinct, and a freed id is not reused while a request naming it is outstanding. | P |
| B-5 | **No use after destroy.** The client sends no request naming a window, pixmap or context it has destroyed. | P |
| B-6 | **Events are validated** before the core sees them (feeds H-3): sizes and coordinates clamped to `Lim`, unknown event codes ignored, strings checked as UTF-8 (T-1). | P |
| B-7 | **Selections.** Clipboard transfers follow a finite state machine; incremental transfers are bounded by `Lim.clipboard`; received text is validated before it reaches the app. | P |
| B-8 | **What is sent is what was rendered** (with R-10). | P |
| B-9 | **Backends agree.** The same program and input trace produce the same frames on headless, X11, Wayland and macOS. | T (conformance suite) |

### 4.11 C — capabilities and information flow

| ID | Property | Kind |
|---|---|---|
| C-0 | **Toolkit footprint.** The toolkit performs no file, network, process or environment operation. Its only effects are the `HostOutput` fields of 3.3. In the shipped driver these are: one connection to the display, the clock, and reading the fonts and authority file named at start-up; and, only for an app that opens an audio session, one connection to the sound server and one read of its cookie file. No `IO` is reachable from an app except through `LeanGtk.Driver`. | C (closed output type) + guard (capability scan, ported from safe-pdf) |
| C-1 | **User activation.** Writing the clipboard, opening a URI, showing a file dialog and starting a drag each need a `UserActivation`. The runtime mints one per genuine input event and checks it at execution against its own record: unknown or older than `Lim.activationWindow` is refused. Hence in every trace, each such effect follows a real input event within the window, **whatever the app does**. | P (over traces) |
| C-2 | **Closed effects.** The built-in commands are a closed inductive type; app-defined effects have the app's own type `ε` and are executed by the host, not by the toolkit. An app can therefore state and prove "this program emits only these effects" by induction on its `update`. | C |
| C-3 | **Grants are values.** A file chosen in a dialog comes back as a grant naming the path and how it was obtained; the toolkit never opens it. | C |
| C-4 | **Drops.** Dropped data is offered to the app only for a drop the user completed over an accepting target, validated and bounded by `Lim.clipboard`. | P |
| C-5 | **No ambient leaks.** Window titles, clipboard contents and accessibility data leave the process only through the commands and trees described above. | C |

### 4.12 P — refinement (the licence to optimise)

| ID | Property | Kind |
|---|---|---|
| P-1 | **Each fast path equals its reference:** `f_fast = f_ref`, installed with `@[csimp]`. | P, one theorem per path |
| P-2 | **Each representation change is a simulation:** `abs (op_fast x) = op_ref (abs x)` and the representation invariant is preserved (arena tree, rope, banded regions, tile grids, atlases). | P |
| P-3 | **Each cache is coherent:** a lookup returns what recomputation would. | P |
| P-4 | **Parallel equals sequential.** | P |
| P-5 | **Handles are safe** (arena tree): a live handle resolves to its node; a stale handle resolves to nothing, never to another node. | P |
| P-6 | **Atlas rectangles** are inside the atlas and pairwise disjoint. | P |
| P-7 | Every golden image is byte-identical before and after each optimisation. | T |

### 4.13 Tested, not proved

Visual quality against Cairo; Unicode conformance files where a kernel-checked run is too
slow; cross-platform equality of frames; frame times, latency and memory; behaviour of real
window managers, compositors and screen readers; the C shims (sanitisers, fuzzing); the stroker
against a geometric definition of a stroke (we prove size and work bounds and totality only).

### 4.14 What the proofs do not say

They say nothing about the Lean compiler and runtime, the operating system, the display
server, the font designer's intent, or whether an app built on the toolkit is correct. They do
not exclude running out of memory or time inside the stated bounds. S-4 bounds recursion depth
but the proof that a given stack size suffices is a test.

### 4.15 M — sound

Added with phase 20. It stands after 4.14 so that the section numbers cited across the code
do not move. A *frame* is one sample per channel.

| ID | Property | Kind |
|---|---|---|
| M-1 | **Formats and time are exact.** `bytes = frames · channels · width`. Decoding then encoding a sample is the identity for each format. Widening a format and narrowing back is the identity; mono → stereo → mono is the identity. Frames due for a duration carry their remainder, so any split of an interval gives the same frames and the same remainder: no drift. | P |
| M-2 | **Gain and mixing never wrap.** A mix is the exact sum of its voices saturated once to `[−32768, 32767]`, so it does not depend on their order. The empty mix is silence; one voice in range is itself. Gain 65536 is the identity bit for bit; gain 0 is silence; a gain of at most unity keeps every sample in range. A fade is monotone and reaches its target exactly at its last frame. | P |
| M-3 | **Resampling is exact in count and bounded in value.** `n` input frames at ratio `p/q` give `⌊(phase + n·p)/q⌋` output frames; resampling a stream in chunks equals resampling it whole. Each output sample is an average or an interpolation whose non-negative weights sum to exactly one, so it lies between the smallest and largest input it reads. Ratio 1 is the identity; a constant input gives a constant output. | P |
| M-4 | **Sound files are untrusted.** WAV decoding is total and bounded: every offset and size is checked, unknown chunks are skipped, at most `Lim.audioClip` bytes are accepted. A hostile file gives an error or a clip whose data length is a whole number of frames. `decode (encode clip) = clip`. | P; 10⁵ mutated files: T |
| M-5 | **Queues are bounded and account for every frame.** In every reachable state `accepted = delivered + queued + dropped` and `queued ≤` the stream's cap `≤ Lim.audioQueue`. Delivered frames are accepted frames in order, none twice; with no drop they are a prefix. Overflow follows the stream's stated policy and is counted. When a device that must be fed asks for more than is queued, the rest is exact silence and one underrun is counted. | P |
| M-6 | **The sound-server codec is total and bounded** (B-1) **and well formed** (B-2): decoders never read past their input, consume at least one byte on success, and accept at most `Lim.audioReply` bytes per frame; each encoded frame's length field equals its payload; `decodeRequest (encode r) = r` against our own model decoder. | P |
| M-7 | **Protocol discipline.** (a) Each reply is attributed to the request with its tag; tags of outstanding requests are distinct and their number is bounded. (b) **Credit:** the bytes written to a stream never exceed the bytes the server asked for, and every write is a whole number of frames. (c) **Lifetime:** nothing is sent for a stream before its creation reply or after its deletion or kill. (d) Every server message, including unknown commands and malformed values, gives a new state or a protocol error. | P |
| M-8 | **What is sent is what was queued.** The audio bytes sent on a stream are exactly the encoding of the frames delivered from its queue after gain and conversion, in order. | P for the pure path; against real servers: T |
| M-9 | **Closed footprint.** The request type has no constructor that opens a record stream, loads a module, uploads a sample, or changes another client, a sink or a default. The session connects only to a local Unix socket named at start-up and reads only the cookie file named at start-up. Sound is produced only from frames the app wrote. | C (closed types, capability scan) |
| M-10 | **Quiescence.** With no stream open, or every stream paused and drained, the session writes no bytes and asks for no wake-up. | P; 0 wake-ups in 5 s: T |
| M-11 | **Backends agree.** The same requests and the same schedule of device demands give the same PCM bytes on the null, sound-server and macOS paths. | T (conformance); the pure pipeline is shared: C |

S-1…S-7 apply to the sound layer unchanged: total, no `Float`, bounded work and size. S-5
extends to sound: golden WAV files are byte-identical on all three platforms.

Not claimed: anything about latency, drift against the display clock, or what the listener
hears. The sound server and the device are outside the proofs (4.14).

---

## 5. API design

### 5.1 Principles

1. **A view is a function of the model.** No widget objects to keep in sync.
2. **Nothing is stringly typed.** Messages, bindings, environment keys, symbols, commands and
   shortcuts are typed values.
3. **Handlers return messages; they do not mutate.** Re-entrancy cannot arise.
4. **Effects are requests.** `update` returns commands; the toolkit or the host carries them out.
5. **Accessibility, right-to-left, text scale and dark mode are on by default.**
6. **Plain Lean.** The builder is ordinary `do` notation; modifiers are ordinary functions;
   there are two macros (`bind%`, `stateful%`) and one command (`#preview`).

What this removes compared with GTK:

| GTK mechanism | Failure it allows | Here |
|---|---|---|
| reference counts, floating references, weak pointers | leaks, use after free | values; identity paths (V-1, V-2, P-5) |
| `g_signal_connect` with a name and `user_data` | wrong signature at run time, dangling closures | typed handlers; closures die with the view (V-2) |
| properties, actions, CSS classes, icon names, builder ids as strings | silent mismatch | constructors and enums |
| main-thread-only objects | races | no shared mutable state (3.3) |
| handlers that change the tree during dispatch | invalidated iterators | messages applied after dispatch (H-2) |
| size-allocation loops | hangs, warnings | single pass (L-6) |
| widget state drifting from the model | stale UI | V-1, V-5 |
| optional accessibility | unlabeled controls | X-2 |

What it takes from Swift and SwiftUI:

| Swift mechanism | lean-gtk | Backed by |
|---|---|---|
| result builders, `some View` | `View μ`, `do` blocks, `Group` | — |
| `@State` | `stateful%` local state of any `Storable` type | V-2 |
| `@Binding`, `$model.field` | `Binding`, `bind% s.field` | V-4 |
| `@Environment` | typed `EnvKey` | V-7 |
| `Layout` protocol | `Layout` + `LawfulLayout` | L-14 |
| `withAnimation`, springs, transitions | same vocabulary | A-1…A-8 |
| gestures | recognisers, composable | H-6 |
| `.task { }` | `.task`, cancelled on disappear | V-2 |
| `@MainActor`, `Sendable` | not needed: one pure `step` | 3.3 |
| optionals instead of null | `Option` | S-3 |
| Dynamic Type, Dark Mode, right-to-left | environment | L-7, L-8, X-5 |
| SF Symbols | `Symbol` enum with bundled outlines | no missing icon |
| Xcode Previews | `#preview` in the editor | — |
| XCUITest | `UITest`, deterministic, headless | S-5 |

### 5.2 Views

`View μ` is a block of nodes that emit messages of type `μ`. The syntax below was checked on
the pinned toolchain; the probe is [docs/probes/ViewDsl.lean](docs/probes/ViewDsl.lean).

```lean
import LeanGtk
open LeanGtk

structure Counter where
  count : Nat := 0
  name  : String := ""

def counterView (s : Counter) : View (Update Counter) :=
  (VStack (spacing := 12) do
    Text s!"Hello, {s.name}" |>.font .title
    TextField "Your name" (bind% s.name)
    HStack do
      Button "−" (fun s => { s with count := s.count - 1 }) |>.disabled (s.count == 0)
      Text (toString s.count) |>.monospacedDigits
      Button "+" (fun s => { s with count := s.count + 1 })
    if s.count > 10 then
      Label "That is a lot" (symbol := .exclamationmarkTriangle) |>.transition .opacity
    for tag in s.name.splitOn " " do
      Chip tag)
  |>.padding 20
  |>.animation .spring (value := s.count)

def main : IO UInt32 :=
  App.run (App.simple (title := "Counter") (init := ({} : Counter)) counterView)
```

Rules the probe established (also in the ledger's Gotchas):

* A block is `ViewM μ PUnit`; `View μ` abbreviates it. A function that *takes* a block declares
  the parameter as `ViewM μ PUnit`, first among the positional parameters, so named arguments
  can precede the block.
* A bare block needs a container: `Group do …`.
* A postfix modifier after an unparenthesised block binds to the block's last statement.
  Parenthesise the container, as above.
* `if`, `if … else`, `match`, `for` and `let` work inside blocks as in any `do`.

### 5.3 State

* **Model.** One value of the app's type `σ`, changed only by `update`.
* **Simple apps.** `Update σ := σ → σ`; handlers are state transformers
  (`App.simple`).
* **Larger apps.** A message type and `update : μ → σ → σ × List (Cmd μ ε)`.
* **Bindings.** `Binding α μ := { get : α, set : α → μ }`. `bind% s.a.b` builds one from a
  field path. Combinators: `.field`, `.map` (isomorphism), `.index` (bounds-checked), `.some`.
* **Local state.** `stateful% (init) fun state setState => …` keeps view-local state (a
  disclosure being open, a draft text) in the retained tree, keyed by identity. The state type
  needs `Storable` (derivable): the store holds a typed universe of values, so no unsafe cast
  is needed, and local state can be saved and restored.
* **Identity.** Position in the block, or `.id key`; `ForEach items (key := ·.id) fun item => …`
  for collections.
* **Toolkit state** (scroll offsets, carets, pressed and hovered flags, running animations)
  lives in the retained tree and never appears in the model unless the app binds it.

### 5.4 Layout

`HStack`, `VStack`, `ZStack`, `Grid`, `Spacer`, `Divider`, `ScrollView`, `LazyVStack`,
`.padding`, `.frame (minWidth := …) (maxWidth := .infinity)`, `.aspectRatio`, `.overlay`,
`.background`, `.alignmentGuide`, `.layoutPriority`, `.flex`. Leading and trailing, never left
and right. A custom layout:

```lean
structure Flow where
  spacing : Len := 8

instance : Layout Flow where
  layout self children c := …        -- each child laid out once

instance : LawfulLayout Flow where
  size_within     := by …            -- L-1
  children_inside := by …            -- L-2
  each_child_once := by …            -- L-6
```

Without the second instance, `Flow` is used as `Layout.clamped Flow`.

### 5.5 Style

Semantic tokens (`.foreground .secondary`, `.background .surface`, `.tint .accent`), a type
scale (`.font .title`), three built-in themes, `Symbol` icons, control styles
(`.buttonStyle .prominent`). The environment carries colour scheme, contrast, direction, text
scale, reduce-motion and locale; `.environment key value` overrides a subtree.

### 5.6 Animation and gestures

```lean
Button "Shuffle" (withAnimation (.spring (response := 0.35) (damping := 0.8)) Msg.shuffle)
card |>.offset s.drag |>.gesture (Drag.onChanged Msg.dragged |>.onEnded Msg.dropped)
row  |>.transition (.move (edge := .trailing) |>.combined .opacity)
```

Implicit animation with `.animation curve (value := x)`; curves `.linear`, `.easeIn`,
`.easeOut`, `.easeInOut`, `.spring`; gestures `Tap`, `DoubleTap`, `LongPress`, `Drag`,
`Hover`, `Magnify`, composed with `.simultaneously`, `.sequenced`, `.exclusively`.

### 5.7 Programs, commands, subscriptions

```lean
structure Program (σ μ ε ρ : Type) where
  init          : σ × List (Cmd μ ε)
  update        : μ → σ → σ × List (Cmd μ ε)
  scene         : σ → Scene μ                    -- windows, menus, commands
  subscriptions : σ → List (Sub μ) := fun _ => []
  onEffect      : EffectId → ρ → Option μ := fun _ _ => none
```

`Cmd μ ε`: `.app (e : ε)` (host-interpreted), `.task (t : Task μ)`, `.after (d) (msg)`,
`.clipboardWrite (act) (text)`, `.clipboardRead (k : String → μ)`, `.openDialog (act) …`,
`.focus (id)`, `.announce (text)`, `.closeWindow`, `.quit`. `Sub μ`: `.frames (f : FrameInfo → μ)`,
`.every (d) (msg)`, `.rawKeys (f : KeyEvent → μ)`, `.windowEvents …`, `.appearance …`.

### 5.8 How the two consumers will look

A document viewer keeps its effects first-order, so its own capability theorems apply:

```lean
inductive Fx | pickAndRead | render (page : Nat) (zoom : Rat) | save (g : Grant)

def update : Msg → Model → Model × List (Cmd Msg Fx)
  | .openClicked _,     m => (m, [.app .pickAndRead])
  | .copyClicked act,   m => (m, [.clipboardWrite act m.selectionText])
  | .tileReady k img,   m => (m.storeTile k img, [])
  | .zoomed z,          m => ({ m with zoom := z }, (m.missingTiles z).map fun t => .app (.render t.page z))
  | …

def pages (m : Model) : View Msg :=
  TiledCanvas (content := m.layout) (tiles := m.tileFor) (onVisible := Msg.visible)
    |>.overlay (SelectionBands m.selection)
    |>.contextMenu (pageMenu m)
```

An emulator keeps its session uniquely referenced and drives it from the frame clock:

```lean
def update : Msg → Session → Session × List (Cmd Msg Fx)
  | .frame info, s => let (s, pcm) := s.runUntil info.time; (s, [.app (.audio (.write 0 pcm))])
  | .key e,      s => (s.setPad e, [])

def view (s : Session) : View Msg :=
  PixelView (.indexed s.frame nesPalette 256 240) (scaling := .letterboxNearest) |>.focusable

def program : Program Session Msg Fx Audio.Status where
  init := …
  update := update
  scene s := Window "NES" (view s)
  subscriptions _ := [.frames Msg.frame, .rawKeys Msg.key]
```

Section 5.10 gives `Fx`, the request that opens the stream, and the sound session.

### 5.9 Tests and previews

```lean
def counterTest : UITest Unit := do
  let app ← launch (App.simple (init := ({} : Counter)) counterView)
  app.tap (.button "+")
  app.type (.textField "Your name") "Ada"
  app.expect (.text "Hello, Ada")
  app.expectSnapshot "counter-ada"

#preview counterView { count := 3, name := "Ada" }     -- rendered in the editor's infoview
```

Elements are found by role and accessible name, so a test that passes also shows the control
is reachable by assistive technology.

### 5.10 Sound

Sound is a sibling module (decision 12 of section 10). An app asks for it with values of the
closed type `Audio.Request`, carried in its own effect type through `Cmd.app`; the host hands
them to an audio session. `Runtime.step`, `HostOutput`, `Cmd` and `Sub` do not change. The
types below were checked on the pinned toolchain; the probe is
[docs/probes/SoundApi.lean](docs/probes/SoundApi.lean), and the design is in
[docs/sound-plan.md](docs/sound-plan.md).

```lean
namespace LeanGtk.Audio

structure Spec where
  rate     : Nat          := 48000        -- frames per second
  channels : Channels     := .stereo      -- .mono | .stereo
  format   : SampleFormat := .s16le       -- .u8 | .s16le

structure StreamConfig where
  latency  : Duration := 80000000         -- target, 80 ms
  maxQueue : Duration := 250000000        -- cap of the local queue
  overflow : Overflow := .flush           -- .dropNewest | .dropOldest | .flush

inductive Request where                   -- closed; nothing here records
  | start (id : StreamId) (spec : Spec) (cfg : StreamConfig := {})
  | write (id : StreamId) (pcm : ByteArray)      -- interleaved, whole frames
  | pause (id : StreamId) (paused : Bool)
  | flush (id : StreamId)
  | gain  (id : StreamId) (q16 : Nat)            -- 65536 is unity
  | query (id : StreamId)
  | stop  (id : StreamId) (drain : Bool := true)

structure Status where                    -- the answer to start, query and stop
  state     : StreamState                 -- closed | starting | playing | paused | failed
  accepted delivered queued dropped underruns : Nat   -- frames; M-5 relates them
```

The emulator of 5.8 with sound:

```lean
inductive Fx | audio (r : Audio.Request)

def update : Msg → Session → Session × List (Cmd Msg Fx)
  | .frame info, s => let (s, pcm) := s.runUntil info.time; (s, [.app (.audio (.write 0 pcm))])
  | .sound st,   s => ({ s with sound := st }, [])
  | .key e,      s => (s.setPad e, [])

def program : Program Session Msg Fx Audio.Status where
  init := (…, [.app (.audio (.start 0 { rate := 44100, channels := .mono }))])
  update := update
  scene s := Window "NES" (view s)
  subscriptions _ := [.frames Msg.frame, .rawKeys Msg.key]
  onEffect _ st := some (.sound st)

def main : IO UInt32 :=
  Driver.Audio.withSession { applicationName := "nes-lean" } fun sound => do
    return (← Driver.run program cfg (effect := fun | .audio r => sound.handle r)).code
```

`start`, `query` and `stop` are answered with the stream's `Status`, which comes back through
`onEffect`; it is part of the input trace, so a replay needs no sound device. `write` and the
other requests are only acknowledged. A failure is silence, never an error for the app: with
no server, a refused connection or a killed stream the session switches to a null device that
consumes frames at the nominal rate, and reports the reason in the next `Status`.

Clips and voices sit on top: `Audio.Clip.ofWav bytes` decodes untrusted bytes; `Voices.play
clip`, `.stop` and `.loop` keep a bounded pool; each frame the app writes `voices.render n` to
a stream. The toolkit never opens a sound file: the app supplies bytes, as with images (C-3).

Tests need no device: `LeanGtk.Test.Audio.run` feeds the requests a program emitted to a
capture device and returns the PCM, which is compared with a golden WAV file.

---

## 6. Specification and proof strategy

### 6.1 Where statements and proofs live

* A guarantee is `def <name> : Prop` in `LeanGtk/Spec/<Category>/<Group>.lean` with a docstring
  in plain language that starts `PRIMARY SPEC` or `SECONDARY SPEC` and cites its ID from
  section 4. Categories: `Security`, `Privacy`, `Stability`, `Correctness`.
* Exactly one `theorem <name> : Spec.<name>` in `LeanGtk/Proofs/<Category>/<Group>.lean`
  proves it, usually by restating a lemma proved next to the code.
* Code under `LeanGtk/<Layer>/` contains the lemmas it needs for itself (bounds, invariants,
  `fast = ref` equalities with `@[csimp]`). It imports neither `Spec` nor `Proofs`.
* `specs.csv` at the repository root lists every PRIMARY spec (folder, topic, description,
  Lean name). It is generated, never edited by hand.
* A theorem whose proof uses `bv_decide` is not a spec (it adds a native axiom).

### 6.2 Integrity rules

Verified tree = everything under `LeanGtk/` except `LeanGtk/Driver/` and `LeanGtk/Dev/`.

* Forbidden there: `IO`, `partial`, `unsafe`, `extern`, `implemented_by`, `axiom`, `sorry`,
  `panic!`, `unreachable!`, any `!` accessor, `native_decide`, `decide +native`, `bv_decide`
  in `Proofs`, `Float`, iteration over a hash map where order can reach an output.
* Forbidden everywhere: `sorry`, `skipKernelTC`.
* No Lake dependency. Adding one needs a Decisions entry.
* A requirement or theorem that cannot be met as stated is never weakened silently: leave it
  out, record the obstacle in the ledger, split the task.

### 6.3 Patterns (details in `docs/proof-patterns.md`, ported from safe-pdf)

1. **The triple:** a simple specification function, an efficient implementation, an equality
   theorem. The slow version stays.
2. **Lawful classes:** `LawfulLayout`, `LawfulLens`, `LawfulAnimatable`. Global theorems are
   parametric in lawful instances; unlawful ones go through a clamping wrapper.
3. **Denotation first** for display lists: prove algebra on `⟦·⟧`, then renderer = denotation.
4. **State machines** for everything interactive: explicit state type, total transition
   function, invariants proved by induction over traces.
5. **Fuel from `Limits`** with a lexicographic measure where structural recursion is not
   available; running out is an error value, and fuel adequacy is a theorem.
6. **Counted twins** for work bounds (`fooCounted` returns the result and a step count;
   `fooCounted_fst = foo`, `fooCounted_snd ≤ bound`).
7. **`@[csimp]`, never `implemented_by`.**
8. **Imperative kernels** (in-place `ByteArray` loops) are written as tail-recursive functions
   with `uset`/`uget` and bound proofs, or in `StateM` and verified with `Std.Do` (`mvcgen`).
9. **Port, do not re-derive.** Where safe-pdf already has proved code (geometry, flattening,
   fill, stroke, inflate, TrueType), copy it with its proofs and record the source commit and
   files in `docs/ported-code.md`.

### 6.4 Tools

`omega`, `grind`, `simp`, `decide`, `fun_induction`, `Std.Do`. There is no Mathlib. Agents use
the `lean-lsp` MCP tools as the proof loop and `lake env lean` / `lake build` as the final
check (CLAUDE.md).

---

## 7. Phased roadmap

One phase is one stacked pull request. A phase is finished when its exit criterion has been
run and its evidence recorded. Tasks, their dependencies and file ownership are in the ledger.
Phase 20 (sound) is the exception to the stacking: its branch is cut from `main` and its pull
request is independent of the performance phases 16–19 (ledger, Decisions).
Phase 23 (consumer requests) is cut from the branch of pull request #38, on which its issues
build; its design is `docs/requests-plan.md`.
Phase 24 (three more requests) follows pull request #50, which fixed the first of its issues; its
design is `docs/requests-plan-2.md`.
Phase 25 (the clipboard on Wayland) is stacked on phase 24; its design is
`docs/wayland-clipboard-plan.md`.
Phase 26 (macOS: a choice in the menu bar is not lost, issue #54; frames keep up with the input,
issues #59 to #61) follows phase 25; its designs are `docs/menu-choice-plan.md` and
`docs/macos-frames-plan.md`.

| # | Phase | Exit criterion |
|---|---|---|
| 0 | Infrastructure | `lake build` and `lake exe tests` pass on the skeleton; `scripts/check-hygiene.sh` passes and `scripts/test-hygiene.sh` shows every planted violation is caught; `docs/probes/ViewDsl.lean` passes the single-file check; CI is green on the pull request. |
| 1 | Foundations | G-1…G-4, R-6 and R-10 are proved and listed in `specs.csv`; property tests run in `lake exe tests`; `lake exe lgtk-snap test-card` writes a PNG that equals its golden byte for byte and that `scripts/png-check.py` decodes to the same pixels. |
| 2 | Raster and display lists (reference) | G-5, R-0…R-5, R-7, R-8, R-11 are proved; at least 30 scene goldens match; PNG decode∘encode is proved the identity; `scripts/cairo-diff.sh` reports mean absolute error ≤ 2/255 over 1 000 random paths, or skips cleanly where Cairo is absent. |
| 3 | Text (reference) | T-1…T-7 and T-9 are proved; `GraphemeBreakTest.txt` passes completely; the bundled fonts parse and 20 paragraph goldens match; 10⁵ mutated fonts yield only errors or valid outlines within the time bound. |
| 4 | Layout | L-1…L-14 are proved for every built-in container; 40 layout goldens match; the executable checkers agree with the theorems on 10⁴ random trees. |
| 5 | Views, state, reconciliation | V-1…V-8 are proved; every code example of section 5 compiles in `Tests/Api/PlanExamples.lean` (elided parts `…` filled in; examples that need later phases are added by those phases); `#preview` renders a view to a PNG. |
| 6 | Input, runtime, headless | H-1…H-8, H-10, V-9, V-10, A-5, C-1 and C-2 are proved; the Counter, Form and Todo apps pass scripted headless tests with golden frames; replaying a recorded trace reproduces every frame; 10⁵ random raw event streams break no invariant checker. |
| 7 | X11 backend | B-1…B-6, B-8 and C-0 are established; `scripts/x11-smoke.sh` opens the Counter on a private Xvfb, clicks and types with `xdotool`, and the screenshot equals the headless golden in the content area; 10⁵ mutated server streams cause no crash and no allocation beyond the limit; the pixel demo presents 256×240 frames at an average of at least 60 per second. |
| 8 | Widgets I, themes, accessibility tree | every Tier 1 control has scripted tests, including keyboard-only operation; X-1…X-6, X-8, L-8, L-9 are established; the gallery's goldens match in 3 themes × 2 text scales × 2 directions. |
| 9 | Animation | A-1…A-4, A-6…A-8 and X-7 are proved; animated demos match goldens at fixed timestamps; an idle Counter on X11 presents 0 frames in 5 s. |
| 10 | Windows, menus, dialogs, navigation | H-5 (modal scopes), H-7, B-7, C-3 and C-4 are proved; the Notes demo (two windows, menus, shortcuts, sheet, file chooser, clipboard, drop) passes scripted tests headless and on Xvfb; a second Lean X11 client reads back the clipboard text. |
| 11 | Text editing and international text | T-3 (full editor), T-8 and H-10 are proved; `LineBreakTest.txt`, `BidiTest.txt` and `BidiCharacterTest.txt` pass for all implemented classes with exclusions listed; the editor demo passes scripted tests. |
| 12 | Linux integration | the D-Bus codec has B-1 and B-2; a Lean test client reads the Gallery's accessibility tree over AT-SPI and it equals the in-process tree; colour scheme, text scale, reduce-motion and scale factor changes re-render correctly in scripted tests. |
| 13 | macOS and Wayland | the macOS CI job builds, passes the headless suite and a native smoke test with frame read-back; the Wayland smoke test passes under a headless compositor, or a Blocked entry explains what is missing; the conformance suite (B-9) passes on every available backend. |
| 14 | Consumer readiness | every R-PDF and R-NES row has a passing test or demo named in `docs/migration/*.md`; `apps/PdfShellDemo` and `apps/NesShellDemo` run on X11 and headless; V-11 is proved; the public API is frozen as 0.9. |
| 15 | Performance baseline | `scripts/bench.sh` runs scenes S1–S8 and writes `docs/perf/baseline.md` with times and profiles; the codegen guard and the fast-versus-reference differential fuzzer run in the gate; targets of section 8 are confirmed or amended by a Decisions entry. |
| 16 | Fast kernels | each kernel has its P-1 theorem; all goldens are byte-identical; S1 full-frame raster is at least 10× faster than baseline; R-NES-8 holds for the blit path. |
| 17 | Incremental pipeline | P-1/P-3 theorems for every cache; 10⁵ random frames identical between the fast and the reference pipeline; S2, S4, S5, S7 meet their targets; idle work is zero. |
| 18 | Data structures and memory | P-2, P-5, P-6 are proved; resident memory stays within 1 MiB over 10⁴ frames of S3 and S6; S8 meets its target. |
| 19 | Parallelism and presentation | P-4 is proved; shared-memory presentation and vsync pacing work on X11 with fallbacks; S1 at 3840×2160, S3 jitter and S6 meet their targets. |
| 20 | Sound | M-1…M-8 and M-10 are proved and listed in `specs.csv`, and M-9 holds by its closed types and the capability scan; `scripts/test-audio.sh` plays a known pattern through a private PulseAudio pipe sink and reads back exactly those bytes, and passes against pipewire-pulse where it is installed; 10⁵ mutated server streams and 10⁵ mutated WAV files cause no crash and no allocation beyond the limit; Lantern Bay plays 60 s at 60.0988 Hz on the private server with no underrun after the first second at the default latency, or the default is amended by a Decisions entry with the measurement; with no stream open the worker makes 0 wake-ups in 5 s; with no sound server the demo runs silently and reports why; the macOS job passes the offline-render comparison; the conformance suite (M-11) passes on every available path. |
| 21 | Release 1.0 | fuzz campaigns run clean for 24 CPU-hours; shims pass ASan/UBSan; every property of section 4 is proved or listed as deferred with a reason in `docs/safety.md`; the final benchmark report is written; `v1.0.0-rc1` is tagged. |
| 22 | Windows | the library, the test runner and the demos build on `windows-x86_64` in a CI job, which passes every suite but those listed with a reason, with goldens byte-identical to the other systems; on the Windows virtual machine Counter opens in a window, is clicked and typed into by a script, and its read-back equals the headless golden; Lantern Bay plays there with sound, and Coast atlas is sharp at 100 %, 150 % and 200 % scale; the conformance suite (B-9) passes on the Win32 path; every byte from Windows goes through a total decoder with B-1; `docs/safety.md` covers the new driver and names the machine of the evidence; a person has used two demos on it. |
| 23 | Consumer requests | every issue of the table in `docs/requests-plan.md` §2 has all its rows done, and each item of its "What would be enough" list has a test or a statement by name, or is a known limit with its reason in `docs/safety.md`; the gate passes, and the CI jobs `gate`, `macos` and `windows` are green on the last commit; `scripts/check-api.sh` shows additions only; a small package that requires lean-gtk builds and runs its own `Tests` modules in CI; an effect answered 200 ms later from another thread arrives once on X11, macOS and Windows while the idle test still counts 0 wake-ups; `scripts/test-portal.sh` chooses a file through a private portal; a person has made the checks of `docs/requests-plan.md` §8 on a Mac, or each one not made is listed under "Never tried". |
| 24 | Consumer requests, second round | every item of the "What would be enough" lists of #47, #48 and #49 has a test or a statement by name in `docs/requests-evidence.md`, or is a known limit with its reason in `docs/safety.md`; on a private X server with the layout `de`, AltGr+Q and AltGr+E typed into a text field give `@` and `€`, and with `de,ru` the second layout still types its own letters; a `UITest` selects a word in a `TextEditor.editable`, copies it, moves the caret and pastes it, and two programs on X11 exchange a word between their fields with Control+C and Control+V; the gate passes, and the CI jobs `gate`, `macos` and `windows` are green on the last commit, with the paste into a field checked in `macos` and `windows`; `scripts/check-api.sh` shows additions only. |
| 25 | The clipboard on Wayland | a program on the Wayland driver copies and pastes text: under a private Weston with a seat, `scripts/wayland-clipboard.sh` passes every check of `docs/wayland-clipboard-plan.md` §5.9 (a word copied in a field of one lean-gtk program is pasted in a field of a second one, cut, a secure field, `Cmd.clipboardWrite` and `Cmd.clipboardRead` from a click, 3 MiB to itself, and owners and readers that stall or end leave the program running); the statements of §5.3 to §5.8 are proved, and `wayland_refusals_harmless` keeps its text; every limit of §5.1 is in `docs/safety.md`; the gate passes, and the CI jobs `gate`, `macos` and `windows` are green on the last commit, with `scripts/wayland-clipboard.sh` run in `gate`; `scripts/check-api.sh` shows additions only. |
| 26 | macOS: a menu choice is not lost, and frames keep up with the input | a choice in the macOS menu bar reaches the program although frames were drawn between the choice and its reading: `scripts/test-macos-driver.sh` passes every check of `docs/menu-choice-plan.md` §5.5, with a stand-in for AppKit in `gate` and on a real menu in `macos` (every choice of a row that is unchanged arrives, also when another row changed; a choice of a row that was disabled or renamed gives no message and is counted in `Stats.refused`); an accessibility action of an older tree reaches its view, or is counted (§5.6); the statements of §5.3, §5.4 and §5.6 are proved, and `menu_activation_mint`, `menu_choice`, `menu_record` and `menu_activation_trace` keep their text; `docs/safety.md` says what the revision stands for, how many older menus are remembered and what is counted; frames on macOS keep up with the input: records that wait while a frame is built are merged by the rule of `docs/macos-frames-plan.md` §5.3 unless the program turns that off, a publication that changes no pixel is not presented and is counted, and `scripts/test-macos-driver.sh` passes every check of that document's §5.5, with a stand-in in `gate` and with a real window in `macos`; its statements of §5.2, §5.3 and §5.4 are proved, and the statements named in its §6 keep their text; the scenes `S10.*` are in the benchmark, each experiment of its §5.7 to §5.9 has a record under `docs/perf/experiments/` with a verdict by Plan.md §8.1, and no golden changed; `docs/safety.md` says what is merged, what never is and what is counted; the gate passes, and the CI jobs `gate`, `macos` and `windows` are green on the last commit; `scripts/check-api.sh` shows additions only. |

---

## 8. Performance plan (phases 15–19)

### 8.1 Rule

An optimisation is admitted only with all four: (1) a theorem of kind P-1…P-6, (2) byte-identical
goldens, (3) a measured gain under the protocol below, (4) no regression above 2 % on any other
scene. An experiment that fails (3) is reverted, and its verdict is kept in
`docs/perf/experiments/<id>.md`. Negative results are results.

### 8.2 Protocol

Write the expected gain and its reason before measuring. Build both arms from one commit.
Run at least ten interleaved rounds per scene on a quiet machine; report medians and a 95 %
interval. Profile with `gdb` sampling over all threads (`perf` does not work in the sandbox).
Record machine, commit and command lines.

### 8.3 Scenes and targets

Reference machine: the development sandbox (aarch64, 8 cores). Targets are for the end of
phase 19; phase 15 may amend them through a Decisions entry once the baseline is known.

| Scene | What | Target |
|---|---|---|
| S1 | settings form, 1280×800, full cold frame | ≤ 6 ms (≤ 25 ms at 3840×2160) |
| S2 | list of 10⁵ rows, scrolling | ≤ 8 ms per frame at p95 |
| S3 | 256×240 indexed buffer at 3×, 60.0988 Hz | toolkit ≤ 2 ms per frame; pacing jitter ≤ 1 ms at p95 |
| S4 | four page images at 150 % on 1920×1080, scrolling | ≤ 8 ms per frame at p95 |
| S5 | typing in a 10⁴-line editor | key to present ≤ 8 ms at p95 |
| S6 | 50 layers animating opacity and offset | 60 frames per second sustained |
| S7 | live resize between 1280×800 and 1920×1080 | ≤ 16 ms per frame |
| S8 | process start to first frame, Counter | ≤ 100 ms |
| S9 | eight voices resampled and mixed to 48 000 Hz stereo (phase 20) | ≤ 2 % of one core; provisional, confirmed or amended by task 20.22 |
| idle | Counter, no input, 5 s | 0 frames, 0 wake-ups |
| memory | Counter resident set | ≤ 40 MiB |

### 8.4 Catalogue

| Area | Optimisation | Theorem |
|---|---|---|
| arithmetic | `Int32`/`Int64`/`UInt32` in hot loops, with ranges from `Limits` | P-1 (G-4) |
| fill | sparse coverage accumulation, spans, opaque row fills | P-1 (R-7) |
| blend | SWAR source-over, opaque and transparent short cuts, `uset` loops | P-1 (R-6) |
| images | row replication for integer scales, single-pass format conversion | P-1 (R-8, R-10) |
| paint | gradient tables, analytic rounded rectangles and borders | P-1 |
| glyphs | coverage cache by size and subpixel bucket, atlas | P-3, P-6 (R-9) |
| text | shaping and paragraph caches, incremental re-layout after edits | P-3 |
| display list | retained per node, incremental paint | P-3 |
| render | damage-driven repaint, partial present | R-4 |
| scroll | tile grid, scroll blit by whole pixels | P-3, R-7 (translation) |
| animation | layer cache: composite only | P-3 |
| overdraw | occlusion culling | R-5 |
| layout | cache and relayout boundaries | L-5 |
| views | dirty flags, memo, keyed diff with minimal moves | V-6, P-1 |
| lists | virtualisation with O(visible) work | V-11 |
| input | motion coalescing | H-9 |
| tree | arena with generational ids, structure of arrays | P-2, P-5 |
| text buffer | rope or piece table | P-2 |
| regions | banded rectangle lists | P-2 |
| memory | scratch buffer reuse, in-place updates checked by the codegen guard | P-1 |
| start-up | lazy font tables and icons | P-3 |
| cores | parallel tile rasterisation on `Task`s | P-4 |
| present | MIT-SHM, Present extension, vsync clock; IOSurface on macOS | R-10 (tested for the C part) |
| experiments | GPU compositing of cached layers; native SIMD kernels | only behind a Decisions entry; never in the default verified build |

---

## 9. Testing and evaluation

* **Unit and property tests** (`Tests/`, own small property-testing kit with a deterministic
  generator and reported seeds).
* **Golden images**: PNG files compared byte for byte; `LGTK_GOLDEN_UPDATE=1` regenerates.
* **Golden sound**: WAV files under `Tests/golden/audio/`, compared byte for byte in the same
  way.
* **A private sound server**: `scripts/with-pulse.sh` starts one with a pipe sink, as
  `with-xvfb.sh` does for X; the end-to-end test reads back exactly the bytes it sent, and an
  adversarial fake server sends malformed frames. The user's sound server is never used.
* **Scripted UI tests** with the headless backend; the same scripts run on Xvfb.
* **Trace replay**: recorded input traces are regression tests.
* **Differential tests**: fast versus reference pipeline; filler versus Cairo; PNG against an
  independent decoder.
* **Conformance files**: Unicode break and bidi tests, pinned by hash.
* **Fuzzing**: fonts, PNG, event streams, server byte streams, D-Bus messages, sound-server
  streams, WAV files.
* **Checkers as tests**: every layout and tree invariant also exists as an executable
  checker, run on random inputs and available as a debug overlay.
* **Guards**: hygiene, axioms, environment scan, capability scan, `specs.csv` in sync,
  codegen (from phase 15).
* **CI**: Linux (build, tests, guards, Xvfb smoke), macOS from phase 13.

---

## 10. Decisions made, and open questions

Made (change them by editing this file; agents record deviations in the ledger):

1. Rebuild, do not bind. Roles, not API compatibility (1.2).
2. The X11 and Wayland clients are written in Lean at the wire level. On Linux no system
   library is linked. Reasons: the trusted C shrinks to a socket shim, the server becomes an
   untrusted peer behind proved decoders, and Lake's linker friction disappears.
3. Sans-IO runtime (3.3).
4. No `Float`; exact and fixed-point arithmetic (3.5).
5. Single-pass box-constraint layout (4.5).
6. Model/update/view with commands as data, plus view-local state through `Storable` (5.3).
7. Statements separate from proofs; `specs.csv` (6.1).
8. Toolchain `leanprover/lean4:v4.36.0`, no Lake dependencies.
9. Licence MIT, as in safe-pdf and nes-lean.
10. Pinned inputs, fetched from GitHub and verified by SHA-256: Unicode Character Database
    files and test files (version fixed by task 3.1); Inter and JetBrains Mono (SIL OFL);
    Lucide icons (ISC); the Compose table subset (phase 11). Proved code ported from safe-pdf
    starts from commit `c5e694d`.
11. CPU rendering is the default and the only verified path.
12. Sound is a sibling module: PCM output only, requests through the app-effect hook, the
    sound-server client written in Lean, AudioToolbox through a shim, no recording (4.15,
    5.10; agreed on 2026-12-22, design in `docs/sound-plan.md`).

Open (non-blocking; defaults apply until the human answers in the ledger):

* **Wayland in the sandbox:** may `weston` be installed from the Debian mirror for the smoke
  test (default: yes, try; otherwise Blocked entry)?
* **macOS runner:** is a GitHub macOS runner available to this private repository (default:
  assume yes)?
* **Bundled fonts and icons:** Inter, JetBrains Mono and Lucide (default), or others?
* **Consumer migrations:** done by whom and when (default: after phase 14, in their own
  repositories, outside this ledger)?

---

## 11. Risks

| Risk | Mitigation |
|---|---|
| Text is a project in itself | staged: simple shaper first, UAX algorithms in phase 11, complex scripts Tier 2; fonts treated as hostile from day one |
| The reference pipeline is too slow to use before phase 15 | demos stay small; the pixel demo may run at 1× scale; phase 7's exit criterion measures it |
| Proof effort explodes in the stroker or the shaper | properties there are bounds and totality only (4.13); deeper properties are deferred with a reason, never faked |
| Elaboration time of large `do` blocks | probe exists; `Tests/Api` tracks elaboration time; fall back to explicit `Group` splits |
| Real window managers differ from Xvfb | ICCCM/EWMH minimum first; a manual test matrix in phase 10; behaviour is T, not P |
| In-place updates silently copy | codegen guard, sharing tests (`dbgTraceIfShared`), the gotchas inherited from safe-pdf |
| Agents collide on shared files | registries edited only by the orchestrator; each task owns its files, including its `Spec`/`Proofs` group files |
| Scope creep toward "all of GTK" | tiers (1.3); consumers' requirement tables decide priority |
| The macOS backend cannot be tested in the sandbox | CI-only verification, as safe-pdf does; conformance suite |
| The sound server's native protocol is specified by its implementation, not by a standard | one pinned version; a closed subset of eight commands; tested against two independent servers; the server is an untrusted peer; any surprise degrades to silence |
| The sound worker thread sits outside the verified tree | all decisions stay in the pure loop; the driver is ≤ 150 lines with one mutex; a stress test hammers `handle` from the main thread while a peer stalls |
| Sound underruns while frame pacing is still rough (S3 jitter is a phase 19 target) | 80 ms default target; task 20.23 measures before the defaults are fixed; the criterion allows the first second and an amended default |
| The reference sound kernels are too slow | the load is small (88 200 samples per second for 44 100 Hz stereo); task 20.22 adds fast paths with P-1; S9 measures |
| The macOS sound path cannot be tested in the sandbox | portable ABI replay on Linux; offline render on the CI runner, which needs no device |
| PulseAudio does not install in the sandbox | extraction fallback now; kit update later; CI installs it normally |
| Zero-cookie authentication to PulseAudio fails now and then | cookie first; one delayed retry; explicit credentials as a recorded fallback |
| Scope creep toward a media framework | the tiers of 1.3; codecs, capture and device selection each need a new decision |
| Licence hygiene for the sound-server client | nothing is ported from PulseAudio (LGPL) or PipeWire; the codec is written from `docs/sound-protocol.md` |

---

## 12. Repository layout

```
Plan.md  progress.md  CLAUDE.md  README.md  LICENSE  specs.csv
lakefile.lean  lean-toolchain  lake-manifest.json  .mcp.json
LeanGtk.lean                 umbrella module (registry)
LeanGtk/
  Core/ Graphics/ Audio/ Text/ Layout/ Tree/ View/ Event/ Anim/ Style/ Widgets/ A11y/ App/
  Backend/                   includes Backend/Pulse/ and Backend/Audio/ (sound)
  Test/                      public test harness (UITest)
  Spec/<Category>/           statements
  Proofs/<Category>/         proofs
  Driver/                    IO loop (not in the verified tree)
  Dev/                       #preview, debug overlay (not in the verified tree)
apps/                        executable roots only (demos, lgtk-snap, bench, tests main)
Tests/                       suites, Registry.lean, golden/, Fuzz/, Api/
c/                           lgtk_posix.c, later shm, wl, macos/ (AppKit and AudioToolbox shims)
scripts/                     guards, generators, smoke tests, bench
assets/                      fonts/ icons/ unicode/ with SHA256SUMS and licences
docs/                        proof-patterns.md ported-code.md safety.md perf/ migration/ probes/
                             sound-plan.md sound-protocol.md sound.md
```

Executable roots live under `apps/` so no module is both a library module and a root.

---

## 13. How to run the plan

From the repository root: `/loop /next-wave`. Each run selects the ready tasks of the lowest
unfinished phase, runs them through parallel subagents, integrates, verifies, commits on the
phase branch, pushes and updates the draft pull request. To stop at a checkpoint, set
`Loop scope: phases A–B` in the ledger header.
