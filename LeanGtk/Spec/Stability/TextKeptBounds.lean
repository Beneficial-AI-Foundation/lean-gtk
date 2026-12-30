import LeanGtk.Spec.Stability.AppKeptBounds
import LeanGtk.Spec.Stability.TreeDepth

/-! # What the text of a window keeps (Plan.md §4.1 S-4, S-6, §4.4 T-3, review/PLAN.md §7b)

Two things hold text between two events: the paragraphs of the tree that is on the screen, and the editors of its
fields with their undo history. A string is counted once for each reference. The text caches of `Text/Fast` are in no
driver, see `docs/resource-bounds.md`. -/

namespace LeanGtk.Spec
variable {lim : Limits}

/-- The strings of a text buffer: the text, and each of its graphemes once more. -/
def bufferStrings (b : TextBuffer lim) : List String := b.text :: b.clusters.toList

/-- The strings of an editor with these buffers, the present one and those for undo and redo, and with this text
of an input method. -/
def editorStrings (buffers : List (TextBuffer lim)) (preedit : Option (Preedit lim)) : List String :=
  buffers.flatMap bufferStrings ++ preedit.toList.map (·.text)

/-- The strings of a field with one line. -/
def lineStrings (ed : Route.Editor lim) : List String :=
  editorStrings (ed.input.history.current :: (ed.input.history.past ++ ed.input.history.future)) ed.input.composition

/-- The strings of a field with several lines. -/
def areaStrings (ed : EditorInput.State lim) : List String :=
  editorStrings ((ed.edits.history.current :: (ed.edits.history.past ++ ed.edits.history.future)).map (·.buffer))
    ed.preedit

/-- All strings of the editors of a window. -/
def fieldStrings {μ α : Type} (s : Route.State μ lim α) : List String :=
  s.editor.toList.flatMap lineStrings ++ s.multiline.entries.flatMap fun x => areaStrings x.2

/-- UTF-8 bytes of all strings together. -/
def stringBytes (xs : List String) : Nat := (xs.map String.utf8ByteSize).sum

/-- PRIMARY SPEC
S-4, S-6. The editors of a window. Whatever happened to a window, it has at most one editor for a field with one
line and `nodes` for fields with several lines, one for each field that had the keyboard. Each keeps at most
`undo` earlier and later texts with its present one, and each text has at most `paragraphBytes` bytes, twice,
because its graphemes are stored as well. With the text of an input method, all strings together have at most
(`nodes` + 1) · (2 · `undo` + 3) · `paragraphBytes` bytes. -/
def field_texts_bounded : Prop :=
  ∀ {μ α : Type} {lim : Limits} (s : Route.State μ lim α),
    s.multiline.entries.length ≤ lim.nodes ∧
    (∀ x ∈ fieldStrings s, x.utf8ByteSize ≤ lim.paragraphBytes) ∧
    stringBytes (fieldStrings s) ≤ (lim.nodes + 1) * ((2 * lim.undo + 3) * lim.paragraphBytes)

/-- SECONDARY SPEC
S-4. The limit on the number of editors takes none from an accepted view: as long as all editors belong to views
of a tree with at most `nodes` nodes, a new or changed one is added and the others stay. -/
def field_editors_kept : Prop :=
  ∀ {lim : Limits} (m : Route.Editors lim) (owner : Lifecycle.Owner) (ed : EditorInput.State lim)
    (views : List Lifecycle.Owner), (∀ o ∈ owner :: m.entries.map Prod.fst, o ∈ views) → views.length ≤ lim.nodes →
    (m.set owner ed).entries = (owner,ed) :: m.entries.eraseP (·.1 == owner)

/-- The number of glyph records in the paragraphs of a tree. The lines of a paragraph share those of its run. -/
def glyphRecords {μ : Type} (t : LaidOut μ lim) : Nat :=
  ((HitTarget.paintOrder t).map fun n => (n.node.paragraph.map (·.run.glyphs.length)).getD 0).sum

/-- The tree that a window has on the screen has at most `nodes` nodes and keeps bounded text: each paragraph has at
most `paragraphBytes` glyph records and graphemes, its lines share them, and there is at most one more line. All
paragraphs together have at most `nodes` · `paragraphBytes` records. -/
def TextBounded {μ : Type} {lim : Limits} (s : Host.State μ lim) : Prop :=
  ∀ root, s.route.root = some root →
    root.Worded ∧ glyphRecords root ≤ lim.nodes * lim.paragraphBytes ∧ Nested.nodes root ≤ lim.nodes

/-- PRIMARY SPEC
S-4, S-6. The paragraphs of a window. In every initialized run of one window and of a set of windows, ordinary or
with a profile that allows kinds of requests, after every input, failure and retry, the text of the tree on the
screen is bounded (`TextBounded`). -/
def screen_text_bounded : Prop :=
  ∀ {σ μ ε ρ : Type} {lim : Limits} (p : Program σ μ ε ρ) (cfg : Runtime.Config μ lim) (mode : Runtime.Mode μ),
    (∀ model initial s out entries, Runtime.History.Run p cfg mode model initial s out entries → TextBounded s.host) ∧
    ∀ profile serialize (m : Windows.Machine σ μ ε ρ lim) entries,
      Windows.History.Run profile p cfg mode serialize m entries →
      ∀ (o : WindowRoster.Owner) (w : Windows.WindowState μ lim), m.state.windows[o]? = some w → TextBounded w.host

/-- PRIMARY SPEC
S-4, S-6. The same after any calls of an embedded session, of the headless hosts, of the X11 host with one window and
of the X11 host with several, if it was started without a grant for each transfer. The other starts are in
`kept_screen_bounded`. -/
def screen_text_bounded_hosts : Prop :=
  ∀ {σ μ ε ρ : Type} {lim : Limits} (p : Program σ μ ε ρ) (cfg : Runtime.Config μ lim) (mode : Runtime.Mode μ),
    (∀ model initial s log, Embed.Calls p cfg model initial s log → TextBounded s.state.host) ∧
    (∀ m, Headless.Calls p cfg mode (.ok m) → TextBounded m.state.host) ∧
    (∀ script r, Headless.Multi.replay p cfg script mode = .ok r →
      ∀ (o : WindowRoster.Owner) (w : Windows.WindowState μ lim), r.machine.state.windows[o]? = some w →
        TextBounded w.host) ∧
    (∀ (config : X11.Backend.Config μ lim) (s : X11.Backend.State σ μ ε ρ lim) reports rt,
      X11.Backend.Calls p config mode s reports → s.runtime = some rt → TextBounded rt.host) ∧
    (∀ profile negotiated (m : Windows.Machine σ μ ε ρ lim) entries,
      X11.Multi.Installation.Recorded profile p mode negotiated (some m) entries →
      ∀ (o : WindowRoster.Owner) (w : Windows.WindowState μ lim), m.state.windows[o]? = some w → TextBounded w.host)

/-- PRIMARY SPEC
S-4, S-6. The same in every state that a host can reach: for every window of a set of windows, also on an X11
connection where each read of the clipboard needs its own grant, and for the one window of Wayland, Win32 and
AppKit, also after the last output. -/
def kept_screen_bounded : Prop :=
  (∀ (σ μ ε ρ : Type) (lim : Limits) (m : Windows.Machine σ μ ε ρ lim), KeptWindows m →
    ∀ (o : WindowRoster.Owner) (w : Windows.WindowState μ lim), m.state.windows[o]? = some w → TextBounded w.host) ∧
  ∀ (σ μ ε ρ : Type) (lim : Limits) (p : Program σ μ ε ρ) running (rt : Runtime.State σ μ lim) waiting left,
    NativeWindow p running rt waiting left → TextBounded rt.host

end LeanGtk.Spec
