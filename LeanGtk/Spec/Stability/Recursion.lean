import LeanGtk.App.EmbedHistory
import LeanGtk.App.Snapshot
import LeanGtk.App.Stored
import LeanGtk.Backend.HeadlessHistory
import LeanGtk.Backend.X11.History
import LeanGtk.Backend.X11.SingleHistory
import LeanGtk.Core.Fold
import LeanGtk.Graphics.Fuel
import LeanGtk.Graphics.Png.Fuel
import LeanGtk.Text.Font.Cmap
import LeanGtk.Text.Font.Outline
import LeanGtk.Text.Markdown
import LeanGtk.Text.Search
import LeanGtk.View.Environment
import LeanGtk.Widgets.Disclosure

/-! # Recursion that a check of the limits does not cover (Plan.md §4.1 S-4, S-6, §6.3, review/PLAN.md §7c)

`LeanGtk/Spec/Stability/TreeDepth.lean` bounds the levels of every tree that was accepted. The statements here
are about what runs before that check, about trees and drawings that a window stores between frames, and about
loops over the payload of a drawing. That a compiled loop uses no stack for each round is a property of the
compiler's output. `Tests/Core/Recursion.lean` reads it, and `core.stress` runs the loops with a small stack. -/

namespace LeanGtk.Spec

/-! ## What an application does with a view before it is checked (7c.rec.view) -/

/-- PRIMARY SPEC
S-4. Mapping the messages of a view keeps its levels, its nodes and what the check of the limits says. So a
mapped view beyond the limits is refused with an error that names a limit, the size found and the largest
accepted one, whatever tree was shown before. -/
def mapped_view_refused : Prop :=
  ∀ {μ ν : Type} (f : μ → ν) (n : Node μ),
    Nested.depth (n.mapMessages f) = Nested.depth n ∧ Nested.nodes (n.mapMessages f) = Nested.nodes n ∧
    ∀ lim, (n.mapMessages f).validate lim = n.validate lim ∧
      (¬Nested.Fits lim n → ∃ k actual most, ∀ old,
        Snapshot.keyed lim old (View.map f (.emit n)) = .error (.limitExceeded k actual most))

/-- PRIMARY SPEC
S-4. The walks that run before the check of the limits keep their unfinished nodes in a list. Each has exactly
the result of the plain recursion: the general fold for every kind of tree, the map over messages, the
environments of a view, and the rows of an outline. -/
def unchecked_walks : Prop :=
  (∀ {α β : Type} (s : Walk.Shape α) (make : α → Array β → β) a, Walk.run s make a = Walk.fold s make a) ∧
  (∀ {μ ν : Type} (f : μ → ν) (n : Node μ), n.mapWalk f = n.mapMessages f) ∧
  (∀ {μ : Type} (n : Node μ) (e : Env), n.propagateWalk e = n.propagate e) ∧
  ∀ {μ α κ : Type} [Storable κ] (roots : Array (OutlineNode α)) (key : α → κ) (title : α → String)
    (expanded : α → Binding Bool μ) (onLeaf : α → μ),
    OutlineGroup.rowsWalk roots key title expanded onLeaf = OutlineGroup.rows roots key title expanded onLeaf

/-- PRIMARY SPEC
S-4, S-6. An outline of any depth becomes a flat list with at most one row for each entry. So its depth cannot
exceed the levels of a window, and the number of its rows is checked with the other children. -/
def outline_rows_bounded : Prop :=
  ∀ {μ α κ : Type} [Storable κ] (roots : Array (OutlineNode α)) (key : α → κ) (title : α → String)
    (expanded : α → Binding Bool μ) (onLeaf : α → μ),
    (OutlineGroup.rows roots key title expanded onLeaf).size ≤ (roots.toList.map Nested.nodes).sum

/-- SECONDARY SPEC
S-4. A `for` loop in a view builder runs on the array of nodes, and has the result of the library's loop, for
lists, arrays and ranges of numbers. -/
def builder_loops : Prop :=
  (∀ {μ α β : Type} (xs : List α) (init : β) (f : α → β → ViewM μ (ForInStep β)),
    forIn xs init f = (@instForInOfForIn' _ _ _ _
      List.instForIn'InferInstanceMembershipOfMonad).forIn xs init f) ∧
  (∀ {μ α β : Type} (xs : Array α) (init : β) (f : α → β → ViewM μ (ForInStep β)),
    forIn xs init f = (@instForInOfForIn' _ _ _ _
      Array.instForIn'InferInstanceMembershipOfMonad).forIn xs init f) ∧
  ∀ {μ β : Type} (xs : Std.Legacy.Range) (init : β) (f : Nat → β → ViewM μ (ForInStep β)),
    forIn xs init f = (@instForInOfForIn' _ _ _ _
      Std.Legacy.Range.instForIn'NatInferInstanceMembershipOfMonad).forIn xs init f

/-! ## Values inside a key (7c.rec.key) -/

/-- PRIMARY SPEC
S-4. A key, a local state and an environment value can have lists inside lists to any depth, and the check of a
view does not count these levels. The loop that compares two values answers whether they are equal, and the loop
that prints a value, whose text is also the hash of a key, gives exactly the text of the plain recursion. So no
key has to be refused for its depth. -/
def value_walks : Prop :=
  (∀ a b : Value, Value.same a b = true ↔ a = b) ∧ ∀ v : Value, v.toTextWalk = v.toText

/-- SECONDARY SPEC
S-4. The loops that replace functions of Lean's library in compiled code have the same results: the sum of a list,
the pairs of two lists, and the test that something holds of every element of a list. -/
def library_loops : Prop :=
  (∀ {α : Type} [Add α] [Zero α] (xs : List α), Fold.sum xs = xs.sum) ∧
  (∀ {α β : Type} (xs : List α) (ys : List β), Fold.zip xs ys = xs.zip ys) ∧
  ∀ {α : Type} (p : α → Prop) [DecidablePred p] (xs : List α),
    @decide _ (Fold.ball p xs) = true ↔ ∀ x ∈ xs, p x

/-! ## What a window stores between two frames (7c.rec.frame) -/

/-- PRIMARY SPEC
S-4, S-6. In every initialized run of one window and of a set of windows, ordinary or with a profile that allows
kinds of requests, after every input, failure and retry, everything that the next frame walks is within the limits: the retained tree, the
drawing on the screen, the paint kept for views that may depart, the drawings of all departed views together,
the records of the animations, of the controls and of scroll views in motion, and the drawn layers that the next
frame can use again (`Runtime.State.Stored`). This covers the full screen
and a view that was refused. `area_view_exists` and `first_view_exists` show that such runs do store a view. -/
def stored_frames_bounded : Prop :=
  ∀ {σ μ ε ρ : Type} {lim : Limits} (p : Program σ μ ε ρ) (cfg : Runtime.Config μ lim)
    (mode : Runtime.Mode μ),
    (∀ model initial s out entries, Runtime.History.Run p cfg mode model initial s out entries → s.Stored) ∧
    ∀ profile serialize (m : Windows.Machine σ μ ε ρ lim) entries,
      Windows.History.Run profile p cfg mode serialize m entries →
      ∀ (o : WindowRoster.Owner) (w : Windows.WindowState μ lim), m.state.windows[o]? = some w →
        Runtime.State.Stored w

/-- PRIMARY SPEC
S-4, S-6. The same after any calls of an embedded session, of the headless hosts, of the X11 host with
one window and of the X11 host with several, if it was started without a grant for each transfer. The X11 start with a grant for each read of the clipboard is in `windows_kept_bounded`, and the native hosts are in
`native_window_kept_bounded`. -/
def stored_frames_bounded_hosts : Prop :=
  ∀ {σ μ ε ρ : Type} {lim : Limits} (p : Program σ μ ε ρ) (cfg : Runtime.Config μ lim)
    (mode : Runtime.Mode μ),
    (∀ model initial s log, Embed.Calls p cfg model initial s log → s.state.Stored) ∧
    (∀ m, Headless.Calls p cfg mode (.ok m) → m.state.Stored) ∧
    (∀ script r, Headless.Multi.replay p cfg script mode = .ok r → r.machine.state.Stored) ∧
    (∀ (config : X11.Backend.Config μ lim) (s : X11.Backend.State σ μ ε ρ lim) reports rt,
      X11.Backend.Calls p config mode s reports → s.runtime = some rt → rt.Stored) ∧
    ∀ profile negotiated (m : Windows.Machine σ μ ε ρ lim) entries,
      X11.Multi.Installation.Recorded profile p mode negotiated (some m) entries → m.state.Stored

/-- PRIMARY SPEC
S-4. The end of a window leaves nothing of the old drawings behind: a closed window stores no tree, no drawing
and no transition. A change of the views is stored only if the tracks
and the departed drawings of the old and the new transitions together are within the limits. -/
def transitions_bounded : Prop :=
  (∀ {σ μ : Type} {lim : Limits} (s : Runtime.State σ μ lim),
    let ended := (Runtime.shutdown s).state
    ended.tree = none ∧ ended.front.isNone ∧ ended.transitions.ghosts = #[] ∧
      ended.transitions.incoming = #[]) ∧
  ∀ {μ : Type} {lim : Limits} (old current : Transitions.Source μ lim) (prior out : Transitions.State) time
    explicit reduce, Transitions.update old current prior time explicit reduce = .ok out →
      out.Bounded lim ∧ ∀ later stop, (out.advance later stop).Bounded lim

/-! ## Loops of the rasterizer (7c.rec.raster) -/

/-- PRIMARY SPEC
S-4, S-6. The number of rounds that the stroker allows for a dashed line is always enough: for every line, pen,
dash pattern and offset, more rounds draw the same edges. So a dash pattern is never cut off in the middle of a
line. The same holds for the search of the place in the pattern where a line starts. A pattern too fine for
`maxDashSteps` is drawn solid before any round (`stroke_work_bound`). -/
def dash_rounds_suffice : Prop :=
  ∀ (line : StrokeStyle) (dm : Int) (pen : Raster.Stroke.Pen) (metric : Raster.Stroke.Metric)
    (pts : Array (Raster.FPt × Bool)) (arr : Array Rat) (per ph : Rat) (extra : Nat) (es : Array Raster.Edge),
    Raster.Stroke.dashSetup line = some (arr,per,ph) →
    let segs := Raster.Stroke.mkSegs pen metric pts
    let st := Raster.Stroke.dashStartGo arr ph arr.size 0 0
    let rounds := segs.size + Raster.Stroke.dashEstimate arr per segs + 1
    Raster.Stroke.dashStartGo arr ph (arr.size+extra) 0 0 = st ∧
    Raster.Stroke.dashLoop line dm pen segs arr (rounds+extra) {idx := st.1, rem := st.2} es =
      Raster.Stroke.dashLoop line dm pen segs arr rounds {idx := st.1, rem := st.2} es

/-- PRIMARY SPEC
S-4, S-6. The other loops of the rasterizer that count rounds also reach their end. The filler activates every
edge that it should and reads every edge for the bounding box. A curve gets exactly the points of its count, and
the last one is the end of the curve. The number of chords of a curve and of a round cap is fine enough for the
tolerance, or it is the cap of the configuration. -/
def raster_rounds_suffice : Prop :=
  (∀ (es : Array Raster.Edge) (bot : Int) (idx extra : Nat) (act : Array Raster.Edge),
    Raster.activate es bot (es.size+extra) idx act = Raster.activate es bot es.size idx act) ∧
  (∀ (es : Array Raster.Edge) (extra : Nat) (a b c d : Int),
    Raster.edgeBBox.go es (es.size+extra) 0 a b c d = Raster.edgeBBox.go es es.size 0 a b c d) ∧
  (∀ (n : Nat) (a b c d : Raster.FPt) (acc : Array (Raster.FPt × Bool)), 0 < n →
    (Raster.Stroke.cubicPts n a b c d n 1 acc).size = acc.size + n ∧
      (Raster.Stroke.cubicPts n a b c d n 1 acc).back? = some (d,false)) ∧
  (∀ cap m tol : Nat, 1 ≤ cap → let n := Raster.segCount cap m tol
    1 ≤ n ∧ n ≤ cap ∧ (3 * m ≤ 4 * tol * (n * n) ∨ n = cap)) ∧
  ∀ (cap : Nat) (r2 : Rat) (tol : Nat), 1 ≤ cap → let n := Raster.Stroke.arcCount cap r2 tol
    1 ≤ n ∧ n ≤ cap ∧ (r2 ≤ 4 * (tol : Rat) * tol * ((n : Rat) * n * n * n) ∨ n = cap)

/-! ## Units of a text (7c.rec.text) -/

/-- PRIMARY SPEC
S-4. A text has at most as many clusters as bytes, and its bytes are within the limit. This is the number of
rounds of each loop over the units of a text. -/
def text_units_bounded : Prop :=
  ∀ {lim : Limits} (b : TextBuffer lim),
    b.length ≤ b.text.utf8ByteSize ∧ b.text.utf8ByteSize ≤ lim.paragraphBytes

/-- PRIMARY SPEC
S-4. Markup and searches do not expand beyond the limits. Markup that is accepted was itself within the limit for
bytes, and so are the text and the number of spans that it gives. Longer markup is refused with the typed error
before it is read. A search finds at most as many places as the limit for children, and it makes at most two
comparisons for each cluster of the text and of the query. -/
def text_results_bounded : Prop :=
  (∀ (lim : Limits) (source : String) (opt : Markdown.Options) (r : Attributed lim),
    Markdown.parse lim source opt = .ok r → source.utf8ByteSize ≤ lim.paragraphBytes ∧
      r.text.utf8ByteSize ≤ lim.paragraphBytes ∧ r.spans.size ≤ lim.children) ∧
  (∀ (lim : Limits) (source : String) (opt : Markdown.Options), lim.paragraphBytes < source.utf8ByteSize →
    Markdown.parse lim source opt =
      .error (.limitExceeded .paragraphBytes source.utf8ByteSize lim.paragraphBytes)) ∧
  ∀ {lim : Limits} (r : TextSearch.Results lim), r.hits.size ≤ lim.children ∧
    r.comparisons ≤ 2 * ((Grapheme.clusters r.query).size + r.source.length)

/-! ## Fonts, which are untrusted input (7c.rec.font) -/

/-- PRIMARY SPEC
S-4, T-5. A glyph can be made of other glyphs, and those again of others. For any font, the levels of this
recursion are at most `Limits.glyphDepth` + 1, and at most `maxOutlineCalls` + 1 however large that limit is,
because each level uses one of the visits that one outline has. Beyond this number more levels change neither the
outline nor the error. A higher limit also never changes an outline that a lower one accepted. With no level left
the answer is the typed error of the limit. -/
def outline_levels_suffice : Prop :=
  ∀ (lim : Limits) (n : Nat) (f : Sfnt.Glyf.Font lim n) (gid : Nat),
    (∀ d, Sfnt.Glyf.maxOutlineCalls < d → Sfnt.Glyf.outlineAux f d [] {} gid =
      Sfnt.Glyf.outlineAux f (Sfnt.Glyf.maxOutlineCalls + 1) [] {} gid) ∧
    (∀ d more e, Sfnt.Glyf.outlineAux f d [] {} gid = .ok e →
      Sfnt.Glyf.outlineAux f (d + more) [] {} gid = .ok e) ∧
    ∀ path work, Sfnt.Glyf.outlineAux f 0 path work gid =
      .error (.limitExceeded .glyphDepth (lim.glyphDepth + 1) lim.glyphDepth)

/-- SECONDARY SPEC
S-4, T-5. The search for the segment of a character in a character map of format 4 has as many rounds as the
table has segments. That is enough: more rounds find nothing else. -/
def cmap_rounds_suffice : Prop :=
  ∀ (d : ByteArray) (base segments code more : Nat),
    Sfnt.seg4Find d base segments code (segments + more) 0 = Sfnt.seg4Find d base segments code segments 0

/-! ## Compressed pictures, which are untrusted input (7c.rec.image) -/

/-- PRIMARY SPEC
S-6, S-7. Two loops of the DEFLATE codec have a fixed number of rounds. Both are enough. Reading one symbol takes
at most 15 rounds, one for each bit of the longest code: for every code that the decoder accepts, more rounds read
the same symbols and no others. Writing out the pending bits takes 3 rounds. While fewer than 32 bits are pending,
more rounds change nothing. -/
def codec_rounds_suffice : Prop :=
  (∀ (kind : Inflate.CodeKind) (lengths : Array Nat) (h : Inflate.Huffman),
    Inflate.build kind lengths = .ok h → ∀ (input : ByteArray) (pos more : Nat) (r : Nat × Nat),
      Inflate.decodeGo input h (15 + more) 1 0 0 0 pos = .ok r ↔
        Inflate.decodeGo input h 15 1 0 0 0 pos = .ok r) ∧
  ∀ (more : Nat) (done : ByteArray) (bits count : UInt64), count.toNat < 32 →
    Deflate.BitW.flush (3 + more) done bits count = Deflate.BitW.flush 3 done bits count

/-- PRIMARY SPEC
S-7. What the chunks of a PNG file leave in memory is not larger than the file, for any number and order of
chunks: the joined compressed data and the palette of an accepted file have together at most its size. The size of
the decompressed data has its own bound, `inflate_output_bounded`. -/
def png_chunks_bounded : Prop :=
  ∀ (lim : Limits) (input : ByteArray) (c : Png.Chunks), Png.parseChunks lim input = .ok c →
    c.idat.size + c.palette.size ≤ input.size

end LeanGtk.Spec
