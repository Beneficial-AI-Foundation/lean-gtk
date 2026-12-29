import LeanGtk.A11y.Tree
import LeanGtk.App.Runtime
import LeanGtk.Audio.Clip
import LeanGtk.Audio.Fast.All
import LeanGtk.Audio.Wav
import LeanGtk.Backend.X11.Present
import LeanGtk.Core.Bytes.Writer
import LeanGtk.Core.FileDrop
import LeanGtk.Core.Fold
import LeanGtk.Core.Storable
import LeanGtk.Graphics.Deflate
import LeanGtk.Graphics.Fast.Fill
import LeanGtk.Graphics.Fast.Stroke
import LeanGtk.Graphics.Inflate
import LeanGtk.Graphics.Png.Decode
import LeanGtk.Graphics.Png.Encode
import LeanGtk.Text.Buffer
import LeanGtk.Text.Edit
import LeanGtk.Text.EditorLayout
import LeanGtk.Text.Fast.Rope
import LeanGtk.Text.Font.Cmap
import LeanGtk.Text.Font.Gsub
import LeanGtk.Text.Font.Kern
import LeanGtk.Text.Font.Outline
import LeanGtk.Text.Markdown
import LeanGtk.Text.Navigate
import LeanGtk.Text.Search
import LeanGtk.Text.Unicode.Utf8
import LeanGtk.View.Builder
import LeanGtk.View.Environment
import LeanGtk.View.Stateful
import LeanGtk.Widgets.Disclosure
import LeanGtk.Widgets.Divider
import LeanGtk.Widgets.TabView
import LeanGtk.Widgets.Toggle
import Tests.Core.StressInput
import Tests.Kit.Suite

/-!
# Loops over payloads need no stack (Plan.md §4.1 S-4)

Pixels, bytes, glyphs and children are numerous, so a loop over them must be a fold or a tail
call. This suite runs the compiled loops in a child process with a stack of 1 MiB. A frame takes
at least 32 bytes on arm64, so a loop that recurses once per element is found from about 33 000
elements on. The small stack is needed: a Lean program has a stack of 1 GiB unless
`LEAN_STACK_SIZE_KB` says otherwise, and recursion over 10⁷ elements fits into that.

Trees are the other way round: a recursion over them uses stack for each level, and `Limits.treeDepth` bounds
the levels. The cases in `nesting` show the deepest view, and that much deeper ones are refused before
anything descends into them.

The ordinary run uses the small size of each case. With `LGTK_STRESS=1` it uses the full size: 10⁷
elements where time and memory allow it, else the size in `cases`.

# Work that grows with the number of siblings and not with its square (S-6)

The compiler gives a definition of function type all its arguments at once. Such a definition can
build a table before it returns the function, and then builds it again for every call. The checks
in `growth` find that without a limit in milliseconds, which would fail on a busy machine:

* a block of siblings is prepared, and then 2000 children are chosen from it. The choices take a
  small part of the time of the preparation. With one preparation for each choice they take 2000
  times as long. The limit is 50 times;
* one task runs with n and with 8n elements. Linear work takes about 8 times as long, quadratic
  work 64 times. The limit is 24 times.

Each time is the best of five runs, and a check fails only if three such rounds fail.
-/

namespace Tests.Core.Stress
open LeanGtk LeanGtk.Audio LeanGtk.Unicode

/-- One payload loop: the element count of the ordinary run and of the full run. -/
private structure Case where
  name : String
  small : Nat
  full : Nat
  run : Nat → IO Bool

private def ink : Rgba := .ofRgb 20 40 60

/-- Rows of 3200 pixels that hold `n` pixels. -/
private def rows (n : Nat) : Nat := n / 3200

private def picture (n : Nat) : Image := Image.ofFn 3200 (rows n) fun x y =>
  .ofRgb x.toUInt8 y.toUInt8 (x * y / 64).toUInt8

/-- `n` characters: letters, one of them with two bytes, spaces and line ends. -/
private def words (n : Nat) : String :=
  (List.range (n / 10)).foldl (fun s _ => s ++ "abc déf\n ") ""

private def fonts : IO (LayoutFonts .default) := do
  let .ok face := Face.parse .default (← IO.FS.readBinFile "assets/fonts/Inter-Regular.ttf")
    | throw (.userError "stress font")
  return .single face

/-- One window through the runtime: layout, painting and packing for the display. -/
private def window (w h : Nat) (view : View Nat) : IO Bool := do
  let cfg : Runtime.Config Nat .default := {
    context := {fonts := ← fonts, constraints := .tight ⟨.ofPx w,.ofPx h⟩}
    target := {w,h,format := .bgrx}}
  let p : Program Unit Nat Empty Unit := {
    init := ((),[]), update := fun _ s => (s,[]), scene := fun _ => Window "" view}
  let (s,o) := Runtime.start p cfg
  let some front := s.front | return false
  return o.errors.isEmpty && o.present.foldl (fun k op => k + op.bytes.size) 0 == 4 * w * h &&
    (List.range h).any fun y => front.surface.get (w / 2) y != .transparent

/-- A control that covers a window of `n` pixels with one drawing command. -/
private def draw (command : Rect → DisplayList) (n : Nat) : IO Bool :=
  let size : Size := ⟨.ofPx 3200,.ofPx (rows n)⟩
  window 3200 (rows n) (.emit {
    kind := .custom "stress"
    props := {minimum := size, draw := some fun _ _ _ => command ⟨0,0,size.w,size.h⟩}})

private def cover (r : Rect) (paint : Paint) : DisplayList := .roundedRect r 0 paint

/-- A container with `n` leaves, each with its own drawing. -/
private def crowd (kind : NodeKind) (n : Nat) : Node Nat :=
  {kind, children := Array.ofFn (n := n) fun i => {
    kind := .custom "leaf"
    props := {
      minimum := ⟨.ofPx 9,.ofPx (i % 2)⟩
      draw := some fun r _ _ => .fill (Path.rect r.x0 r.y0 9 1) .nonzero (.solid ink)}}}

private def placed (kind : NodeKind) (n : Nat) : IO (Option (LaidOut Nat .default)) := do
  let old := build (crowd kind n)
  let tree := reconcile (some old) (crowd kind n)
  let .ok measured := tree.toLayout (← fonts) | return none
  let .ok out := measured.place (.tight ⟨.ofPx 300,.ofPx 300⟩) | return none
  return some out.root

private def stacked (kind : NodeKind) (n : Nat) : IO Bool := do
  let some root ← placed kind n | return false
  return root.children.size == n && root.box.children.size == n

private def painted (kind : NodeKind) (n : Nat) : IO Bool := do
  let some root ← placed kind n | return false
  let .ok p := root.paint | return false
  let out := Spans.renderGrid p (.ofRect ⟨0,0,300,300⟩) (Image.ofFn 300 300 fun _ _ => .transparent)
  return p.root.children.size == n && out.get 150 150 != .transparent

private def sound (n : Nat) : Pcm :=
  Pcm.ofFn {} (n / 2) fun f c => (f * 7 + c) % 30000

private def png (mode : Png.Compression) (n : Nat) : IO Bool := do
  let s := picture (n / 4)
  let .ok bytes := Png.encode s mode | return false
  let .ok back := Png.decode .default bytes | return false
  return back.bytes == s.bytes

private def paragraph (text : String) (style : ParagraphStyle) :
    IO (Option (Nat × Nat)) := do
  let .ok run := shape ((← fonts).face .body) 12 text | return none
  let p := Paragraph.layout run style
  let .ok t := p.paint (.solid ink) | return none
  return some (p.lines.length,t.glyphs.size)

private def pixels : List Case := [
  ⟨"pixels, solid control",320000,10000000,draw fun r => cover r (.solid ink)⟩,
  ⟨"pixels, rounded control",320000,10000000,draw fun r => .roundedRect r 9 (.solid ink)⟩,
  -- The reference interpreter draws these two, at several microseconds for each pixel.
  ⟨"pixels, gradient",35200,100000,draw fun r =>
    cover r (.linear ⟨0,0⟩ ⟨3200,0⟩ [(0,ink),(1,.ofRgb 255 0 0)])⟩,
  ⟨"pixels, translucent group",35200,100000,draw fun r =>
    .opacityGroup 128 (cover r (.solid ink))⟩,
  ⟨"pixels, image",320000,10000000,fun n =>
    let img := picture n
    draw (fun _ => .image img .nearest) n⟩,
  ⟨"pixels, shadow",320000,3000000,draw fun r =>
    .shadow (Mask.ofRect ⟨0,0,3200,(r.y1 - r.y0).toRat.floor⟩) ⟨2,3,6,ink⟩⟩,
  ⟨"pixels, blur",64000,1000000,fun n =>
    return (Blur.blurR 12 (Mask.ofRect ⟨0,0,3200,rows n⟩)).get 1600 (rows n / 2) != 0⟩,
  ⟨"pixels, X11 packets",320000,10000000,fun n => do
    let target : X11.Present.Target := ⟨⟨65535,some 4194303⟩,1,2,24,.bgrx⟩
    let mut size := 0
    for op in Presentation.upload .bgrx (picture n) .full do
      let .ok chunks := X11.Present.encode .default target op | return false
      size := size + (X11.Present.collect chunks).size
    return size == 4 * 3200 * rows n⟩]

private def bytes : List Case := [
  ⟨"bytes, stored PNG",320000,10000000,png .stored⟩,
  ⟨"bytes, compressed PNG",320000,10000000,png .fixed⟩,
  ⟨"bytes, UTF-8",320000,10000000,fun n =>
    return (LeanGtk.Utf8.decode (words n).toUTF8).utf8ByteSize == (words n).utf8ByteSize⟩,
  ⟨"bytes, WAV file",320000,10000000,fun n => do
    let p := sound n
    let .ok file := Wav.encode .default p | return false
    let .ok back := Wav.decode .default file | return false
    return back == p⟩,
  ⟨"samples, gain, conversion, resampling and mixing",320000,10000000,fun n => do
    let p := sound n
    let .ok r := ((p.gain 30000).convert .mono .u8).resample .default .audioClip 44100
      | return false
    let m := Pcm.mix p.spec [⟨p,65536⟩,⟨p,3000⟩] (by simp)
    return r.frames > n / 4 && m.frames == p.frames⟩]

private def glyphs : List Case := [
  ⟨"characters, line breaks",100000,10000000,fun n =>
    return (LineBreak.boundaries (words n)).size > n / 2⟩,
  ⟨"characters, clusters and editing",100000,1000000,fun n => do
    let .ok b := TextBuffer.ofString .default (words n) | return false
    let .ok c := b.apply (.insert "x") | return false
    return c.length == b.length + 1⟩,
  ⟨"characters, search",100000,1000000,fun n => do
    let .ok r := TextSearch.inString .default (words n) "déf" | return false
    return r.hits.size == n / 10⟩,
  ⟨"characters, bidirectional order",100000,1000000,fun n => do
    let .ok ps := Bidi.resolveString .default (words n) | return false
    return ps.foldl (fun k p => k + p.line.order.length) 0 > n / 2⟩,
  ⟨"glyphs, shaping",60000,500000,fun n => do
    let .ok r := shape ((← fonts).face .body) 12 (words n) | return false
    return r.glyphs.length > n / 2⟩,
  ⟨"glyphs, wrapped paragraph",60000,100000,fun n => do
    let some (lines,count) ← paragraph (words n) {width := some 400, lineHeight := 16}
      | return false
    return lines > n / 20 && count > n / 2⟩,
  -- A million clusters also pass, with 8 GB of memory for the glyphs.
  ⟨"glyphs, one long line",40000,200000,fun n =>
    return (← paragraph (String.ofList (List.replicate n 'a')) {lineHeight := 16}) == some (1,n)⟩]

private def cyc (s : String) (n : Nat) : String := String.join (List.replicate (n / s.length) s)

private def order (s : String) : Nat :=
  match Bidi.resolveString .default s with
  | .ok ps => ps.foldl (fun k p => k + p.line.order.length) 0
  | .error _ => 0

private def buffer (s : String) (e : Edit) : Option (TextBuffer .default) :=
  (TextBuffer.ofString .default s >>= (·.apply e)).toOption

/-- Texts that make one unit, one nesting or one table as large as the text itself. -/
private def units : List Case := [
  ⟨"characters, one cluster",100000,1000000,fun n =>
    return (Grapheme.clusters ("a" ++ cyc "\u0301" n)).size == 1⟩,
  ⟨"characters, nested isolates",100000,1000000,fun n => return order (cyc "\u2066" n) == n⟩,
  ⟨"characters, open brackets",100000,1000000,fun n => return order ("א" ++ cyc "(" n) == n + 1⟩,
  ⟨"characters, closed isolates",99999,999999,fun n => return order (cyc "\u2067a\u2069" n) == n⟩,
  ⟨"characters, paragraphs",100000,1000000,fun n => return order (cyc "a\u2029" n) == n⟩,
  ⟨"characters, open marks of Markdown",100000,1000000,fun n => do
    let .ok a := Markdown.parse .default (cyc "[a" n) | return false
    return a.spans.size == 1 && a.text.length == n⟩,
  ⟨"characters, spans of Markdown",100000,1000000,fun n => do
    let .ok a := Markdown.parse .default (cyc "*a*b" n) | return false
    return a.spans.size == n / 2 && a.text.length == n / 2⟩,
  ⟨"characters, one word",100000,1000000,fun n => do
    let some b := buffer (cyc "a" n) (.select n n) | return false
    let .ok c := b.apply (.move .word .backward) | return false
    return c.caret == 0 && Navigate.wordRangeAt b (n / 2) == (0,n)⟩,
  ⟨"characters, one line",100000,1000000,fun n => do
    let some b := buffer ("\n" ++ cyc "a" n) (.select n n) | return false
    let .ok c := b.apply (.move .line .backward) | return false
    return c.caret == 0⟩,
  -- Each comparison that fails near the end falls back through the whole table.
  ⟨"characters, search with a long prefix",100000,1000000,fun n => do
    let .ok r := TextSearch.inString .default (cyc "a" n) (cyc "a" (n / 2) ++ "b") | return false
    return r.hits.isEmpty && r.comparisons > 2 * n⟩,
  ⟨"characters, pieces of a table",100000,1000000,fun n => do
    let mut b : Rope.Buffer .default := .contextual (.empty _)
    for _ in [0:n] do
      let .ok c := b.apply (.insert "x") | return false
      b := c
    -- The middle edit walks half of the pieces, and all of them are joined again.
    let .ok c := b.apply (.select (n / 2) (n / 2)) | return false
    let .ok d := c.apply (.insert "yz") | return false
    let .table t := d | return false
    return t.pieces.length == n + 1 && d.compact.abs.length == n + 2⟩,
  -- The window is as high as the text, because only visible rows are marked.
  ⟨"characters, marked rows of an editor",20000,100000,fun n => do
    let some b := buffer (cyc "ab cd " n) .selectAll | return false
    let .ok e := EditorLayout.make ((← fonts).face .body) b ⟨.ofPx 300,.ofPx n⟩ 12 16 | return false
    return e.selection.length > n / 100⟩]

private def font (lim : Limits) (glyphs : Array ByteArray) : Result (Sfnt.Glyf.Font lim glyphs.size) :=
  let (loca,data) := glyphs.foldl (fun (w,d) g =>
    let next := d ++ g
    (w.u32be next.size.toUInt32,next)) ((Bytes.Writer.empty 32).u32be 0,ByteArray.empty)
  Sfnt.Glyf.readGlyphs lim data loca.bytes true glyphs.size

-- A glyph made of `count` copies of glyph `gid`.
private def madeOf (gid count : Nat) : ByteArray :=
  ((List.range count).foldl (fun (w : Bytes.Writer) i =>
    (w.u16be (if i + 1 == count then 2 else 34)).u16be gid.toUInt16 |>.zeros 2)
      ((Bytes.Writer.empty 32).i16be (-1) |>.zeros 8)).bytes

-- Glyph 0 is empty, and each of the others is made of the one before.
private def chain (length : Nat) (copies : Nat := 1) : Array ByteArray :=
  #[ByteArray.empty] ++ (Array.range length).map (madeOf · copies)

private def fails {α : Type} (r : Result α) (test : Error → Bool) : Bool :=
  match r with
  | .ok _ => false
  | .error e => test e

/-- Crafted fonts. The limit for levels is 250 times the default in most of them, so that the visits and the
stack are what is left. -/
private def crafted : List Case :=
  let deep : Limits := {Limits.default with glyphDepth := 2000}
  [⟨"levels, glyph in a glyph",2000,2000,fun n => do
    let .ok f := font deep (chain n) | return false
    let .ok o := f.outline n | return false
    return o.work.calls == n + 1⟩,
  ⟨"levels, glyph in a glyph, too many",20000,60000,fun n => do
    let .ok f := font deep (chain n) | return false
    let .ok g := font .default (chain n) | return false
    return fails (f.outline n) (· matches .limitExceeded .glyphDepth 2001 2000) &&
      fails (g.outline n) (· matches .limitExceeded .glyphDepth 9 8) && (g.outline 8).isOk⟩,
  -- 2^n visits without the budget.
  ⟨"levels, glyphs that double",60,2000,fun n => do
    let .ok f := font deep (chain n 2) | return false
    return fails (f.outline n) (· matches .malformed "glyf" ..) && (f.outline 11).isOk⟩,
  ⟨"components, one glyph",4095,4095,fun n => do
    let .ok f := font .default #[ByteArray.empty,madeOf 0 n,madeOf 0 (n + 1)] | return false
    return (f.outline 1).isOk && fails (f.outline 2) (· matches .malformed "glyf" ..)⟩,
  ⟨"points, one contour",60000,65535,fun n => do
    let w := (Bytes.Writer.empty (n + 32)).u16be 1 |>.zeros 8 |>.u16be (n - 1).toUInt16 |>.u16be 0
    let flags := (List.replicate n (0x31 : UInt8)).foldl Bytes.Writer.u8 w
    let .ok f := font .default #[flags.bytes] | return false
    let .ok o := f.outline 0 | return false
    return o.work.points == n⟩,
  ⟨"records, character map",100000,1000000,fun n => do
    let w := (Bytes.Writer.empty (12 * n + 32)).u16be 0 |>.u16be 1 |>.u16be 3 |>.u16be 10 |>.u32be 12
      |>.u16be 12 |>.u16be 0 |>.u32be (16 + 12 * n).toUInt32 |>.u32be 0 |>.u32be n.toUInt32
    let table := (List.range n).foldl (fun (w : Bytes.Writer) i =>
      w.u32be i.toUInt32 |>.u32be i.toUInt32 |>.u32be 7) w
    let .ok c := Sfnt.parseCmap table.bytes 9 | return false
    return c.glyphOfUnicode (n - 1) == some 7 && c.glyphOfUnicode n == none⟩,
  ⟨"records, kerning tables",20000,65535,fun n => do
    let w := (Bytes.Writer.empty (14 * n + 32)).u16be 0 |>.u16be n.toUInt16
    let table := (List.range n).foldl (fun (w : Bytes.Writer) _ =>
      w.u16be 0 |>.u16be 14 |>.u16be 1 |>.zeros 8) w
    let .ok k := Sfnt.Kern.parse table.bytes 9 | return false
    return k.subs.size == n && (k.lookup 1 2).toOption == some 0⟩,
  -- One lookup that joins the glyphs 2 and 3.
  ⟨"glyphs, substitution",100000,1000000,fun n => do
    let table := ([1,0,10,30,44, 1,0x4446,0x4c54,8, 4,0, 0,0xffff,1,0, 1,0x6c69,0x6761,8, 0,1,0, 1,4,
      4,0,1,8, 1,8,1,14, 1,1,2, 1,4, 5,2,3] : List UInt16).foldl Bytes.Writer.u16be (Bytes.Writer.empty 128)
    let .ok d := Sfnt.OpenTypeLayout.parse .default .gsub table.bytes 8 | return false
    let .ok plan := d.select {features := ["liga"]} | return false
    let input := (Array.range n).map fun i => 2 + i % 2
    let .ok out := Sfnt.Gsub.apply plan input | return false
    return out.glyphs.size == n / 2 && !(Sfnt.Gsub.apply plan input n).isOk⟩]

private def decoded (lim : Limits) (w h : Nat) (kind : UInt8) (interlace : UInt8) (chunks : ByteArray) : Bool :=
  let head := Png.be32 w.toUInt32 ++ Png.be32 h.toUInt32 ++ ⟨#[8,kind,0,0,interlace]⟩
  match Png.decode lim (Png.signature ++ Png.chunk Png.tIHDR head ++ chunks ++ Png.chunk Png.tIEND .empty) with
  | .ok s => s.w == w && s.h == h
  | .error _ => false

/-- Crafted pictures: each has one kind of part as often as possible. -/
private def pictures : List Case :=
  let wide : Limits := {Limits.default with side := 1000000, imageSide := 1000000}
  let gray (n : Nat) (filter : UInt8) : ByteArray := ⟨Array.replicate n filter⟩
  [⟨"chunks, one byte of data in each",100000,1000000,fun n =>
    -- 11 bytes are around the one stored block, and a row begins with its filter.
    let data := Deflate.zlibFixed (gray (n + 1) 0) (lz77 := false)
    let chunks := (List.range data.size).foldl (fun out i =>
      out ++ Png.chunk Png.tIDAT (data.extract i (i + 1))) ByteArray.empty
    return data.size > n / 2 && decoded wide n 1 0 0 chunks⟩,
  ⟨"chunks, empty and unknown",100000,1000000,fun n =>
    let none := (List.range n).foldl (fun out _ => out ++ Png.chunk "teXt".toUTF8 .empty) ByteArray.empty
    return decoded .default 1 1 0 0 (none ++ Png.chunk Png.tIDAT (Deflate.zlibStored (gray 2 0)))⟩,
  ⟨"blocks, empty",100000,1000000,fun n =>
    let none := (List.range n).foldl (fun out _ => out ++ Deflate.storedHeader false 0) ByteArray.empty
    let last := Deflate.storedBlock true (gray 2 0)
    return decoded .default 1 1 0 0 (Png.chunk Png.tIDAT (Deflate.zlibWrap (none ++ last) (gray 2 0)))⟩,
  ⟨"rows, one pixel in each",100000,1000000,fun n =>
    let data := Png.chunk Png.tIDAT (Deflate.zlibFixed (gray (2 * n) 4))
    return decoded wide 1 n 0 0 data && decoded wide 1 n 0 1 data &&
      -- One row more than the data have.
      !decoded wide 1 (n - 1) 0 0 data⟩,
  -- About 1000 times the size of the file. The limit is the size that the header promises.
  ⟨"bytes, data that expand",1000000,100000000,fun n =>
    let data := Deflate.zlibFixed (gray n 0)
    return data.size < n / 50 && (Inflate.zlibDecode .imageSide n data).isOk &&
      fails (Inflate.zlibDecode .imageSide 1000 data) (· matches .limitExceeded .imageSide ..)⟩]

private def children : List Case := [
  -- With the container this is `Limits.nodes`, 2²⁰.
  ⟨"children, layout, accessibility, hit test and focus",60000,1048575,fun n => do
    let some root ← placed .zstack n | return false
    let hit := hitTest root ⟨900,900⟩
    return root.children.size == n && (A11y.derive root).entries.length == n + 1 &&
      hit.isNone && (Focus.Scope.ofTree root).order.isEmpty⟩,
  -- Six drawing commands for each child stay within `Limits.nodes`.
  ⟨"children, painting",60000,170000,painted .zstack⟩,
  ⟨"children, painting a vertical stack",60000,170000,painted .vstack⟩,
  ⟨"children, vertical stack",60000,1048575,stacked .vstack⟩,
  ⟨"children, horizontal stack",60000,1048575,stacked .hstack⟩,
  ⟨"children, scroll view",60000,1048575,stacked .scrollView⟩,
  ⟨"children, loop in a builder",60000,1000000,fun n => do
    let v : ViewM Nat PUnit := do
      for i in [0:n] do
        if i % 2 == 0 then Divider
      for i in List.range n do
        if i % 2 == 1 then Divider
    return v.nodes.size == n⟩,
  ⟨"children, whole window from a builder",16000,64000,fun n => window 300 300 (VStack do
    for i in [0:n] do
      Divider (length := some (.ofPx (300 - i % 7))))⟩]

/-- A path of `n` short lines, each a subpath of its own. -/
private def lines (n : Nat) : Path := ⟨(Array.range n).flatMap fun i =>
  let x : Rat := (i % 300 : Nat)
  let y : Rat := (i / 300 % 300 : Nat)
  #[.moveTo ⟨x,y⟩,.lineTo ⟨x + 1,y + 1/2⟩]⟩

/-- Lists inside each other. -/
private def nested (n : Nat) : Value := (List.range n).foldl (fun v _ => .list [v]) .unit

/-- A key can have any depth. It is compared, hashed and kept between frames. -/
private def keys : List Case := [
  ⟨"key levels, compared",100000,1000000,fun n =>
    return nested n == nested n && nested n != nested (n + 1)⟩,
  ⟨"key levels, printed",100000,1000000,fun n =>
    return (nested n).toText.length == 15 * n + 10⟩,
  ⟨"key levels, two windows",100000,1000000,fun n => do
    let page (k : Nat) : Node Nat := {kind := .zstack, children := #[{kind := .spacer, key := some (nested k)}]}
    let cfg : Runtime.Config Nat .default := {
      context := {fonts := ← fonts, constraints := .tight ⟨.ofPx 9,.ofPx 9⟩}, target := {w := 9,h := 9}}
    let p : Program Nat Nat Empty Unit := {
      init := (n,[]), update := fun m _ => (m,[]), scene := fun k => Window "" (.emit (page k))}
    let (s,o) := Runtime.start p cfg
    let (s,q) := Runtime.step p s (.retry [{message := n + 1}])
    return o.errors.isEmpty && q.errors.isEmpty && s.front.isSome⟩,
  ⟨"items, tabs and radio buttons",100000,1000000,fun n =>
    let options := (Array.range n).map fun i => (i,"x")
    let tabs := (TabView (μ := Nat) ⟨n - 1,id⟩ options fun _ => pure ()).one
    let radio := (RadioGroup (μ := Nat) "x" ⟨n - 1,id⟩ options).one
    return (tabs.children[0]?.map (·.children.size)) == some n && radio.children.size == n + 1⟩,
  ⟨"items, list of a local state",100000,1000000,fun n =>
    return ((Storable.decode (Storable.encode (List.replicate n 1)) : Option (List Nat)).map List.length) == some n⟩,
  ⟨"items, pairs of two lists",100000,1000000,fun n =>
    return ((List.replicate n 1).zip (List.replicate n 2)).length == n⟩,
  ⟨"items, URI list",20000,100000,fun n =>
    let lim : Limits := {Limits.default with children := n, clipboard := 100 * n}
    let text := (List.range n).foldl (fun s i => s ++ s!"file:///f{i}\r\n") ""
    return match FileDrop.decode lim text.toUTF8 with
      | .ok p => p.files.size == n
      | .error _ => false⟩]

/-- Loops over the subpaths and edges of one path. A path has no limit of its own. -/
private def edges : List Case := [
  ⟨"edges, dashed lines",40000,1000000,fun n =>
    return (Raster.FastStroke.strokePath {} Aff.id {dash := #[4,4]} (lines n)).size == 4 * n⟩,
  ⟨"edges, solid lines",40000,1000000,fun n =>
    return (Raster.FastStroke.strokePath {} Aff.id {} (lines n)).size == 4 * n⟩,
  ⟨"edges, filled",40000,1000000,fun n =>
    let shape := Raster.FastStroke.strokePath {} Aff.id {} (lines n)
    return (Raster.Sparse.fill shape .nonzero ⟨0,0,300,300⟩ {}).data.size ≥ 300 * min 300 (n / 300)⟩]

/-- `n` stacks inside each other. -/
private def tower (n : Nat) : Node Nat :=
  (List.range (n - 1)).foldl (fun v _ => {kind := .zstack, children := #[v]})
    {kind := .spacer, props := {minimum := ⟨9,9⟩, background := some ink}
     handlers := {onTap := some 1}}

/-- A tree with too many levels ends with the error of the limit and shows nothing. The window is asked a
second time, because the first refusal leaves no tree to compare with. -/
private def refused {μ : Type} (mode : Runtime.Mode μ) (view : View μ) : IO Bool := do
  let cfg : Runtime.Config μ .default := {
    context := {fonts := ← fonts, constraints := .tight ⟨.ofPx 60,.ofPx 60⟩}
    target := {w := 60,h := 60}}
  let p : Program Unit μ Empty Unit := {
    init := ((),[]), update := fun _ s => (s,[]), scene := fun _ => Window "" view}
  let limit := Limits.default.treeDepth
  let (s,o) := Runtime.startWith mode p cfg
  let (s,_) := Runtime.stepWith mode p {s with dirty := true} .pump
  return o.errors == [.limitExceeded .treeDepth (limit + 1) limit] && s.front.isNone && s.tree.isNone

private def own (d : DisplayList) : View Nat :=
  .emit {kind := .custom "own", props := {draw := some fun _ _ _ => d}}

-- The body of each state holds the next one, so the tree has no end of its own.
private def states : Nat → View (LocalMsg Nat)
  | 0 => .emit {kind := .spacer}
  | n+1 => stateful "level" n fun (_ : Nat) _ => states n

private def nesting : List Case := [
  -- The deepest view that the default limits show: two display levels for each of 127 and one for the color of
  -- the innermost. The next one would need 257.
  ⟨"levels, deepest view, reconciled, painted and hit",127,127,fun n => do
    let ok ← window 300 300 (.emit (tower n))
    let some old := (Snapshot.keyed .default none (.emit (tower n))).toOption | return false
    let .ok tree := Snapshot.keyed .default (some old) (.emit (tower n)) | return false
    let .ok m := tree.toLayout (← fonts) | return false
    let .ok out := m.place (.tight ⟨300,300⟩) | return false
    return ok && (← refused .ordinary (.emit (tower (n + 1)))) &&
      (hitTest out.root ⟨150,150⟩).any fun h => h.ancestors.length + 1 == n⟩,
  ⟨"levels, deepest measured tree",256,256,fun n => do
    let .ok tree := Snapshot.keyed .default none (.emit (tower n)) | return false
    let .ok m := tree.toLayout (← fonts) | return false
    let .ok out := m.place (.tight ⟨300,300⟩) | return false
    return (A11y.derive out.root).entries.length == n && (hitTest out.root ⟨-1,-1⟩).isNone⟩,
  ⟨"levels, refused view",100000,1000000,fun n => refused .ordinary (.emit (tower n))⟩,
  ⟨"levels, refused local state",100000,1000000,fun n => refused .localState (states n)⟩,
  ⟨"levels, refused drawing",100000,1000000,fun n =>
    refused .ordinary (own ((List.range n).foldl (fun d _ => .container [d]) (.container [])))⟩,
  ⟨"levels, refused clip",100000,1000000,fun n =>
    refused .ordinary (own (.clip ((List.range n).foldl (fun c _ => .both c (.rect ⟨0,0,9,9⟩))
      (.rect ⟨0,0,9,9⟩)) (.container [])))⟩]

/-- An outline with `n` entries inside each other. -/
private def nestedOutline (n : Nat) : OutlineNode Nat :=
  (List.range (n - 1)).foldl (fun below i => {value := i + 1, children := #[below]}) {value := 0}

-- What an application calls on its own description, before anything has checked the levels.
private def unchecked : List Case := [
  ⟨"unchecked levels, mapped messages",100000,1000000,fun n => do
    let mapped := View.map (· + 1) (.emit (tower n))
    return mapped.nodes.size == 1 && (← refused .ordinary mapped) &&
      (← refused .localState (View.withLocalState (.emit (tower n))))⟩,
  ⟨"unchecked levels, environments",100000,1000000,fun n =>
    return ((tower n).propagate.locate [0,0,0]).isSome⟩,
  ⟨"unchecked levels, outline",20000,1000000,fun n =>
    let rows := OutlineGroup.rows (μ := Nat) #[nestedOutline n] id toString (fun _ => ⟨true,fun _ => 0⟩) id
    return rows.size == n && rows.back?.any fun r => r.key == some (.int 0)⟩]

private def cases : List Case :=
  pixels ++ edges ++ keys ++ units ++ crafted ++ pictures ++ bytes ++ glyphs ++ children ++ nesting ++ unchecked ++
    StressInput.cases.map fun (name,small,full,run) => ⟨name,small,full,run⟩

/-- Best time of five runs, in nanoseconds. -/
private def best (act : IO Bool) : IO Nat := do
  let mut least := none
  for _ in [0:5] do
    let start ← IO.monoNanosNow
    unless ← act do throw (.userError "growth: wrong result")
    let time := (← IO.monoNanosNow) - start
    least := some (min time (least.getD time))
  return max 1 (least.getD 1)

/-- Whether `large` stays below `limit` times `small` in one of three rounds. -/
private def within (name : String) (limit : Nat) (small large : IO Bool) : IO Nat := do
  let mut seen := []
  for _ in [0:3] do
    let a ← best small
    let b ← best large
    if (← IO.getEnv "LGTK_STRESS") == some "1" then
      IO.eprintln s!"growth: {name}, {b * 100 / a} percent, limit {limit * 100}"
    if b < limit * a then return 0
    seen := b / a :: seen
  expect s!"{name}: {seen} times as long, limit {limit}" false

private def siblings (keyed : Bool) (n : Nat) : Node Nat :=
  {kind := .vstack, children := Array.ofFn (n := n) fun i =>
    {kind := .custom "leaf", key := if keyed then some (.int i.val) else none}}

/-- Choose the old child for 2000 new ones from one prepared block of 20 000. -/
private def choices (keyed : Bool) : IO Nat := do
  let v := siblings keyed 20000
  let old := (build v).children
  let make : IO (Reconcile.Selector Nat) := IO.lazyPure fun _ => Keyed.resolve old v.children
  let select ← make
  let choose := fun (s : Reconcile.Selector Nat) (i : Nat) => match v.children[i]? with
    | some c => (s.select i c).old.isSome
    | none => false
  within s!"choices in a prepared block, keys {keyed}" 50
    (do return choose (← make) 7)
    (IO.lazyPure fun _ => (List.range 2000).all (choose select))

private def reconciled (keyed : Bool) (n : Nat) : IO (IO Bool) := do
  let v := siblings keyed n
  let old := build v
  return IO.lazyPure fun _ => (Keyed.run (some old) v).tree.children.size == n

private def focused (n : Nat) : IO (IO Bool) := do
  let entries : List Focus.Entry := (List.range n).map fun i =>
    ⟨⟨IdPath.root.child i,.button,none⟩,true,true,true⟩
  return IO.lazyPure fun _ => (Focus.Scope.ofEntries entries).order.length == n

/-- One frame in which every child of a window is in motion. -/
private def moving (n : Nat) : IO (IO Bool) := do
  let cfg : Runtime.Config Nat .default := {
    context := {fonts := ← fonts, constraints := .tight ⟨.ofPx 300,.ofPx 300⟩}
    target := {w := 300,h := 300}}
  let p : Program Nat Nat Empty Unit := {
    init := (0,[]), update := fun _ k => (k + 1,[]), subscriptions := fun _ => [.frames fun _ => 1]
    scene := fun k => Window "" (VStack do
      for i in [0:n] do
        (Divider (length := some (.ofPx (300 - (i + k) % 7)))).animation (.easeOut 9000000000) k)}
  let (s,_) := Runtime.start p cfg
  let (s,_) := Runtime.step p s (.clock 20000000)
  return IO.lazyPure fun _ =>
    let (next,out) := Runtime.step p s (.clock 40000000)
    out.published && out.errors.isEmpty && next.animation.tracks.length ≥ n

private def grows (name : String) (n : Nat) (task : Nat → IO (IO Bool)) : IO Nat := do
  within name 24 (← task n) (← task (8 * n))

private def growth : IO Nat := do
  return (← choices true) + (← choices false) +
    (← grows "reconciliation with keys" 500 (reconciled true)) +
    (← grows "reconciliation without keys" 500 (reconciled false)) +
    (← grows "focus order" 1000 focused) +
    (← grows "frame of a moving window" 200 moving)

/-- Entry of the child process (`tests --stress-probe`). Names each case before it runs, so that
the last name tells where the stack ended. `LGTK_STRESS_CASE` limits a run by hand to the cases whose name begins
with it. -/
def probe : IO UInt32 := do
  let full := (← IO.getEnv "LGTK_STRESS") == some "1"
  let only := (← IO.getEnv "LGTK_STRESS_CASE").getD ""
  let mut failed := 0
  for c in cases do
    unless c.name.startsWith only do continue
    let n := if full then c.full else c.small
    IO.eprintln s!"stress: {c.name}, {n}"
    let start ← IO.monoMsNow
    let ok ← c.run n
    IO.eprintln s!"stress:   {if ok then "ok" else "FAIL"} in {(← IO.monoMsNow) - start} ms"
    unless ok do failed := failed + 1
  return if failed == 0 then 0 else 1

/-- Run every payload loop on a stack of 1 MiB, then compare times. -/
def suite : Suite where
  name := "core.stress"
  run := do
    let result ← IO.Process.output {
      cmd := (← IO.appPath).toString, args := #["--stress-probe"]
      env := #[("LEAN_STACK_SIZE_KB",some "1024"),("LGTK_STRESS_CASE",none)]}
    let ok := result.exitCode == 0
    if !ok || (← IO.getEnv "LGTK_STRESS") == some "1" then IO.eprint result.stderr
    return (← expect s!"payload loops on a small stack, exit code {result.exitCode}" ok) + (← growth)

end Tests.Core.Stress
