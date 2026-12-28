import LeanGtk.Test.Trace

/-! # Public scripted UI tests (Plan.md §3.3, §5.9)

Use `launch` inside a `UITest` block, then `UITest.run cfg script`.
The test supplies fonts and expected PNG bytes as values. Set `record` to
capture missing goldens intentionally. The report includes named images
and a replay of every external input against a fresh instance of the program.
-/

namespace LeanGtk

/-- Accessible role and name, displayed text or a stable retained identity. -/
inductive Query where
  /-- A button with this accessible name. -/
  | button (name : String)
  /-- A text field with this accessible name. -/
  | textField (name : String)
  /-- A text, or a text field, that shows exactly this. -/
  | text (value : String)
  /-- A node of this kind with this accessible name. -/
  | role (kind : NodeKind) (name : String)
  /-- The node with this identity. -/
  | id (value : NodeId)
  deriving Repr

/-- Visible geometry and control state resolved from the installed tree. -/
structure Element where
  /-- Identity of the node. -/
  id : NodeId
  /-- Its accessible name. -/
  name : String
  /-- The text that it shows, or the content of a text field. -/
  text : String
  /-- The visible part, in logical pixels of the window. -/
  frame : Rect
  /-- False if the node or a container around it is disabled. -/
  enabled : Bool

namespace UITest

/-- Dimensions are device pixels at scale one. All files stay with the caller. -/
structure Config where
  /-- The fonts to lay out and draw with. -/
  fonts : LayoutFonts .default
  /-- Width of the window in pixels. -/
  width : Nat := 320
  /-- Height of the window in pixels. -/
  height : Nat := 200
  /-- The color behind the content. -/
  background : Rgba := .transparent
  /-- The expected PNG files for `App.expectSnapshot`, by name. -/
  goldens : Array (String × ByteArray) := #[]
  /-- Accept every snapshot without comparing. The report then has the new files. -/
  record : Bool := false

/-- Snapshots are deterministic RGBA8 PNGs. Replay checks all intermediate
frames, including ones between named assertions. -/
structure Report where
  /-- The PNG files of `App.expectSnapshot`, by name, in order. -/
  snapshots : Array (String × ByteArray)
  /-- What the runtime did in each step. -/
  samples : Array Headless.Sample
  /-- Run all inputs again on a new instance of the program and check that every step is the
  same. -/
  replay : Unit → Result Unit

/-- One launched window. The types stay packaged together across do-notation. -/
inductive Session : Type 1 where
  /-- The program, its settings, its current state and the inputs so far. -/
  | running {σ μ ε ρ : Type} (mode : Runtime.Mode μ) (program : Program σ μ ε ρ)
      (cfg : Runtime.Config μ .default) (machine : Headless.Machine σ μ ε .default)
      (trace : Headless.Trace μ ρ)

/-- Pure interpreter state local to one test invocation. -/
structure Context where
  /-- The settings of the test. -/
  config : Config
  /-- The window, once the test has launched one. -/
  session : Option Session := none
  /-- The snapshots taken so far. -/
  snapshots : Array (String × ByteArray) := #[]

end UITest

/-- A fallible pure computation over a test's window and captured snapshots. -/
structure UITest (α : Type) where
  /-- Run the test from a context. The result is an answer and the next context, or the first
  error. -/
  eval : UITest.Context → Except Error (α × UITest.Context)

instance : Monad UITest where
  pure a := ⟨fun ctx => .ok (a,ctx)⟩
  bind x f := ⟨fun ctx => do
    let (a,next) ← x.eval ctx
    (f a).eval next⟩

namespace UITest

variable {σ μ ε ρ : Type} {α : Type}

/-- A handle for the single window of this test. -/
structure App where
  private mk ::

private def checked (m : Headless.Machine σ μ ε .default) : Result Unit := do
  for st in m.steps do
    if let some e := st.output.errors.head? then throw e

/-- Construct a test window with explicit routing policy for custom controls. -/
def launchWith (p : Program σ μ ε ρ) (mode : Runtime.Mode μ)
    (host : Host.Config μ .default := {}) : UITest App := ⟨fun ctx => do
  if ctx.session.isSome then throw (.invalidArgument "window already launched")
  let c := ctx.config
  let size : Size := ⟨⟨c.width * 64⟩,⟨c.height * 64⟩⟩
  let cfg : Runtime.Config μ .default :=
    {context := {fonts := c.fonts,constraints := .tight size,clip := some (.ofOriginSize ⟨0,0⟩ size)}
     target := {w := c.width,h := c.height,background := c.background},host}
  match Headless.start p cfg mode with
  | .error e => throw e
  | .ok m =>
    if let .error e := checked m then throw e
    return (⟨⟩,{ctx with session := some (.running mode p cfg m (.initial m))})⟩

/-- Execute a test without a display and expose a reproducible transcript. -/
def run (cfg : Config) (script : UITest α) : Result (α × Report) := do
  match script.eval {config := cfg} with
  | .error e => throw e
  | .ok (answer,ctx) =>
    let some (.running mode p initial _ trace) := ctx.session | throw (.notFound "no window launched")
    let replay := fun _ : Unit => (trace.replay p initial mode).map fun _ => ()
    return (answer,⟨ctx.snapshots,trace.samples,replay⟩)

end UITest

/-- Launch an ordinary application on the headless runtime. -/
def launch {σ μ ε ρ : Type} (p : Program σ μ ε ρ) : UITest UITest.App :=
  UITest.launchWith p .ordinary

/-- Launch a program whose messages include typed local setters. -/
def launchLocal {σ μ ε ρ : Type} (p : Program σ (LocalMsg μ) ε ρ) : UITest UITest.App :=
  UITest.launchWith p .localState

namespace UITest

variable {α μ : Type}

private def element? (t : HitTarget μ .default) (query : Query) : Option Element := do
  let n := t.node
  let p := n.source.props
  let name := p.accessibilityLabel.getD (if n.id.kind == .text then p.text else p.label)
  let matchesQuery : Bool := match query with
    | .role k label => n.id.kind == k && name == label
    | .button label => n.id.kind == .button && name == label
    | .textField label => n.id.kind == .textField && name == label
    | .text value => (n.id.kind == .text || n.id.kind == .textField) && p.text == value
    | .id id => n.id == id
  guard matchesQuery
  guard (!t.path.any fun a => a.style.hidden || a.source.props.hidden || a.source.props.opacity == 0)
  let frame := n.frame ∩ n.clip.getD n.frame
  guard (!decide frame.IsEmpty)
  let enabled := !t.path.any fun a => a.style.disabled || a.source.props.disabled
  return ⟨n.id,name,p.text,frame,enabled⟩

private def inspectWindow (f : ∀ {σ μ ε : Type}, Headless.Machine σ μ ε .default → Result α) :
    UITest α := ⟨fun ctx => do
  let some (.running _ _ _ m _) := ctx.session | throw (.notFound "no window launched")
  match f m with
  | .error e => throw e
  | .ok a => return (a,ctx)⟩

/-- Resolve a unique visible element. Ambiguity is explicit so actions never
silently switch between two same-name controls. -/
def App.find (_app : App) (query : Query) : UITest Element :=
  inspectWindow fun m => do
    let some root := m.state.host.route.root | throw (.notFound "no presented layout")
    match (HitTarget.frontToBack root).filterMap (element? · query) with
    | [] => throw (.notFound (reprStr query))
    | [el] => return el
    | _ => throw (.invalidArgument ("ambiguous element " ++ reprStr query))

/-- Require that the displayed window contains an unambiguous match. -/
def App.expect (app : App) (q : Query) : UITest Unit := do
  let _ ← app.find q

private def dispatchState
    (make : ∀ {σ μ ρ : Type}, Runtime.State σ μ .default → HostInput μ ρ) : UITest Unit :=
  ⟨fun ctx => do
    let some (.running mode p initial m trace) := ctx.session | throw (.notFound "no window launched")
    if m.state.closed then throw (.invalidArgument "window closed")
    let input := make m.state
    match Headless.send p m input mode with
    | .error e => throw e
    | .ok next =>
      if let .error e := checked next then throw e
      let trace := trace.push input next
      -- The text for a paste is an input of its own, so a replay needs no clipboard.
      let some answer := next.paste? | return ((),{ctx with session := some (.running mode p initial next trace)})
      match Headless.send p next answer mode with
      | .error e => throw e
      | .ok last =>
        if let .error e := checked last then throw e
        return ((),{ctx with session := some (.running mode p initial last (trace.push answer last))})⟩

private def dispatch (make : ∀ {μ ρ : Type}, Instant → HostInput μ ρ) : UITest Unit :=
  dispatchState fun s => make s.host.clock.now

/-- Send a raw event through validation and the same dispatch path as a driver. The key for a paste in a
text field gets the text of the clipboard at once, if there is any. -/
def App.event (_app : App) (e : RawEvent) : UITest Unit :=
  dispatch fun _ => .native e

/-- Advance monotone time by this many nanoseconds in one scheduler sample. -/
def App.advance (_app : App) (elapsed : Duration) : UITest Unit :=
  dispatch fun now => .clock (now + elapsed)

/-- Move the window to a screen with this scale. It keeps its size in device pixels, so its size in
logical pixels changes, and `Sub.windowEvents` hears it as `.resized`. Send `.window (.resized size)`
afterwards to give the window another size. Fails if the size is no whole number of 1/64 logical pixels at this scale. -/
def App.scale (_app : App) (value : Scale) : UITest Unit :=
  dispatch fun _ => .scale value

/-- Tell the program that the window has entered full screen or left it, as a driver does when the
system reports it. Only `Sub.fullScreen` hears it. The window itself does not change. -/
def App.fullScreen (_app : App) (on : Bool) : UITest Unit :=
  dispatchState fun s => s.fullScreenInput on

private def position (app : App) (q : Query) : UITest (Element × Point) := do
  let el ← app.find q
  let r := el.frame
  let pt : Point := ⟨⟨(r.x0.units+r.x1.units)/2⟩,⟨(r.y0.units+r.y1.units)/2⟩⟩
  inspectWindow fun m => do
    let some root := m.state.host.route.root | throw (.notFound "no presented layout")
    let hit := hitTest root pt m.state.cfg.host.routing.accept
    if !el.enabled || hit.map HitTarget.id != some el.id then
      throw (.invalidArgument ("unreachable control " ++ reprStr q))
    return (el,pt)

-- A fresh window has no pointer crossing yet. Motion and scrolling outside
-- the window would be suppressed by the input validator. Recheck the target
-- after hover handlers have had a chance to change the layout.
private def moveTo (app : App) (q : Query) : UITest Point := do
  let (_,pt) ← position app q
  let inside ← inspectWindow fun m => .ok m.state.host.route.stream.inside
  app.event (.pointer {action := if inside then .move else .enter,position := pt})
  let (_,p) ← position app q
  return p

/-- Move to the clipped center, then press and release the primary button. -/
def App.tap (app : App) (q : Query) : UITest Unit := do
  let p ← moveTo app q
  app.event (.pointer {action := .down 1,position := p})
  app.event (.pointer {action := .up 1,position := p})

/-- Gain focus by tapping and deliver a real text commit to the focused field. -/
def App.type (app : App) (q : Query) (text : String) : UITest Unit := do
  let el ← app.find q
  app.tap q
  let _ ← inspectWindow fun m => do
    if el.id.kind != .textField || m.state.host.route.focus != some el.id then
      throw (.invalidArgument "text field did not acquire focus")
    return ()
  app.event (.text (.commit text))

/-- Generate paired physical transitions for a logical key. -/
def App.key (app : App) (logical : LogicalKey) (modifiers : Modifiers := {})
    (physical : UInt32 := 1) : UITest Unit := do
  app.event (.key {physical,logical,modifiers,down := true})
  app.event (.key {physical,logical,modifiers,down := false})

/-- Scroll at an eligible control in logical coordinates. -/
def App.scroll (app : App) (q : Query) (delta : Point) : UITest Unit := do
  let pt ← moveTo app q
  app.event (.scroll {position := pt,delta})

/-- Move the pointer to the clipped center of a view and begin a pinch there. Fails if the pinch would
not reach this view, one around it or one inside it: if nobody there has `.onMagnify`, or something
covers it. -/
def App.beginMagnify (app : App) (q : Query) (change : Int := 0) : UITest Unit := do
  let el ← app.find q
  let place : Point := ⟨⟨(el.frame.x0.units+el.frame.x1.units)/2⟩,⟨(el.frame.y0.units+el.frame.y1.units)/2⟩⟩
  let inside ← inspectWindow fun m => .ok m.state.host.route.stream.inside
  app.event (.pointer {action := if inside then .move else .enter,position := place})
  inspectWindow fun m => do
    let route := m.state.host.route
    let some r := Route.magnifyTarget (Host.routing m.state.cfg.host m.state.subscriptions) route place
      | throw (.invalidArgument ("no view for a pinch at " ++ reprStr q))
    let near := (HitTarget.frontToBack ((route.root.getD r.target.node))).any fun t =>
      t.id == el.id && (r.target.path.any (·.id == el.id) || t.path.any (·.id == r.target.id))
    if !el.enabled || !near then throw (.invalidArgument ("covered control " ++ reprStr q))
  app.event (.magnify {phase := .began,position := place,change})

/-- The next event of the open pinch, at its last place. Fails without one. Use `App.event` for a
stream that is out of order, or to move the place. -/
def App.stepMagnify (app : App) (phase : MagnifyPhase) (change : Int := 0) : UITest Unit := do
  let place ← inspectWindow fun m => match m.state.host.route.stream.pinch with
    | some p => .ok p
    | none => throw (.invalidArgument "no pinch is open")
  app.event (.magnify {phase,position := place,change})

/-- A whole pinch over a view: `began`, one `changed` for each number, and the end. A change is in
1/65536 of the scale, so 65536 doubles it and -32768 halves it. -/
def App.magnify (app : App) (q : Query) (changes : List Int) (finish : MagnifyPhase := .ended) :
    UITest Unit := do
  app.beginMagnify q
  for change in changes do app.stepMagnify .changed change
  app.stepMagnify finish

/-- The shape of the mouse pointer that the window asked its host for last. Move the pointer with
`App.event`, `App.tap` or `App.scroll` first. A new window has the arrow. -/
def App.pointer (_app : App) : UITest PointerShape := inspectWindow fun m => .ok m.pointer

/-- The text of the clipboard, `none` before the first write. A write of the program or of a key in a
text field counts only if it passed the same gate as with a real display. -/
def clipboard : UITest (Option String) := inspectWindow fun m => .ok m.clipboard

/-- Put text into the clipboard, as another program would. This is no input: the window does not hear
of it until the user pastes. -/
def setClipboard (text : String) : UITest Unit := ⟨fun ctx => do
  let some (.running mode p initial m trace) := ctx.session | throw (.notFound "no window launched")
  return ((),{ctx with session := some (.running mode p initial {m with clipboard := some text} trace)})⟩

/-- Capture exact bytes of the complete displayed frame as a deterministic PNG. -/
def App.snapshot (_app : App) : UITest ByteArray := inspectWindow fun m => m.png

private def compare (name : String) (png : ByteArray) : UITest Unit := ⟨fun ctx => do
  if ctx.snapshots.any (·.1 == name) then throw (.invalidArgument ("duplicate snapshot " ++ name))
  if !ctx.config.record then
    let some (_,expected) := ctx.config.goldens.find? (·.1 == name)
      | throw (.notFound ("golden " ++ name))
    if expected != png then throw (.invalidArgument ("snapshot differs " ++ name))
  return ((),{ctx with snapshots := ctx.snapshots.push (name,png)})⟩

/-- Compare a snapshot with supplied golden bytes, or collect it in record mode. -/
def App.expectSnapshot (app : App) (name : String) : UITest Unit := do
  compare name (← app.snapshot)

end UITest
end LeanGtk
