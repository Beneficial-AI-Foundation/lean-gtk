import LeanGtk.App.Scene
import LeanGtk.Backend.X11.Startup

/-!
# X11 size policy and full-screen intent (Plan.md §4.10 B-2/B-5, R-PDF-9)

[ICCCM §4.1.2.3](https://www.x.org/releases/X11R7.7/doc/xorg-docs/icccm/icccm.html)
defines WM_NORMAL_HINTS in client pixels. The initial size travels in
CreateWindow. PSize records that the program supplied it.
[EWMH §§3, 5.7 and 9.11](https://specifications.freedesktop.org/wm/latest-single/)
distinguish a newly created window's initial property from a root-directed
state change on a managed window. The client asks, the WM decides. Keep
using ConfigureNotify for actual geometry. See also
[X11 protocol Appendix B](https://www.x.org/releases/X11R7.7/doc/xproto/x11protocol.html).

Use one Plan per top-level generation. Submit each request with the plan's
window as authority through Client.State.issue. Retry the identical suffix
at a sequence barrier. Commit the state only after all its requests enter
the send queue. Neither planning nor checking consumes a serial or an XID.
-/

namespace LeanGtk.X11.WmState
open Wire
open Ids (Handle)

variable {lim : Limits} {caps : Request.Caps}

/-- Extra names needed in the startup atom round trip. -/
def atomNames : List ByteArray :=
  ["_NET_WM_STATE".toUTF8,"_NET_WM_STATE_FULLSCREEN".toUTF8]

/-- Complete multi-window startup list, preserving previous reply order. -/
def startupAtoms : List ByteArray := Startup.atomNames ++ atomNames

private structure Atoms where
  state : UInt32
  full : UInt32

private def resolve (c : Client.State lim) (w : Handle) : Result Atoms := do
  if c.closed || w.kind != .window || !c.ids.live w then
    throw (.invalidArgument "expected a live X11 window generation")
  let some state := c.atoms.lookup "_NET_WM_STATE".toUTF8
    | throw (.notFound "_NET_WM_STATE")
  let some full := c.atoms.lookup "_NET_WM_STATE_FULLSCREEN".toUTF8
    | throw (.notFound "_NET_WM_STATE_FULLSCREEN")
  if state ≤ 68 || full ≤ 68 || full == state || c.choice.screen.root ≤ 1 then
    throw (.protocol "X11" "invalid WM state atoms or root")
  return ⟨state,full⟩

private def dimensions (lim : Limits) (scale : Scale) (s : Size) :
    Result (UInt16 × UInt16) := do
  let t ← Startup.target lim s scale .rgba
  return (t.w.toUInt16,t.h.toUInt16)

/-- Combine optional logical bounds and the startup host's device bounds.
Reject an empty intersection and any dimension lost to CARD16 conversion. -/
def hints (lim : Limits) (scale : Scale) (options : WindowOptions)
    (host : Wm.SizeHints := {}) : Result Wm.SizeHints := do
  options.validate lim scale
  let (x,y) := host.minimum
  if x == 0 || y == 0 then throw (.invalidArgument "zero host minimum")
  let (u,v) ← match options.minimum with
    | some size => dimensions lim scale size
    | none => pure (x,y)
  let lo := (max x u,max y v)
  lim.check .side lo.1.toNat
  lim.check .side lo.2.toNat
  let hi ← match options.maximum with
    | none => pure host.maximum
    | some size => do
      let (w,h) ← dimensions lim scale size
      let (a,b) := host.maximum.getD (w,h)
      pure (some (min w a,min h b))
  if let some (a,b) := hi then
    if a < lo.1 || b < lo.2 then throw (.invalidArgument "inconsistent X11 size hints")
    lim.check .side a.toNat
    lim.check .side b.toNat
  return ⟨lo,hi⟩

/-- Geometry shared by window creation, event translation and first paint. -/
structure Opening where
  logical : Size
  target : Presentation.Target
  bounds : Wm.SizeHints

/-- Resolve default logical size once at the connection's chosen scale.
Incompatible host policy is a diagnostic before CreateWindow. -/
def opening (lim : Limits) (cfg : Startup.Config) (scale : Scale)
    (options : WindowOptions) (format : PixelFormat) : Result Opening := do
  let bounds ← hints lim scale options cfg.wm.hints
  let logical ← options.openingSize cfg.size lim scale
  let t ← Startup.target lim logical scale format
  let (x,y) := bounds.minimum
  if t.w < x.toNat || t.h < y.toNat ||
      bounds.maximum.any (fun (u,v) => t.w > u.toNat || t.h > v.toNat) then
    throw (.invalidArgument "X11 opening size outside host bounds")
  return ⟨logical,t,bounds⟩

private def words (xs : List UInt32) : ByteArray :=
  (xs.foldl Bytes.Writer.u32le (Bytes.Writer.empty 0)).bytes

-- WM_NORMAL_HINTS : WM_SIZE_HINTS/32. The obsolete position and size
-- fields are padding. Leave increments, aspect, base and gravity unspecified.
private def normal (bounds : Wm.SizeHints) : ByteArray :=
  let (a,b) := bounds.minimum
  let (c,d) := bounds.maximum.getD (0,0)
  words [if bounds.maximum.isSome then 56 else 24,0,0,0,0,
    a.toUInt32,b.toUInt32,c.toUInt32,d.toUInt32,0,0,0,0,0,0,0,0,0]

private def setHints (w : Handle) (data : ByteArray) : WindowRequest :=
  .changeProperty 0 w.id 40 41 32 data

private def message (root : UInt32) (w : Handle) (a : Atoms) (full : Bool) : WindowRequest :=
  -- ClientMessage/32, zero sequence. ADD or REMOVE exactly one state.
  -- Source 1 is an ordinary application. All unused long words are zero.
  let bytes := (ByteArray.mk #[33,32,0,0]) ++
    words [w.id,a.state,if full then 1 else 0,a.full,0,1,0]
  .sendEvent false root 0x180000 bytes

/-- Last submitted intent, independent of the window manager's actual state.
Keep host bounds separate so later removal of a logical constraint works. -/
structure State where
  private mk ::
  window : Handle
  private host : Wm.SizeHints
  private data : ByteArray
  fullScreen : Bool

/-- Typed pending requests already checked against the connection limits.
The state belongs to the client that produced this plan. -/
structure Plan (lim : Limits) (caps : Request.Caps) where
  private mk ::
  state : State
  requests : List WindowRequest
  accepted : ∀ op ∈ requests, (op.encode lim caps).isOk = true

private def check (lim : Limits) (caps : Request.Caps) : List WindowRequest → Result Unit
  | [] => .ok ()
  | op :: rest => match op.encode lim caps with
    | .error e => .error e
    | .ok _ => check lim caps rest

private theorem checked (xs : List WindowRequest) (h : check lim caps xs = .ok ()) :
    ∀ op ∈ xs, (op.encode lim caps).isOk = true := by
  induction xs with
  | nil => simp
  | cons op rest ih =>
    rw [check] at h
    cases e : op.encode lim caps with
    | error => simp [e] at h
    | ok => simp [e] at h; exact List.forall_mem_cons.mpr ⟨by simp [e,Except.isOk,Except.toBool],ih h⟩

private def plan (lim : Limits) (caps : Request.Caps) (state : State) (xs : List WindowRequest) :
    Result (Plan lim caps) := do
  lim.check .eventQueue xs.length
  match h : check lim caps xs with
  | .ok _ => return ⟨state,xs,checked xs h⟩
  | .error e => throw e

/-- Every planned operation has a bounded encoding with a negotiated length,
and decoding that complete request recovers the precise operation. -/
theorem Plan.bounded (p : Plan lim caps) (op : WindowRequest) (mem : op ∈ p.requests) :
    ∃ b, op.encode lim caps = .ok b ∧ b.size ≤ lim.displayReply ∧
      op.fields.WireLaw lim caps b ∧ WindowRequest.decode lim caps b = .ok op := by
  have h := p.accepted op mem
  cases e : op.encode lim caps with
  | error => simp [e,Except.isOk,Except.toBool] at h
  | ok b =>
    have law := (WindowRequest.wire lim caps op b e).2
    have bound : b.size ≤ lim.displayReply := by
      obtain ⟨_,_,_,_,_,_,bound,_⟩ := law
      exact bound
    exact ⟨b,rfl,bound,law,WindowRequest.decode_encode lim caps op b e⟩

/-- All properties for a new window, before MapWindow. Use `cfg.title` for
this slot. Replace the default hints in place to keep exactly one write.
A fresh normal window needs no initial _NET_WM_STATE property. -/
def initial (c : Client.State lim) (w : Handle) (cfg : Startup.Config)
    (scale : Scale) (options : WindowOptions) : Result (Plan lim c.caps) := do
  let atoms ← resolve c w
  if Startup.atomNames.any (fun name => (c.atoms.lookup name).any (· ≤ 68)) then
    throw (.protocol "X11" "startup atom aliases a predefined atom")
  let geometry ← opening lim cfg scale options c.choice.pixels
  let data := normal geometry.bounds
  let props ← Startup.properties c w {cfg with wm.hints := geometry.bounds}
  let requests := props.map fun
    | .changeProperty 0 _ 40 41 32 _ => setHints w data
    | op => op
  let extra : List WindowRequest := if options.fullScreen then
    [.changeProperty 0 w.id atoms.state 4 32 (words [atoms.full])] else []
  plan lim c.caps ⟨w,cfg.wm.hints,data,options.fullScreen⟩ (requests ++ extra)

/-- Recompute policy at the current scale. Never reset current geometry to
the requested initial size. A changed full-screen request goes to the WM
without overwriting any other state it maintains. Title updates use Icon.title. -/
def mapped (c : Client.State lim) (s : State) (scale : Scale) (options : WindowOptions) :
    Result (Plan lim c.caps) := do
  let atoms ← resolve c s.window
  let data := normal (← hints lim scale options s.host)
  let props := if data == s.data then [] else [setHints s.window data]
  let extra := if options.fullScreen == s.fullScreen then []
    else [message c.choice.screen.root s.window atoms options.fullScreen]
  plan lim c.caps ⟨s.window,s.host,data,options.fullScreen⟩ (props ++ extra)

private theorem plan_ok (state : State) (xs : List WindowRequest) (p : Plan lim caps)
    (h : plan lim caps state xs = .ok p) : p.state = state ∧ p.requests = xs := by
  simp only [plan,bind,Except.bind,pure,Except.pure] at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  cases h
  exact ⟨rfl,rfl⟩

private theorem words_size (xs : List UInt32) : (words xs).size = xs.length * 4 := by
  have aux (w : Bytes.Writer) :
      (xs.foldl Bytes.Writer.u32le w).size = w.size + xs.length * 4 := by
    induction xs generalizing w with
    | nil => simp
    | cons x xs ih => rw [List.foldl_cons,ih,Bytes.Writer.size_u32le,List.length_cons]; omega
  change (xs.foldl Bytes.Writer.u32le (Bytes.Writer.empty 0)).size = _
  rw [aux]
  exact Nat.zero_add _

/-- Managed windows only receive size hints directly. State changes travel
as non-propagating ClientMessages to the selected screen's WM. -/
def Managed (root window : UInt32) : WindowRequest → Prop
  | .changeProperty 0 w 40 41 32 data => w = window ∧ data.size = 72
  | .sendEvent false dest 0x180000 event => dest = root ∧ event.size = 32
  | _ => False

/-- A mapped update keeps the original generation and records the requested
intent. It never writes _NET_WM_STATE directly, and issues at most two requests. -/
theorem mapped_ok (c : Client.State lim) (s : State) (scale : Scale)
    (options : WindowOptions) (p : Plan lim c.caps)
    (h : mapped c s scale options = .ok p) :
    p.state.window = s.window ∧ p.state.fullScreen = options.fullScreen ∧
      p.requests.length ≤ 2 ∧ ∀ op ∈ p.requests, Managed c.choice.screen.root s.window.id op := by
  simp only [mapped,bind,Except.bind] at h
  cases hr : resolve c s.window <;> simp only [hr] at h
  · contradiction
  cases hb : hints lim scale options s.host <;> simp only [hb] at h
  · contradiction
  obtain ⟨state,ops⟩ := plan_ok _ _ _ h
  rw [state,ops]
  refine ⟨rfl,rfl,?_⟩
  split <;> split <;> simp [Managed,setHints,normal,message,words_size,ByteArray.size_append] <;> rfl

end LeanGtk.X11.WmState
