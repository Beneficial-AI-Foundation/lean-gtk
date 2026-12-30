import LeanGtk.Backend.Authentication.Hold
import LeanGtk.App.Arrivals
import LeanGtk.Backend.Interface
import LeanGtk.Widgets.WindowControls
import LeanGtk.Backend.Wayland.Session
import LeanGtk.Backend.Wayland.Source
import LeanGtk.Backend.Wayland.Transfer

/-! # Pure Wayland runtime bridge (Plan.md §3.4, §4.10 B-6 to B-9, §4.11 C-1)

Use the frozen interface for fragments and runtime inputs. Consume each
successor's session.operations with the matching display bytes. When
keymapBytes is present, supply exactly that descriptor payload via keymap
before the next normal step. Drain more with pump. On terminal exit or
transport failure disconnect and release all remaining mappings and fds.

**The clipboard** (docs/wayland-clipboard-plan.md §5.7). With `Config.clipboard` every step carries out
the clipboard requests among its receipts, in their order and with the ledger that the runtime has
then. The driver does the following, and nothing here needs a pipe.

* `Operation.receive offset` in `session.operations`: make a pipe. Its write end goes with that byte of
  the output. There is one such read at a time, `State.reader`. When it has ended, wait until the state
  is `settled` and call `pasted` with the bytes or with the reason of the failure. If `reader` is none,
  the window has ended: drop the pipe.
* `State.descriptor` is `sink payload` or `discard`: do that with the oldest descriptor, then call
  `served`. Until then no later frame is looked at.
* `State.refused`: why requests of this turn had no effect. Count each. A refusal tells the program
  nothing, as on X11 and macOS. The router keeps a refused paste open, and the next press of the key
  takes its place.

**Key repeat.** The driver makes the repeats of a held key, because the compositor sends none. The time of
`HostInput.clock` is the time of the presses that follow it. When `State.repeatAt` has come and nothing
that arrived is left unread, call `repeated`: a release that is there already comes first.
-/

namespace LeanGtk.Wayland.Backend
open LeanGtk.Backend

variable {σ μ ε ρ : Type} {lim : Limits}

/-- Opt in with a projection of processed application messages and a
separate constructor for initial and changed compositor state. Map close
in the application update policy. Never interpret a confirmation as a
request. The shell v1 protocol has no server decoration negotiation. -/
structure Controls (μ : Type) where
  action : μ → Option WindowControls.Action
  confirmed : WindowControls → μ

/-- Default logical size when the compositor leaves one or both axes open. -/
structure Config (μ : Type) (lim : Limits) where
  fonts : LayoutFonts lim
  width : Nat := 640
  height : Nat := 480
  title : String := "LeanGtk"
  appId : String := "org.leangtk.App"
  endian : Wire.Endian := .little
  env : Env := {}
  background : Rgba := .ofRgb 255 255 255
  host : Host.Config μ lim := {}
  controlMotion : Bool := true
  controls : Option (Controls μ) := none
  /-- The driver can pass pipes, so copy and paste are carried out. Without it the clipboard requests stay
  in the receipts of the outputs, and the driver has to refuse them. -/
  clipboard : Bool := false

/-- Selection boundary and the grant of its originating copy, in runtime
clock units. Even a missing grant retains a boundary for fail-closed use. -/
structure SelectionClaim where
  frame : DataDevice.Claim
  grant : Option Transfer.Grant

/-- Internal continuations always precede another framed event. A blocked
publication waits for the compositor independently of application timers. -/
structure State (σ μ ε ρ : Type) (lim : Limits) where
  private mk ::
  cfg : Config μ lim
  session : Session lim
  runtime : Option (Runtime.State σ μ lim) := none
  private launch : Runtime.Config μ lim → Runtime.State σ μ lim × HostOutput μ ε
  private advance : Runtime.State σ μ lim → HostInput μ ρ → List (Cmd μ ε) →
    Runtime.State σ μ lim × HostOutput μ ε
  private pointer : Runtime.State σ μ lim → List RawEvent → List (Cmd μ ε) →
    Runtime.State σ μ lim × HostOutput μ ε
  private pointerRev : List Event := []
  private epoch : Instant
  private wake : Option Instant := none
  private exit : Option UInt32 := none
  private disconnected : Bool := false
  private buffered : ByteArray := {}
  private inspect : Bool := false
  private offset : Nat := 0
  private held : Option (Wire.Frame × Ancillary lim) := none
  private pending : List Event := []
  private next : Option (HostInput μ ρ) := none
  private commands : List (Cmd μ ε) := []
  -- The number and the text bytes of `commands`. A turn counts what it adds and decides, not what waits.
  private weight : Runtime.Weight commands := .count _
  private advanceBalanced : ∀ rt e cmds, Runtime.Balanced cmds (advance rt e cmds).2
  private pointerBalanced : ∀ rt raw cmds, Runtime.Balanced cmds (pointer rt raw cmds).2
  -- The connection is lost, or the host has said that the window is gone. Nothing new comes in then.
  private gone : Bool := false
  private installed : Geometry
  private confirmation : Option μ := none
  private previous : Option (Snapshot.Context lim × LeanGtk.Presentation.Target) := none
  /-- What the stamps of the display say about how long its events wait (docs/publications.md §4). -/
  private arrivals : Option SecureAction.Arrival := none
  /-- Who gets the text of the open read. None if no read is open. -/
  reader : Option (Transfer.Reader μ lim) := none
  /-- The reads that wait for the open one. -/
  waiting : Transfer.Waiting μ lim := {}
  /-- Why clipboard requests had no effect, each once, in the turn in which it was decided. -/
  refused : List Error := []
  /-- Authority of the last successful copy in runtime clock units. -/
  copyGrant : Option Transfer.Grant := none
  /-- Claims of this display batch only, newest first. No payload is retained. -/
  claims : List SelectionClaim := []
  /-- The effects that are questions to the authentication service. It never changes. -/
  asks : ε → Bool
  /-- Which keys the program may get after such a question, in runtime clock units. -/
  keys : Authentication.Hold := .initial

/-- Translate exactly the deadline issued with this source to the clock
used by the socket loop. A descriptor never receives a fresh deadline. -/
def State.sinkGrant (s : State σ μ ε ρ lim) : Option Transfer.Grant :=
  s.copyGrant.map fun g => {g with deadline := s.epoch + g.deadline}

/-- The original claim in connection time for a first display write,
separate from the grant now associated with the source payload. -/
def State.claimGrant (s : State σ μ ε ρ lim) (claim : SelectionClaim) : Option Transfer.Grant :=
  claim.grant.map fun g => {g with deadline := s.epoch + g.deadline}

/-- What to do with the oldest descriptor before anything else goes on. Then call `keymap` or
`served`. -/
def State.descriptor (s : State σ μ ε ρ lim) : Option (Ancillary lim) := s.held.map Prod.snd

/-- Required size of the next keyboard descriptor, independent of which
byte fragment carried the descriptor. No payload is a wire argument. The
descriptor of a clipboard text is no keymap. -/
def State.keymapBytes (s : State σ μ ε ρ lim) : Option Nat :=
  match s.held with
  | some (_,.keymap size) => some size
  | _ => none

/-- The transport has not reported the end of the connection. -/
def State.connected (s : State σ μ ε ρ lim) : Bool := !s.disconnected

private def bad := Error.protocol "Wayland backend"

private def immediate (s : State σ μ ε ρ lim) :=
  s.inspect || !s.pending.isEmpty || s.next.isSome || s.confirmation.isSome

/-- Nothing is left to do for the inputs so far, and the window has not exited. -/
def State.settled (s : State σ μ ε ρ lim) : Bool :=
  s.exit.isNone && s.held.isNone && !immediate s

/-- The bytes that wait to be read, from this place on. -/
def State.unread (s : State σ μ ε ρ lim) : ByteArray × Nat := (s.buffered,s.offset)

/-- The unread bytes may hold a frame, and it is read without new input. -/
def State.unfinished (s : State σ μ ε ρ lim) : Bool := s.inspect

/-- The window has ended, with an exit code. -/
def State.ended (s : State σ μ ε ρ lim) : Bool := s.exit.isSome

/-- Samples of the pointer wait for the end of their group. -/
def State.grouped (s : State σ μ ε ρ lim) : Bool := !s.pointerRev.isEmpty

/-- These samples, in the order of the compositor. -/
def State.samples (s : State σ μ ε ρ lim) : List Event := s.pointerRev.reverse

/-- The frame that waits for its descriptor. -/
def State.halted (s : State σ μ ε ρ lim) : Option Wire.Frame := s.held.map Prod.fst

/-- The bytes that `step` looks for a frame in with this input, and the place where it looks. None if this
step does something else. -/
def State.incoming (s : State σ μ ε ρ lim) (input : HostInput μ ρ) : Option (ByteArray × Nat) :=
  if s.exit.isSome || s.held.isSome then none
  else if immediate s then
    if input matches .pump && s.next.isNone && s.confirmation.isNone && s.pending.isEmpty then some s.unread
    else none
  else match input with
    | .display b => if s.buffered.size + b.size ≤ lim.displayReply then some (s.buffered ++ b,s.offset) else none
    | _ => none

/-- The approved user actions, at the time of the runtime's clock. -/
def State.ledger (s : State σ μ ε ρ lim) : Option Activation.State :=
  s.runtime.map fun rt => rt.host.route.activation.tick lim rt.host.clock.now

/-- `ledger` with the start of the clock that dates it, for a host that keeps the time of the system. -/
def State.presses (s : State σ μ ε ρ lim) : Option (Instant × Activation.State) :=
  s.ledger.map (s.epoch,·)

private def yieldTurn (s : State σ μ ε ρ lim) (outputs : Array (HostOutput μ ε) := #[]) :
    Result (State σ μ ε ρ lim × Output μ ε) := do
  let more := s.exit.isNone && s.held.isNone && immediate s
  let idle := !more && s.exit.isNone && s.held.isNone
  -- The shape of the pointer waits until all input that arrived is handled. So it is the newest.
  let session ← if s.disconnected then pure s.session.clear
    else if s.exit.isSome then s.session.finish
    else if idle then do (← s.session.flush).showPointer
    else s.session.flush
  return ({s with session,claims := bif outputs.isEmpty then [] else s.claims},{
    display := session.display,uploaded := if session.uploaded then 1 else 0
    outputs,more,exit := s.exit
    wakeAt := if idle then s.wake else none
    readLimit := if idle then lim.displayReply - s.buffered.size else 0})

-- Regenerate synthetic releases from the runtime's own stream. Never
-- reinterpret a lost device's cancellation as a physical button release.
private def pointer (mode : Runtime.Mode μ) (p : Program σ μ ε ρ)
    (rt : Runtime.State σ μ lim) (raw : List RawEvent) (commands : List (Cmd μ ε)) :=
  let h := rt.dispatchHost
  let cfg := Host.routing rt.cfg.host rt.subscriptions
  let routed := if raw.isEmpty then Route.cancelPointer cfg h.route h.clock.now
    else Route.batch cfg h.route h.clock.now raw
  let incoming := {Host.enqueueTransactions {h with route := routed.state} routed.emissions with
    events := routed.events,errors := routed.errors
    refused := routed.errors.filter (· == .secretRefused)}
  let work := Runtime.update mode p rt incoming commands
  Runtime.finish incoming work (Runtime.publish mode p incoming work)

private theorem pointer_balanced (mode : Runtime.Mode μ) (p : Program σ μ ε ρ)
    (rt : Runtime.State σ μ lim) (raw : List RawEvent) (commands : List (Cmd μ ε)) :
    Runtime.Balanced commands (pointer mode p rt raw commands).2 :=
  Runtime.finish_balanced mode p rt _ commands (.pump : HostInput μ ρ)

/-- Start discovery. The program and its first timer epoch start at the
initial acknowledged configure, using the last host clock sample. -/
def start (p : Program σ μ ε ρ) (cfg : Config μ lim) (mode : Runtime.Mode μ := .ordinary)
    (now : Instant := 0) (asks : ε → Bool := fun _ => false)
    (held : Bool := false) : Result (State σ μ ε ρ lim × Output μ ε) := do
  if lim.eventQueue == 0 || lim.msgsPerFrame == 0 then throw (bad "empty runtime budget")
  let session ← Session.start lim cfg.endian cfg.width cfg.height
  yieldTurn {
    cfg,session,asks,keys := .start held,epoch := now,installed := session.geometry
    launch := Runtime.startWith mode p,pointer := pointer mode p
    advance := fun rt e cmds => Runtime.stepWith mode p rt e cmds
    advanceBalanced := fun rt e cmds => Runtime.step_balanced mode p rt e cmds
    pointerBalanced := fun rt raw cmds => pointer_balanced mode p rt raw cmds}

variable {asks : ε → Bool} {held : Bool}

/-- One rectangle around all native uploads of a runtime step. -/
def changed (ops : Array PresentOp) : IRect := ops.foldl (fun r op => r ∪ op.rect) .empty

/-- No upload is left out. -/
theorem changed_covers {ops : Array PresentOp} {op : PresentOp} (h : op ∈ ops) :
    op.rect ⊆ changed ops := by
  have step : ∀ (l : List PresentOp) (r : IRect) (p : IPoint),
      (r.contains p ∨ ∃ op ∈ l, op.rect.contains p) →
      (l.foldl (fun r op => r ∪ op.rect) r).contains p := by
    intro l
    induction l with
    | nil => intro r p h; simpa using h
    | cons a l ih =>
      intro r p h
      apply ih
      rcases h with h|⟨b,hb,h⟩
      · exact .inl (GRect.subset_hull_left _ _ p h)
      · rcases List.mem_cons.mp hb with rfl|hb
        · exact .inl (GRect.subset_hull_right _ _ p h)
        · exact .inr ⟨b,hb,h⟩
  intro p k
  rw [changed,← Array.foldl_toList]
  exact step _ _ _ (.inr ⟨op,Array.mem_toList_iff.mpr h,k⟩)

-- The window controls that a program asked for, in order.
private def controlled (action : μ → Option WindowControls.Action) (session : Session lim)
    (msgs : List μ) : Result (Session lim) :=
  msgs.foldlM (fun session msg => match action msg with
    | some .maximize => session.control .maximize
    | some .restore => session.control .restore
    | some .minimize => session.control .minimize
    | some .close | none => .ok session) session

/-! ## Clipboard requests -/

-- What a turn has done with the clipboard so far. The refusals are in order.
private structure Clips (μ : Type) (lim : Limits) where
  session : Session lim
  reader : Option (Transfer.Reader μ lim) := none
  waiting : Transfer.Waiting μ lim := {}
  refused : Array Error := #[]
  grant : Option Transfer.Grant := none
  claims : List SelectionClaim := []

private def Clips.refuse (c : Clips μ lim) (why : Error) : Clips μ lim :=
  {c with refused := c.refused.push why}

-- Begin the first of these reads that can begin, and refuse those before it.
private def Clips.begin (c : Clips μ lim) :
    (readers : List (Transfer.Reader μ lim)) → readers.length ≤ 16 → Clips μ lim
  | [],_ => {c with waiting := {}}
  | reader :: rest,room =>
    have room := Nat.le_of_succ_le room
    match c.session.read with
    | .ok (.done session) => {c with session,reader := some reader,waiting := ⟨rest,room⟩}
    | .ok (.refused why) | .error why => (c.refuse why).begin rest room

private def Clips.start (c : Clips μ lim) : Clips μ lim :=
  if c.reader.isSome then c else c.begin c.waiting.readers c.waiting.bounded

private def Clips.ask (c : Clips μ lim) (reader : Transfer.Reader μ lim) : Clips μ lim :=
  match c.waiting.add reader with
  | .ok waiting => {c with waiting}.start
  | .error why => c.refuse why

/-- Derive the grant from the ledger and exact request being applied. -/
def receiptGrant (lim : Limits) (ledger : Activation.State) (r : Commands.Receipt μ ε) :
    Option Transfer.Grant :=
  match r.request with
  | .privileged token (.clipboardWrite _) => (ledger.deadline? lim token).map (⟨token,·⟩)
  | _ => none

private def Clips.copy (c : Clips μ lim) (payload : Clipboard.Payload lim)
    (grant : Option Transfer.Grant) : Clips μ lim :=
  let located := c.session.copyLocated payload
  match located.1 with
  | .ok (.done session) =>
    let claims := match located.2 with
      | some frame => ⟨frame,grant⟩ :: c.claims
      | none => c.claims
    {c with session,grant,claims}
  | .ok (.refused why) | .error why => c.refuse why

private def Clips.take (ledger : Activation.State) (c : Clips μ lim) (r : Commands.Receipt μ ε) :
    Clips μ lim :=
  match Clipboard.request lim ledger r.request with
  | .ok none => c
  | .ok (some (.copy payload)) => c.copy payload (receiptGrant lim ledger r)
  | .ok (some (.paste deliver)) => c.ask (.paste deliver)
  | .ok (some (.fieldPaste ticket)) => c.ask (.field ticket)
  | .error why => c.refuse why

private def retired : Error := .notFound "retired clipboard window"

-- The requests of a turn that ends with this runtime. When the window or the connection has ended,
-- everything is refused, also the open read: its text has nowhere to go.
private def serve (s : State σ μ ε ρ lim) (rt : Runtime.State σ μ lim)
    (records : List (Commands.Receipt μ ε)) (session : Session lim) : Clips μ lim :=
  if !s.cfg.clipboard then {session}
  else if s.disconnected || rt.closing || rt.closed then
    let count := s.reader.toList.length + s.waiting.readers.length +
      (records.filter (Clipboard.accepted ·.request)).length
    {session,refused := Array.replicate count retired}
  else
    let ledger := rt.host.route.activation.tick lim rt.host.clock.now
    records.foldl (Clips.take ledger) (Clips.start {session,reader := s.reader,waiting := s.waiting,grant := s.copyGrant})

/-- The effects of this turn that are questions to the authentication service. The driver gets them next. -/
def questions (asks : ε → Bool) (records : List (Commands.Receipt μ ε)) : List EffectId :=
  records.filterMap fun r => match r.request with
    | .app id e => if asks e then some id else none
    | _ => none

/-- What the driver gets of an output of the runtime. The rest is the work of this module. -/
def passed (out : HostOutput μ ε) : HostOutput μ ε :=
  {out with present := #[],retryCommands := [],retry := [],wakeAt := none,exit := none}

-- What a turn does with its result, when the limits allow it.
private def settle (s : State σ μ ε ρ lim) (result : Runtime.State σ μ lim × HostOutput μ ε)
    (weight : Runtime.Weight result.2.retryCommands) : Result (State σ μ ε ρ lim × Output μ ε) := do
  let (rt,out) := result
  let next := Runtime.continuation (ρ := ρ) rt out
  let pending := if rt.closing || rt.closed then [] else s.pending
  let installed := if out.published && s.previous.isSome then s.session.geometry else s.installed
  let mut session := s.session.report out.pointer
  if let some controls := s.cfg.controls then
    if !rt.closed && !rt.closing && !s.disconnected then
      session ← controlled controls.action session out.processed
  if out.published then
    let some front := rt.front | throw (bad "missing publication")
    session ← session.enqueue installed front.surface (some (changed out.present))
  let clips := serve s rt out.records session
  let keys := s.keys.asked (questions s.asks out.records) rt.host.clock.now
  let previous := if out.published || rt.closed then none else s.previous
  let (rt,previous) := match previous with
    | some (ctx,t) =>
      if next.isNone then ({rt with cfg.context := ctx,cfg.target := t,beforeScale := none},none)
      else (rt,previous)
    | none => (rt,none)
  let t := {s with
    confirmation := if rt.closing || rt.closed then none else s.confirmation
    session := clips.session,reader := clips.reader,waiting := clips.waiting
    refused := clips.refused.toList,copyGrant := clips.grant,claims := clips.claims,keys
    runtime := some rt,commands := result.2.retryCommands,weight,pending,next,installed,previous
    wake := out.wakeAt.map (s.epoch + ·),exit := out.exit}
  yieldTurn t #[passed out]

-- Every turn of the program comes through here. One that asks for more than the limits allow is an error
-- before anything of it is kept or carried out. The last output is not refused, because the end must not fail for a
-- limit. The turns after the connection or the window is gone are checked like all others: answers to effects can
-- still come then, and a program could answer each with more commands.
private def commit (s : State σ μ ε ρ lim) (result : Runtime.State σ μ lim × HostOutput μ ε)
    (weight : Runtime.Weight result.2.retryCommands := .count _) :
    Result (State σ μ ε ρ lim × Output μ ε) := do
  if result.2.exit.isNone then Runtime.allow result.1 result.2 weight
  settle s result weight

private theorem commit_settle {s : State σ μ ε ρ lim} {result : Runtime.State σ μ lim × HostOutput μ ε}
    {w : Runtime.Weight result.2.retryCommands} {r : State σ μ ε ρ lim × Output μ ε}
    (h : commit s result w = .ok r) :
    (result.2.exit = none → Runtime.allow result.1 result.2 w = .ok ()) ∧
      settle s result w = .ok r := by
  simp only [commit,bind,Except.bind] at h
  split at h
  · split at h
    · contradiction
    · exact ⟨fun _ => by assumption,h⟩
  · rename_i free
    exact ⟨fun last => absurd (by rw [last]; rfl) free,h⟩

-- One turn of the program with this input. Here the load of what waits is counted anew.
private def enter (s : State σ μ ε ρ lim) (rt : Runtime.State σ μ lim) (e : HostInput μ ρ) :
    Result (State σ μ ε ρ lim × Output μ ε) := commit s (s.advance rt e s.commands)

-- What runs: the load is carried on.
private def enterFast (s : State σ μ ε ρ lim) (rt : Runtime.State σ μ lim) (e : HostInput μ ρ) :
    Result (State σ μ ε ρ lim × Output μ ε) :=
  commit s (s.advance rt e s.commands) (s.weight.next (s.advanceBalanced rt e s.commands))

@[csimp] private theorem enter_fast : @enter = @enterFast := by
  funext _ _ _ _ _ s _ _
  exact congrArg (fun w => commit s _ w) (Subsingleton.elim _ _)

-- The same for a group of events of the pointer.
private def sample (s : State σ μ ε ρ lim) (rt : Runtime.State σ μ lim) (raw : List RawEvent) :
    Result (State σ μ ε ρ lim × Output μ ε) := commit s (s.pointer rt raw s.commands)

private def sampleFast (s : State σ μ ε ρ lim) (rt : Runtime.State σ μ lim) (raw : List RawEvent) :
    Result (State σ μ ε ρ lim × Output μ ε) :=
  commit s (s.pointer rt raw s.commands) (s.weight.next (s.pointerBalanced rt raw s.commands))

@[csimp] private theorem sample_fast : @sample = @sampleFast := by
  funext _ _ _ _ _ s _ _
  exact congrArg (fun w => commit s _ w) (Subsingleton.elim _ _)

private def resize (s : State σ μ ε ρ lim) :
    Result (State σ μ ε ρ lim × Output μ ε) := do
  let some p := s.session.presentation | throw (bad "no surface")
  let g := s.session.geometry
  let d ← p.measure g.width g.height
  let size : Size := ⟨.ofPx g.width,.ofPx g.height⟩
  let cfg := s.cfg
  let some rt := s.runtime | return ← commit {s with installed := g} (s.launch {
    context := {fonts := cfg.fonts,env := cfg.env,scale := d.scale,constraints := .tight size}
    target := {w := d.width,h := d.height,background := cfg.background}
    host := cfg.host,controlMotion := cfg.controlMotion,applicationName := cfg.appId})
  if s.installed == g then return ← yieldTurn s
  let ctx := {rt.cfg.context with scale := d.scale}
  -- Pointer coordinates stay in logical units. A density change cancels
  -- the grab at publication with ratio one. Keep old geometry for rollback.
  let staged := {rt with
    cfg.context := ctx
    beforeScale := if rt.cfg.context.scale == d.scale then none else some ctx}
  let t := {s with previous := some (rt.cfg.context,rt.cfg.target)}
  enter t staged (.native (.window (.resized size)))

private def deliver (s : State σ μ ε ρ lim) :
    Result (State σ μ ε ρ lim × Output μ ε) := do
  let some rt := s.runtime | throw (bad "input before configure")
  let e :: rest := s.pending | throw (bad "empty delivery")
  if !e.synthetic && (e.raw matches .pointer _ | .scroll _) then
    let group := s.pending.takeWhile fun v =>
      !v.synthetic && (v.raw matches .pointer _ | .scroll _)
    -- What the program sees of them says nothing about Shift while keys are kept away.
    let raw := s.keys.seen lim rt.host.clock.now (group.map (·.raw))
    -- A press that was made before the rest of its target was over starts that rest anew.
    let late := Runtime.Native.late rt s.arrivals raw
    return ← sample {s with
        pending := s.pending.drop group.length
        keys := s.keys.events lim rt.host.clock.now (group.map (·.raw))
        arrivals := SecureAction.hearAll lim rt.host.clock.now raw s.arrivals}
      (Runtime.Native.restrain late rt) raw
  if !e.synthetic then
    let heard := s.keys.event lim rt.host.clock.now e.raw
    -- A key that is kept away leaves nothing behind.
    return ← enter {s with pending := rest,keys := heard.1} rt (if heard.2 then .native (s.keys.shown e.raw) else .pump)
  let repairs := s.pending.takeWhile (·.synthetic)
  if repairs != Validator.repairs lim rt.host.route.stream then throw (bad "inconsistent cancellation")
  sample {s with pending := s.pending.drop repairs.length} rt []

private def confirmed (session : Session lim) : Option WindowControls := do
  let p ← session.presentation
  let w ← session.client.presentable p.surface
  return {
    size := ⟨.ofPx session.geometry.width,.ofPx session.geometry.height⟩
    maximized := w.current.maximized,fullscreen := w.current.fullscreen
    canMaximize := true,canMinimize := true }

private def receive (s : State σ μ ε ρ lim) (frame : Wire.Frame) (payload : Option ByteArray) :
    Result (State σ μ ε ρ lim × Output μ ε) := do
  let session ← s.session.receive s.cfg.title s.cfg.appId frame payload
  -- The program starts with the first configure. Before that it cannot answer
  -- a close request, so the window just goes.
  if s.runtime.isNone && session.events.any (·.raw matches .window .closeRequested) then
    return ← yieldTurn {s with session,pointerRev := [],exit := some 0}
  let isPointer := (s.session.client.registry.lookup frame.objectId).any
    (fun x => !x.retired && x.iface == "wl_pointer")
  if isPointer && frame.opcode != 5 then
    lim.check .eventQueue (s.pointerRev.length + session.events.length)
    return ← yieldTurn {s with session,pointerRev := session.events.reverseAux s.pointerRev}
  let t := {s with session,pending := s.pointerRev.reverseAux session.events,pointerRev := []}
  if session.resize then
    if let some controls := s.cfg.controls then
      let some w := confirmed session | throw (bad "missing configured window")
      if confirmed s.session != some w then
        return ← resize {t with confirmation := some (controls.confirmed w)}
    return ← resize t
  if !t.pending.isEmpty then return ← deliver t
  yieldTurn t

-- This frame waits for its descriptor.
private def State.hold (s : State σ μ ε ρ lim) (x : Wire.Frame × Ancillary lim) : State σ μ ε ρ lim :=
  {s with held := some x}

private def inspect (s : State σ μ ε ρ lim) :
    Result (State σ μ ε ρ lim × Output μ ε) := do
  -- Keep a cursor through coalesced messages and compact only an
  -- incomplete tail. Copying the whole suffix per frame is quadratic.
  match ← Wire.Frame.scan lim s.cfg.endian s.buffered s.offset with
  | .need _ =>
    let tail := if s.offset == 0 then s.buffered else s.buffered.extract s.offset s.buffered.size
    yieldTurn {s with buffered := tail,offset := 0,inspect := false}
  | .done frame stop =>
    -- Preserve wire order if another interface interrupts a pointer group.
    -- Do not consume the interrupting frame until the group has drained.
    if !s.pointerRev.isEmpty && !(s.session.client.registry.lookup frame.objectId).any
        (fun x => x.iface == "wl_pointer" && !x.retired) then
      return ← deliver {s with pending := s.pointerRev.reverse,pointerRev := [],inspect := true}
    let t := if stop < s.buffered.size then {s with offset := stop,inspect := true}
      else {s with buffered := {},offset := 0,inspect := false}
    match ← s.session.ancillary frame with
    | some what => yieldTurn (t.hold (frame,what))
    | none => receive t frame none

/-- Consume the oldest descriptor exactly once. Always close that fd in
the driver, including on error. Drain the resulting turn like a normal step. -/
def keymap (state : State σ μ ε ρ lim) (bytes : ByteArray) :
    Result (State σ μ ε ρ lim × Output μ ε) := do
  let some (frame,.keymap size) := state.held | throw (bad "unexpected descriptor")
  if bytes.size != size then throw (bad "wrong descriptor size")
  receive {state with session := state.session.clear,refused := [],held := none} frame (some bytes)

/-- Go on after a `send`: the loop has done with the oldest descriptor what `State.descriptor` said, or
has closed it because too many readers are being served. Drain the resulting turn like a normal step. -/
def served (state : State σ μ ε ρ lim) : Result (State σ μ ε ρ lim × Output μ ε) :=
  match state.held with
  | some (frame,.sink _) | some (frame,.discard) =>
    receive {state with session := state.session.clear,refused := [],held := none} frame none
  | some (_,.keymap _) | none => .error (bad "no clipboard text was asked for")

/-- The driver left the `set_selection` of this source out of the stream, because its approval had ended
before the first byte. The compositor knows the source and will never select it. So the source ends here
exactly as after `wl_data_source.cancelled`: it is destroyed, its number is retired, and the next copy makes
a new one, even with the same serial. A source that was replaced or cancelled meanwhile is left alone. Call
it when the state is `settled`. Drain the resulting turn like a normal step. -/
def denied (state : State σ μ ε ρ lim) (source : Registry.Handle "wl_data_source") :
    Result (State σ μ ε ρ lim × Output μ ε) :=
  if state.exit.isSome || !state.settled then .error (bad "denied selection out of turn")
  else
    let s := {state with session := state.session.clear,refused := []}
    if s.session.clipboard.source.any (·.handle == source) then receive s ⟨source.id,2,{}⟩ none
    else yieldTurn s

/-- One turn of the runtime with this input, as the program given to `start` makes it. -/
def State.turn (s : State σ μ ε ρ lim) (rt : Runtime.State σ μ lim) (input : HostInput μ ρ) :
    Runtime.State σ μ lim × HostOutput μ ε := s.advance rt input s.commands

/-- How a text comes to the one who asked for it: to a field with its ticket, to the program as its
message at the end of the queue. -/
def reply : Transfer.Reader μ lim → Clipboard.Payload lim → HostInput μ ρ
  | .paste deliver,payload => .retry [{message := deliver payload}]
  | .field ticket,payload => .pasted ticket payload.text

/-- The open read has ended: with all its bytes, which may be none, or without a text for this reason.
The next one begins. Call it when the state is `settled`. If the window has ended meanwhile, there is
no open read and nothing happens. Drain the resulting turn like a normal step. -/
def pasted (state : State σ μ ε ρ lim) (result : Result ByteArray) :
    Result (State σ μ ε ρ lim × Output μ ε) := do
  if state.exit.isSome then throw (bad "window has exited")
  let s := {state with session := state.session.clear,refused := []}
  let some reader := s.reader | return ← yieldTurn s
  if !s.settled then throw (bad "clipboard text out of turn")
  let some rt := s.runtime | throw (bad "clipboard text before configure")
  let t := {s with reader := none}
  match result.bind (Clipboard.decode lim) with
  | .ok payload => enter t rt (reply reader payload)
  | .error why =>
    let clips := serve t rt [] t.session
    yieldTurn {t with
      session := clips.session,reader := clips.reader,waiting := clips.waiting
      refused := reader.told why :: clips.refused.toList}

-- Go on with work that is left from an earlier input.
private def proceed (s : State σ μ ε ρ lim) (input : HostInput μ ρ) :
    Result (State σ μ ε ρ lim × Output μ ε) := do
  let .pump := input | throw (bad "pump required")
  if let some e := s.next then
    let some rt := s.runtime | throw (bad "continuation without runtime")
    -- `Runtime.continuation` gives nothing else.
    let e := match e with
      | .retry xs => HostInput.retry xs
      | _ => .pump
    return ← enter s rt e
  if let some msg := s.confirmation then
    let some rt := s.runtime | throw (bad "confirmation without runtime")
    let offered := Host.enqueue rt.host [msg]
    if !offered.retry.isEmpty then throw (bad "undrained confirmation queue")
    return ← enter {s with confirmation := none} {rt with host := offered.state} .pump
  if !s.pending.isEmpty then return ← deliver s
  inspect s

-- The end of an effect may be that of a question.
private def heard (hold : Authentication.Hold) (input : HostInput μ ρ) (now : Instant) : Authentication.Hold :=
  match input with
  | .effectDone id _ | .acknowledge id => hold.answered id now
  | _ => hold

-- Take a new input. Nothing else is left to do.
private def accept (s : State σ μ ε ρ lim) (input : HostInput μ ρ) :
    Result (State σ μ ε ρ lim × Output μ ε) := do
  match input with
  | .display b =>
    lim.check .displayReply (s.buffered.size + b.size)
    inspect {s with buffered := s.buffered ++ b}
  | .native (.window .disconnected) | .native (.window .closed) =>
    let t := {s with disconnected := input matches .native (.window .disconnected),gone := true}
    let some rt := s.runtime | return ← yieldTurn {t with exit := some 0}
    enter t rt input
  | .native (.window .expose) | .clock _ | .appearance _ | .effectDone .. | .taskDone .. |
      .acknowledge .. | .pump =>
    let some rt := s.runtime | do
      if let .clock now := input then return ← yieldTurn {s with epoch := max s.epoch now}
      if let .pump := input then return ← yieldTurn s
      throw (bad "input before configure")
    let e := match input with
      | .clock now => HostInput.clock (now - s.epoch)
      | _ => input
    enter {s with keys := heard s.keys input rt.host.clock.now} rt e
  | _ => throw (bad "unvalidated host input")

-- The connection is gone while a frame waits for its descriptor.
private def lose (s : State σ μ ε ρ lim) (input : HostInput μ ρ) :
    Result (State σ μ ε ρ lim × Output μ ε) := do
  let t := {s with disconnected := true,gone := true,held := none,buffered := {},offset := 0,inspect := false}
  let some rt := s.runtime | return ← yieldTurn {t with exit := some 0}
  enter t rt input

-- The clock of the host is also that of the session.
private def State.timed (s : State σ μ ε ρ lim) : HostInput μ ρ → State σ μ ε ρ lim
  | .clock now => {s with session := s.session.clock now}
  | _ => s

/-- One framed event or runtime budget per turn. A local exposure
invalidates a compositor copy. All pointer, keyboard and geometry samples
must arrive through a checked display frame. -/
def step (state : State σ μ ε ρ lim) (input : HostInput μ ρ) :
    Result (State σ μ ε ρ lim × Output μ ε) :=
  if state.exit.isSome then .error (bad "window has exited")
  else
    let s := {state with session := state.session.clear,refused := []}
    if s.held.isSome then
      if input matches .native (.window .disconnected) then lose s input
      else .error (bad "descriptor required")
    else if immediate s then proceed s input
    else accept (s.timed input) input

-- The next repeat of the held key.
private def State.beat (s : State σ μ ε ρ lim) : Option Instant :=
  match s.runtime with
  | none => none
  | some rt => if s.disconnected || s.exit.isSome || rt.closing || rt.closed then none
      else s.session.repeatAt

/-- When `repeated` has something to do: a repeat for the program, or the end of the quiet time after a question
(`Authentication.Hold.due`). There is no such time without a held key that repeats and without such a question,
and none before the first configure and after the end of the window or the connection. -/
def State.repeatAt (s : State σ μ ε ρ lim) : Option Instant :=
  match s.runtime with
  | none => none
  | some rt => if s.disconnected || s.exit.isSome || rt.closing || rt.closed then none
      else [s.session.repeatAt,(s.keys.due lim).map (s.epoch + ·)].reduceOption.min?

/-- A time of the host on the clock of the runtime. -/
def State.time (s : State σ μ ε ρ lim) (now : Instant) : Instant := now - s.epoch

/-- Repeat the held key if its time has come. Call it when the state is `settled` and nothing that arrived
is left unread. The runtime gets the time first and then, in the turns that drain this one like a normal
step, the events of the key as at its press, marked as repeated. They wait behind the events of the
pointer that arrived before them. At most one repeat is made, and `repeatAt` is then later than `now`.

A repeat that `Authentication.Hold` keeps away gives the runtime no turn, not even one with the time. Otherwise a program
could tell from its frames that a letter is held and not Shift. The quiet time starts anew with it, as with every key. The key
goes on repeating as long as it is held, so the program gets a later repeat if keys pass again and it had got the press.

If keys were kept away since a question to the authentication service, and it was quiet long enough, the program gets
keys again. -/
def repeated (state : State σ μ ε ρ lim) (now : Instant) : Result (State σ μ ε ρ lim × Output μ ε) := do
  if state.exit.isSome then throw (bad "window has exited")
  if !state.settled then throw (bad "key repeat out of turn")
  let s := {state with
    session := state.session.clear,refused := [],keys := state.keys.rest lim (state.time now)}
  let some rt := s.runtime | return ← yieldTurn s
  if s.beat.isNone then return ← yieldTurn s
  let session ← s.session.again now
  if session.events.isEmpty then return ← yieldTurn {s with session}
  if let some keys := s.keys.withheld lim (state.time now) (session.events.head?.map (·.raw)) then
    return ← yieldTurn {s with session,keys}
  enter {s with session,pending := s.pointerRev.reverseAux session.events,pointerRev := []} rt
    (.clock (now - s.epoch))

/-- The same transition for wire scripts and the native driver. -/
def interface : Interface (State σ μ ε ρ lim) μ ε ρ := ⟨step⟩

/-! ## What becomes of the pointer -/

/-- The shapes that the runtime reports in a turn. -/
def told (out : Output μ ε) : List PointerShape := out.outputs.toList.filterMap (·.pointer)

/-- The driver may wait for the compositor or the clock now, and no frame waits for its descriptor. -/
def Rests (t : State σ μ ε ρ lim) (out : Output μ ε) : Prop :=
  out.more = false ∧ out.exit = none ∧ t.descriptor = none ∧ t.connected = true

/-- A turn ends with `t` and `out`, and `u` was the session after its frame. From then on the pointer
neither enters nor gets objects. What the runtime reports is kept. At most one request is sent, as
the last bytes of the turn, and a turn that rests leaves none out. -/
def Answered (u : Session lim) (t : State σ μ ε ρ lim) (out : Output μ ε) : Prop :=
  ∃ xs, Cursor.Run u.cursor xs t.session.cursor ∧ Cursor.reports xs = told out ∧
    Cursor.enters xs = [] ∧ (∀ m, .bound m ∉ xs) ∧ (u.Aligned → t.session.Aligned) ∧
    (Cursor.requests xs = [] ∨ ∃ r bytes before, Cursor.requests xs = [r] ∧
      r.encode lim t.session.client.registry.endian = .ok bytes ∧ out.display = before ++ bytes) ∧
    (Rests t out → t.session.cursor.next = none)

/-- A turn reads at most one frame, and then answers. -/
def Turn (s t : State σ μ ε ρ lim) (out : Output μ ε) : Prop :=
  Answered s.session.clear t out ∨ ∃ frame payload u,
    s.session.clear.receive s.cfg.title s.cfg.appId frame payload = .ok u ∧ Answered u t out

/-- Turns that follow each other, with their outputs. These are all that the loop of the driver
does with the state: `step`, `keymap` and `served` after a descriptor was handled, `pasted` after a
read of the clipboard has ended, `repeated` for a held key, and `denied` after a selection request was
left out. -/
inductive Turns : State σ μ ε ρ lim → List (Output μ ε) → State σ μ ε ρ lim → Prop where
  | refl (s : State σ μ ε ρ lim) : Turns s [] s
  | step {s t u : State σ μ ε ρ lim} {outs : List (Output μ ε)} {out : Output μ ε} (h : Turns s outs t)
      (input : HostInput μ ρ) (ok : Backend.step t input = .ok (u,out)) : Turns s (outs ++ [out]) u
  | keymap {s t u : State σ μ ε ρ lim} {outs : List (Output μ ε)} {out : Output μ ε} (h : Turns s outs t)
      (bytes : ByteArray) (ok : Backend.keymap t bytes = .ok (u,out)) : Turns s (outs ++ [out]) u
  | served {s t u : State σ μ ε ρ lim} {outs : List (Output μ ε)} {out : Output μ ε} (h : Turns s outs t)
      (ok : Backend.served t = .ok (u,out)) : Turns s (outs ++ [out]) u
  | pasted {s t u : State σ μ ε ρ lim} {outs : List (Output μ ε)} {out : Output μ ε} (h : Turns s outs t)
      (result : Result ByteArray) (ok : Backend.pasted t result = .ok (u,out)) :
      Turns s (outs ++ [out]) u
  | repeated {s t u : State σ μ ε ρ lim} {outs : List (Output μ ε)} {out : Output μ ε} (h : Turns s outs t)
      (now : Instant) (ok : Backend.repeated t now = .ok (u,out)) : Turns s (outs ++ [out]) u
  | denied {s t u : State σ μ ε ρ lim} {outs : List (Output μ ε)} {out : Output μ ε} (h : Turns s outs t)
      (source : Registry.Handle "wl_data_source") (ok : Backend.denied t source = .ok (u,out)) :
      Turns s (outs ++ [out]) u

private theorem Aligned.same {s t : Session lim} (a : t.cursor.inside.isSome = s.cursor.inside.isSome)
    (b : t.seat = s.seat) (h : s.Aligned) : t.Aligned := by
  unfold Session.Aligned at *
  rw [a,b,h]

private theorem yieldTurn_answered {s t : State σ μ ε ρ lim} {outputs : Array (HostOutput μ ε)}
    {out : Output μ ε} (ok : yieldTurn s outputs = .ok (t,out)) {u : Session lim}
    (shape : Option PointerShape) (cursor : s.session.cursor = u.cursor.report shape)
    (only : outputs.toList.filterMap (·.pointer) = shape.toList) (seat : s.session.seat = u.seat) :
    Answered u t out := by
  obtain ⟨xs,run,rep,req,ent,bnd⟩ := u.cursor.report_run shape
  rw [← cursor] at run
  have all (o : Output μ ε) (h : o.outputs = outputs) : told o = shape.toList := by
    unfold told; rw [h,only]
  have inside : s.session.cursor.inside.isSome = u.cursor.inside.isSome := by
    rw [cursor]; cases shape <;> rfl
  have aligned (h : u.Aligned) : s.session.Aligned := Aligned.same inside seat h
  simp only [yieldTurn,bind,Except.bind,pure,Except.pure] at ok
  split at ok
  · rename_i gone
    cases ok
    exact ⟨xs,run,rep.trans (all _ rfl).symm,ent,bnd,aligned,.inl req,
      fun r => absurd r.2.2.2 (by simp [State.connected,gone])⟩
  split at ok
  · rename_i over
    split at ok <;> try contradiction
    rename_i turn
    cases ok
    obtain ⟨⟨⟨ys,run',rep',req',ent',bnd'⟩,al⟩,_⟩ := Session.finish_path turn
    refine ⟨xs ++ ys,run.trans run',?_,?_,?_,al ∘ aligned,.inl ?_,fun r => ?_⟩
    · rw [all _ rfl,← rep]
      simp_all [Cursor.reports]
    · have : Cursor.enters ys = [] := List.eq_nil_iff_forall_not_mem.mpr ent'
      simp_all [Cursor.enters]
    · intro m h
      exact (List.mem_append.mp h).elim (bnd m) (bnd' m)
    · simp_all [Cursor.requests]
    · have e : s.exit = none := r.2.1
      simp [e] at over
  split at ok
  · split at ok <;> try contradiction
    rename_i w flushed
    split at ok <;> try contradiction
    rename_i v turn
    cases ok
    have f := Session.flush_same flushed
    obtain ⟨rest,seat',client,sent⟩ := Session.showPointer_sends turn
    have al (h : u.Aligned) : w.Aligned := Aligned.same (by rw [f.1]) f.2 (aligned h)
    rcases sent with ⟨_,same⟩ | ⟨r,bytes,missing,made,display,after⟩
    · subst same
      exact ⟨xs,f.1 ▸ run,rep.trans (all _ rfl).symm,ent,bnd,al,.inl req,fun _ => rest⟩
    · refine ⟨xs ++ [.sent r],?_,?_,?_,?_,?_,.inr ⟨r,bytes,w.display,?_,?_,display⟩,fun _ => rest⟩
      · show Cursor.Run _ _ v.cursor
        rw [after]
        exact (f.1 ▸ run).step (.sent r) missing
      · rw [all _ rfl,← rep]
        simp [Cursor.reports]
      · simp_all [Cursor.enters]
      · simpa using bnd
      · refine fun h => Aligned.same ?_ seat' (al h)
        rw [after]
        simp [Cursor.State.sent]
      · simp_all [Cursor.requests]
      · rw [show State.session _ = v from rfl,client]
        exact made
  · rename_i busy
    split at ok <;> try contradiction
    rename_i turn
    cases ok
    have f := Session.flush_same turn
    refine ⟨xs,f.1 ▸ run,rep.trans (all _ rfl).symm,ent,bnd,
      fun h => Aligned.same (by rw [f.1]) f.2 (aligned h),.inl req,fun r => ?_⟩
    obtain ⟨more,exit,key,_⟩ := r
    simp_all [State.descriptor]

private theorem controlled_same {action : μ → Option WindowControls.Action} {s t : Session lim}
    {msgs : List μ} (ok : controlled action s msgs = .ok t) :
    t.cursor = s.cursor ∧ t.seat = s.seat := by
  unfold controlled at ok
  induction msgs generalizing s with
  | nil => cases ok; exact ⟨rfl,rfl⟩
  | cons m ms ih =>
    simp only [List.foldlM_cons,bind,Except.bind] at ok
    split at ok <;> try contradiction
    rename_i u asked
    have h := ih ok
    have k : u.cursor = s.cursor ∧ u.seat = s.seat := by
      split at asked
      all_goals first | exact Session.control_same asked | (cases asked; exact ⟨rfl,rfl⟩)
    exact ⟨h.1.trans k.1,h.2.trans k.2⟩

-- What a request does to the session: at most a copy or a read.
private theorem begin_same (c : Clips μ lim) (readers : List (Transfer.Reader μ lim))
    (room : readers.length ≤ 16) : (c.begin readers room).session.cursor = c.session.cursor ∧
      (c.begin readers room).session.seat = c.session.seat := by
  induction readers generalizing c with
  | nil => exact ⟨rfl,rfl⟩
  | cons _ _ ih =>
    unfold Clips.begin
    split
    · exact Session.read_same ‹_›
    · exact ih (c.refuse _) _
    · exact ih (c.refuse _) _

private theorem start_same (c : Clips μ lim) : c.start.session.cursor = c.session.cursor ∧
    c.start.session.seat = c.session.seat := by
  unfold Clips.start
  split
  · exact ⟨rfl,rfl⟩
  · exact begin_same ..

private theorem ask_same (c : Clips μ lim) (reader : Transfer.Reader μ lim) :
    (c.ask reader).session.cursor = c.session.cursor ∧ (c.ask reader).session.seat = c.session.seat := by
  unfold Clips.ask
  split
  · exact start_same _
  · exact ⟨rfl,rfl⟩

private theorem take_same (ledger : Activation.State) (c : Clips μ lim) (r : Commands.Receipt μ ε) :
    (c.take ledger r).session.cursor = c.session.cursor ∧
      (c.take ledger r).session.seat = c.session.seat := by
  unfold Clips.take
  split
  · exact ⟨rfl,rfl⟩
  · simp only [Clips.copy,Session.copyLocated_answer]
    split
    · exact Session.copy_same ‹_›
    · exact ⟨rfl,rfl⟩
    · exact ⟨rfl,rfl⟩
  · exact ask_same ..
  · exact ask_same ..
  · exact ⟨rfl,rfl⟩

private theorem serve_same (s : State σ μ ε ρ lim) (rt : Runtime.State σ μ lim)
    (records : List (Commands.Receipt μ ε)) (session : Session lim) :
    (serve s rt records session).session.cursor = session.cursor ∧
      (serve s rt records session).session.seat = session.seat := by
  unfold serve
  split
  · exact ⟨rfl,rfl⟩
  split
  · exact ⟨rfl,rfl⟩
  have fold (c : Clips μ lim) (ledger) : (records.foldl (Clips.take ledger) c).session.cursor =
      c.session.cursor ∧ (records.foldl (Clips.take ledger) c).session.seat = c.session.seat := by
    induction records generalizing c with
    | nil => exact ⟨rfl,rfl⟩
    | cons r rs ih =>
      have a := ih (c.take ledger r)
      have b := take_same ledger c r
      exact ⟨a.1.trans b.1,a.2.trans b.2⟩
  have a := fold (Clips.start {session,reader := s.reader,waiting := s.waiting,grant := s.copyGrant})
    (rt.host.route.activation.tick lim rt.host.clock.now)
  have b := start_same ({session,reader := s.reader,waiting := s.waiting,grant := s.copyGrant} : Clips μ lim)
  exact ⟨a.1.trans b.1,a.2.trans b.2⟩

private theorem commit_answered {s t : State σ μ ε ρ lim}
    {result : Runtime.State σ μ lim × HostOutput μ ε} {out : Output μ ε}
    (ok : commit s result = .ok (t,out)) : Answered s.session t out := by
  obtain ⟨rt,host⟩ := result
  replace ok := (commit_settle ok).2
  simp only [settle,bind,Except.bind] at ok
  repeat' split at ok
  all_goals try contradiction
  all_goals
    refine yieldTurn_answered ok host.pointer ((serve_same ..).1.trans ?_)
      (by cases h : host.pointer <;> simp [passed,h]) ((serve_same ..).2.trans ?_)
    all_goals first
      | rfl
      | exact (Session.enqueue_same (s := s.session.report host.pointer) ‹_›).1
      | exact (Session.enqueue_same (s := s.session.report host.pointer) ‹_›).2
      | exact (controlled_same (s := s.session.report host.pointer) ‹_›).1
      | exact (controlled_same (s := s.session.report host.pointer) ‹_›).2
      | exact (Session.enqueue_same ‹_›).1.trans (controlled_same (s := s.session.report host.pointer) ‹_›).1
      | exact (Session.enqueue_same ‹_›).2.trans (controlled_same (s := s.session.report host.pointer) ‹_›).2

private theorem idle_answered {s t : State σ μ ε ρ lim} {out : Output μ ε}
    (ok : yieldTurn s = .ok (t,out)) : Answered s.session t out :=
  yieldTurn_answered ok none rfl rfl rfl

private theorem resize_answered {s t : State σ μ ε ρ lim} {out : Output μ ε}
    (ok : resize s = .ok (t,out)) : Answered s.session t out := by
  simp only [resize,bind,Except.bind] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | (have h := commit_answered ok; exact h)
    | (have h := idle_answered ok; exact h)

private theorem deliver_answered {s t : State σ μ ε ρ lim} {out : Output μ ε}
    (ok : deliver s = .ok (t,out)) : Answered s.session t out := by
  simp only [deliver,bind,Except.bind] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | (have h := commit_answered ok; exact h)

private theorem receive_turn {s t : State σ μ ε ρ lim} {f : Wire.Frame} {b : Option ByteArray}
    {out : Output μ ε} (ok : receive s f b = .ok (t,out)) :
    ∃ u, s.session.receive s.cfg.title s.cfg.appId f b = .ok u ∧ Answered u t out := by
  simp only [receive,bind,Except.bind] at ok
  split at ok <;> try contradiction
  rename_i u got
  refine ⟨u,got,?_⟩
  repeat' split at ok
  all_goals first
    | contradiction
    | (have h := idle_answered ok; exact h)
    | (have h := resize_answered ok; exact h)
    | (have h := deliver_answered ok; exact h)

private theorem inspect_turn {s t : State σ μ ε ρ lim} {out : Output μ ε}
    (ok : inspect s = .ok (t,out)) : Answered s.session t out ∨ ∃ f b u,
      s.session.receive s.cfg.title s.cfg.appId f b = .ok u ∧ Answered u t out := by
  simp only [inspect,bind,Except.bind] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | (have h := idle_answered ok; exact .inl h)
    | (have h := deliver_answered ok; exact .inl h)
    | (have h := receive_turn ok; exact .inr ⟨_,_,h⟩)

private theorem proceed_turn {s t : State σ μ ε ρ lim} {input : HostInput μ ρ} {out : Output μ ε}
    (ok : proceed s input = .ok (t,out)) : Answered s.session t out ∨ ∃ f b u,
      s.session.receive s.cfg.title s.cfg.appId f b = .ok u ∧ Answered u t out := by
  simp only [proceed,bind,Except.bind] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | (have h := commit_answered ok; exact .inl h)
    | (have h := deliver_answered ok; exact .inl h)
    | (have h := inspect_turn ok; exact h)

private theorem accept_turn {s t : State σ μ ε ρ lim} {input : HostInput μ ρ} {out : Output μ ε}
    (ok : accept s input = .ok (t,out)) : Answered s.session t out ∨ ∃ f b u,
      s.session.receive s.cfg.title s.cfg.appId f b = .ok u ∧ Answered u t out := by
  simp only [accept,bind,Except.bind] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | (have h := idle_answered ok; exact .inl h)
    | (have h := commit_answered ok; exact .inl h)
    | (have h := inspect_turn ok; exact h)

-- The time is nothing to the pointer.
private theorem tick_answered {s t : State σ μ ε ρ lim} {now : Instant} {out : Output μ ε}
    (ok : accept s (.clock now) = .ok (t,out)) : Answered s.session t out := by
  simp only [accept] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | (have h := idle_answered ok; exact h)
    | (have h := commit_answered ok; exact h)

private theorem lose_answered {s t : State σ μ ε ρ lim} {input : HostInput μ ρ} {out : Output μ ε}
    (ok : lose s input = .ok (t,out)) : Answered s.session t out := by
  unfold lose at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | (have h := idle_answered ok; exact h)
    | (have h := commit_answered ok; exact h)

/-- Every step is such a turn. -/
theorem step_turn {s t : State σ μ ε ρ lim} {input : HostInput μ ρ} {out : Output μ ε}
    (ok : step s input = .ok (t,out)) : Turn s t out := by
  unfold step at ok
  split at ok <;> try contradiction
  dsimp only at ok
  split at ok
  · split at ok <;> try contradiction
    have h := lose_answered ok
    exact .inl h
  · split at ok
    · have h := proceed_turn ok
      exact h
    · have h := accept_turn ok
      cases input with
      | clock now => have h := tick_answered ok; exact .inl h
      | _ => exact h

/-- So is a frame with a descriptor. -/
theorem keymap_turn {s t : State σ μ ε ρ lim} {bytes : ByteArray} {out : Output μ ε}
    (ok : keymap s bytes = .ok (t,out)) : Turn s t out := by
  simp only [keymap,bind,Except.bind] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | (have h := receive_turn ok; exact .inr ⟨_,_,h⟩)

/-- So is the end of a `send`. -/
theorem served_turn {s t : State σ μ ε ρ lim} {out : Output μ ε} (ok : served s = .ok (t,out)) :
    Turn s t out := by
  unfold served at ok
  split at ok
  all_goals first
    | contradiction
    | (have h := receive_turn ok; exact .inr ⟨_,_,h⟩)

/-- So is the end of a source that was never selected. -/
theorem denied_turn {s t : State σ μ ε ρ lim} {source : Registry.Handle "wl_data_source"}
    {out : Output μ ε} (ok : denied s source = .ok (t,out)) : Turn s t out := by
  unfold denied at ok
  split at ok <;> try contradiction
  dsimp only at ok
  split at ok
  all_goals first
    | contradiction
    | (have h := receive_turn ok; exact .inr ⟨_,_,h⟩)
    | (have h := idle_answered ok; exact .inl h)

/-- So is the end of a read. It reads no frame. -/
theorem pasted_turn {s t : State σ μ ε ρ lim} {result : Result ByteArray} {out : Output μ ε}
    (ok : pasted s result = .ok (t,out)) : Turn s t out := by
  simp only [pasted,bind,Except.bind] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | (have h := idle_answered ok; exact .inl h)
    | (have h := commit_answered ok; exact .inl h)
    | (have h := yieldTurn_answered ok none (serve_same ..).1 rfl (serve_same ..).2; exact .inl h)

/-- So is a repeat. It reads no frame. -/
theorem repeated_turn {s t : State σ μ ε ρ lim} {now : Instant} {out : Output μ ε}
    (ok : repeated s now = .ok (t,out)) : Turn s t out := by
  refine .inl ?_
  have after {u : Session lim} (path : Session.Path s.session.clear u (fun _ => False) fun _ => False)
      (h : Answered u t out) : Answered s.session.clear t out := by
    obtain ⟨⟨xs,run,rep,req,ent,bnd⟩,al⟩ := path
    obtain ⟨ys,more,told_,enters,binds,al',sent,rests⟩ := h
    have none_ : Cursor.enters xs = [] := List.eq_nil_iff_forall_not_mem.mpr ent
    refine ⟨xs ++ ys,run.trans more,?_,?_,?_,fun a => al' (al a),?_,rests⟩
    · simp_all [Cursor.reports]
    · simp_all [Cursor.enters]
    · intro m h
      exact (List.mem_append.mp h).elim (bnd m) (binds m)
    · have none_ : Cursor.requests xs = [] := req
      have all : Cursor.requests (xs ++ ys) = Cursor.requests ys := by
        rw [Cursor.requests,List.filterMap_append]
        exact (congrArg (· ++ Cursor.requests ys) none_).trans (List.nil_append _)
      rw [all]
      exact sent
  simp only [repeated,bind,Except.bind] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok
  · split at ok
    · have h := idle_answered ok; exact h
    split at ok <;> try contradiction
    rename_i u made
    have path := Session.again_path made
    split at ok
    · have h := idle_answered ok; exact after path h
    split at ok
    · have h := idle_answered ok; exact after path h
    · have h := commit_answered ok; exact after path h
  · have h := idle_answered ok; exact h

-- The end of a turn leaves the held key.
private theorem yieldTurn_repeats {s t : State σ μ ε ρ lim} {outputs : Array (HostOutput μ ε)}
    {out : Output μ ε} (ok : yieldTurn s outputs = .ok (t,out)) {due : Instant}
    (has : t.repeatAt = some due) : s.repeatAt = some due := by
  have keep {u : Session lim} (e : u.seat = s.session.seat)
      (has : State.repeatAt {s with session := u} = some due) : s.repeatAt = some due := by
    simp only [State.repeatAt,Session.repeatAt,e] at has
    exact has
  simp only [yieldTurn,bind,Except.bind,pure,Except.pure] at ok
  split at ok
  · cases ok; exact keep rfl has
  split at ok
  · rename_i gone
    split at ok <;> cases ok
    simp only [State.repeatAt,gone,Bool.or_true,Bool.true_or,ite_true] at has
    split at has <;> cases has
  split at ok
  · split at ok <;> try contradiction
    split at ok <;> try contradiction
    cases ok
    exact keep ((Session.showPointer_sends ‹_›).2.1.trans (Session.flush_same ‹_›).2) has
  · split at ok <;> try contradiction
    cases ok
    exact keep (Session.flush_same ‹_›).2 has

private theorem State.repeatAt_cases {s : State σ μ ε ρ lim} {due : Instant} (h : s.repeatAt = some due) :
    s.session.repeatAt = some due ∨ ∃ d, s.keys.due lim = some d ∧ s.epoch + d = due := by
  simp only [State.repeatAt] at h
  repeat' split at h
  all_goals try contradiction
  have mem := List.min?_mem h
  simp only [List.reduceOption,List.mem_filterMap,List.mem_cons,List.not_mem_nil,or_false,id_eq] at mem
  obtain ⟨_,rfl | a,b⟩ := mem
  · exact .inl b
  · rw [a] at b
    exact .inr (Option.map_eq_some_iff.mp b)

private theorem State.beat_none {s : State σ μ ε ρ lim} (h : s.beat = none) {due : Instant}
    (has : s.repeatAt = some due) : s.session.repeatAt = none := by
  simp only [State.repeatAt,State.beat] at h has
  repeat' split at h
  all_goals first | exact h | simp_all

private theorem commit_repeats {s t : State σ μ ε ρ lim}
    {result : Runtime.State σ μ lim × HostOutput μ ε} {out : Output μ ε}
    (ok : commit s result = .ok (t,out)) {due : Instant} (has : t.repeatAt = some due) :
    s.session.repeatAt = some due ∨ (s.keys.due lim).map (s.epoch + ·) = some due := by
  obtain ⟨rt,host⟩ := result
  have from_ {u : State σ μ ε ρ lim} (h : u.repeatAt = some due) (seat : u.session.seat = s.session.seat)
      (keys : ∃ ids now, u.keys = s.keys.asked ids now) (epoch : u.epoch = s.epoch) :
      s.session.repeatAt = some due ∨ (s.keys.due lim).map (s.epoch + ·) = some due := by
    rcases State.repeatAt_cases h with a | ⟨d,a,rfl⟩
    · unfold Session.repeatAt at a ⊢
      rw [← seat]; exact .inl a
    · obtain ⟨ids,now,keys⟩ := keys
      rw [keys] at a
      rw [Authentication.Hold.due_asked a,epoch]
      exact .inr rfl
  replace ok := (commit_settle ok).2
  simp only [settle,bind,Except.bind] at ok
  repeat' split at ok
  all_goals try contradiction
  all_goals
    refine from_ (yieldTurn_repeats ok has) ?_ ⟨_,_,rfl⟩ rfl
    refine (serve_same ..).2.trans ?_
    first
      | rfl
      | exact (Session.enqueue_same (s := s.session.report host.pointer) ‹_›).2
      | exact (controlled_same (s := s.session.report host.pointer) ‹_›).2
      | exact (Session.enqueue_same ‹_›).2.trans (controlled_same (s := s.session.report host.pointer) ‹_›).2

/-- After a repeat the next one is later, so a loop that sleeps until `repeatAt` never spins. -/
theorem repeated_later {s t : State σ μ ε ρ lim} {now : Instant} {out : Output μ ε}
    (ok : repeated s now = .ok (t,out)) {due : Instant} (has : t.repeatAt = some due) : now < due := by
  simp only [repeated,bind,Except.bind] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  have quiet {d} (h : (s.keys.rest lim (s.time now)).due lim = some d) : now < s.epoch + d := by
    have := Authentication.Hold.rest_later h
    simp only [State.time,Instant] at *
    omega
  split at ok
  · split at ok
    · rename_i rest
      have h := yieldTurn_repeats ok has
      rcases State.repeatAt_cases h with a | ⟨d,a,rfl⟩
      · rw [State.beat_none (Option.isNone_iff_eq_none.mp rest) h] at a; cases a
      · exact quiet a
    split at ok <;> try contradiction
    rename_i made
    split at ok
    · rcases State.repeatAt_cases (yieldTurn_repeats ok has) with a | ⟨d,a,rfl⟩
      · exact Session.again_later made a
      · exact quiet a
    split at ok
    · rename_i away
      rcases State.repeatAt_cases (yieldTurn_repeats ok has) with a | ⟨d,a,rfl⟩
      · exact Session.again_later made a
      · obtain ⟨c,b,le⟩ := Authentication.Hold.withheld_later away a
        exact Nat.lt_of_lt_of_le (quiet b) (Nat.add_le_add_left le _)
    · rcases commit_repeats ok has with a | a
      · exact Session.again_later made a
      · obtain ⟨d,b,rfl⟩ := Option.map_eq_some_iff.mp a
        exact quiet b
  · rename_i none_
    have h := yieldTurn_repeats ok has
    have none_ : s.runtime = none := Option.eq_none_iff_forall_ne_some.mpr none_
    simp [State.repeatAt,none_] at h

/-- A new connection has the state of a new window. -/
theorem start_cursor {p : Program σ μ ε ρ} {cfg : Config μ lim} {mode : Runtime.Mode μ} {now : Instant}
    {s : State σ μ ε ρ lim} {out : Output μ ε} (ok : start p cfg mode now asks held = .ok (s,out)) :
    s.cfg = cfg ∧ ∃ u : Session lim, u.cursor = {} ∧ u.Aligned ∧ told out = [] ∧ Answered u s out := by
  simp only [start,bind,Except.bind] at ok
  repeat (split at ok <;> try contradiction)
  rename_i u made
  have h := Session.start_cursor made
  have a := idle_answered ok
  simp only [yieldTurn,bind,Except.bind,pure,Except.pure] at ok
  have : s.cfg = cfg ∧ told out = [] := by
    repeat' split at ok
    all_goals first | contradiction | (cases ok; exact ⟨rfl,rfl⟩)
  exact ⟨this.1,u,h.1,h.2,this.2,a⟩

/-! ## What becomes of the clipboard -/

/-- The text of a receipt, if it is a clipboard write that `Clipboard.write` accepts with this
ledger. -/
def approved (ledger : Activation.State) (r : Commands.Receipt μ ε) : Option (Clipboard.Payload lim) :=
  match r.request with
  | .privileged act (.clipboardWrite text) => (Clipboard.write lim ledger act text).toOption
  | _ => none

/-- The approved texts of a turn that ends with `t` and `out`, in the order of the receipts. -/
def approvals (t : State σ μ ε ρ lim) (out : Output μ ε) : List (Clipboard.Payload lim) :=
  match t.ledger with
  | some ledger => (out.outputs.toList.flatMap (·.records)).filterMap (approved ledger)
  | none => []

-- A part of a turn, as a history of the session that copies at most these texts.
private def Went (s t : Session lim) (texts : List (Clipboard.Payload lim)) : Prop :=
  ∃ xs, Session.Run s xs t ∧ (xs.filterMap Session.Turn.copied).Sublist texts

private theorem Went.refl (s : Session lim) : Went s s [] := ⟨[],.refl s,.refl _⟩

private theorem Went.trans {s t u : Session lim} {a b : List (Clipboard.Payload lim)}
    (h : Went s t a) (k : Went t u b) : Went s u (a ++ b) := by
  obtain ⟨xs,run,sub⟩ := h
  obtain ⟨ys,more,less⟩ := k
  exact ⟨_,run.trans more,by rw [List.filterMap_append]; exact sub.append less⟩

private theorem Went.act {s t : Session lim} (c : Session.Cause lim) (ok : s.act c = .ok t)
    (quiet : ∀ p, c ≠ .copy p := by nofun) : Went s t [] := by
  refine ⟨_,(Session.Run.refl s).step c ok,?_⟩
  cases c <;> first | exact .refl _ | exact absurd rfl (quiet _)

private theorem Went.quiet {s t u : Session lim} {a : List (Clipboard.Payload lim)}
    (h : Went s t []) (k : Went t u a) : Went s u a := h.trans k

private theorem read_went {s t : Session lim} (ok : s.read = .ok (.done t)) : Went s t [] :=
  .act .read (by simp [Session.act,ok,Functor.map,Except.map,Answer.after])

private theorem begin_went (c : Clips μ lim) (readers : List (Transfer.Reader μ lim))
    (room : readers.length ≤ 16) : Went c.session (c.begin readers room).session [] := by
  induction readers generalizing c with
  | nil => exact .refl _
  | cons _ _ ih =>
    unfold Clips.begin
    split
    · exact read_went ‹_›
    · exact ih (c.refuse _) _
    · exact ih (c.refuse _) _

private theorem start_went (c : Clips μ lim) : Went c.session c.start.session [] := by
  unfold Clips.start
  split
  · exact .refl _
  · exact begin_went ..

private theorem ask_went (c : Clips μ lim) (reader : Transfer.Reader μ lim) :
    Went c.session (c.ask reader).session [] := by
  unfold Clips.ask
  split
  · rename_i waiting _
    exact start_went {c with waiting}
  · exact .refl _

private theorem request_copy {ledger : Activation.State} {r : Commands.Receipt μ ε}
    {p : Clipboard.Payload lim} (h : Clipboard.request lim ledger r.request = .ok (some (.copy p))) :
    approved ledger r = some p := by
  unfold Clipboard.request at h
  unfold approved
  split at h
  · rename_i act text eq
    rw [eq]
    simp only [bind,Except.bind,pure,Except.pure] at h
    split at h <;> cases h
    simp [‹Clipboard.write lim ledger act text = _›,Except.toOption]
  all_goals cases h

private theorem take_went (ledger : Activation.State) (c : Clips μ lim) (r : Commands.Receipt μ ε) :
    Went c.session (c.take ledger r).session (approved ledger r).toList := by
  have more {t : Session lim} {texts} (h : Went c.session t []) : Went c.session t texts :=
    let ⟨xs,run,sub⟩ := h
    ⟨xs,run,sub.trans (List.nil_sublist _)⟩
  unfold Clips.take
  split
  · exact more (.refl _)
  · rename_i payload asked
    simp only [Clips.copy,Session.copyLocated_answer]
    split
    · rename_i session done
      rw [request_copy asked]
      exact ⟨_,(Session.Run.refl _).step (.copy payload)
        (by simp [Session.act,done,Functor.map,Except.map,Answer.after]),.refl _⟩
    · exact more (.refl _)
    · exact more (.refl _)
  · exact more (ask_went ..)
  · exact more (ask_went ..)
  · exact more (.refl _)

private theorem serve_went (s : State σ μ ε ρ lim) (rt : Runtime.State σ μ lim)
    (records : List (Commands.Receipt μ ε)) (session : Session lim) :
    Went session (serve s rt records session).session
      (records.filterMap (approved (rt.host.route.activation.tick lim rt.host.clock.now))) := by
  have none_ : Went session session
      (records.filterMap (approved (rt.host.route.activation.tick lim rt.host.clock.now))) :=
    ⟨[],.refl _,List.nil_sublist _⟩
  unfold serve
  split
  · exact none_
  split
  · exact none_
  refine .quiet (start_went {session,reader := s.reader,waiting := s.waiting,grant := s.copyGrant}) ?_
  generalize Clips.start _ = c
  generalize rt.host.route.activation.tick lim rt.host.clock.now = ledger
  clear none_
  induction records generalizing c with
  | nil => exact .refl _
  | cons r rs ih =>
    have h := (take_went ledger c r).trans (ih (c.take ledger r))
    rw [List.filterMap_cons]
    cases k : approved (lim := lim) ledger r <;> simpa [k] using h

private theorem controlled_went {action : μ → Option WindowControls.Action} {s t : Session lim}
    {msgs : List μ} (ok : controlled action s msgs = .ok t) : Went s t [] := by
  unfold controlled at ok
  induction msgs generalizing s with
  | nil => cases ok; exact .refl _
  | cons m ms ih =>
    simp only [List.foldlM_cons,bind,Except.bind] at ok
    split at ok <;> try contradiction
    rename_i u asked
    refine .quiet ?_ (ih ok)
    split at asked
    all_goals first
      | exact .act (.control _) asked
      | (cases asked; exact .refl _)

/-- The session of a turn, from `s` to `t`: a history, at the end of the window its orderly close, and
the copies in it are at most these. -/
def Copied (s t : Session lim) (texts : List (Clipboard.Payload lim)) : Prop :=
  ∃ xs u, Session.Run s xs u ∧ (xs.filterMap Session.Turn.copied).Sublist texts ∧
    (t = u ∨ u.finish = .ok t)

private theorem Copied.refl {s : Session lim} : Copied s s [] := ⟨[],s,.refl s,.refl _,.inl rfl⟩

private theorem Went.copied {s t u : Session lim} {a : List (Clipboard.Payload lim)} (h : Went s t a)
    (k : Copied t u []) : Copied s u a := by
  obtain ⟨xs,run,sub⟩ := h
  obtain ⟨ys,v,more,less,last⟩ := k
  refine ⟨_,v,run.trans more,?_,last⟩
  rw [List.filterMap_append]
  simpa using sub.append less

-- The end of a turn: it copies nothing, and hands over what it was given.
private theorem yieldTurn_copied {s t : State σ μ ε ρ lim} {outputs : Array (HostOutput μ ε)}
    {out : Output μ ε} (ok : yieldTurn s outputs = .ok (t,out)) :
    Copied s.session t.session [] ∧ out.outputs = outputs ∧ t.runtime = s.runtime ∧
      t.reader = s.reader ∧ t.waiting = s.waiting ∧ t.refused = s.refused := by
  simp only [yieldTurn,bind,Except.bind,pure,Except.pure] at ok
  split at ok
  · cases ok
    obtain ⟨xs,run,sub⟩ := Went.act (s := s.session) .clear rfl
    exact ⟨⟨xs,_,run,sub,.inl rfl⟩,rfl,rfl,rfl,rfl,rfl⟩
  split at ok
  · split at ok <;> try contradiction
    cases ok
    exact ⟨⟨[],_,.refl _,.refl _,.inr ‹_›⟩,rfl,rfl,rfl,rfl,rfl⟩
  split at ok
  · split at ok <;> try contradiction
    split at ok <;> try contradiction
    rename_i flushed _ _ _ shown
    cases ok
    obtain ⟨xs,run,sub⟩ := (Went.act .flush ‹_›).quiet (.act .showPointer ‹_›)
    exact ⟨⟨xs,_,run,sub,.inl rfl⟩,rfl,rfl,rfl,rfl,rfl⟩
  · split at ok <;> try contradiction
    cases ok
    obtain ⟨xs,run,sub⟩ := Went.act .flush ‹_›
    exact ⟨⟨xs,_,run,sub,.inl rfl⟩,rfl,rfl,rfl,rfl,rfl⟩

private theorem commit_copied {s t : State σ μ ε ρ lim}
    {result : Runtime.State σ μ lim × HostOutput μ ε} {out : Output μ ε}
    (ok : commit s result = .ok (t,out)) :
    Copied s.session t.session (approvals t out) ∧ out.outputs = #[passed result.2] := by
  obtain ⟨rt,host⟩ := result
  -- Only the geometry of the runtime can still change, so the ledger is the one of the receipts.
  have finish {w : Session lim} {u : State σ μ ε ρ lim} (before : Went s.session w [])
      (made : u.session = (serve s rt host.records w).session)
      (ledger : u.ledger = some (rt.host.route.activation.tick lim rt.host.clock.now))
      (ok : yieldTurn u #[passed host] = .ok (t,out)) :
      Copied s.session t.session (approvals t out) ∧ out.outputs = #[passed host] := by
    obtain ⟨last,outputs,runtime,_⟩ := yieldTurn_copied ok
    refine ⟨?_,outputs⟩
    have same : t.ledger = some (rt.host.route.activation.tick lim rt.host.clock.now) := by
      rw [← ledger]; unfold State.ledger; rw [runtime]
    have texts : approvals t out = host.records.filterMap
        (approved (rt.host.route.activation.tick lim rt.host.clock.now)) := by
      unfold approvals
      rw [same,outputs]
      simp [passed]
    rw [texts]
    exact (before.quiet (serve_went s rt host.records w)).copied (made ▸ last)
  have told : Went s.session (s.session.report host.pointer) [] := .act (.report _) rfl
  replace ok := (commit_settle ok).2
  simp only [settle,bind,Except.bind] at ok
  repeat' split at ok
  all_goals try contradiction
  all_goals
    refine finish ?_ rfl rfl ok
    first
      | exact told
      | exact told.quiet (.act (.enqueue ..) ‹_›)
      | exact told.quiet (controlled_went ‹_›)
      | exact told.quiet ((controlled_went ‹_›).quiet (.act (.enqueue ..) ‹_›))

private theorem idle_copied {s t : State σ μ ε ρ lim} {out : Output μ ε}
    (ok : yieldTurn s = .ok (t,out)) :
    Copied s.session t.session (approvals t out) ∧ out.outputs = #[] := by
  obtain ⟨⟨xs,u,run,sub,last⟩,outputs,_⟩ := yieldTurn_copied ok
  exact ⟨⟨xs,u,run,sub.trans (List.nil_sublist _),last⟩,outputs⟩

-- The runtime of a turn before its input: that of the state, perhaps for another geometry, and
-- perhaps with the message about a changed window.
private def State.Same (s : State σ μ ε ρ lim) (rt : Runtime.State σ μ lim) : Prop :=
  ∃ old, s.runtime = some old ∧ (rt.host = old.host ∨
    ∃ msg, s.confirmation = some msg ∧ rt.host = (Host.enqueue old.host [msg]).state)

/-- The output comes from one turn of the runtime that was given nothing from the clipboard: the start
of the program, events of the pointer, or an input that is neither `HostInput.pasted` nor any message
that the runtime had not given back itself. At most the message about a changed window
(`Controls.confirmed`) was added to its queue. Before events of the pointer the rest on a protected target
may start anew. -/
def State.Plain (s : State σ μ ε ρ lim) (o : HostOutput μ ε) : Prop :=
  (∃ cfg, o = passed (s.launch cfg).2) ∨
  (∃ rt late raw, s.Same rt ∧ o = passed (s.pointer (Runtime.Native.restrain late rt) raw s.commands).2) ∨
  ∃ rt e, s.Same rt ∧ (∀ ticket text, e ≠ .pasted ticket text) ∧
    (∀ xs, e = .retry xs → s.next = some (.retry xs)) ∧ o = passed (s.turn rt e).2

-- The same without a message in front and without a continuation. The rest of the state is not asked.
private def Bare (s : State σ μ ε ρ lim) (o : HostOutput μ ε) : Prop :=
  (∃ cfg, o = passed (s.launch cfg).2) ∨
  (∃ rt old late raw, s.runtime = some old ∧ rt.host = old.host ∧
    o = passed (s.pointer (Runtime.Native.restrain late rt) raw s.commands).2) ∨
  ∃ rt old e, s.runtime = some old ∧ rt.host = old.host ∧ (∀ ticket text, e ≠ .pasted ticket text) ∧
    (∀ xs, e ≠ .retry xs) ∧ o = passed (s.advance rt e s.commands).2

private theorem Bare.turn {s : State σ μ ε ρ lim} {rt old : Runtime.State σ μ lim} {e : HostInput μ ρ}
    (has : s.runtime = some old) (same : rt.host = old.host)
    (a : ∀ ticket text, e ≠ .pasted ticket text) (b : ∀ xs, e ≠ .retry xs) :
    Bare s (passed (s.advance rt e s.commands).2) := .inr (.inr ⟨rt,old,e,has,same,a,b,rfl⟩)

private theorem Bare.samples {s : State σ μ ε ρ lim} {rt old : Runtime.State σ μ lim}
    {raw : List RawEvent} (late : Bool) (has : s.runtime = some old) (same : rt.host = old.host) :
    Bare s (passed (s.pointer (Runtime.Native.restrain late rt) raw s.commands).2) :=
  .inr (.inl ⟨rt,old,late,raw,has,same,rfl⟩)

private theorem Bare.plain {s : State σ μ ε ρ lim} {o : HostOutput μ ε} (h : Bare s o) : s.Plain o := by
  rcases h with h | ⟨rt,old,late,raw,has,same,h⟩ | ⟨rt,old,e,has,same,a,b,h⟩
  · exact .inl h
  · exact .inr (.inl ⟨rt,late,raw,⟨old,has,.inl same⟩,h⟩)
  · exact .inr (.inr ⟨rt,e,⟨old,has,.inl same⟩,a,fun xs eq => absurd eq (b xs),h⟩)

/-- A turn that began with the session `u`: what it copied was approved, and its outputs come from the
runtime without a text of the clipboard. -/
def Ordinary (s : State σ μ ε ρ lim) (u : Session lim) (t : State σ μ ε ρ lim) (out : Output μ ε) : Prop :=
  Copied u t.session (approvals t out) ∧ ∀ o ∈ out.outputs, s.Plain o

private def Simple (s : State σ μ ε ρ lim) (u : Session lim) (t : State σ μ ε ρ lim)
    (out : Output μ ε) : Prop :=
  Copied u t.session (approvals t out) ∧ ∀ o ∈ out.outputs, Bare s o

private theorem Simple.ordinary {s t : State σ μ ε ρ lim} {u : Session lim} {out : Output μ ε}
    (h : Simple s u t out) : Ordinary s u t out := ⟨h.1,fun o mem => (h.2 o mem).plain⟩

private theorem idle_simple {s t : State σ μ ε ρ lim} {out : Output μ ε}
    (ok : yieldTurn s = .ok (t,out)) : Simple s s.session t out := by
  have h := idle_copied ok
  exact ⟨h.1,by rw [h.2]; simp⟩

private theorem commit_simple {s t : State σ μ ε ρ lim}
    {result : Runtime.State σ μ lim × HostOutput μ ε} {out : Output μ ε}
    (ok : commit s result = .ok (t,out)) (bare : Bare s (passed result.2)) :
    Simple s s.session t out := by
  have h := commit_copied ok
  exact ⟨h.1,by rw [h.2]; simpa using bare⟩

private theorem resize_simple {s t : State σ μ ε ρ lim} {out : Output μ ε}
    (ok : resize s = .ok (t,out)) : Simple s s.session t out := by
  simp only [resize,bind,Except.bind] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | (have h := idle_simple ok; exact h)
    | (have h := commit_simple ok (.inl ⟨_,rfl⟩); exact h)
    | (have h := commit_simple ok <| by
        apply Bare.turn <;> first | assumption | rfl | (intros; intro h; cases h)
       exact h)

private theorem deliver_simple {s t : State σ μ ε ρ lim} {out : Output μ ε}
    (ok : deliver s = .ok (t,out)) : Simple s s.session t out := by
  simp only [deliver,bind,Except.bind] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | (have h := commit_simple ok <| by
        first
          | exact Bare.samples _ (by assumption) rfl
          | exact Bare.samples false (by assumption) rfl
       exact h)
    | (have h := commit_simple ok <| by
        apply Bare.turn <;> first | assumption | rfl | (intros; intro h; cases h)
       exact h)

private theorem receive_simple {s t : State σ μ ε ρ lim} {f : Wire.Frame} {b : Option ByteArray}
    {out : Output μ ε} (ok : receive s f b = .ok (t,out)) : Simple s s.session t out := by
  simp only [receive,bind,Except.bind] at ok
  split at ok <;> try contradiction
  rename_i u got
  have first : Went s.session u [] := .act (.frame ..) got
  have add (h : Simple s u t out) : Simple s s.session t out := by
    obtain ⟨⟨xs,v,run,sub,last⟩,bare⟩ := h
    obtain ⟨ys,before,none_⟩ := first
    refine ⟨⟨_,v,before.trans run,?_,last⟩,bare⟩
    rw [List.filterMap_append,List.eq_nil_of_sublist_nil none_]
    exact sub
  apply add
  repeat' split at ok
  all_goals first
    | contradiction
    | (have h := idle_simple ok; exact h)
    | (have h := resize_simple ok; exact h)
    | (have h := deliver_simple ok; exact h)

private theorem inspect_simple {s t : State σ μ ε ρ lim} {out : Output μ ε}
    (ok : inspect s = .ok (t,out)) : Simple s s.session t out := by
  simp only [inspect,bind,Except.bind] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | (have h := idle_simple ok; exact h)
    | (have h := deliver_simple ok; exact h)
    | (have h := receive_simple ok; exact h)

private theorem commit_ordinary {s t : State σ μ ε ρ lim}
    {result : Runtime.State σ μ lim × HostOutput μ ε} {out : Output μ ε}
    (ok : commit s result = .ok (t,out)) (plain : s.Plain (passed result.2)) :
    Ordinary s s.session t out := by
  have h := commit_copied ok
  exact ⟨h.1,by rw [h.2]; simpa using plain⟩

private theorem proceed_ordinary {s t : State σ μ ε ρ lim} {input : HostInput μ ρ} {out : Output μ ε}
    (ok : proceed s input = .ok (t,out)) : Ordinary s s.session t out := by
  simp only [proceed,bind,Except.bind] at ok
  split at ok <;> try contradiction
  split at ok
  · rename_i e next
    split at ok <;> try contradiction
    rename_i rt has
    refine commit_ordinary ok (.inr (.inr ⟨rt,_,⟨rt,has,.inl rfl⟩,?_,?_,rfl⟩))
    · split <;> nofun
    · intro xs
      split
      · rintro ⟨⟩; exact next
      · nofun
  split at ok
  · rename_i msg has
    split at ok <;> try contradiction
    rename_i rt runtime
    split at ok <;> try contradiction
    have h := commit_copied ok
    refine ⟨h.1,?_⟩
    rw [h.2]
    have plain : s.Plain (passed (s.turn {rt with host := (Host.enqueue rt.host [msg]).state} .pump).2) :=
      .inr (.inr ⟨_,.pump,⟨rt,runtime,.inr ⟨msg,has,rfl⟩⟩,nofun,nofun,rfl⟩)
    intro o mem
    cases List.mem_singleton.mp (Array.mem_toList_iff.mpr mem)
    exact plain
  split at ok
  · exact (deliver_simple ok).ordinary
  · exact (inspect_simple ok).ordinary

private theorem accept_simple {s t : State σ μ ε ρ lim} {input : HostInput μ ρ} {out : Output μ ε}
    (ok : accept s input = .ok (t,out)) : Simple s s.session t out := by
  simp only [accept,bind,Except.bind] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | (have h := idle_simple ok; exact h)
    | (have h := inspect_simple ok; exact h)
    | (have h := commit_simple ok <| by
        apply Bare.turn <;> first | assumption | rfl | (intros; intro h; cases h)
       exact h)

private theorem lose_simple {s t : State σ μ ε ρ lim} {input : HostInput μ ρ} {out : Output μ ε}
    (ok : lose s input = .ok (t,out)) (what : input = .native (.window .disconnected)) :
    Simple s s.session t out := by
  subst what
  unfold lose at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | (have h := idle_simple ok; exact h)
    | (have h := commit_simple ok <| by
        apply Bare.turn <;> first | assumption | rfl | (intros; intro h; cases h)
       exact h)

-- The output of the turn before is cleared first.
private theorem Ordinary.cleared {s t : State σ μ ε ρ lim} {out : Output μ ε}
    (h : Ordinary s s.session.clear t out) : Ordinary s s.session t out := by
  obtain ⟨⟨xs,v,run,sub,last⟩,plain⟩ := h
  exact ⟨⟨_,v,((Session.Run.refl s.session).step .clear rfl).trans run,sub,last⟩,plain⟩

/-- Every step is an ordinary turn. -/
theorem step_ordinary {s t : State σ μ ε ρ lim} {input : HostInput μ ρ} {out : Output μ ε}
    (ok : step s input = .ok (t,out)) : Ordinary s s.session t out := by
  apply Ordinary.cleared
  unfold step at ok
  split at ok <;> try contradiction
  dsimp only at ok
  split at ok
  · split at ok <;> try contradiction
    have h := (lose_simple ok (by simp_all)).ordinary
    exact h
  · split at ok
    · have h := proceed_ordinary ok
      exact h
    · have h := (accept_simple ok).ordinary
      unfold State.timed at h
      split at h
      · obtain ⟨⟨xs,v,run,sub,last⟩,plain⟩ := h
        exact ⟨⟨_,v,((Session.Run.refl s.session.clear).step (.clock _) rfl).trans run,sub,last⟩,plain⟩
      · exact h

/-- So is a frame with a keymap. -/
theorem keymap_ordinary {s t : State σ μ ε ρ lim} {bytes : ByteArray} {out : Output μ ε}
    (ok : keymap s bytes = .ok (t,out)) : Ordinary s s.session t out := by
  apply Ordinary.cleared
  simp only [keymap,bind,Except.bind] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | (have h := (receive_simple ok).ordinary; exact h)

/-- So is the end of a `send`. -/
theorem served_ordinary {s t : State σ μ ε ρ lim} {out : Output μ ε} (ok : served s = .ok (t,out)) :
    Ordinary s s.session t out := by
  apply Ordinary.cleared
  unfold served at ok
  split at ok
  all_goals first
    | contradiction
    | (have h := (receive_simple ok).ordinary; exact h)

/-- So is the end of a source that was never selected. -/
theorem denied_ordinary {s t : State σ μ ε ρ lim} {source : Registry.Handle "wl_data_source"}
    {out : Output μ ε} (ok : denied s source = .ok (t,out)) : Ordinary s s.session t out := by
  apply Ordinary.cleared
  unfold denied at ok
  split at ok <;> try contradiction
  dsimp only at ok
  split at ok
  all_goals first
    | contradiction
    | (have h := (receive_simple ok).ordinary; exact h)
    | (have h := (idle_simple ok).ordinary; exact h)

/-- So is a repeat of the held key. -/
theorem repeated_ordinary {s t : State σ μ ε ρ lim} {now : Instant} {out : Output μ ε}
    (ok : repeated s now = .ok (t,out)) : Ordinary s s.session t out := by
  apply Ordinary.cleared
  have after {u : Session lim} (first : s.session.clear.again now = .ok u)
      (h : Ordinary s u t out) : Ordinary s s.session.clear t out := by
    obtain ⟨⟨xs,v,run,sub,last⟩,plain⟩ := h
    exact ⟨⟨_,v,((Session.Run.refl s.session.clear).step (.again now) first).trans run,sub,last⟩,plain⟩
  simp only [repeated,bind,Except.bind] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok
  · rename_i rt runtime
    split at ok
    · have h := (idle_simple ok).ordinary; exact h
    split at ok <;> try contradiction
    rename_i u made
    refine after made ?_
    split at ok
    · have h := (idle_simple ok).ordinary; exact h
    split at ok
    · have h := (idle_simple ok).ordinary; exact h
    · have h := (commit_simple ok (.inr (.inr ⟨rt,rt,.clock (now - s.epoch),runtime,rfl,nofun,nofun,rfl⟩))).ordinary
      exact h
  · have h := (idle_simple ok).ordinary; exact h

/-- `step` takes no text for a field. Only `pasted` does. -/
theorem step_pasted (s : State σ μ ε ρ lim) (ticket : Nat) (text : String) :
    ∃ e, step s (.pasted ticket text) = .error e := by
  unfold step
  split
  · exact ⟨_,rfl⟩
  dsimp only
  split
  · exact ⟨_,rfl⟩
  split
  · exact ⟨_,rfl⟩
  · exact ⟨_,rfl⟩

/-- The end of a read. Either the runtime gets nothing and stays as it is, or it takes one turn, with
the reply for the one who asked, and the text was made by `Clipboard.decode` from the bytes. -/
theorem pasted_ends {s t : State σ μ ε ρ lim} {result : Result ByteArray} {out : Output μ ε}
    (ok : pasted s result = .ok (t,out)) :
    Copied s.session t.session (approvals t out) ∧
    ((s.reader = none ∧ out.outputs = #[] ∧ t.runtime = s.runtime ∧ t.refused = []) ∨
      (∃ reader why later, s.reader = some reader ∧ result.bind (Clipboard.decode lim) = .error why ∧
        out.outputs = #[] ∧ t.runtime = s.runtime ∧ t.refused = reader.told why :: later) ∨
      ∃ reader rt bytes payload, s.reader = some reader ∧ s.runtime = some rt ∧ result = .ok bytes ∧
        Clipboard.decode lim bytes = .ok payload ∧
        out.outputs = #[passed (s.turn rt (reply reader payload)).2]) := by
  have clear {x : List (Clipboard.Payload lim)} (h : Copied s.session.clear t.session x) :
      Copied s.session t.session x := by
    obtain ⟨xs,v,run,sub,last⟩ := h
    exact ⟨_,v,((Session.Run.refl s.session).step .clear rfl).trans run,sub,last⟩
  simp only [pasted,bind,Except.bind] at ok
  split at ok <;> try contradiction
  split at ok
  · rename_i reader has
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    rename_i rt runtime
    split at ok
    · rename_i payload read
      have h := commit_copied ok
      refine ⟨clear h.1,.inr (.inr ?_)⟩
      cases result with
      | error => cases read
      | ok bytes => exact ⟨reader,rt,bytes,payload,has,runtime,rfl,read,h.2⟩
    · rename_i why failed
      obtain ⟨last,outputs,same,_,_,refused⟩ := yieldTurn_copied ok
      have went := serve_went (ε := ε) (ρ := ρ) {s with
        session := s.session.clear,refused := [],reader := none} rt [] s.session.clear
      obtain ⟨xs,v,run,sub,close⟩ := went.copied last
      refine ⟨clear ⟨xs,v,run,sub.trans (List.nil_sublist _),close⟩,.inr (.inl
        ⟨reader,why,_,has,failed,outputs,same,refused⟩)⟩
  · rename_i none_
    have h := idle_copied ok
    obtain ⟨_,_,same,_,_,refused⟩ := yieldTurn_copied ok
    exact ⟨clear h.1,.inl ⟨Option.eq_none_iff_forall_ne_some.mpr none_,h.2,same,refused⟩⟩

private theorem yieldTurn_refused (s : State σ μ ε ρ lim) (refused : List Error) :
    yieldTurn {s with refused} = (yieldTurn s).map fun x => ({x.1 with refused},x.2) := by
  have same : immediate {s with refused} = immediate s := rfl
  simp only [yieldTurn,same,bind,Except.bind,pure,Except.pure]
  repeat' split
  all_goals simp_all [Except.map]

private theorem yieldTurn_reason (s : State σ μ ε ρ lim) (why other : Error) (rest : List Error) :
    (∀ e, yieldTurn {s with refused := why :: rest} = .error e →
      yieldTurn {s with refused := other :: rest} = .error e) ∧
    ∀ t out, yieldTurn {s with refused := why :: rest} = .ok (t,out) → out.outputs = #[] ∧
      t.refused = why :: rest ∧
        yieldTurn {s with refused := other :: rest} = .ok ({t with refused := other :: rest},out) := by
  refine ⟨fun e h => ?_,fun t out h => ?_⟩
  · rw [yieldTurn_refused] at h ⊢
    cases turn : yieldTurn s with
    | error => rw [turn] at h; exact h
    | ok => rw [turn] at h; cases h
  · rw [yieldTurn_refused] at h
    cases turn : yieldTurn s with
    | error => rw [turn] at h; cases h
    | ok x =>
      rw [turn] at h
      cases h
      obtain ⟨_,outputs,_⟩ := yieldTurn_copied (t := x.1) (out := x.2) turn
      exact ⟨outputs,rfl,by rw [yieldTurn_refused,turn]; rfl⟩

/-- A text that cannot be used is the same as a read that failed for that reason. -/
theorem pasted_unusable (s : State σ μ ε ρ lim) {bytes : ByteArray} {why : Error}
    (bad : Clipboard.decode lim bytes = .error why) : pasted s (.ok bytes) = pasted s (.error why) := by
  simp only [pasted,bind,Except.bind,bad]

/-- Why a read failed changes nothing but the first of the refusals: the turn fails for all reasons or for
none, and all else is the same. -/
theorem pasted_refused {s : State σ μ ε ρ lim} {reader} (has : s.reader = some reader) (why other : Error) :
    (∀ e, pasted s (.error why) = .error e → pasted s (.error other) = .error e) ∧
    ∀ t out, pasted s (.error why) = .ok (t,out) → out.outputs = #[] ∧
      ∃ rest, t.refused = reader.told why :: rest ∧
        pasted s (.error other) = .ok ({t with refused := reader.told other :: rest},out) := by
  simp only [pasted,has,bind,Except.bind]
  split
  · exact ⟨fun _ h => h,fun _ _ h => by cases h⟩
  split
  · exact ⟨fun _ h => h,fun _ _ h => by cases h⟩
  split
  · rename_i rt _
    generalize serve (ε := ε) (ρ := ρ) _ rt [] _ = clips
    have h := yieldTurn_reason {s with
      reader := clips.reader,session := clips.session,waiting := clips.waiting}
      (reader.told why) (reader.told other) clips.refused.toList
    exact ⟨h.1,fun t out ok => ⟨(h.2 t out ok).1,_,(h.2 t out ok).2⟩⟩
  · exact ⟨fun _ h => h,fun _ _ h => by cases h⟩

namespace History

/-- The production callback for a grouped pointer delivery. The empty list
selects regeneration of the cancellation from the current validator stream. -/
def group (mode : Runtime.Mode μ) (p : Program σ μ ε ρ) (rt : Runtime.State σ μ lim)
    (raw : List RawEvent) (commands : List (Cmd μ ε)) :=
  pointer mode p rt raw commands

/-- The actual callbacks installed by discovery. -/
def Configured (mode : Runtime.Mode μ) (p : Program σ μ ε ρ) (s : State σ μ ε ρ lim) : Prop :=
  s.launch = Runtime.startWith mode p ∧ s.pointer = group mode p ∧
  s.advance = fun rt e cmds => Runtime.stepWith mode p rt e cmds

/-- No runtime precedes configure. The program and both callbacks have
already been installed, including the group used for device cancellation. -/
theorem configured_start {p : Program σ μ ε ρ} {cfg : Config μ lim} {mode : Runtime.Mode μ}
    {now : Instant} {s : State σ μ ε ρ lim} {out : Output μ ε}
    (ok : start p cfg mode now asks held = .ok (s,out)) : Configured mode p s ∧ s.runtime = none := by
  simp only [start,bind,Except.bind] at ok
  repeat (split at ok <;> try contradiction)
  simp only [yieldTurn,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first | contradiction | (cases ok; exact ⟨⟨rfl,rfl,rfl⟩,rfl⟩)


variable {p : Program σ μ ε ρ} {mode : Runtime.Mode μ} {cfg : Config μ lim}
  {s t : State σ μ ε ρ lim} {out : Output μ ε} {epoch : Instant}

/-- Discovery can process frames and advance the time origin. No runtime,
continuation, staged presentation or unissued application command exists yet. -/
structure Waiting (mode : Runtime.Mode μ) (p : Program σ μ ε ρ) (cfg : Config μ lim)
    (epoch : Instant) (s : State σ μ ε ρ lim) : Prop where
  configured : Configured mode p s
  config : s.cfg = cfg
  origin : s.epoch = epoch
  absent : s.runtime = none
  idle : s.next = none
  empty : s.commands = []
  unstaged : s.previous = none
  unheard : s.arrivals = none
  /-- No key has come, and no question was asked. -/
  fresh : ∃ held, s.keys = .start held

private theorem yield_exact {outputs : Array (HostOutput μ ε)}
    (ok : yieldTurn s outputs = .ok (t,out)) :
    ∃ u, t = {s with session := u,claims := bif outputs.isEmpty then [] else s.claims} ∧
      out.outputs = outputs := by
  simp only [yieldTurn,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first | contradiction | (cases ok; exact ⟨_,rfl,rfl⟩)

/-- Discovery returns no application report or claim. -/
theorem start_claims (ok : Backend.start p cfg mode epoch asks held = .ok (s,out)) : s.claims = [] := by
  simp only [Backend.start,bind,Except.bind] at ok
  repeat (split at ok <;> try contradiction)
  obtain ⟨_,rfl,_⟩ := yield_exact ok
  rfl

/-- Successful discovery installs the supplied program, mode and clock origin
and returns no application report. -/
theorem waiting_start (ok : start p cfg mode epoch asks held = .ok (s,out)) :
    Waiting mode p cfg epoch s ∧ out.outputs = #[] := by
  simp only [start,bind,Except.bind] at ok
  repeat (split at ok <;> try contradiction)
  obtain ⟨_,rfl,reports⟩ := yield_exact ok
  exact ⟨⟨⟨rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl,rfl,rfl,_,rfl⟩,reports⟩

/-- The tentative geometry remains during continuation. An unpublished
settled turn restores the saved context and target. -/
def restored (s : State σ μ ε ρ lim) (rt : Runtime.State σ μ lim) (host : HostOutput μ ε) :
    Runtime.State σ μ lim × Option (Snapshot.Context lim × LeanGtk.Presentation.Target) :=
  let previous := if host.published || rt.closed then none else s.previous
  match previous with
  | some (ctx,target) =>
    if (Runtime.continuation (ρ := ρ) rt host).isNone then
      ({rt with cfg.context := ctx,cfg.target := target,beforeScale := none},none)
    else (rt,previous)
  | none => (rt,none)

/-- Restoration cannot edit the clock, validator stream, activation ledger
or any other host component. -/
theorem restored_host (s : State σ μ ε ρ lim) (rt : Runtime.State σ μ lim)
    (host : HostOutput μ ε) : (restored s rt host).1.host = rt.host := by
  unfold restored
  dsimp only
  repeat' split
  all_goals rfl

/-- Nor the subscriptions. -/
theorem restored_subscriptions (s : State σ μ ε ρ lim) (rt : Runtime.State σ μ lim)
    (host : HostOutput μ ε) : (restored s rt host).1.subscriptions = rt.subscriptions := by
  unfold restored
  dsimp only
  repeat' split
  all_goals rfl

/-- Projection of the actual commit, including the exact commands for the
next call, the continuation, and shutdown's disposal of pending events. -/
structure Installed (s : State σ μ ε ρ lim) (rt : Runtime.State σ μ lim)
    (host : HostOutput μ ε) (t : State σ μ ε ρ lim) (out : Output μ ε) : Prop where
  callbacks : ∀ {mode p}, Configured mode p s → Configured mode p t
  config : t.cfg = s.cfg
  origin : t.epoch = s.epoch
  active : t.runtime = some (restored s rt host).1
  staged : t.previous = (restored s rt host).2
  heard : t.arrivals = s.arrivals
  keys : t.asks = s.asks ∧ t.keys = s.keys.asked (questions s.asks host.records) rt.host.clock.now
  held : t.held = s.held
  suffix : t.commands = host.retryCommands
  next : t.next = Runtime.continuation rt host
  pending : t.pending = if rt.closing || rt.closed then [] else s.pending
  reports : out.outputs = #[passed host]
  wake : t.wake = host.wakeAt.map (s.epoch + ·)

private theorem commit_installed {rt : Runtime.State σ μ lim} {host : HostOutput μ ε}
    (ok : commit s (rt,host) = .ok (t,out)) : Installed s rt host t out := by
  replace ok := (commit_settle ok).2
  simp only [settle,bind,Except.bind] at ok
  repeat' first
    | contradiction
    | (obtain ⟨_,rfl,reports⟩ := yield_exact ok
       exact ⟨fun h => h,rfl,rfl,rfl,rfl,rfl,⟨rfl,rfl⟩,rfl,rfl,rfl,rfl,reports,rfl⟩)
    | split at ok


/-- Configuration passed to the application at the first measured surface. -/
def initial (cfg : Config μ lim) (g : Geometry) (d : Presentation.Extent lim) :
    Runtime.Config μ lim :=
  let size : Size := ⟨.ofPx g.width,.ofPx g.height⟩
  {context := {fonts := cfg.fonts,env := cfg.env,scale := d.scale,constraints := .tight size}
   target := {w := d.width,h := d.height,background := cfg.background}
   host := cfg.host,controlMotion := cfg.controlMotion,applicationName := cfg.appId}

/-- Evidence of the first runtime call, including the checked display
transition and the successful commit of the resulting initial report. -/
def Launched (mode : Runtime.Mode μ) (p : Program σ μ ε ρ) (cfg : Config μ lim)
    (epoch : Instant) (t : State σ μ ε ρ lim) (out : Output μ ε) : Prop :=
  ∃ s : State σ μ ε ρ lim, Waiting mode p cfg epoch s ∧
    (∃ u : Session lim, ∃ f b, u.receive cfg.title cfg.appId f b = .ok s.session) ∧
    s.session.resize = true ∧ s.held = none ∧
    ∃ surface d rt host, s.session.presentation = some surface ∧
      surface.measure s.session.geometry.width s.session.geometry.height = .ok d ∧
      Runtime.startWith mode p (initial cfg s.session.geometry d) = (rt,host) ∧
      Installed s rt host t out

/-- A successful pre-configure turn either waits without application output,
or starts the one measured runtime. -/
def Arrival (mode : Runtime.Mode μ) (p : Program σ μ ε ρ) (cfg : Config μ lim)
    (epoch : Instant) (t : State σ μ ε ρ lim) (out : Output μ ε) : Prop :=
  (Waiting mode p cfg epoch t ∧ out.outputs = #[]) ∨ Launched mode p cfg epoch t out

private theorem Waiting.changed (h : Waiting mode p cfg epoch s)
    (callbacks : Configured mode p t) (config : t.cfg = s.cfg) (origin : t.epoch = s.epoch)
    (absent : t.runtime = s.runtime) (idle : t.next = s.next)
    (empty : t.commands = s.commands) (unstaged : t.previous = s.previous)
    (unheard : t.arrivals = s.arrivals := by rfl) (keys : t.keys = s.keys := by rfl) : Waiting mode p cfg epoch t :=
  ⟨callbacks,config.trans h.config,origin.trans h.origin,absent.trans h.absent,
    idle.trans h.idle,empty.trans h.empty,unstaged.trans h.unstaged,unheard.trans h.unheard,
    h.fresh.imp fun _ => keys.trans⟩

private theorem waiting_yield (ok : yieldTurn s = .ok (t,out)) (h : Waiting mode p cfg epoch s) :
    Arrival mode p cfg epoch t out := by
  obtain ⟨_,rfl,reports⟩ := yield_exact ok
  exact .inl ⟨h.changed h.configured rfl rfl rfl rfl rfl rfl,reports⟩

private theorem waiting_resize (ok : resize s = .ok (t,out)) (h : Waiting mode p cfg epoch s)
    (received : ∃ u : Session lim, ∃ f b, u.receive cfg.title cfg.appId f b = .ok s.session)
    (resizing : s.session.resize = true) (free : s.held = none) : Arrival mode p cfg epoch t out := by
  simp only [resize,bind,Except.bind] at ok
  split at ok <;> try contradiction
  rename_i surface shown
  split at ok <;> try contradiction
  rename_i d measured
  let rc := initial s.cfg s.session.geometry d
  obtain ⟨rt,host,made⟩ : ∃ rt host, Runtime.startWith mode p rc = (rt,host) := ⟨_,_,rfl⟩

  split at ok
  · rename_i rt found
    rw [h.absent] at found
    contradiction
  change commit {s with installed := s.session.geometry} (s.launch rc) = .ok (t,out) at ok
  have eq : s.launch rc = (rt,host) := by rw [h.configured.1,made]
  rw [eq] at ok
  refine .inr ⟨{s with installed := s.session.geometry},
    h.changed h.configured rfl rfl rfl rfl rfl rfl,received,resizing,free,surface,d,rt,host,
    shown,measured,?_,commit_installed ok⟩
  rw [← h.config]
  exact made

private theorem no_delivery (ok : deliver s = .ok (t,out)) (absent : s.runtime = none) : False := by
  unfold deliver at ok
  split at ok
  · rename_i rt found
    rw [absent] at found
    contradiction
  · contradiction

private theorem waiting_receive {frame : Wire.Frame} {b : Option ByteArray}
    (ok : receive s frame b = .ok (t,out)) (h : Waiting mode p cfg epoch s) (free : s.held = none) :
    Arrival mode p cfg epoch t out := by
  simp only [receive,bind,Except.bind] at ok
  split at ok <;> try contradiction
  rename_i u made
  rw [h.config] at made
  repeat' split at ok
  all_goals first
    | contradiction
    | exact False.elim (no_delivery ok h.absent)
    | exact waiting_yield ok (h.changed h.configured rfl rfl rfl rfl rfl rfl)
    | exact waiting_resize ok (h.changed h.configured rfl rfl rfl rfl rfl rfl)
        ⟨_,_,_,made⟩ (by exact ‹u.resize = true›) free


private theorem settled_free (h : s.settled = true) : s.held = none := by
  simp only [State.settled,Bool.and_eq_true] at h
  simpa using h.1.2

private theorem settled_next (h : s.settled = true) : s.next = none := by
  simp only [State.settled,Bool.and_eq_true,Bool.not_eq_true'] at h
  have quiet := h.2
  simp only [immediate,Bool.or_eq_false_iff] at quiet
  cases next : s.next with
  | none => rfl
  | some i => simp [next] at quiet

private theorem waiting_inspect (ok : inspect s = .ok (t,out)) (h : Waiting mode p cfg epoch s)
    (free : s.held = none) :
    Arrival mode p cfg epoch t out := by
  simp only [inspect,bind,Except.bind] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | exact False.elim (no_delivery ok h.absent)
    | exact waiting_yield ok (h.changed h.configured rfl rfl rfl rfl rfl rfl)
    | exact waiting_receive ok (h.changed h.configured rfl rfl rfl rfl rfl rfl) free

/-- Before configure only clock inputs can raise the origin. Old samples
are ignored. A clock input that requires a pending pump is refused. -/
def origin (epoch : Instant) : HostInput μ ρ → Instant
  | .clock now => max epoch now
  | _ => epoch

private theorem waiting_proceed {i : HostInput μ ρ} (ok : proceed s i = .ok (t,out))
    (h : Waiting mode p cfg epoch s) (free : s.held = none) :
    Arrival mode p cfg (origin epoch i) t out := by
  simp only [proceed,bind,Except.bind] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | exact False.elim ((Option.eq_none_iff_forall_ne_some.mp h.absent) _ ‹s.runtime = some _›)
    | exact False.elim (no_delivery ok h.absent)
    | exact waiting_inspect ok h free

private theorem waiting_accept {i : HostInput μ ρ} (ok : accept s i = .ok (t,out))
    (h : Waiting mode p cfg epoch s) (free : s.held = none) :
    Arrival mode p cfg (origin epoch i) t out := by
  simp only [accept,bind,Except.bind] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | exact False.elim ((Option.eq_none_iff_forall_ne_some.mp h.absent) _ ‹s.runtime = some _›)
    | exact waiting_inspect ok (h.changed h.configured rfl rfl rfl rfl rfl rfl) free
    | exact waiting_yield ok (h.changed h.configured rfl rfl rfl rfl rfl rfl)
    | exact waiting_yield ok ⟨h.configured,h.config,by simp [origin,h.origin] <;> grind,
        h.absent,h.idle,h.empty,h.unstaged,h.unheard,h.fresh⟩

private theorem waiting_lose {i : HostInput μ ρ} (ok : lose s i = .ok (t,out))
    (h : Waiting mode p cfg epoch s) : Arrival mode p cfg epoch t out := by
  unfold lose at ok
  split at ok
  · exact False.elim ((Option.eq_none_iff_forall_ne_some.mp h.absent) _ ‹s.runtime = some _›)
  exact waiting_yield ok (h.changed h.configured rfl rfl rfl rfl rfl rfl)

/-- Every successful backend step in discovery preserves the pending
initializer, or starts precisely the measured program with that epoch. -/
theorem Waiting.step {i : HostInput μ ρ} (h : Waiting mode p cfg epoch s)
    (ok : step s i = .ok (t,out)) : Arrival mode p cfg (History.origin epoch i) t out := by
  unfold Backend.step at ok
  split at ok <;> try contradiction
  dsimp only at ok
  split at ok
  · repeat' first
      | contradiction
      | exact waiting_lose ok (h.changed h.configured rfl rfl rfl rfl rfl rfl)
      | split at ok
  rename_i free
  have free : s.held = none := by simpa using free
  split at ok
  · exact waiting_proceed ok (h.changed h.configured rfl rfl rfl rfl rfl rfl) free
  refine waiting_accept ok ?_ ?_
  · cases i <;> exact h.changed h.configured rfl rfl rfl rfl rfl rfl
  · cases i <;> exact free

/-- Descriptors can complete discovery via the same checked frame receiver. -/
theorem Waiting.keymap {bytes : ByteArray} (h : Waiting mode p cfg epoch s)
    (ok : keymap s bytes = .ok (t,out)) : Arrival mode p cfg epoch t out := by
  simp only [Backend.keymap,bind,Except.bind] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | exact waiting_receive ok (h.changed h.configured rfl rfl rfl rfl rfl rfl) rfl

/-- Completing a descriptor write does not bypass the configure check. -/
theorem Waiting.served (h : Waiting mode p cfg epoch s)
    (ok : served s = .ok (t,out)) : Arrival mode p cfg epoch t out := by
  unfold Backend.served at ok
  split at ok
  all_goals first
    | contradiction
    | exact waiting_receive ok (h.changed h.configured rfl rfl rfl rfl rfl rfl) rfl


/-- Neither does the end of a source that was never selected. -/
theorem Waiting.denied {source : Registry.Handle "wl_data_source"} (h : Waiting mode p cfg epoch s)
    (ok : denied s source = .ok (t,out)) : Arrival mode p cfg epoch t out := by
  unfold Backend.denied at ok
  split at ok <;> try contradiction
  rename_i turn
  have free : s.held = none := by
    have := turn
    simp only [Bool.or_eq_true,Bool.not_eq_true',not_or,Bool.not_eq_false] at this
    exact settled_free this.2
  dsimp only at ok
  split at ok
  all_goals first
    | contradiction
    | exact waiting_receive ok (h.changed h.configured rfl rfl rfl rfl rfl rfl) free
    | (obtain ⟨_,rfl,reports⟩ := yield_exact ok
       exact .inl ⟨h.changed h.configured rfl rfl rfl rfl rfl rfl,reports⟩)

/-- A read completion cannot initialize the program before configure. -/
theorem Waiting.pasted {result : Result ByteArray} (h : Waiting mode p cfg epoch s)
    (ok : pasted s result = .ok (t,out)) : Waiting mode p cfg epoch t ∧ out.outputs = #[] := by
  simp only [Backend.pasted,bind,Except.bind] at ok
  repeat' first
    | contradiction
    | exact False.elim ((Option.eq_none_iff_forall_ne_some.mp h.absent) _ ‹s.runtime = some _›)
    | (obtain ⟨_,rfl,reports⟩ := yield_exact ok
       exact ⟨h.changed h.configured rfl rfl rfl rfl rfl rfl,reports⟩)
    | split at ok

private theorem Waiting.rested (h : Waiting mode p cfg epoch s) (now : Instant) :
    s.keys.rest lim (s.time now) = s.keys := by
  obtain ⟨held,eq⟩ := h.fresh
  rw [eq,Authentication.Hold.rest_start]

/-- A repeat timer cannot initialize the program or change its time origin. -/
theorem Waiting.repeated {now : Instant} (h : Waiting mode p cfg epoch s)
    (ok : repeated s now = .ok (t,out)) : Waiting mode p cfg epoch t ∧ out.outputs = #[] := by
  simp only [Backend.repeated,bind,Except.bind] at ok
  repeat' first
    | contradiction
    | exact False.elim ((Option.eq_none_iff_forall_ne_some.mp h.absent) _ ‹s.runtime = some _›)
    | (obtain ⟨_,rfl,reports⟩ := yield_exact ok
       exact ⟨h.changed h.configured rfl rfl rfl rfl rfl rfl (keys := h.rested now),reports⟩)
    | split at ok

/-- A configured runtime retains the program, origin and exact work owed
to the next call. -/
structure Running (mode : Runtime.Mode μ) (p : Program σ μ ε ρ) (cfg : Config μ lim)
    (epoch : Instant) (t : State σ μ ε ρ lim) (rt : Runtime.State σ μ lim)
    (last : HostOutput μ ε) : Prop where
  configured : Configured mode p t
  config : t.cfg = cfg
  origin : t.epoch = epoch
  active : t.runtime = some rt
  suffix : t.commands = last.retryCommands
  next : t.next = Runtime.continuation rt last
  /-- A frame that waits for its descriptor never waits for a continuation too. -/
  waits : t.held.isSome = true → t.next = none

/-- The first commit cannot roll back to a previous geometry, even if
publication fails or command issue leaves a continuation. -/
theorem Launched.running (h : Launched mode p cfg epoch t out) :
    ∃ g d rt host, Runtime.startWith mode p (initial cfg g d) = (rt,host) ∧
      Running mode p cfg epoch t rt host ∧ t.previous = none ∧
      out.outputs = #[passed host] ∧ t.wake = host.wakeAt.map (epoch + ·) := by
  obtain ⟨s,wait,_,_,free,_,d,rt,host,_,_,made,installed⟩ := h
  have same : restored s rt host = (rt,none) := by simp [restored,wait.unstaged]
  have active := installed.active
  have unstaged := installed.staged
  rw [same] at active unstaged
  exact ⟨_,d,rt,host,made,
    ⟨installed.callbacks wait.configured,installed.config.trans wait.config,
      installed.origin.trans wait.origin,active,installed.suffix,installed.next,
      by rw [installed.held,free]; exact fun no => Bool.noConfusion no⟩,
    unstaged,installed.reports,by rw [installed.wake,wait.origin]⟩


/-- The repeat that is due at this time, before `Authentication.Hold` has seen it. -/
def _root_.LeanGtk.Wayland.Backend.State.echo (s : State σ μ ε ρ lim) (now : Instant) : Option RawEvent :=
  if s.beat.isNone then none else
    match s.session.clear.again now with
    | .ok u => u.events.head?.map (·.raw)
    | .error _ => none

/-- The same state after nothing was left to read at this time, and after a repeat that is kept away. -/
def _root_.LeanGtk.Wayland.Backend.State.quieted (s : State σ μ ε ρ lim) (now : Instant) : State σ μ ε ρ lim :=
  let keys := s.keys.rest lim (s.time now)
  {s with keys := (keys.withheld lim (s.time now) (s.echo now)).getD keys}

/-- The rule after that is the one after the look at the time, or after one key or text more that is kept away. -/
theorem quieted_keys (s : State σ μ ε ρ lim) (now : Instant) :
    (s.quieted now).keys = s.keys.rest lim (s.time now) ∨ ∃ e, Authentication.Hold.typed e = true ∧
      (s.keys.rest lim (s.time now)).event lim (s.time now) e = ((s.quieted now).keys,false) := by
  cases away : (s.keys.rest lim (s.time now)).withheld lim (s.time now) (s.echo now) with
  | none => exact .inl (by simp only [State.quieted,away,Option.getD_none])
  | some keys =>
    obtain ⟨e,_,key,eq⟩ := Authentication.Hold.withheld_event away
    exact .inr ⟨e,key,by simp only [State.quieted,away,Option.getD_some]; exact eq⟩

/-- The questions stay, and it keeps keys away if it did so after the look at the time. -/
theorem quieted_same (s : State σ μ ε ρ lim) (now : Instant) :
    (s.quieted now).keys.questions = s.keys.questions ∧
      (s.quieted now).keys.holding = (s.keys.rest lim (s.time now)).holding := by
  have rest : (s.keys.rest lim (s.time now)).questions = s.keys.questions := by
    unfold Authentication.Hold.rest; split <;> rfl
  cases away : (s.keys.rest lim (s.time now)).withheld lim (s.time now) (s.echo now) with
  | none => simp only [State.quieted,away,Option.getD_none]; exact ⟨rest,trivial⟩
  | some keys =>
    have same := Authentication.Hold.withheld_same away
    simp only [State.quieted,away,Option.getD_some]
    exact ⟨same.1.trans rest,same.2.1⟩

private theorem quieted_idle (s : State σ μ ε ρ lim) {now : Instant} (h : s.beat.isNone = true) :
    s.keys.rest lim (s.time now) = (s.quieted now).keys := by
  simp only [State.quieted,State.echo,h,ite_true,Authentication.Hold.withheld,Option.getD_none]

private theorem quieted_again (s : State σ μ ε ρ lim) {now : Instant} {u : Session lim} (h : ¬s.beat.isNone = true)
    (made : s.session.clear.again now = .ok u) {found : Option Authentication.Hold}
    (away : (s.keys.rest lim (s.time now)).withheld lim (s.time now) (u.events.head?.map (·.raw)) = found) :
    found.getD (s.keys.rest lim (s.time now)) = (s.quieted now).keys := by
  simp only [State.quieted,State.echo,h,made,← away]
  rfl

private theorem withheld_nil {keys : Authentication.Hold} {now : Instant} {es : List Event} (h : es.isEmpty = true) :
    keys.withheld lim now (es.head?.map (·.raw)) = none := by
  rw [List.isEmpty_iff.mp h]; rfl

/-- What the backend keeps beside the runtime of the program: `kept`. -/
abbrev Kept (lim : Limits) :=
  Option (Snapshot.Context lim × LeanGtk.Presentation.Target) × Option SecureAction.Arrival × Authentication.Hold

/-- The geometry to go back to if the view with a new one cannot be shown, and what the stamps of the display
say about how long its events wait. And which keys the program may get. -/
def kept (s : State σ μ ε ρ lim) : Kept lim := (s.previous,s.arrivals,s.keys)

/-- The first budget comes before every event of the pointer. -/
theorem Launched.unheard (h : Launched mode p cfg epoch t out) : (kept t).2.1 = none := by
  obtain ⟨_,wait,_,_,_,_,_,_,_,_,_,_,installed⟩ := h
  exact installed.heard.trans wait.unheard

/-- Restoring geometry changes neither the retry input nor the need for
another pump. -/
theorem restored_continuation (s : State σ μ ε ρ lim) (rt : Runtime.State σ μ lim)
    (host : HostOutput μ ε) :
    Runtime.continuation (ρ := ρ) (restored s rt host).1 host = Runtime.continuation rt host := by
  unfold restored
  dsimp only
  repeat' split
  all_goals rfl

/-- Every successful installation preserves the program, mode, epoch
and the exact producer protocol, including a rolled-back presentation. -/
theorem Installed.running {rt : Runtime.State σ μ lim} {host : HostOutput μ ε}
    (installed : Installed s rt host t out) (program : Configured mode p s)
    (config : s.cfg = cfg) (time : s.epoch = epoch) (free : s.held = none) :
    Running mode p cfg epoch t (restored s rt host).1 host :=
  ⟨installed.callbacks program,installed.config.trans config,installed.origin.trans time,
    installed.active,installed.suffix,installed.next.trans (restored_continuation s rt host).symm,
    by rw [installed.held,free]; exact fun no => Bool.noConfusion no⟩


/-- A direct runtime turn consumes the entire command suffix of the
previous report using the original program and mode. -/
theorem Running.turn {rt : Runtime.State σ μ lim} {last : HostOutput μ ε}
    (h : Running mode p cfg epoch s rt last) (input : HostInput μ ρ) :
    s.turn rt input = Runtime.stepWith mode p rt input last.retryCommands := by
  rw [State.turn,h.configured.2.2,h.suffix]


variable {rt : Runtime.State σ μ lim} {last : HostOutput μ ε}
  {saved : Kept lim}

/-- The only changes made to the runtime before selecting an input. -/
inductive Stage (μ : Type) where
  | direct
  | resize (scale : Scale)
  | confirmation (msg : μ)

/-- Staging a scale stores the new scale on both sides. Wayland sends logical
pointer positions, so the ratio on installation is one. -/
def Stage.prepare (rt : Runtime.State σ μ lim) : Stage μ → Runtime.State σ μ lim
  | .direct => rt
  | .resize scale =>
    let ctx := {rt.cfg.context with scale}
    {rt with
      cfg.context := ctx
      beforeScale := if rt.cfg.context.scale == scale then none else some ctx}
  | .confirmation msg => {rt with host := (Host.enqueue rt.host [msg]).state}

/-- Preparing geometry or enqueuing a control confirmation leaves the
ledger, validation state and clock alone. -/
theorem Stage.preserved (rt : Runtime.State σ μ lim) (stage : Stage μ) :
    (stage.prepare rt).host.route.activation = rt.host.route.activation ∧
    (stage.prepare rt).host.route.stream = rt.host.route.stream ∧
    (stage.prepare rt).host.clock = rt.host.clock := by
  cases stage <;> exact ⟨rfl,rfl,rfl⟩

/-- Which runtime callback and input actually consumed a budget. -/
inductive Budget (μ ρ : Type) where
  | input (stage : Stage μ) (i : HostInput μ ρ)
  /-- Events of the pointer. `late` says that the rest on a protected target starts anew before them. -/
  | pointer (late : Bool) (raw : List RawEvent)

/-- Both callbacks consume exactly the saved command suffix. -/
def Budget.run (mode : Runtime.Mode μ) (p : Program σ μ ε ρ) (rt : Runtime.State σ μ lim)
    (last : HostOutput μ ε) : Budget μ ρ → Runtime.State σ μ lim × HostOutput μ ε
  | .input stage i => Runtime.stepWith mode p (stage.prepare rt) i last.retryCommands
  | .pointer late raw => group mode p (Runtime.Native.restrain late rt) raw last.retryCommands

/-- An input of its own is never a scale (`scale_rejected`) and never an event of the pointer, which comes in
a group. -/
def Aside (i : HostInput μ ρ) : Prop := (∀ value, i ≠ .scale value) ∧ ∀ q, i ≠ .native (.pointer q)

/-- What the runtime gets for this input under the rule about the keys, and the keys after it. -/
def offer (lim : Limits) (keys : Authentication.Hold) (now : Instant) : HostInput μ ρ → Authentication.Hold × HostInput μ ρ
  | .native e => ((keys.event lim now e).1,if (keys.event lim now e).2 then .native (keys.shown e) else .pump)
  | .effectDone id r => (keys.answered id now,.effectDone id r)
  | .acknowledge id => (keys.answered id now,.acknowledge id)
  | i => (keys,i)

/-- The runtime gets this for some input under the rule, or it is a notice of the backend itself about the window. -/
def Filtered (lim : Limits) (keys : Authentication.Hold) (now : Instant) (i : HostInput μ ρ)
    (next : Authentication.Hold) : Prop :=
  (∃ j, offer lim keys now j = (next,i)) ∨ next = keys ∧ ∃ w, i = .native (.window w)

/-- What the backend saves for the case that the view with a new geometry cannot be shown. Only a resize
saves something, and none starts while a continuation is due. The geometry never comes as an input with a
scale: `scale_rejected`. And only events of the pointer say something about the clock of the display. The rest
starts anew exactly if one of them is a press that was made too early. The keys follow their rule. -/
def Budget.Saves (rt : Runtime.State σ μ lim) (last : HostOutput μ ε)
    (before now : Kept lim) : Budget μ ρ → Prop
  | .input (.resize _) i => Runtime.continuation (ρ := ρ) rt last = none ∧
      now = (some (rt.cfg.context,rt.cfg.target),before.2) ∧ Aside i ∧ ∃ w, i = .native (.window w)
  | .input _ i => now = (before.1,before.2.1,now.2.2) ∧ Aside i ∧ Filtered lim before.2.2 rt.host.clock.now i now.2.2
  | .pointer late raw => now = (before.1,SecureAction.hearAll lim rt.host.clock.now raw before.2.1,now.2.2) ∧
      late = Runtime.Native.late rt before.2.1 raw ∧
      ∃ came, before.2.2.seen lim rt.host.clock.now came = raw ∧ before.2.2.events lim rt.host.clock.now came = now.2.2

/-- A witness for the runtime call and the actual successful backend commit.
The argument state includes any framing, queue or geometry edits made before
that call. `saved` is what was kept before. -/
def Committed (mode : Runtime.Mode μ) (p : Program σ μ ε ρ) (cfg : Config μ lim)
    (epoch : Instant) (saved : Kept lim)
    (rt : Runtime.State σ μ lim) (last : HostOutput μ ε)
    (b : Budget μ ρ) (t : State σ μ ε ρ lim) (out : Output μ ε) : Prop :=
  ∃ staged, Running mode p cfg epoch staged rt last ∧
    (staged.held = none ∧ b.Saves rt last saved (kept staged)) ∧
    commit staged (b.run mode p rt last) = .ok (t,out)

/-- Either an unchanged producer with no runtime report or one exact
callback and installation. -/
def Selected (mode : Runtime.Mode μ) (p : Program σ μ ε ρ) (cfg : Config μ lim)
    (epoch : Instant) (saved : Kept lim)
    (rt : Runtime.State σ μ lim) (last : HostOutput μ ε)
    (t : State σ μ ε ρ lim) (out : Output μ ε) : Prop :=
  (Running mode p cfg epoch t rt last ∧ out.outputs = #[] ∧ kept t = saved) ∨
    ∃ b, Committed mode p cfg epoch saved rt last b t out

/-- Invert a commit without assuming any properties of the result ledger. -/
theorem Committed.installed {b : Budget μ ρ}
    (h : Committed mode p cfg epoch saved rt last b t out) :
    ∃ staged next host, Running mode p cfg epoch staged rt last ∧
      (staged.held = none ∧ b.Saves rt last saved (kept staged)) ∧
      b.run mode p rt last = (next,host) ∧ Installed staged next host t out := by
  obtain ⟨staged,prior,kept,ok⟩ := h
  cases eq : b.run mode p rt last with
  | mk next host =>
    rw [eq] at ok
    exact ⟨_,_,_,prior,kept,rfl,commit_installed ok⟩

private theorem Running.changed (h : Running mode p cfg epoch s rt last)
    (callbacks : Configured mode p t) (config : t.cfg = s.cfg) (time : t.epoch = s.epoch)
    (active : t.runtime = s.runtime) (suffix : t.commands = s.commands) (next : t.next = s.next)
    (held : t.held = s.held ∨ t.held = none ∨ s.next = none := by
      first | exact .inl rfl | exact .inr (.inl rfl) | exact .inr (.inr (by assumption))) :
    Running mode p cfg epoch t rt last :=
  ⟨callbacks,config.trans h.config,time.trans h.origin,active.trans h.active,
    suffix.trans h.suffix,next.trans h.next,fun wait => by
      rcases held with same | none | idle
      · exact next.trans (h.waits (same ▸ wait))
      · rw [none] at wait; cases wait
      · exact next.trans idle⟩

private theorem running_yield (ok : yieldTurn s = .ok (t,out))
    (h : Running mode p cfg epoch s rt last)
    (same : kept s = saved := by rfl) :
    Running mode p cfg epoch t rt last ∧ out.outputs = #[] ∧ kept t = saved := by
  subst same
  obtain ⟨_,rfl,reports⟩ := yield_exact ok
  exact ⟨h.changed h.configured rfl rfl rfl rfl rfl,reports,rfl⟩

private theorem running_direct {i : HostInput μ ρ}
    (ok : commit s (s.turn rt i) = .ok (t,out)) (h : Running mode p cfg epoch s rt last)
    (free : s.held = none) (plain : Aside i) (offered : Filtered lim s.keys rt.host.clock.now i s.keys)
    (same : kept s = saved := by rfl) :
    Committed mode p cfg epoch saved rt last (.input .direct i) t out := by
  subst same
  rw [h.turn] at ok
  exact ⟨s,h,⟨free,rfl,plain,offered⟩,ok⟩

private theorem Running.advance (h : Running mode p cfg epoch s rt last)
    (before : Runtime.State σ μ lim) (i : HostInput μ ρ) :
    s.advance before i s.commands = Runtime.stepWith mode p before i last.retryCommands := by
  rw [h.configured.2.2,h.suffix]

/-- Actual measured geometry dispatch with the previous target saved
for rollback. Unchanged geometry does not call the program. -/
theorem Running.resize (h : Running mode p cfg epoch s rt last)
    (ok : resize s = .ok (t,out)) :
    (Running mode p cfg epoch t rt last ∧ out.outputs = #[] ∧ kept t = kept s ∧
      s.installed == s.session.geometry) ∨
    ∃ surface d, s.session.presentation = some surface ∧
      surface.measure s.session.geometry.width s.session.geometry.height = .ok d ∧
      (s.installed == s.session.geometry) = false ∧
      let g := s.session.geometry
      let size : Size := ⟨.ofPx g.width,.ofPx g.height⟩
      let b := Budget.input (.resize d.scale) (HostInput.native (ρ := ρ) (.window (.resized size)))
      let staged := {s with previous := some (rt.cfg.context,rt.cfg.target)}
      commit staged (b.run mode p rt last) = .ok (t,out) := by
  simp only [Backend.resize,bind,Except.bind] at ok
  split at ok <;> try contradiction
  rename_i surface present
  split at ok <;> try contradiction
  rename_i d measured
  split at ok
  · rename_i actual found
    cases Option.some.inj (found.symm.trans h.active)
    split at ok
    · have quiet := running_yield ok h
      exact .inl ⟨quiet.1,quiet.2.1,quiet.2.2,by assumption⟩
    · refine .inr ⟨surface,d,present,measured,by simp_all only [Bool.not_eq_true],?_⟩
      dsimp only [Budget.run,Stage.prepare]
      rw [← h.advance]
      exact ok
  · rename_i absent
    exact False.elim (absent _ h.active)


private theorem selected_resize (ok : resize s = .ok (t,out))
    (h : Running mode p cfg epoch s rt last) (free : s.held = none) (idle : s.next = none)
    (same : kept s = saved := by rfl) :
    Selected mode p cfg epoch saved rt last t out := by
  subst same
  rcases h.resize ok with ⟨same,reports,kept,_⟩ | ⟨_,d,_,_,_,made⟩
  · exact .inl ⟨same,reports,kept⟩
  · exact .inr ⟨.input (.resize d.scale) _,{s with previous := some (rt.cfg.context,rt.cfg.target)},
      h.changed h.configured rfl rfl rfl rfl rfl,
      ⟨free,h.next.symm.trans idle,rfl,⟨fun _ no => (by cases no),fun _ no => (by cases no)⟩,_,rfl⟩,made⟩

/-- The clock subtraction uses the fixed origin from discovery. Other
admitted inputs pass through unchanged. -/
def adjusted (epoch : Instant) : HostInput μ ρ → HostInput μ ρ
  | .clock now => .clock (now - epoch)
  | i => i

private theorem running_accept {i : HostInput μ ρ} (ok : accept s i = .ok (t,out))
    (h : Running mode p cfg epoch s rt last) (free : s.held = none) (plain : ∀ b, i ≠ .display b)
    (same : kept s = saved := by rfl) :
    Committed mode p cfg epoch saved rt last (.input .direct (adjusted epoch i)) t out := by
  subst same
  have go {keys} {i : HostInput μ ρ} (ok : enter {s with keys := keys} rt i = .ok (t,out)) (aside : Aside i)
      (offered : Filtered lim s.keys rt.host.clock.now i keys) :
      Committed mode p cfg epoch (kept s) rt last (.input .direct i) t out :=
    ⟨{s with keys := keys},h.changed h.configured rfl rfl rfl rfl rfl,⟨free,rfl,aside,offered⟩,
      by rw [Budget.run,Stage.prepare,← h.advance]; exact ok⟩
  simp only [accept,bind,Except.bind] at ok
  split at ok
  all_goals try contradiction
  all_goals try exact False.elim (plain _ rfl)
  all_goals split at ok
  all_goals first
    | exact False.elim (‹∀ a, s.runtime ≠ some a› rt h.active)
    | (rename_i actual found
       cases Option.some.inj (found.symm.trans h.active)
       have time := h.origin
       subst epoch
       first
         | exact go ok ⟨fun _ no => (by cases no),fun _ no => (by cases no)⟩ (by
             first
               | exact .inr ⟨rfl,_,rfl⟩
               | exact .inl ⟨.clock _,rfl⟩
               | exact .inl ⟨.appearance _,rfl⟩
               | exact .inl ⟨.effectDone _ _,rfl⟩
               | exact .inl ⟨.taskDone _ _,rfl⟩
               | exact .inl ⟨.acknowledge _,rfl⟩
               | exact .inl ⟨.pump,rfl⟩)
         | exact ⟨{s with disconnected := true,gone := true},h.changed h.configured rfl rfl rfl rfl rfl,
             ⟨free,rfl,⟨fun _ no => (by cases no),fun _ no => (by cases no)⟩,.inr ⟨rfl,_,rfl⟩⟩,by rw [Budget.run,Stage.prepare,← h.advance]; exact ok⟩
         | exact ⟨{s with disconnected := false,gone := true},h.changed h.configured rfl rfl rfl rfl rfl,
             ⟨free,rfl,⟨fun _ no => (by cases no),fun _ no => (by cases no)⟩,.inr ⟨rfl,_,rfl⟩⟩,by rw [Budget.run,Stage.prepare,← h.advance]; exact ok⟩)


/-- A successful direct external step at rest is exactly the adjusted
input, including a clock rollback or a refused completion. Display fragments
pass through the frame decoder separately. -/
theorem Running.direct {i : HostInput μ ρ} (h : Running mode p cfg epoch s rt last)
    (idle : s.settled = true) (plain : ∀ b, i ≠ .display b)
    (ok : step s i = .ok (t,out)) :
    Committed mode p cfg epoch (kept s) rt last (.input .direct (adjusted epoch i)) t out := by
  simp only [State.settled,Bool.and_eq_true,Bool.not_eq_true'] at idle
  have exit : s.exit.isSome = false := by simpa using idle.1.1
  have held : s.held.isSome = false := by simpa using idle.1.2
  unfold step at ok
  split at ok <;> try contradiction
  dsimp only at ok
  split at ok
  · rename_i found
    change s.held.isSome = true at found
    rw [held] at found
    contradiction
  split at ok
  · rename_i found
    change immediate s = true at found
    rw [idle.2] at found
    contradiction
  have free : s.held = none := by simpa using held
  have made := running_accept ok (by cases i <;> exact h.changed h.configured rfl rfl rfl rfl rfl)
    (by cases i <;> exact free) plain
  cases i <;> exact made

/-- A clock reading that is taken at all is taken at rest, and it is one budget with this time. -/
theorem Running.clock {now : Instant} (h : Running mode p cfg epoch s rt last)
    (ok : step s (.clock now) = .ok (t,out)) :
    Committed mode p cfg epoch (kept s) rt last (.input .direct (.clock (now - epoch))) t out := by
  refine h.direct ?_ (fun _ no => by cases no) ok
  unfold step at ok
  split at ok <;> try contradiction
  rename_i alive
  dsimp only at ok
  split at ok
  · split at ok <;> contradiction
  rename_i free
  split at ok
  · unfold proceed at ok
    contradiction
  rename_i calm
  simp only [State.settled,Bool.and_eq_true,Bool.not_eq_true']
  exact ⟨⟨by simpa using alive,by simpa using free⟩,Bool.eq_false_iff.mpr calm⟩

/-- Paste completion either commits the precise decoded answer or returns
without any runtime output. An invalid payload never enters the application. -/
theorem Running.paste {result : Result ByteArray} (h : Running mode p cfg epoch s rt last)
    (ok : pasted s result = .ok (t,out)) :
    (Running mode p cfg epoch t rt last ∧ out.outputs = #[] ∧ kept t = kept s) ∨
    ∃ reader payload, s.reader = some reader ∧ result.bind (Clipboard.decode lim) = .ok payload ∧
      Committed mode p cfg epoch (kept s) rt last (.input .direct (reply reader payload)) t out := by
  simp only [pasted,bind,Except.bind] at ok
  split at ok <;> try contradiction
  split at ok
  · rename_i reader found
    split at ok <;> try contradiction
    rename_i turn
    have free : s.held = none := settled_free (s := {s with session := s.session.clear,refused := []})
      (by simpa using turn)
    split at ok
    · rename_i current live
      cases Option.some.inj (live.symm.trans h.active)
      split at ok
      · rename_i payload decoded
        exact .inr ⟨reader,payload,found,decoded,
          running_direct ok (h.changed h.configured rfl rfl rfl rfl rfl) free
            (by cases reader <;> exact ⟨fun _ no => (by cases no),fun _ no => (by cases no)⟩)
            (.inl ⟨reply reader payload,by cases reader <;> rfl⟩)⟩
      · exact .inl (running_yield ok (h.changed h.configured rfl rfl rfl rfl rfl))
    · rename_i none_
      exact False.elim (none_ _ h.active)
  · exact .inl (running_yield ok (h.changed h.configured rfl rfl rfl rfl rfl))

/-- The external scale input is rejected even if the backend is waiting
for a descriptor or continuation. Only measured display geometry can
select the resize path. -/
theorem scale_rejected (s : State σ μ ε ρ lim) (scale : Scale) :
    ∃ why, step s (.scale scale) = .error why := by
  simp only [step,State.timed]
  repeat' split
  all_goals first | contradiction | exact ⟨_,rfl⟩

/-- An unsuccessful read or malformed payload cannot replace the program,
clock or validator stream, consume command work, or emit any receipt. -/
theorem Running.refused {result : Result ByteArray} {why : Error}
    (h : Running mode p cfg epoch s rt last)
    (failed : result.bind (Clipboard.decode lim) = .error why)
    (ok : pasted s result = .ok (t,out)) :
    Running mode p cfg epoch t rt last ∧ out.outputs = #[] := by
  rcases h.paste ok with same | ⟨_,_,_,decoded,_⟩
  · exact ⟨same.1,same.2.1⟩
  rw [failed] at decoded
  contradiction


private theorem selected_accept {i : HostInput μ ρ} (ok : accept s i = .ok (t,out))
    (h : Running mode p cfg epoch s rt last) (free : s.held = none) (plain : ∀ b, i ≠ .display b) :
    Selected mode p cfg epoch (kept s) rt last t out :=
  .inr ⟨_,running_accept ok h free plain⟩

private theorem selected_lose {i : HostInput μ ρ} (ok : lose s i = .ok (t,out))
    (h : Running mode p cfg epoch s rt last) (plain : Aside i) (notice : ∃ w, i = .native (.window w))
    (same : kept s = saved := by rfl) :
    Selected mode p cfg epoch saved rt last t out := by
  subst same
  unfold lose at ok
  split at ok
  · rename_i actual found
    cases Option.some.inj (found.symm.trans h.active)
    exact .inr ⟨.input .direct i,
      {s with disconnected := true,gone := true,held := none,buffered := {},offset := 0,inspect := false},
      h.changed h.configured rfl rfl rfl rfl rfl,⟨rfl,rfl,plain,.inr ⟨rfl,notice⟩⟩,
      by rw [Budget.run,Stage.prepare,← h.advance]; exact ok⟩
  · rename_i none_
    exact False.elim (none_ _ h.active)


/-- Pending events in their original dispatch order. -/
def queue (s : State σ μ ε ρ lim) : List Event := s.pending

/-- Pointer events that still await their frame delimiter. -/
def bufferedPointer (s : State σ μ ε ρ lim) : List Event := s.pointerRev.reverse

/-- A group stops at every key, synthetic event and non-pointer sample. -/
def grouped (e : Event) : Bool :=
  !e.synthetic && (e.raw matches .pointer _ | .scroll _)

/-- Which nonempty prefix the callback consumes. The cancellation case
requires equality with all outstanding validator repairs, in order. `keys` says at this time which other events the
program may get, and what it sees of an event. -/
inductive Dequeued (lim : Limits) (keys : Authentication.Hold) (now : Instant) (stream : Validator.State) (pending : List Event) :
    Budget μ ρ → List Event → Prop where
  | pointer {late block rest} : block = pending.takeWhile grouped → block ≠ [] →
      pending = block ++ rest → Dequeued lim keys now stream pending (.pointer late (keys.seen lim now (block.map (·.raw)))) rest
  | single {e rest} : pending = e :: rest → grouped e = false → e.synthetic = false → (keys.event lim now e.raw).2 = true →
      Dequeued lim keys now stream pending (.input .direct (.native (keys.shown e.raw))) rest
  /-- A key that is kept away after a question to the authentication service. The program gets nothing. -/
  | kept {e rest} : pending = e :: rest → grouped e = false → e.synthetic = false → (keys.event lim now e.raw).2 = false →
      Dequeued lim keys now stream pending (.input .direct .pump) rest
  | cancel {rest} : pending.takeWhile (·.synthetic) = Validator.repairs lim stream →
      Validator.repairs lim stream ≠ [] → pending = Validator.repairs lim stream ++ rest →
      Dequeued lim keys now stream pending (.pointer false []) rest

/-! ## Two lists of waiting events that differ in what is kept away -/

/-- The same state with these events in place of those that wait. -/
def _root_.LeanGtk.Wayland.Backend.State.withQueue (s : State σ μ ε ρ lim) (es : List Event) : State σ μ ε ρ lim :=
  {s with pending := es}

/-- What cuts the list into turns: made by the validator or not, and a sample of the pointer or not. -/
def shape (e : Event) : Bool × Bool := (e.synthetic,grouped e)

/-- These may wait in place of the events of this state. The list is cut in the same way, and what the next turn takes is the
same, but for what `Authentication.Hold` hides now: which key or text it is if it is kept away in both, and the modifiers
while keys are kept away. -/
def Hidden (s : State σ μ ε ρ lim) (fs : List Event) : Prop :=
  (queue s).map shape = fs.map shape ∧ ∀ rt, s.runtime = some rt →
    let now := rt.host.clock.now
    Authentication.Hold.Veiled lim now s.keys (((queue s).takeWhile grouped).map (·.raw)) ((fs.takeWhile grouped).map (·.raw)) ∧
    (queue s).takeWhile (·.synthetic) = fs.takeWhile (·.synthetic) ∧
    ∀ e ∈ (queue s).head?, ∀ f ∈ fs.head?, shape e = (false,false) → e.raw = f.raw ∨
      (s.keys.event lim now e.raw).2 = false ∧ (s.keys.event lim now f.raw).2 = false ∧ Authentication.Hold.SameKind e.raw f.raw ∨
      s.keys.holding = true ∧ Authentication.Hold.plain e.raw = Authentication.Hold.plain f.raw

/-- A result without the events that still wait. -/
def unqueued (r : Result (State σ μ ε ρ lim × Output μ ε)) : Result (State σ μ ε ρ lim × Output μ ε) :=
  r.map fun x => (x.1.withQueue [],x.2)

private theorem bind_unqueued {α : Type} {x : Result α} {f g : α → Result (State σ μ ε ρ lim × Output μ ε)}
    (h : ∀ a, unqueued (f a) = unqueued (g a)) : unqueued (x >>= f) = unqueued (x >>= g) := by
  cases x with
  | error _ => rfl
  | ok a => exact h a

private theorem ite_unqueued {c : Prop} [Decidable c] {a b a' b' : Result (State σ μ ε ρ lim × Output μ ε)}
    (yes : c → unqueued a = unqueued a') (no : ¬c → unqueued b = unqueued b') :
    unqueued (if c then a else b) = unqueued (if c then a' else b') := by
  split
  · exact yes ‹_›
  · exact no ‹_›

private theorem yield_unqueued (s : State σ μ ε ρ lim) {es fs : List Event} (same : es.isEmpty = fs.isEmpty)
    (outputs : Array (HostOutput μ ε)) :
    unqueued (yieldTurn (s.withQueue es) outputs) = unqueued (yieldTurn (s.withQueue fs) outputs) := by
  have more : immediate (s.withQueue es) = immediate (s.withQueue fs) := by
    simp only [immediate,State.withQueue,same]
  unfold yieldTurn
  rw [more]
  generalize immediate (s.withQueue fs) = b
  dsimp only [State.withQueue]
  exact ite_unqueued (fun _ => bind_unqueued fun _ => rfl) fun _ => ite_unqueued (fun _ => bind_unqueued fun _ => rfl) fun _ =>
    ite_unqueued (fun _ => bind_unqueued fun _ => bind_unqueued fun _ => rfl) fun _ => bind_unqueued fun _ => rfl

private theorem yield_alike {s t : State σ μ ε ρ lim} (eq : s.withQueue [] = t.withQueue [])
    (same : s.pending.isEmpty = t.pending.isEmpty) {outputs : Array (HostOutput μ ε)} :
    unqueued (yieldTurn s outputs) = unqueued (yieldTurn t outputs) := by
  have h := yield_unqueued (s.withQueue []) same outputs
  rw [show (s.withQueue []).withQueue t.pending = (t.withQueue []).withQueue t.pending from congrArg (·.withQueue t.pending) eq] at h
  exact h

private theorem commit_unqueued (s : State σ μ ε ρ lim) {es fs : List Event} (same : es.isEmpty = fs.isEmpty)
    (result : Runtime.State σ μ lim × HostOutput μ ε) (w : Runtime.Weight result.2.retryCommands) :
    unqueued (commit (s.withQueue es) result w) = unqueued (commit (s.withQueue fs) result w) := by
  have settled : unqueued (settle (s.withQueue es) result w) = unqueued (settle (s.withQueue fs) result w) := by
    obtain ⟨rt,host⟩ := result
    have left : (if rt.closing || rt.closed then [] else es).isEmpty = (if rt.closing || rt.closed then [] else fs).isEmpty := by
      split
      · rfl
      · exact same
    unfold settle
    cases controls : s.cfg.controls <;> cases front : rt.front <;>
      rw [show (s.withQueue es).cfg.controls = _ from controls,show (s.withQueue fs).cfg.controls = _ from controls] <;>
      simp only [front,State.withQueue] <;>
      repeat' first
        | with_reducible refine bind_unqueued fun _ => ?_
        | with_reducible refine ite_unqueued (fun _ => ?_) fun _ => ?_
        | with_reducible rfl
    all_goals first
      | refine yield_alike ?_ ?_; rfl; exact left
      | refine bind_unqueued fun _ => yield_alike ?_ ?_; rfl; exact left
  unfold commit
  split
  · exact bind_unqueued fun _ => settled
  · exact settled

private theorem enter_unqueued (s : State σ μ ε ρ lim) {es fs : List Event} (same : es.isEmpty = fs.isEmpty)
    (rt : Runtime.State σ μ lim) (i : HostInput μ ρ) :
    unqueued (enter (s.withQueue es) rt i) = unqueued (enter (s.withQueue fs) rt i) :=
  commit_unqueued s same (s.advance rt i s.commands) (.count _)

private theorem cut {es fs : List Event} (same : es.map shape = fs.map shape) : es.isEmpty = fs.isEmpty := by
  cases es <;> cases fs <;> first | rfl | cases same

private theorem cut_drop {es fs : List Event} (same : es.map shape = fs.map shape) (n : Nat) :
    (es.drop n).isEmpty = (fs.drop n).isEmpty := cut (by rw [List.map_drop,List.map_drop,same])

private theorem veiled_length {now : Instant} : ∀ {es fs : List RawEvent} {k : Authentication.Hold},
    Authentication.Hold.Veiled lim now k es fs → es.length = fs.length
  | [],[],_,_ => rfl
  | _ :: _,_ :: _,_,h => congrArg (· + 1) (veiled_length h.2)
  | [],_ :: _,_,h | _ :: _,[],_,h => h.elim

private theorem deliver_hidden (s : State σ μ ε ρ lim) {es fs : List Event} (h : Hidden (s.withQueue es) fs) :
    unqueued (deliver (s.withQueue es)) = unqueued (deliver (s.withQueue fs)) := by
  obtain ⟨same,h⟩ := h
  change es.map shape = fs.map shape at same
  cases run : s.runtime with
  | none => simp only [deliver,State.withQueue,run]
  | some rt =>
    have h := h rt run
    cases es with
    | nil => cases fs with
      | nil => rfl
      | cons _ _ => cases same
    | cons e es => cases fs with
      | nil => cases same
      | cons f fs =>
        obtain ⟨group,synth,single⟩ := h
        have eqs : shape e = shape f ∧ es.map shape = fs.map shape := by simpa using same
        have step (e : Event) (es : List Event) : deliver (s.withQueue (e :: es)) =
            if grouped e then
              let group : List Event := (e :: es).takeWhile grouped
              let raw := s.keys.seen lim rt.host.clock.now (group.map Event.raw)
              sample ({s with
                  keys := s.keys.events lim rt.host.clock.now (group.map Event.raw)
                  arrivals := SecureAction.hearAll lim rt.host.clock.now raw s.arrivals}.withQueue ((e :: es).drop group.length))
                (Runtime.Native.restrain (Runtime.Native.late rt s.arrivals raw) rt) raw
            else if e.synthetic then
              let repairs := (e :: es).takeWhile (·.synthetic)
              if repairs != Validator.repairs lim rt.host.route.stream then throw (bad "inconsistent cancellation")
              else sample (s.withQueue ((e :: es).drop repairs.length)) rt []
            else
              let heard := s.keys.event lim rt.host.clock.now e.raw
              enter ({s with keys := heard.1}.withQueue es) rt (if heard.2 then .native (s.keys.shown e.raw) else .pump) := by
          unfold deliver
          rw [show (s.withQueue (e :: es)).runtime = some rt from run]
          obtain ⟨raw,made⟩ := e
          cases made with
          | true => rfl
          | false => cases raw <;> rfl
        rw [step,step]
        have one := congrArg Prod.fst eqs.1
        have two := congrArg Prod.snd eqs.1
        dsimp only [shape] at one two
        rw [← two,← one]
        refine ite_unqueued (fun _ => ?_) fun plain => ite_unqueued (fun _ => ?_) fun made => ?_
        · obtain ⟨seen,keys⟩ := Authentication.Hold.seen_veiled group
          have size := veiled_length group
          rw [List.length_map,List.length_map] at size
          change _ = s.keys.seen lim rt.host.clock.now _ at seen
          change _ = s.keys.events lim rt.host.clock.now _ at keys
          dsimp only
          rw [← seen,← keys,← size]
          exact commit_unqueued _ (cut_drop same _) _ _
        · dsimp only
          rw [← synth]
          exact ite_unqueued (fun _ => rfl) fun _ => commit_unqueued _ (cut_drop same _) _ _
        · have single := single e rfl f rfl (Prod.ext (by simpa [shape] using made) (by simpa [shape] using plain))
          change _ ∨ (s.keys.event lim rt.host.clock.now e.raw).2 = false ∧ _ ∨ _ at single
          have next : s.keys.event lim rt.host.clock.now e.raw = s.keys.event lim rt.host.clock.now f.raw ∧
              ((s.keys.event lim rt.host.clock.now f.raw).2 = false ∨ s.keys.shown e.raw = s.keys.shown f.raw) := by
            rcases single with eq | ⟨one,two,kind⟩ | ⟨busy,eq⟩
            · rw [eq]; exact ⟨rfl,.inr rfl⟩
            · exact ⟨Authentication.Hold.event_kept kind one two,.inl two⟩
            · exact ⟨Authentication.Hold.event_plain lim busy _ eq,.inr (Authentication.Hold.shown_plain busy eq)⟩
          dsimp only
          rw [next.1]
          have input : (if (s.keys.event lim rt.host.clock.now f.raw).2 = true then HostInput.native (s.keys.shown e.raw) else .pump) =
              (if (s.keys.event lim rt.host.clock.now f.raw).2 = true then HostInput.native (s.keys.shown f.raw) else .pump
                : HostInput μ ρ) := by
            rcases next.2 with none_ | eq
            · rw [none_]; rfl
            · rw [eq]
          rw [input]
          exact commit_unqueued _ (cut eqs.2) _ _

private theorem proceed_hidden (u : State σ μ ε ρ lim) {e f : Event} {es fs : List Event}
    (h : Hidden (u.withQueue (e :: es)) (f :: fs)) :
    unqueued (proceed (u.withQueue (e :: es)) .pump) = unqueued (proceed (u.withQueue (f :: fs)) .pump) := by
  unfold proceed
  dsimp only
  cases next : u.next with
  | some i =>
    rw [show (u.withQueue (e :: es)).next = some i from next,show (u.withQueue (f :: fs)).next = some i from next]
    cases run : u.runtime with
    | none =>
      rw [show (u.withQueue (e :: es)).runtime = none from run,show (u.withQueue (f :: fs)).runtime = none from run]; rfl
    | some rt =>
      rw [show (u.withQueue (e :: es)).runtime = some rt from run,show (u.withQueue (f :: fs)).runtime = some rt from run]
      exact enter_unqueued (es := e :: es) (fs := f :: fs) u rfl rt _
  | none =>
    rw [show (u.withQueue (e :: es)).next = none from next,show (u.withQueue (f :: fs)).next = none from next]
    cases conf : u.confirmation with
    | some msg =>
      rw [show (u.withQueue (e :: es)).confirmation = some msg from conf,
        show (u.withQueue (f :: fs)).confirmation = some msg from conf]
      cases run : u.runtime with
      | none =>
        rw [show (u.withQueue (e :: es)).runtime = none from run,show (u.withQueue (f :: fs)).runtime = none from run]; rfl
      | some rt =>
        rw [show (u.withQueue (e :: es)).runtime = some rt from run,show (u.withQueue (f :: fs)).runtime = some rt from run]
        dsimp only
        exact ite_unqueued (fun _ => rfl) fun _ =>
          enter_unqueued (es := e :: es) (fs := f :: fs) {u with confirmation := none} rfl
              {rt with host := (Host.enqueue rt.host [msg]).state} .pump
    | none =>
      rw [show (u.withQueue (e :: es)).confirmation = none from conf,show (u.withQueue (f :: fs)).confirmation = none from conf]
      exact deliver_hidden u h

/-- The next turn without new input does the same with both lists, and leaves the same but for the events that wait then. -/
theorem pump_hidden (s : State σ μ ε ρ lim) {fs : List Event} (h : Hidden s fs) :
    unqueued (Backend.step s .pump) = unqueued (Backend.step (s.withQueue fs) .pump) := by
  obtain ⟨es,eq⟩ : ∃ es, s.pending = es := ⟨_,rfl⟩
  have self : s = s.withQueue es := by subst eq; rfl
  have same : es.map shape = fs.map shape := eq ▸ h.1
  cases es with
  | nil => cases fs with
    | nil => rw [← self]
    | cons _ _ => cases same
  | cons e es => cases fs with
    | nil => cases same
    | cons f fs =>
      let u : State σ μ ε ρ lim := {s with session := s.session.clear,refused := []}
      have busy (x : Event) (xs : List Event) : immediate (u.withQueue (x :: xs)) = true := by
        simp [immediate,State.withQueue]
      have step (x : Event) (xs : List Event) : Backend.step (s.withQueue (x :: xs)) .pump =
          if s.exit.isSome then .error (bad "window has exited") else
            if s.held.isSome then .error (bad "descriptor required") else proceed (u.withQueue (x :: xs)) .pump := by
        unfold Backend.step
        dsimp only
        change (if s.exit.isSome = true then _ else if s.held.isSome = true then _ else
          if immediate (u.withQueue (x :: xs)) = true then _ else _) = _
        rw [busy]
        rfl
      have h : Hidden (u.withQueue (e :: es)) (f :: fs) := by rw [self] at h; exact h
      rw [show Backend.step s .pump = Backend.step (s.withQueue (e :: es)) .pump from congrArg (Backend.step · .pump) self,step,step]
      refine ite_unqueued (fun _ => rfl) fun _ => ite_unqueued (fun _ => rfl) fun _ => ?_
      exact proceed_hidden u h

/-- Whether something is left to do depends only on whether an event waits. -/
theorem settled_hidden {s : State σ μ ε ρ lim} {fs : List Event} (h : Hidden s fs) :
    s.settled = (s.withQueue fs).settled := by
  have same : s.pending.isEmpty = fs.isEmpty := cut h.1
  simp only [State.settled,immediate,State.withQueue,same]

/-- A state is given by its queue and the rest. -/
theorem withQueue_queue {s t : State σ μ ε ρ lim} (eq : s.withQueue [] = t.withQueue []) : t = s.withQueue (queue t) :=
  show (t.withQueue []).withQueue (queue t) = _ from congrArg (·.withQueue (queue t)) eq.symm

/-- Whether the program gets this event now, if it is not one of the pointer. -/
def _root_.LeanGtk.Wayland.Backend.State.hears (s : State σ μ ε ρ lim) (rt : Runtime.State σ μ lim) (e : RawEvent) :
    Bool := (s.keys.event lim rt.host.clock.now e).2

/-- Commit keeps the exact unconsumed suffix except during shutdown. -/
def retained (rt : Runtime.State σ μ lim) (rest : List Event) : List Event :=
  if rt.closing || rt.closed then [] else rest

private theorem take_drop (pending : List Event) (test : Event → Bool) :
    pending = pending.takeWhile test ++ pending.drop (pending.takeWhile test).length := by
  obtain ⟨rest,eq⟩ := List.takeWhile_prefix (l := pending) test
  have keep := congrArg (List.drop (pending.takeWhile test).length) eq
  rw [List.drop_left] at keep
  rw [← keep]
  exact eq.symm

private theorem committed_queue {b : Budget μ ρ}
    (h : Running mode p cfg epoch s rt last) (free : s.held = none)
    (saves : b.Saves rt last saved (kept s))
    (ok : commit s (b.run mode p rt last) = .ok (t,out)) :
    Committed mode p cfg epoch saved rt last b t out ∧
    queue t = retained (b.run mode p rt last).1 (queue s) := by
  refine ⟨⟨s,h,⟨free,saves⟩,ok⟩,?_⟩
  cases eq : b.run mode p rt last with
  | mk next host =>
    rw [eq] at ok
    exact (commit_installed ok).pending

private theorem Running.pointer (h : Running mode p cfg epoch s rt last) (before : Runtime.State σ μ lim)
    (raw : List RawEvent) : s.pointer before raw s.commands = group mode p before raw last.retryCommands := by
  rw [h.configured.2.1,h.suffix]

/-- A successful run of the private queue dispatcher. -/
def Delivered (s t : State σ μ ε ρ lim) (out : Output μ ε) : Prop := deliver s = .ok (t,out)

/-- Invert the actual dispatcher down to the selected callback, prefix,
and exact pending queue after possible shutdown. -/
theorem Running.delivery (h : Running mode p cfg epoch s rt last) (free : s.held = none)
    (ok : Delivered s t out) :
    ∃ b rest, Dequeued lim s.keys rt.host.clock.now rt.host.route.stream (queue s) b rest ∧
      Committed mode p cfg epoch (kept s) rt last b t out ∧
      queue t = retained (b.run mode p rt last).1 rest := by
  simp only [Delivered,deliver,bind,Except.bind] at ok
  split at ok <;> try contradiction
  rename_i current active
  cases Option.some.inj (active.symm.trans h.active)
  split at ok <;> try contradiction
  rename_i e rest head
  let block := s.pending.takeWhile grouped
  change (if grouped e then _ else _) = _ at ok
  by_cases first : grouped e = true
  · rw [ite_eq_left first] at ok
    have nonempty : block ≠ [] := by
      unfold block
      rw [head,List.takeWhile_cons_of_pos (show grouped e = true from first)]
      simp
    refine ⟨_,_,.pointer (late := Runtime.Native.late rt s.arrivals (s.keys.seen lim rt.host.clock.now (block.map (·.raw)))) rfl nonempty
      (take_drop s.pending grouped),?_⟩
    refine committed_queue (s := {s with
        pending := s.pending.drop block.length
        keys := s.keys.events lim rt.host.clock.now (block.map (·.raw))
        arrivals := SecureAction.hearAll lim rt.host.clock.now (s.keys.seen lim rt.host.clock.now (block.map (·.raw))) s.arrivals})
      (h.changed h.configured rfl rfl rfl rfl rfl) free ?_ ?_
    · exact ⟨rfl,rfl,_,rfl,rfl⟩
    rw [Budget.run,← h.pointer]
    exact ok
  rw [ite_eq_right first] at ok
  have nongroup : grouped e = false := Bool.eq_false_iff.mpr first
  split at ok
  · rename_i ordinary
    split at ok
    case isFalse =>
      refine ⟨_,_,.kept head nongroup (by simpa using ordinary) (Bool.eq_false_iff.mpr ‹_›),?_⟩
      refine committed_queue (s := {s with
          pending := rest,keys := (s.keys.event lim rt.host.clock.now e.raw).1})
        (h.changed h.configured rfl rfl rfl rfl rfl) free
        ⟨rfl,⟨fun _ no => (by cases no),fun _ no => (by cases no)⟩,.inl ⟨.native e.raw,by
          dsimp only [offer]; rw [ite_eq_right ‹_›]; rfl⟩⟩ ?_
      rw [Budget.run,Stage.prepare,← h.advance]
      exact ok
    refine ⟨_,_,.single head nongroup (by simpa using ordinary) ‹_›,?_⟩
    refine committed_queue (s := {s with
        pending := rest,keys := (s.keys.event lim rt.host.clock.now e.raw).1})
      (h.changed h.configured rfl rfl rfl rfl rfl) free ?_ ?_
    · refine ⟨rfl,⟨fun _ no => (by cases no),fun q no => ?_⟩,.inl ⟨.native e.raw,by
        dsimp only [offer]; rw [ite_eq_left ‹_›]; rfl⟩⟩
      obtain ⟨_,raw⟩ := Authentication.Hold.pointer_shown (HostInput.native.inj no)
      have plain : e.synthetic = false := by simpa using ordinary
      rw [grouped,plain,raw] at nongroup
      cases nongroup
    rw [Budget.run,Stage.prepare,← h.advance]
    exact ok
  rename_i synthetic
  split at ok <;> try contradiction
  rename_i equal
  have repairs : s.pending.takeWhile (·.synthetic) = Validator.repairs lim rt.host.route.stream := by
    simpa using equal
  have nonempty : Validator.repairs lim rt.host.route.stream ≠ [] := by
    rw [← repairs,head,List.takeWhile_cons_of_pos (p := (fun x : Event => x.synthetic))
      (show e.synthetic = true by simpa using synthetic)]
    simp
  have order := take_drop s.pending (·.synthetic)
  rw [repairs] at order
  refine ⟨_,_,.cancel repairs nonempty order,?_⟩
  refine committed_queue (s := {s with pending := s.pending.drop (Validator.repairs lim rt.host.route.stream).length})
    (h.changed h.configured rfl rfl rfl rfl rfl) free ?_ ?_
  · exact ⟨rfl,rfl,[],Authentication.Hold.seen_nil ..,rfl⟩
  rw [Budget.run,← h.pointer,← repairs]
  exact ok


private theorem selected_delivery (ok : deliver s = .ok (t,out))
    (h : Running mode p cfg epoch s rt last) (free : s.held = none)
    (same : kept s = saved := by rfl) :
    Selected mode p cfg epoch saved rt last t out := by
  subst same
  obtain ⟨b,_,_,made,_⟩ := h.delivery free ok
  exact .inr ⟨b,made⟩

/-- A successful decoded frame sits ahead of any following wire frames.
Immediate delivery uses the queued pointer prefix followed by this session's
events. Waiting and measured resize have their own paths. -/
theorem Running.frame {f : Wire.Frame} {bytes : Option ByteArray}
    (h : Running mode p cfg epoch s rt last) (free : s.held = none) (idle : s.next = none)
    (ok : receive s f bytes = .ok (t,out)) :
    ∃ u, s.session.receive s.cfg.title s.cfg.appId f bytes = .ok u ∧
      ((Running mode p cfg epoch t rt last ∧ out.outputs = #[] ∧ kept t = kept s) ∨
        (u.resize = true ∧ Selected mode p cfg epoch (kept s) rt last t out) ∨
        (∃ staged, Running mode p cfg epoch staged rt last ∧ staged.held = none ∧
          kept staged = kept s ∧ queue staged = bufferedPointer s ++ u.events ∧ Delivered staged t out)) := by
  simp only [receive,bind,Except.bind] at ok
  split at ok <;> try contradiction
  rename_i u got
  refine ⟨u,got,?_⟩
  repeat' split at ok
  all_goals first
    | contradiction
    | exact .inl (running_yield ok (h.changed h.configured rfl rfl rfl rfl rfl))
    | exact .inr (.inl ⟨‹u.resize = true›,
        selected_resize ok (h.changed h.configured rfl rfl rfl rfl rfl) free idle⟩)
    | exact .inr (.inr ⟨{s with session := u,pending := s.pointerRev.reverseAux u.events,pointerRev := []},
        h.changed h.configured rfl rfl rfl rfl rfl,free,rfl,List.reverseAux_eq_append,ok⟩)

private theorem selected_receive {f : Wire.Frame} {bytes : Option ByteArray}
    (ok : receive s f bytes = .ok (t,out)) (h : Running mode p cfg epoch s rt last)
    (free : s.held = none) (idle : s.next = none)
    (same : kept s = saved := by rfl) : Selected mode p cfg epoch saved rt last t out := by
  subst same
  obtain ⟨_,_,wait | ⟨_,selected⟩ | ⟨_,running,open',same,_,delivered⟩⟩ := h.frame free idle ok
  · exact .inl wait
  · exact selected
  · rw [← same]; exact selected_delivery delivered running open'

/-- Display inspection can buffer an incomplete tail, stop for a descriptor,
drain the interrupted pointer prefix, or consume a decoded frame. -/
theorem Running.inspect (h : Running mode p cfg epoch s rt last) (free : s.held = none)
    (idle : s.next = none) (ok : inspect s = .ok (t,out))
    (same : kept s = saved := by rfl) :
    Selected mode p cfg epoch saved rt last t out := by
  subst same
  simp only [Backend.inspect,bind,Except.bind] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | exact .inl (running_yield ok (h.changed h.configured rfl rfl rfl rfl rfl))
    | exact selected_delivery ok (h.changed h.configured rfl rfl rfl rfl rfl) free
    | exact selected_receive ok (h.changed h.configured rfl rfl rfl rfl rfl) free idle

/-- The keymap descriptor must match both the selected frame and the payload
length. Successful delivery uses exactly that payload. -/
theorem Running.keymap {bytes : ByteArray} (h : Running mode p cfg epoch s rt last)
    (ok : keymap s bytes = .ok (t,out)) :
    (∃ f u, s.held = some (f,.keymap bytes.size) ∧
      s.session.clear.receive s.cfg.title s.cfg.appId f (some bytes) = .ok u) ∧
      Selected mode p cfg epoch (kept s) rt last t out := by
  simp only [Backend.keymap,bind,Except.bind] at ok
  split at ok <;> try contradiction
  rename_i f size held
  split at ok <;> try contradiction
  rename_i length
  have eq : bytes.size = size := by simpa using length
  obtain ⟨u,got,_⟩ := receive_turn ok
  have wait : s.held.isSome = true := by rw [held]; rfl
  exact ⟨⟨f,u,by rw [eq,held],got⟩,
    selected_receive ok (h.changed h.configured rfl rfl rfl rfl rfl) rfl (h.waits wait)⟩

/-- A served or discarded descriptor consumes its selected frame without
supplying a keymap payload. -/
theorem Running.served (h : Running mode p cfg epoch s rt last) (ok : served s = .ok (t,out)) :
    (∃ f u, (s.held = some (f,.discard) ∨ ∃ sink, s.held = some (f,.sink sink)) ∧
      s.session.clear.receive s.cfg.title s.cfg.appId f none = .ok u) ∧
      Selected mode p cfg epoch (kept s) rt last t out := by
  unfold Backend.served at ok
  split at ok
  all_goals try contradiction
  all_goals
    obtain ⟨u,got,_⟩ := receive_turn ok
    have wait : s.held.isSome = true := Option.isSome_iff_exists.mpr ⟨_,by assumption⟩
    refine ⟨⟨_,u,?_,got⟩,selected_receive ok (h.changed h.configured rfl rfl rfl rfl rfl) rfl
      (h.waits wait)⟩
    first | exact .inl (by assumption) | exact .inr ⟨_,by assumption⟩


/-- Ending a source that was never selected uses the same checked receiver. -/
theorem Running.denied {source : Registry.Handle "wl_data_source"} (h : Running mode p cfg epoch s rt last)
    (ok : denied s source = .ok (t,out)) : Selected mode p cfg epoch (kept s) rt last t out := by
  unfold Backend.denied at ok
  split at ok <;> try contradiction
  rename_i turn
  have rest : s.settled = true := by
    simp only [Bool.or_eq_true,Bool.not_eq_true',not_or,Bool.not_eq_false] at turn
    exact turn.2
  dsimp only at ok
  split at ok
  all_goals first
    | contradiction
    | exact selected_receive ok (h.changed h.configured rfl rfl rfl rfl rfl) (settled_free rest)
        (settled_next rest)
    | exact .inl (running_yield ok (h.changed h.configured rfl rfl rfl rfl rfl))

/-- A repeat either leaves the producer untouched or commits only a clock
input, staging the session's repeat events after the buffered pointer prefix.
Closing and closed runtimes discard the entire staged queue. -/
theorem Running.repeatTurn {now : Instant} (h : Running mode p cfg epoch s rt last)
    (ok : repeated s now = .ok (t,out)) :
    (Running mode p cfg epoch t rt last ∧ out.outputs = #[] ∧ kept t = kept (s.quieted now)) ∨
    ∃ u, s.session.clear.again now = .ok u ∧ u.events ≠ [] ∧
      let b := Budget.input .direct (HostInput.clock (μ := μ) (ρ := ρ) (now - epoch))
      Committed mode p cfg epoch (kept (s.quieted now)) rt last b t out ∧
      queue t = retained (b.run mode p rt last).1 (bufferedPointer s ++ u.events) := by
  simp only [repeated,bind,Except.bind] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i turn
  have free : s.held = none := settled_free (by simpa using turn)
  split at ok
  · rename_i current active
    cases Option.some.inj (active.symm.trans h.active)
    split at ok
    · rename_i idle
      exact .inl (running_yield ok (h.changed h.configured rfl rfl rfl rfl rfl)
        (congrArg (s.previous,s.arrivals,·) (quieted_idle s idle)))
    rename_i beats
    split at ok <;> try contradiction
    rename_i u made
    split at ok
    · rename_i none_
      exact .inl (running_yield ok (h.changed h.configured rfl rfl rfl rfl rfl)
        (congrArg (s.previous,s.arrivals,·) (quieted_again s beats made (withheld_nil none_))))
    rename_i due
    split at ok
    · rename_i keys away
      exact .inl (running_yield ok (h.changed h.configured rfl rfl rfl rfl rfl)
        (congrArg (s.previous,s.arrivals,·) (quieted_again s beats made away)))
    rename_i free_
    have after : kept (s.quieted now) = (s.previous,s.arrivals,s.keys.rest lim (s.time now)) :=
      congrArg (s.previous,s.arrivals,·) (quieted_again s beats made (Option.eq_none_iff_forall_ne_some.mpr free_)).symm
    rw [after]
    refine .inr ⟨u,made,by simpa using due,?_⟩
    have time := h.origin
    subst epoch
    dsimp only
    rw [show bufferedPointer s ++ u.events = s.pointerRev.reverseAux u.events from
      List.reverseAux_eq_append.symm]
    refine committed_queue (s := {s with
      session := u,refused := [],keys := s.keys.rest lim (s.time now)
      pending := s.pointerRev.reverseAux u.events,pointerRev := []})
      (h.changed h.configured rfl rfl rfl rfl rfl) free ?_ ?_
    · exact ⟨rfl,⟨fun _ no => (by cases no),fun _ no => (by cases no)⟩,.inl ⟨.clock _,rfl⟩⟩
    rw [Budget.run,Stage.prepare,← h.advance]
    exact ok
  · rename_i none_
    exact False.elim (none_ _ h.active)

private def resumeInput : HostInput μ ρ → HostInput μ ρ
  | .retry xs => .retry xs
  | _ => .pump

private theorem continuation_plain {i : HostInput μ ρ} (due : Runtime.continuation rt last = some i) :
    Aside i := by
  unfold Runtime.continuation at due
  split at due
  · cases due; exact ⟨fun _ no => (by cases no),fun _ no => (by cases no)⟩
  split at due <;> cases due
  exact ⟨fun _ no => (by cases no),fun _ no => (by cases no)⟩

private theorem continuation_filtered {i : HostInput μ ρ} (due : Runtime.continuation rt last = some i)
    {keys : Authentication.Hold} {now : Instant} : Filtered lim keys now i keys := by
  unfold Runtime.continuation at due
  split at due
  · cases due; exact .inl ⟨.retry _,rfl⟩
  split at due <;> cases due
  exact .inl ⟨.pump,rfl⟩

private theorem continuation_input {i : HostInput μ ρ}
    (due : Runtime.continuation rt last = some i) :
    resumeInput i = i := by
  unfold Runtime.continuation at due
  split at due
  · cases due; rfl
  split at due <;> cases due
  rfl

/-- A pending runtime continuation takes precedence over queued confirmation
and display events. No retry messages are lost in the driver's normalization. -/
theorem Running.resume {i input : HostInput μ ρ} (h : Running mode p cfg epoch s rt last)
    (free : s.held = none)
    (due : Runtime.continuation rt last = some i) (ok : proceed s input = .ok (t,out)) :
    input = .pump ∧ Committed mode p cfg epoch (kept s) rt last (.input .direct i) t out ∧
    queue t = retained (Runtime.stepWith mode p rt i last.retryCommands).1 (queue s) := by
  simp only [proceed,bind,Except.bind] at ok
  split at ok <;> try contradiction
  split at ok
  · rename_i e found
    cases Option.some.inj (found.symm.trans (h.next.trans due))
    split at ok
    · rename_i current active
      cases Option.some.inj (active.symm.trans h.active)
      refine ⟨rfl,?_⟩
      refine committed_queue h free ?_ ?_
      · exact ⟨rfl,continuation_plain due,continuation_filtered due⟩
      rw [Budget.run,Stage.prepare,← h.advance]
      change commit s (s.advance rt (resumeInput i) s.commands) = .ok (t,out) at ok
      rw [continuation_input due] at ok
      exact ok
    · rename_i none_
      exact False.elim (none_ _ h.active)
  · rename_i none_
    exact False.elim (none_ _ (h.next.trans due))

/-- Every continuation, controls confirmation, pending delivery and deferred
frame reaches one of the two runtime callbacks or leaves the producer idle. -/
theorem Running.proceed {input : HostInput μ ρ} (h : Running mode p cfg epoch s rt last)
    (free : s.held = none)
    (ok : proceed s input = .ok (t,out))
    (same : kept s = saved := by rfl) : Selected mode p cfg epoch saved rt last t out := by
  subst same
  cases due : Runtime.continuation (ρ := ρ) rt last with
  | some i => exact .inr ⟨_,(h.resume free due ok).2.1⟩
  | none =>
    simp only [Backend.proceed,bind,Except.bind] at ok
    split at ok <;> try contradiction
    split at ok
    · rename_i e found
      rw [h.next,due] at found
      contradiction
    split at ok
    · rename_i msg confirmed
      split at ok
      · rename_i current active
        cases Option.some.inj (active.symm.trans h.active)
        split at ok <;> try contradiction
        exact .inr ⟨.input (.confirmation msg) .pump,{s with confirmation := none},
          h.changed h.configured rfl rfl rfl rfl rfl,
          ⟨free,rfl,⟨fun _ no => (by cases no),fun _ no => (by cases no)⟩,.inl ⟨.pump,rfl⟩⟩,by rw [Budget.run,← h.advance]; exact ok⟩
      · rename_i none_
        exact False.elim (none_ _ h.active)
    split at ok
    · exact selected_delivery ok h free
    · exact h.inspect free (h.next.trans due) ok


private theorem selected_input {i : HostInput μ ρ} (ok : accept s i = .ok (t,out))
    (h : Running mode p cfg epoch s rt last) (free : s.held = none) (idle : s.next = none)
    (same : kept s = saved := by rfl) :
    Selected mode p cfg epoch saved rt last t out := by
  subst same
  by_cases plain : ∀ b, i ≠ .display b
  · exact selected_accept ok h free plain
  obtain ⟨b,rfl⟩ := Classical.not_forall.mp plain |>.imp fun _ => Classical.not_not.mp
  simp only [accept,bind,Except.bind] at ok
  split at ok <;> try contradiction
  exact Running.inspect (s := {s with buffered := s.buffered ++ b})
    (h.changed h.configured rfl rfl rfl rfl rfl) free idle ok

/-- All admitted external steps select the installed runtime callbacks.
This includes descriptor loss, partial display frames and continuations. -/
theorem Running.step {input : HostInput μ ρ} (h : Running mode p cfg epoch s rt last)
    (ok : step s input = .ok (t,out)) : Selected mode p cfg epoch (kept s) rt last t out := by
  unfold Backend.step at ok
  split at ok <;> try contradiction
  dsimp only at ok
  split at ok
  · repeat' first
      | contradiction
      | exact selected_lose (s := {s with session := s.session.clear,refused := []}) ok
          (h.changed h.configured rfl rfl rfl rfl rfl) ⟨fun _ no => (by cases no),fun _ no => (by cases no)⟩ ⟨_,rfl⟩
      | split at ok
  rename_i free
  have free : s.held = none := by simpa using free
  split at ok
  · exact Running.proceed (s := {s with session := s.session.clear,refused := []})
      (h.changed h.configured rfl rfl rfl rfl rfl) free ok
  rename_i calm
  have idle : s.next = none := by
    cases next : s.next with
    | none => rfl
    | some i => simp [immediate,next] at calm
  have made := selected_input ok (by cases input <;> exact h.changed h.configured rfl rfl rfl rfl rfl)
    (by cases input <;> exact free) (by cases input <;> exact idle)
  cases input <;> exact made


/-- The public pump reaches the queued events after continuations, controls
and descriptors have drained. -/
def Dispatchable (s : State σ μ ε ρ lim) : Prop :=
  s.held = none ∧ s.next = none ∧ s.confirmation = none ∧ queue s ≠ []

/-- A successful pump at a pending group feeds exactly that queue into the
dispatcher. Clearing the prior session report changes no producer fields. -/
theorem Running.pump_delivery (h : Running mode p cfg epoch s rt last) (due : Dispatchable s)
    (ok : Backend.step s .pump = .ok (t,out)) :
    ∃ staged, Running mode p cfg epoch staged rt last ∧ staged.held = none ∧
      kept staged = kept s ∧ queue staged = queue s ∧ staged.keys = s.keys ∧ Delivered staged t out := by
  let staged := {s with session := s.session.clear,refused := []}
  refine ⟨staged,h.changed h.configured rfl rfl rfl rfl rfl,due.1,rfl,rfl,rfl,?_⟩
  have held : staged.held.isSome = false := by change s.held.isSome = _; rw [due.1]; rfl
  have pending : staged.pending.isEmpty = false := List.isEmpty_eq_false_iff.mpr due.2.2.2
  have ready : immediate staged = true := by simp [immediate,pending]
  unfold Backend.step at ok
  split at ok <;> try contradiction
  dsimp only at ok
  split at ok
  · rename_i has
    exact False.elim (Bool.false_ne_true (held.symm.trans has))
  change Backend.proceed staged .pump = .ok (t,out) at ok
  have next : staged.next = none := due.2.1
  have confirmed : staged.confirmation = none := due.2.2.1
  simpa only [Delivered,Backend.proceed,next,confirmed,pending,Bool.not_false,↓reduceIte] using ok

/-- As long as a continuation is due the public pump supplies exactly the
retry or pump requested, preserving every queued event unless closing. -/
theorem Running.pump_resume {i : HostInput μ ρ} (h : Running mode p cfg epoch s rt last)
    (due : Runtime.continuation rt last = some i) (ok : Backend.step s .pump = .ok (t,out)) :
    Committed mode p cfg epoch (kept s) rt last (.input .direct i) t out ∧
    queue t = retained (Runtime.stepWith mode p rt i last.retryCommands).1 (queue s) := by
  let staged := {s with session := s.session.clear,refused := []}
  have ready : immediate staged = true := by
    have next : staged.next = some i := h.next.trans due
    simp [immediate,next]
  unfold Backend.step at ok
  split at ok <;> try contradiction
  dsimp only at ok
  split at ok
  · contradiction
  rename_i free
  have free : s.held = none := by simpa using free
  have running : Running mode p cfg epoch staged rt last :=
    h.changed h.configured rfl rfl rfl rfl rfl
  exact (running.resume free due ok).2


/-! ## Clipboard service during a committed callback -/

/-- The session at the entrance to the clipboard fold, after controls and
any successful surface enqueue. -/
def beforeServe (s : State σ μ ε ρ lim) (rt : Runtime.State σ μ lim) (out : HostOutput μ ε) :
    Result (Session lim) := do
  let installed := if out.published && s.previous.isSome then s.session.geometry else s.installed
  let mut session := s.session.report out.pointer
  if let some controls := s.cfg.controls then
    if !rt.closed && !rt.closing && !s.disconnected then
      session ← controlled controls.action session out.processed
  if out.published then
    let some front := rt.front | throw (bad "missing publication")
    session ← session.enqueue installed front.surface (some (changed out.present))
  return session

private def afterServe (s : State σ μ ε ρ lim) (rt : Runtime.State σ μ lim)
    (out : HostOutput μ ε) (session : Session lim) : State σ μ ε ρ lim :=
  let clips := serve s rt out.records session
  let installed := if out.published && s.previous.isSome then s.session.geometry else s.installed
  {s with
    confirmation := if rt.closing || rt.closed then none else s.confirmation
    session := clips.session,reader := clips.reader,waiting := clips.waiting
    refused := clips.refused.toList,copyGrant := clips.grant,claims := clips.claims
    keys := s.keys.asked (questions s.asks out.records) rt.host.clock.now
    runtime := some (restored s rt out).1,commands := out.retryCommands,weight := .count _
    pending := retained rt s.pending,next := Runtime.continuation rt out,installed
    previous := (restored s rt out).2
    wake := out.wakeAt.map (s.epoch + ·),exit := out.exit}

private theorem settle_split (s : State σ μ ε ρ lim) (rt : Runtime.State σ μ lim)
    (host : HostOutput μ ε) :
    settle s (rt,host) (.count _) = (do
      let u ← beforeServe s rt host
      yieldTurn (afterServe s rt host u) #[passed host]) := by
  simp only [settle,beforeServe,afterServe,restored,retained,bind,Except.bind,pure,Except.pure]
  repeat' first | rfl | split

/-- A successful clipboard service between the actual publication and
the end of turn. Both the input session and final output are fixed. -/
def Served (s : State σ μ ε ρ lim) (rt : Runtime.State σ μ lim) (host : HostOutput μ ε)
    (u : Session lim) (t : State σ μ ε ρ lim) (out : Output μ ε) : Prop :=
  beforeServe s rt host = .ok u ∧ yieldTurn (afterServe s rt host u) #[passed host] = .ok (t,out)

/-- Reconstruct the actual clipboard service from a committed callback. -/
theorem Committed.service {b : Budget μ ρ}
    (made : Committed mode p cfg epoch saved rt last b t out) :
    ∃ staged next host u, Running mode p cfg epoch staged rt last ∧
      b.run mode p rt last = (next,host) ∧ Served staged next host u t out := by
  obtain ⟨staged,prior,_,ok⟩ := made
  cases eq : b.run mode p rt last with
  | mk next host =>
    rw [eq] at ok
    replace ok := (commit_settle ok).2
    rw [settle_split] at ok
    simp only [bind,Except.bind] at ok
    split at ok <;> try contradiction
    exact ⟨_,_,_,_,prior,rfl,by assumption,ok⟩

/-- Public view of the service state after processing any prefix of the
report. The actual accumulator and its constructor remain private. -/
structure Service (μ : Type) (lim : Limits) where
  session : Session lim
  reader : Option (Transfer.Reader μ lim)
  waiting : Transfer.Waiting μ lim
  refused : List Error

private def view (c : Clips μ lim) : Service μ lim :=
  ⟨c.session,c.reader,c.waiting,c.refused.toList⟩

/-- The production service evaluated on a receipt prefix. -/
def service (s : State σ μ ε ρ lim) (rt : Runtime.State σ μ lim) (u : Session lim)
    (records : List (Commands.Receipt μ ε)) : Service μ lim :=
  view (serve s rt records u)

/-- The live service branch. A disabled driver leaves clipboard decisions
to its caller. A retiring runtime refuses all requests. -/
def Available (s : State σ μ ε ρ lim) (rt : Runtime.State σ μ lim) : Prop :=
  s.cfg.clipboard = true ∧ s.disconnected = false ∧ rt.closing = false ∧ rt.closed = false

/-- The installed reader slots, refusal list and ledger are the ones used
during service, including a possible presentation rollback. The subsequent
session cleanup, flush and pointer update cannot perform any copy. -/
theorem Served.result {u : Session lim} {host : HostOutput μ ε}
    (ok : Served s rt host u t out) :
    let c := service s rt u host.records
    out.outputs = #[passed host] ∧
    t.ledger = some (rt.host.route.activation.tick lim rt.host.clock.now) ∧
    t.reader = c.reader ∧ t.waiting = c.waiting ∧ t.refused = c.refused ∧
    Copied c.session t.session [] := by
  obtain ⟨quiet,shown,runtime,reader,waiting,refused⟩ := yieldTurn_copied ok.2
  refine ⟨shown,?_,reader,waiting,refused,quiet⟩
  rw [State.ledger,runtime]
  simp only [afterServe,Option.map_some,restored_host]


/-- Apply one production clipboard decision. The view preserves the session,
reader queue and refusal order. `serviceGrant` tracks the approval separately. -/
def Service.take (ledger : Activation.State) (c : Service μ lim) (r : Commands.Receipt μ ε) :
    Service μ lim :=
  view (Clips.take ledger ⟨c.session,c.reader,c.waiting,c.refused.toArray,none,[]⟩ r)

private theorem begin_grant (c : Clips μ lim) (xs : List (Transfer.Reader μ lim))
    (room : xs.length ≤ 16) (g : Option Transfer.Grant) (marks : List SelectionClaim) :
    ({c with grant := g,claims := marks} : Clips μ lim).begin xs room = {c.begin xs room with grant := g,claims := marks} := by
  induction xs generalizing c with
  | nil => rfl
  | cons _ _ ih =>
    simp only [Clips.begin]
    split
    · rfl
    · exact ih (c.refuse _) _
    · exact ih (c.refuse _) _

private theorem start_grant (c : Clips μ lim) (g : Option Transfer.Grant) (marks : List SelectionClaim) :
    ({c with grant := g,claims := marks} : Clips μ lim).start = {c.start with grant := g,claims := marks} := by
  simp only [Clips.start]
  split
  · rfl
  · exact begin_grant c _ _ _ _

private theorem ask_grant (c : Clips μ lim) (reader : Transfer.Reader μ lim)
    (g : Option Transfer.Grant) (marks : List SelectionClaim) :
    ({c with grant := g,claims := marks} : Clips μ lim).ask reader = {c.ask reader with grant := g,claims := marks} := by
  simp only [Clips.ask]
  split
  · rename_i waiting _
    exact start_grant {c with waiting} _ _
  · rfl

private theorem view_take (ledger : Activation.State) (c : Clips μ lim) (r : Commands.Receipt μ ε) :
    (view c).take ledger r = view (c.take ledger r) := by
  have h : (view c).take ledger r = view (Clips.take ledger {c with grant := none,claims := []} r) := by
    simp [Service.take,view]
  rw [h]
  simp only [Clips.take]
  split <;> first | rfl | (rw [ask_grant]; rfl) | (simp only [Clips.copy,Session.copyLocated_answer]; split <;> rfl)

/-- Prefix law for the real service fold. It includes startup of previously
waiting reads before the first receipt. -/
theorem service_snoc (live : Available s rt) (u : Session lim)
    (before : List (Commands.Receipt μ ε)) (r : Commands.Receipt μ ε) :
    service s rt u (before ++ [r]) = (service s rt u before).take
      (rt.host.route.activation.tick lim rt.host.clock.now) r := by
  obtain ⟨enabled,connected,open_,active⟩ := live
  simp only [service,serve,enabled,connected,open_,active,Bool.not_true,Bool.false_or,
    Bool.false_eq_true,↓reduceIte,List.foldl_append,List.foldl_cons,List.foldl_nil,view_take]

/-- Disabling driver clipboard support takes no copy action and stores no
reader or refusal. -/
theorem service_disabled (disabled : s.cfg.clipboard = false) (rt : Runtime.State σ μ lim)
    (u : Session lim) (records : List (Commands.Receipt μ ε)) :
    service s rt u records = ⟨u,none,{},[]⟩ := by
  simp [service,serve,disabled,view]

/-- The backend stops accepting clipboard requests at connection loss
or as soon as shutdown begins. -/
def stopped (s : State σ μ ε ρ lim) (rt : Runtime.State σ μ lim) : Bool :=
  s.disconnected || rt.closing || rt.closed

/-- Availability follows from the actual service branch conditions. -/
theorem Available.of_active (enabled : s.cfg.clipboard = true) (active : stopped s rt = false) :
    Available s rt := by
  simp only [stopped,Bool.or_eq_false_iff] at active
  exact ⟨enabled,active.1.1,active.1.2,active.2⟩

/-- On retirement the old reader, waiting readers and accepted requests
are all refused once, without attempting a copy or initiating a read. -/
theorem service_retired (enabled : s.cfg.clipboard = true)
    (ended : stopped s rt = true)
    (u : Session lim) (records : List (Commands.Receipt μ ε)) :
    service s rt u records = ⟨u,none,{},List.replicate
      (s.reader.toList.length + s.waiting.readers.length +
        (records.filter (Clipboard.accepted ·.request)).length)
      (.notFound "retired clipboard window")⟩ := by
  unfold stopped at ended
  simp [service,serve,enabled,ended,view,retired]


/-- The clipboard fold starts by progressing pending reads, never copies. -/
theorem service_start (s : State σ μ ε ρ lim) (rt : Runtime.State σ μ lim) (u : Session lim) :
    ∃ xs, Session.Run u xs (service s rt u []).session ∧ xs.filterMap Session.Turn.copied = [] := by
  unfold service serve
  split
  · exact ⟨[],.refl _,rfl⟩
  split
  · exact ⟨[],.refl _,rfl⟩
  obtain ⟨xs,run,sub⟩ := start_went (μ := μ) {session := u,reader := s.reader,waiting := s.waiting,grant := s.copyGrant}
  exact ⟨xs,run,List.sublist_nil.mp sub⟩

/-- The copy actually attempted for this receipt, after permission and
encoding checks. A session refusal still counts as an attempt. -/
def attempt (lim : Limits) (ledger : Activation.State) (r : Commands.Receipt μ ε) :
    Option (Clipboard.Payload lim) :=
  match Clipboard.request lim ledger r.request with
  | .ok (some (.copy payload)) => some payload
  | _ => none

/-- An attempted copy has the exact payload approved by the runtime
ledger. -/
theorem attempt_approved {ledger : Activation.State} {r : Commands.Receipt μ ε}
    {payload : Clipboard.Payload lim} (ok : attempt lim ledger r = some payload) :
    Clipboard.request lim ledger r.request = .ok (some (.copy payload)) ∧
    approved ledger r = some payload := by
  unfold attempt at ok
  split at ok <;> try contradiction
  cases ok
  exact ⟨by assumption,request_copy (by assumption)⟩

/-- A successfully applied copy. Its session may reuse the existing source
if the compositor serial has not changed. -/
def Service.sent (ledger : Activation.State) (c : Service μ lim) (r : Commands.Receipt μ ε) :
    Option (Clipboard.Payload lim) := do
  let payload ← attempt lim ledger r
  match c.session.copy payload with
  | .ok (.done _) => some payload
  | _ => none

/-- Permission and payload rejection leave the session and readers alone
and append precisely the rejection reason. -/
theorem Service.rejected {ledger : Activation.State} {r : Commands.Receipt μ ε} {why : Error}
    (c : Service μ lim) (no : Clipboard.request lim ledger r.request = .error why) :
    c.take ledger r = {c with refused := c.refused ++ [why]} ∧ attempt lim ledger r = none := by
  simp [Service.take,Clips.take,Clips.refuse,no,view,attempt]

/-- A denied command is inert at clipboard service, including its refusal
list. The command receipt already carries that refusal. -/
theorem Service.denied {ledger : Activation.State} {r : Commands.Receipt μ ε} {why : Error}
    (c : Service μ lim) (no : r.request = .denied why) :
    c.take ledger r = c ∧ attempt lim ledger r = none := by
  simp [Service.take,Clips.take,Clipboard.request,no,view,attempt]

/-- The precise outcome of an authorized session copy. Both session-level
refusal and transport construction failure retain the original source and
produce a single error at this receipt position. -/
theorem Service.copy_result {ledger : Activation.State} {r : Commands.Receipt μ ε}
    {payload : Clipboard.Payload lim} (c : Service μ lim)
    (ok : attempt lim ledger r = some payload) :
    match c.session.copy payload with
    | .ok (.done next) =>
      c.take ledger r = {c with session := next} ∧ c.sent ledger r = some payload
    | .ok (.refused why) | .error why =>
      c.take ledger r = {c with refused := c.refused ++ [why]} ∧ c.sent ledger r = none := by
  have requested := (attempt_approved ok).1
  simp only [Service.take,Clips.take,requested,Clips.copy,Session.copyLocated_answer,Service.sent,ok,bind,Option.bind]
  split <;> simp_all only [view,Clips.refuse,Array.toList_push,and_self]

/-- A single decision maps to the real session path. Its list of applied
copies is empty on every failure and on all non-copy requests. -/
theorem Service.session_path (ledger : Activation.State) (c : Service μ lim)
    (r : Commands.Receipt μ ε) :
    ∃ xs, Session.Run c.session xs (c.take ledger r).session ∧
      xs.filterMap Session.Turn.copied = (c.sent ledger r).toList := by
  let acc : Clips μ lim := ⟨c.session,c.reader,c.waiting,c.refused.toArray,none,[]⟩
  change ∃ xs, Session.Run acc.session xs (acc.take ledger r).session ∧
    xs.filterMap Session.Turn.copied = (c.sent ledger r).toList
  have fromRead {v : Session lim} (walk : Went acc.session v []) :
      ∃ xs, Session.Run acc.session xs v ∧ xs.filterMap Session.Turn.copied = [] := by
    obtain ⟨xs,run,sub⟩ := walk
    exact ⟨xs,run,List.sublist_nil.mp sub⟩
  unfold Clips.take
  split
  · rename_i eq
    exact ⟨[],.refl _,by simp [Service.sent,attempt,eq]⟩
  · rename_i payload eq
    simp only [Clips.copy,Session.copyLocated_answer]
    split
    · rename_i next done
      exact ⟨_,(Session.Run.refl acc.session).step (.copy payload)
        (by simp [Session.act,done,Functor.map,Except.map,Answer.after]),
        by change c.session.copy payload = _ at done
           simp [Service.sent,attempt,eq,done,Session.Turn.copied]⟩
    all_goals
      rename_i why failed
      change c.session.copy payload = _ at failed
      exact ⟨[],.refl _,by simp [Service.sent,attempt,eq,failed]⟩
  · rename_i deliver eq
    simp only [Service.sent,attempt,eq,bind,Option.bind,Option.toList_none]
    exact fromRead (ask_went ..)
  · rename_i ticket eq
    simp only [Service.sent,attempt,eq,bind,Option.bind,Option.toList_none]
    exact fromRead (ask_went ..)
  · rename_i why eq
    exact ⟨[],.refl _,by simp [Service.sent,attempt,eq]⟩


private theorem settle_failure {host : HostOutput μ ε} {why : Error}
    (failed : settle s (rt,host) (.count _) = .error why) :
    beforeServe s rt host = .error why ∨
      ∃ u, beforeServe s rt host = .ok u ∧
        yieldTurn (afterServe s rt host u) #[passed host] = .error why := by
  rw [settle_split] at failed
  simp only [bind,Except.bind] at failed
  split at failed
  · cases failed
    exact .inl (by assumption)
  · exact .inr ⟨_,by assumption,failed⟩

/-- A terminal failure is a turn over the limits of what waits, preparation before any clipboard decision,
or failure of the final turn. None returns a successor or driver report. -/
theorem commit_failure {host : HostOutput μ ε} {why : Error}
    (failed : commit s (rt,host) = .error why) :
    Runtime.allow rt host = .error why ∨ beforeServe s rt host = .error why ∨
      ∃ u, beforeServe s rt host = .ok u ∧
        yieldTurn (afterServe s rt host u) #[passed host] = .error why := by
  simp only [commit,bind,Except.bind] at failed
  split at failed
  · split at failed
    · cases failed
      exact .inl (by assumption)
    · exact .inr (settle_failure failed)
  · exact .inr (settle_failure failed)


/-- Exact effects of progressing waiting readers. The session used by a
failed read is unchanged, so it refuses the entire remaining suffix. -/
def Started (c d : Service μ lim) : Prop :=
  match c.reader,c.waiting.readers with
  | some _,_ | none,[] => d = c
  | none,reader :: rest =>
    match c.session.read with
    | .ok (.done v) => d.session = v ∧ d.reader = some reader ∧
        d.waiting.readers = rest ∧ d.refused = c.refused
    | .ok (.refused why) | .error why =>
      d = ⟨c.session,none,{},c.refused ++ List.replicate (rest.length + 1) why⟩

private theorem begin_failed (c : Clips μ lim) (xs : List (Transfer.Reader μ lim))
    (room : xs.length ≤ 16) (why : Error)
    (no : c.session.read = .ok (.refused why) ∨ c.session.read = .error why) :
    view (c.begin xs room) =
      ⟨c.session,c.reader,{},c.refused.toList ++ List.replicate xs.length why⟩ := by
  induction xs generalizing c with
  | nil => simp [view,Clips.begin]
  | cons x xs ih =>
    have recStep := ih (c.refuse why) (Nat.le_of_succ_le room) no
    rcases no with no | no <;> rw [Clips.begin,no] <;>
      simpa [Clips.refuse,List.replicate_succ] using recStep

private theorem start_exact (c : Clips μ lim) : Started (view c) (view c.start) := by
  cases h : c.reader with
  | some r => simp [Started,view,Clips.start,h]
  | none =>
    generalize hx : c.waiting.readers = xs
    have room := hx ▸ c.waiting.bounded
    have eq : c.start = c.begin xs room := by subst xs; simp [Clips.start,h]
    rw [eq]
    cases xs with
    | nil =>
      cases c with
      | mk session reader waiting refused grant claims =>
        cases waiting
        simp_all [Started,view,Clips.begin]
    | cons x xs =>
      simp only [Started,view,h,hx]
      split
      · rename_i v read
        rw [Clips.begin,read]
        exact ⟨rfl,rfl,rfl,rfl⟩
      all_goals
        rename_i why read
        have failed := begin_failed c (x :: xs) room why (by first | exact .inl read | exact .inr read)
        rw [h] at failed
        exact failed

/-- The initial service state advances exactly the oldest waiting reader. -/
theorem service_readers (live : Available s rt) (u : Session lim) :
    Started ⟨u,s.reader,s.waiting,[]⟩ (service s rt u []) := by
  obtain ⟨enabled,connected,open_,active⟩ := live
  simp only [service,serve,enabled,connected,open_,active,Bool.not_true,Bool.false_or,
    Bool.false_eq_true,↓reduceIte,List.foldl_nil]
  exact start_exact {session := u,reader := s.reader,waiting := s.waiting,grant := s.copyGrant}


/-- The precise read callback or field ticket admitted by a receipt. -/
def reading (lim : Limits) (r : Commands.Receipt μ ε) : Option (Transfer.Reader μ lim) :=
  match r.request with
  | .clipboardRead k => some (.paste (fun payload => k payload.text))
  | .fieldPaste ticket => some (.field ticket)
  | _ => none

/-- Admission appends to the FIFO before attempting to start. A full
waiting queue leaves both slots intact and reports exactly one error. -/
def Asked (c : Service μ lim) (r : Transfer.Reader μ lim) (d : Service μ lim) : Prop :=
  if room : c.waiting.readers.length < 16 then
    Started {c with waiting := ⟨c.waiting.readers ++ [r],by rw [List.length_append]; exact room⟩} d
  else d = {c with refused := c.refused ++ [.invalidArgument "more than 16 clipboard reads wait"]}

private theorem ask_exact (c : Clips μ lim) (r : Transfer.Reader μ lim) :
    Asked (view c) r (view (c.ask r)) := by
  unfold Asked Clips.ask Transfer.Waiting.add
  simp only [view]
  split
  · rename_i room
    exact start_exact {c with waiting := ⟨c.waiting.readers ++ [r],by rw [List.length_append]; exact room⟩}
  · simp [Clips.refuse]

/-- Other receipts, even successful writes, preserve both reader slots. -/
theorem Service.readers_step (c : Service μ lim) (ledger : Activation.State)
    (r : Commands.Receipt μ ε) :
    let d := c.take ledger r
    match reading lim r with
    | some reader => Asked c reader d
    | none => d.reader = c.reader ∧ d.waiting = c.waiting := by
  have ask (reader : Transfer.Reader μ lim) :=
    ask_exact ⟨c.session,c.reader,c.waiting,c.refused.toArray,none,[]⟩ reader
  simp [view] at ask
  dsimp only
  cases req : r.request with
  | clipboardRead k => exact (by rw [reading,Service.take,Clips.take,req]; exact ask _)
  | fieldPaste ticket => exact (by rw [reading,Service.take,Clips.take,req]; exact ask _)
  | privileged token op =>
    cases op <;> try simp [reading,Service.take,Clips.take,req,Clipboard.request,view]
    rename_i text
    cases h : Clipboard.write lim ledger token text
    · exact ⟨rfl,rfl⟩
    · simp only [Functor.map,Except.map,Clips.copy]
      split <;> exact ⟨rfl,rfl⟩
  | _ => simp [reading,Service.take,Clips.take,req,Clipboard.request,view]

/-- Non-reply operations preserve the exact input queue until the service
fold. This includes the initial configure and presentation rollback. -/
def Flow (reader : Option (Transfer.Reader μ lim)) (waiting : Transfer.Waiting μ lim)
    (t : State σ μ ε ρ lim) (out : Output μ ε) : Prop :=
  (t.reader = reader ∧ t.waiting = waiting ∧ out.outputs = #[]) ∨
  ∃ staged rt host u, staged.reader = reader ∧ staged.waiting = waiting ∧
    Served staged rt host u t out


/-- A quiet session fragment can discard a source, but cannot replace it. -/
def Survives (from_ to_ : Session lim) : Prop :=
  ∀ source, to_.clipboard.source = some source → from_.clipboard.source = some source

private theorem Went.source {v w : Session lim} (h : Went v w []) : Survives v w := by
  obtain ⟨xs,run,empty⟩ := h
  obtain ⟨ys,course,sub⟩ := Session.run_copies run
  exact fun _ live => course.quiet_source (List.sublist_nil.mp (sub.trans empty)) live

/-- Even an orderly close cannot manufacture a source. -/
theorem copied_quiet {v w : Session lim} (h : Copied v w []) : Survives v w := by
  obtain ⟨xs,u,run,empty,rfl | finish⟩ := h
  · exact Went.source ⟨xs,run,empty⟩
  · intro source live
    rw [(Session.finish_quiet finish).2] at live
    contradiction

private theorem prepared_quiet {host : HostOutput μ ε} {v : Session lim}
    (ok : beforeServe s rt host = .ok v) : Went s.session v [] := by
  have told : Went s.session (s.session.report host.pointer) [] := .act (.report _) rfl
  simp only [beforeServe,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | (cases ok; exact told)
    | (cases ok; exact (told.quiet (.act (.enqueue ..) ‹_›)))
    | (cases ok; exact (told.quiet (controlled_went ‹_›)))
    | (cases ok; exact (told.quiet ((controlled_went ‹_›).quiet (.act (.enqueue ..) ‹_›))))

/-- A turn cannot offer a new sink except through the session's
descriptor decoder. Its input FIFO reaches service without alteration. -/
def TransferStep (v : Session lim) (d : Option (Ancillary lim))
    (reader : Option (Transfer.Reader μ lim)) (waiting : Transfer.Waiting μ lim)
    (t : State σ μ ε ρ lim) (out : Output μ ε) : Prop :=
  (∀ payload, t.descriptor = some (.sink payload) → d = some (.sink payload) ∨
    ∃ source, v.clipboard.source = some source ∧ source.payload = payload) ∧
  ((t.reader = reader ∧ t.waiting = waiting ∧ out.outputs = #[] ∧ Survives v t.session) ∨
  ∃ staged rt host u, staged.reader = reader ∧ staged.waiting = waiting ∧
    Served staged rt host u t out ∧ Survives v u)


/-- Stronger transfer projection carrying the grant into the service
accumulator. An operation that reveals a new descriptor is quiet and
therefore cannot replace the approval while selecting its payload. -/
def GrantStep (grant : Option Transfer.Grant) (v : Session lim) (d : Option (Ancillary lim))
    (reader : Option (Transfer.Reader μ lim)) (waiting : Transfer.Waiting μ lim)
    (t : State σ μ ε ρ lim) (out : Output μ ε) : Prop :=
  (∀ payload, t.descriptor = some (.sink payload) → d = some (.sink payload) ∨
    ∃ source, v.clipboard.source = some source ∧ source.payload = payload) ∧
  ((t.reader = reader ∧ t.waiting = waiting ∧ out.outputs = #[] ∧
    Copied v t.session [] ∧ t.copyGrant = grant ∧ t.claims = []) ∨
  ∃ staged rt host u, staged.reader = reader ∧ staged.waiting = waiting ∧
    Served staged rt host u t out ∧ Copied v u [] ∧ staged.copyGrant = grant ∧ t.descriptor = d)

private theorem GrantStep.pre {v w : Session lim} {grant d reader waiting}
    (h : GrantStep grant w d reader waiting t out) (prev : Went v w []) :
    GrantStep grant v d reader waiting t out := by
  refine ⟨fun p has => (h.1 p has).imp_right ?_,?_⟩
  · rintro ⟨source,current,eq⟩
    exact ⟨_,Went.source prev _ current,eq⟩
  · rcases h.2 with ⟨r,q,e,same,g⟩ | ⟨stage,next,host,u,r,q,ok,same,g,desc⟩
    · exact .inl ⟨r,q,e,Went.copied prev same,g⟩
    · exact .inr ⟨stage,next,host,u,r,q,ok,Went.copied prev same,g,desc⟩

private theorem GrantStep.cleared {v : Session lim} {grant d reader waiting}
    (h : GrantStep grant v.clear d reader waiting t out) : GrantStep grant v d reader waiting t out :=
  h.pre (.act .clear rfl)

/-- Project to the existing reader and source interface after accounting
for any descriptor that the operation consumed. -/
theorem GrantStep.transfer {v : Session lim} {grant reader waiting d}
    (h : GrantStep grant v none reader waiting t out) : TransferStep v d reader waiting t out := by
  refine ⟨fun p has => (h.1 p has).imp_left (fun no => by contradiction),?_⟩
  rcases h.2 with ⟨r,q,e,same,_⟩ | ⟨stage,next,host,u,r,q,ok,same,_⟩
  · exact .inl ⟨r,q,e,copied_quiet same⟩
  · exact .inr ⟨stage,next,host,u,r,q,ok,copied_quiet same⟩
/-- Projection preserving the original slot interface. -/
theorem TransferStep.slots {v : Session lim} {reader waiting d}
    (h : TransferStep v d reader waiting t out) : Flow reader waiting t out := by
  rcases h.2 with ⟨r,q,e,_⟩ | ⟨stage,next,host,u,r,q,ok,_⟩
  · exact .inl ⟨r,q,e⟩
  · exact .inr ⟨stage,next,host,u,r,q,ok⟩

private theorem commit_transfer {pair : Runtime.State σ μ lim × HostOutput μ ε}
    (ok : commit s pair = .ok (t,out)) : GrantStep s.copyGrant s.session s.descriptor s.reader s.waiting t out := by
  obtain ⟨next,host⟩ := pair
  replace ok := (commit_settle ok).2
  rw [settle_split] at ok
  simp only [bind,Except.bind] at ok
  split at ok <;> try contradiction
  have desc : t.descriptor = s.descriptor := by
    obtain ⟨_,rfl,_⟩ := yield_exact ok
    rfl
  exact ⟨fun _ has => .inl (desc.symm.trans has),
    .inr ⟨s,_,_,_,rfl,rfl,⟨by assumption,ok⟩,(prepared_quiet (by assumption)).copied .refl,rfl,desc⟩⟩

private theorem idle_transfer (ok : yieldTurn s = .ok (t,out)) :
    GrantStep s.copyGrant s.session s.descriptor s.reader s.waiting t out := by
  have same := (yieldTurn_copied ok).1
  obtain ⟨_,rfl,outputs⟩ := yield_exact ok
  exact ⟨fun _ has => .inl has,.inl ⟨rfl,rfl,outputs,same,rfl,rfl⟩⟩


private theorem resize_transfer
    (ok : resize s = .ok (t,out)) : GrantStep s.copyGrant s.session s.descriptor s.reader s.waiting t out := by
  simp only [resize,bind,Except.bind] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | (have h := commit_transfer ok; exact h)
    | (have h := idle_transfer ok; exact h)

private theorem deliver_transfer
    (ok : deliver s = .ok (t,out)) : GrantStep s.copyGrant s.session s.descriptor s.reader s.waiting t out := by
  simp only [deliver,bind,Except.bind] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | (have h := commit_transfer ok; exact h)

private theorem receive_transfer {f : Wire.Frame} {b : Option ByteArray}
    (ok : receive s f b = .ok (t,out)) : GrantStep s.copyGrant s.session s.descriptor s.reader s.waiting t out := by
  simp only [receive,bind,Except.bind] at ok
  split at ok <;> try contradiction
  rename_i u got
  have first : Went s.session u [] := .act (.frame ..) got
  refine GrantStep.pre ?_ first
  repeat' split at ok
  all_goals first
    | contradiction
    | (have h := idle_transfer ok; exact h)
    | (have h := resize_transfer ok; exact h)
    | (have h := deliver_transfer ok; exact h)

private theorem inspect_transfer
    (ok : inspect s = .ok (t,out)) : GrantStep s.copyGrant s.session s.descriptor s.reader s.waiting t out := by
  simp only [inspect,bind,Except.bind] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | (have h := idle_transfer ok; exact h)
    | (have h := deliver_transfer ok; exact h)
    | (have h := receive_transfer ok; exact h)
    | (have same := (yieldTurn_copied ok).1
       obtain ⟨_,rfl,outputs⟩ := yield_exact ok
       refine ⟨?_,.inl ⟨rfl,rfl,outputs,same,rfl,rfl⟩⟩
       intro payload sink
       change some _ = some (Ancillary.sink payload) at sink
       cases sink
       obtain ⟨_,live,eq,_⟩ := Session.sink_source ‹_›
       exact .inr ⟨_,live,eq⟩)

private theorem proceed_transfer {input : HostInput μ ρ}
    (ok : proceed s input = .ok (t,out)) : GrantStep s.copyGrant s.session s.descriptor s.reader s.waiting t out := by
  simp only [proceed,bind,Except.bind] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | (have h := commit_transfer ok; exact h)
    | (have h := deliver_transfer ok; exact h)
    | (have h := inspect_transfer ok; exact h)

private theorem accept_transfer {input : HostInput μ ρ}
    (ok : accept s input = .ok (t,out)) : GrantStep s.copyGrant s.session s.descriptor s.reader s.waiting t out := by
  simp only [accept,bind,Except.bind] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | (have h := idle_transfer ok; exact h)
    | (have h := commit_transfer ok; exact h)
    | (have h := inspect_transfer ok; exact h)

private theorem lose_transfer {input : HostInput μ ρ}
    (ok : lose s input = .ok (t,out)) : GrantStep s.copyGrant s.session none s.reader s.waiting t out := by
  simp only [lose] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | (have h := idle_transfer ok; first | exact h | exact h.cleared)
    | (have h := commit_transfer ok; first | exact h | exact h.cleared)

/-- The keymap operation preserves slots up to service. -/
theorem keymap_grant {bytes : ByteArray}
    (ok : keymap s bytes = .ok (t,out)) : GrantStep s.copyGrant s.session none s.reader s.waiting t out := by
  simp only [keymap,bind,Except.bind] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | (have h := receive_transfer ok; first | exact h | exact h.cleared)

/-- The served operation preserves slots up to service. -/
theorem served_grant
    (ok : served s = .ok (t,out)) : GrantStep s.copyGrant s.session none s.reader s.waiting t out := by
  simp only [served] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | (have h := receive_transfer ok; first | exact h | exact h.cleared)

/-- Ending a source that was never selected preserves slots up to service. -/
theorem denied_grant {source : Registry.Handle "wl_data_source"}
    (ok : denied s source = .ok (t,out)) :
    GrantStep s.copyGrant s.session none s.reader s.waiting t out := by
  unfold denied at ok
  split at ok <;> try contradiction
  rename_i settled
  have d : s.descriptor = none := by
    simp [State.settled] at settled
    simp [State.descriptor,settled]
  rw [← d]
  dsimp only at ok
  split at ok
  · have h := receive_transfer ok; first | exact h | exact h.cleared
  · have h := idle_transfer ok; first | exact h | exact h.cleared

/-- The repeated operation preserves slots up to service. -/
theorem repeated_grant {now : Instant}
    (ok : repeated s now = .ok (t,out)) : GrantStep s.copyGrant s.session none s.reader s.waiting t out := by
  simp only [repeated,bind,Except.bind] at ok
  have same {v : Session lim} (got : s.session.clear.again now = .ok v) :
      Went s.session v [] := (Went.act .clear rfl).quiet (.act (s := s.session.clear) (.again now) got)
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i settled
  have d : s.descriptor = none := by
    simp [State.settled] at settled
    simp [State.descriptor,settled.1.2]
  rw [← d]
  repeat' split at ok
  all_goals first
    | contradiction
    | (have h := idle_transfer ok; first | exact h | exact h.cleared)
    | (have h := idle_transfer ok; exact h.pre (same ‹_›))
    | (have h := commit_transfer ok; exact h.pre (same ‹_›))

/-- A normal display or pump step preserves slots up to service. -/
theorem step_grant {input : HostInput μ ρ}
    (ok : step s input = .ok (t,out)) : GrantStep s.copyGrant s.session none s.reader s.waiting t out := by
  unfold step at ok
  split at ok <;> try contradiction
  dsimp only at ok
  split at ok
  · split at ok <;> try contradiction
    have h := lose_transfer ok
    first | exact h | exact h.cleared
  · rename_i empty
    have d : s.descriptor = none := by
      change ¬ s.held.isSome = true at empty
      simp [State.descriptor,Option.not_isSome_iff_eq_none.mp empty]
    rw [← d]
    split at ok
    · have h := proceed_transfer ok
      first | exact h | exact h.cleared
    · have h := accept_transfer ok
      cases input with
      | clock now => exact (h.pre (.act (s := s.session.clear) (.clock now) rfl)).cleared
      | _ => exact h.cleared

/-- Source and reader projection of the keymap operation. -/
theorem keymap_transfer {bytes : ByteArray}
    (ok : keymap s bytes = .ok (t,out)) : TransferStep s.session s.descriptor s.reader s.waiting t out :=
  (keymap_grant ok).transfer

/-- Source and reader projection of the served operation. -/
theorem served_transfer
    (ok : served s = .ok (t,out)) : TransferStep s.session s.descriptor s.reader s.waiting t out :=
  (served_grant ok).transfer

/-- Source and reader projection of ending a source that was never selected. -/
theorem denied_transfer {source : Registry.Handle "wl_data_source"}
    (ok : denied s source = .ok (t,out)) : TransferStep s.session s.descriptor s.reader s.waiting t out :=
  (denied_grant ok).transfer

/-- Source and reader projection of the repeated operation. -/
theorem repeated_transfer {now : Instant}
    (ok : repeated s now = .ok (t,out)) : TransferStep s.session s.descriptor s.reader s.waiting t out :=
  (repeated_grant ok).transfer

/-- Source and reader projection of the step operation. -/
theorem step_transfer {input : HostInput μ ρ}
    (ok : step s input = .ok (t,out)) : TransferStep s.session s.descriptor s.reader s.waiting t out :=
  (step_grant ok).transfer

/-- The keymap operation preserves slots up to service. -/
theorem keymap_slots {bytes : ByteArray}
    (ok : keymap s bytes = .ok (t,out)) : Flow s.reader s.waiting t out := by
  exact (keymap_transfer ok).slots

/-- The served operation preserves slots up to service. -/
theorem served_slots
    (ok : served s = .ok (t,out)) : Flow s.reader s.waiting t out := by
  exact (served_transfer ok).slots

/-- The repeated operation preserves slots up to service. -/
theorem repeated_slots {now : Instant}
    (ok : repeated s now = .ok (t,out)) : Flow s.reader s.waiting t out := by
  exact (repeated_transfer ok).slots

/-- A normal display or pump step preserves slots up to service. -/
theorem step_slots {input : HostInput μ ρ}
    (ok : step s input = .ok (t,out)) : Flow s.reader s.waiting t out := by
  exact (step_transfer ok).slots

/-- Initialization supplies no reader or pending ticket. -/
theorem start_slots (ok : start p cfg mode epoch asks held = .ok (s,out)) :
    s.reader = none ∧ s.waiting = {} ∧ out.outputs = #[] := by
  simp only [start,bind,Except.bind] at ok
  repeat (split at ok <;> try contradiction)
  obtain ⟨_,rfl,reports⟩ := yield_exact ok
  exact ⟨rfl,rfl,reports⟩


/-- Drop just the completed reader before delivery or failure cleanup. -/
def released (s : State σ μ ε ρ lim) : State σ μ ε ρ lim :=
  {s with session := s.session.clear,refused := [],reader := none}

/-- A late answer cannot trigger a callback. A failed read or malformed
payload consumes the head, prefixes its refusal and progresses waiting
readers without running the application. A good payload goes to precisely
the open callback or field ticket before processing any new receipts. -/
theorem pasted_slots {result : Result ByteArray} (ok : pasted s result = .ok (t,out)) :
    (s.reader = none ∧ t.reader = none ∧ t.waiting = s.waiting ∧ out.outputs = #[] ∧
      t.runtime = s.runtime ∧ t.refused = []) ∨
    ∃ reader rt, s.reader = some reader ∧ s.runtime = some rt ∧
      ((∃ why, result.bind (Clipboard.decode lim) = .error why ∧
        let c := service (released s) rt s.session.clear []
        t.reader = c.reader ∧ t.waiting = c.waiting ∧ t.refused = reader.told why :: c.refused ∧
          out.outputs = #[] ∧ t.runtime = s.runtime) ∨
       ∃ bytes payload u, result = .ok bytes ∧ Clipboard.decode lim bytes = .ok payload ∧
        let pair := s.turn rt (reply reader payload)
        Served (released s) pair.1 pair.2 u t out) := by
  simp only [pasted,bind,Except.bind] at ok
  split at ok <;> try contradiction
  split at ok
  · rename_i reader has
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    rename_i rt runtime
    refine .inr ⟨reader,rt,has,runtime,?_⟩
    split at ok
    · rename_i payload read
      cases result with
      | error => cases read
      | ok bytes =>
        have stated : ∃ u,
            let pair := s.turn rt (reply reader payload)
            Served (released s) pair.1 pair.2 u t out := by
          change commit (released s) (s.turn rt (reply reader payload)) = _ at ok
          generalize s.turn rt (reply reader payload) = pair at ok ⊢
          obtain ⟨next,host⟩ := pair
          replace ok := (commit_settle ok).2
          rw [settle_split] at ok
          simp only [bind,Except.bind] at ok
          split at ok <;> try contradiction
          exact ⟨_,by assumption,ok⟩
        exact .inr ⟨bytes,payload,_,rfl,read,stated.choose_spec⟩
    · rename_i why failed
      obtain ⟨_,outputs,same,r,w,refused⟩ := yieldTurn_copied ok
      exact .inl ⟨why,failed,r,w,refused,outputs,same⟩
  · rename_i missing
    obtain ⟨_,rfl,outputs⟩ := yield_exact ok
    have empty : s.reader = none := by
      cases eq : s.reader with
      | none => rfl
      | some r => exact False.elim (missing r eq)
    exact .inl ⟨empty,empty,rfl,outputs,rfl,rfl⟩


/-- Discovery has no clipboard source and no descriptor awaiting service. -/
theorem start_empty (ok : start p cfg mode epoch asks held = .ok (s,out)) :
    s.session.clipboard.source = none ∧ s.descriptor = none := by
  simp only [start,bind,Except.bind] at ok
  repeat (split at ok <;> try contradiction)
  rename_i initial made
  have quiet : Survives initial s.session := copied_quiet (yieldTurn_copied ok).1
  obtain ⟨_,rfl,_⟩ := yield_exact ok
  refine ⟨Option.eq_none_iff_forall_ne_some.mpr ?_,rfl⟩
  intro source has
  have live := quiet _ has
  rw [(Session.start_desk made).2.1] at live
  contradiction

/-- A late reply with no reader can retain a held descriptor, but
cannot renew its grant. An actual callback requires a settled backend
and therefore cannot run while a descriptor is held. -/
theorem pasted_claims {result : Result ByteArray} (ok : pasted s result = .ok (t,out)) :
    t.descriptor = s.descriptor ∧
    ((out.outputs = #[] ∧ Copied s.session t.session [] ∧ t.copyGrant = s.copyGrant ∧
        t.claims = [] ∧ (s.reader = none ∨ t.descriptor = none)) ∨
      ∃ rt host u, Served (released s) rt host u t out ∧ Copied s.session u [] ∧ t.descriptor = none) := by
  have quiet (e : out.outputs = #[]) : Copied s.session t.session [] := by
    have h := (pasted_ends ok).1
    have empty : approvals t out = [] := by unfold approvals; split <;> simp [e]
    rw [empty] at h
    exact h
  have deliver {pair : Runtime.State σ μ lim × HostOutput μ ε}
      (committed : commit (released s) pair = .ok (t,out)) :
      t.descriptor = s.descriptor ∧ ∃ v, Served (released s) pair.1 pair.2 v t out ∧
        Copied s.session v [] := by
    obtain ⟨next,host⟩ := pair
    replace committed := (commit_settle committed).2
    rw [settle_split] at committed
    simp only [bind,Except.bind] at committed
    split at committed <;> try contradiction
    rename_i v before
    have desc : t.descriptor = s.descriptor := by
      obtain ⟨_,rfl,_⟩ := yield_exact committed
      rfl
    exact ⟨desc,v,⟨before,committed⟩,Went.copied (.act .clear rfl) (Went.copied (prepared_quiet (s := released s) before) .refl)⟩
  simp only [pasted,bind,Except.bind] at ok
  split at ok <;> try contradiction
  split at ok
  · split at ok <;> try contradiction
    rename_i settled
    have empty : s.descriptor = none := by
      simp [State.settled] at settled
      simp [State.descriptor,settled.1.2]
    split at ok <;> try contradiction
    split at ok
    · obtain ⟨desc,v,served,same⟩ := deliver ok
      exact ⟨desc,.inr ⟨_,_,v,served,same,desc.trans empty⟩⟩
    · obtain ⟨_,same,e⟩ := yield_exact ok
      exact ⟨by rw [same]; rfl,.inl ⟨e,quiet e,by rw [same],by rw [same]; rfl,.inr (by rw [same]; exact empty)⟩⟩
  · rename_i noReader
    obtain ⟨_,same,e⟩ := yield_exact ok
    exact ⟨by rw [same]; rfl,.inl ⟨e,quiet e,by rw [same],by rw [same]; rfl,
      .inl (Option.eq_none_iff_forall_ne_some.mpr noReader)⟩⟩

/-- Preserve the grant and reader interface separately from display markers. -/
theorem pasted_grant {result : Result ByteArray} (ok : pasted s result = .ok (t,out)) :
    t.descriptor = s.descriptor ∧
    ((out.outputs = #[] ∧ Survives s.session t.session ∧ t.copyGrant = s.copyGrant ∧
        (s.reader = none ∨ t.descriptor = none)) ∨
      ∃ rt host u, Served (released s) rt host u t out ∧ Survives s.session u ∧ t.descriptor = none) := by
  obtain ⟨d,h⟩ := pasted_claims ok
  exact ⟨d,h.imp (fun ⟨e,v,g,_,r⟩ => ⟨e,copied_quiet v,g,r⟩)
    fun ⟨rt,host,u,ok,v,e⟩ => ⟨rt,host,u,ok,copied_quiet v,e⟩⟩

/-- A reply cannot manufacture a descriptor. On delivery, source
preservation holds up to the callback's own service fold. -/
theorem pasted_transfer {result : Result ByteArray} (ok : pasted s result = .ok (t,out)) :
    t.descriptor = s.descriptor ∧
    ((out.outputs = #[] ∧ Survives s.session t.session) ∨
      ∃ rt host u, Served (released s) rt host u t out ∧ Survives s.session u) := by
  obtain ⟨desc,quiet | served⟩ := pasted_grant ok
  · exact ⟨desc,.inl ⟨quiet.1,quiet.2.1⟩⟩
  · obtain ⟨rt,host,u,report,same,_⟩ := served
    exact ⟨desc,.inr ⟨rt,host,u,report,same⟩⟩

/-- Stored approval after an actual service prefix. This follows the
last successful session update, even for repeated identical text. -/
def serviceGrant (s : State σ μ ε ρ lim) (rt : Runtime.State σ μ lim) (u : Session lim)
    (records : List (Commands.Receipt μ ε)) := (serve s rt records u).grant

/-- Commit and presentation rollback install the grant from the same service. -/
theorem Served.grant {host : HostOutput μ ε} {u : Session lim}
    (ok : Served s rt host u t out) : t.copyGrant = serviceGrant s rt u host.records := by
  obtain ⟨_,rfl,_⟩ := yield_exact ok.2
  rfl

/-- An unavailable service fails closed. -/
theorem serviceGrant_disabled (off : ¬ Available s rt) (u : Session lim)
    (rs : List (Commands.Receipt μ ε)) : serviceGrant s rt u rs = none := by
  simp only [serviceGrant,serve]
  split
  · rfl
  split
  · rfl
  rename_i enabled active
  exact absurd (by simpa [Available,and_assoc] using And.intro enabled active) off

/-- Read startup before the first command cannot replace an approval. -/
theorem serviceGrant_start (live : Available s rt) (u : Session lim) :
    serviceGrant s rt u [] = s.copyGrant := by
  obtain ⟨enabled,connected,open_,active⟩ := live
  simp only [serviceGrant,serve,enabled,connected,open_,active,Bool.not_true,Bool.false_or,
    Bool.false_eq_true,↓reduceIte,List.foldl_nil]
  let c : Clips μ lim := {session := u,reader := s.reader,waiting := s.waiting,grant := s.copyGrant}
  exact congrArg Clips.grant (start_grant c c.grant c.claims)

private theorem take_grant (ledger : Activation.State) (c : Clips μ lim)
    (r : Commands.Receipt μ ε) :
    (c.take ledger r).grant =
      if ((view c).sent ledger r).isSome then receiptGrant lim ledger r else c.grant := by
  have unchanged (reader : Transfer.Reader μ lim) : (c.ask reader).grant = c.grant := by
    have same := congrArg Clips.grant (ask_grant c reader c.grant c.claims)
    exact same
  simp only [Clips.take,Service.sent,attempt,view,bind,Option.bind]
  split <;> rename_i req <;> simp only [req]
  · rfl
  · simp only [Clips.copy,Session.copyLocated_answer]; split <;> rename_i copied <;> rw [copied] <;> rfl
  · apply unchanged
  · apply unchanged
  · rfl

/-- Only a successful copy replaces the previous grant. In particular
a later refused copy does not refresh an older source. -/
theorem serviceGrant_snoc (live : Available s rt) (u : Session lim)
    (rs : List (Commands.Receipt μ ε)) (r : Commands.Receipt μ ε) :
    let ledger := rt.host.route.activation.tick lim rt.host.clock.now
    serviceGrant s rt u (rs ++ [r]) =
      if ((service s rt u rs).sent ledger r).isSome then receiptGrant lim ledger r
      else serviceGrant s rt u rs := by
  obtain ⟨enabled,connected,open_,active⟩ := live
  simp only [serviceGrant,service,serve,enabled,connected,open_,active,Bool.not_true,Bool.false_or,
    Bool.false_eq_true,↓reduceIte,List.foldl_append,List.foldl_cons,List.foldl_nil]
  exact take_grant ..

/-! ## Incoming pipe installation -/

/-- The input head is still installed or retired without new pipe work,
or an empty slot became occupied by one successful protocol read.
The witness includes its actual display position before appending. -/
def Pipes (prior : Option (Transfer.Reader μ lim)) (offsets : List Nat)
    (head : Option (Transfer.Reader μ lim)) : Prop :=
  (offsets = [] ∧ (head = prior ∨ head = none)) ∨
  (prior = none ∧ ∃ reader, ∃ (v w : Session lim), head = some reader ∧ v.receives = [] ∧
    v.read = .ok (.done w) ∧ offsets = [v.display.size])

/-- During the live fold an active reader cannot disappear. Retirement
is possible only at the initial disabled or stopped service branch. -/
private def InFold (prior : Option (Transfer.Reader μ lim)) (c : Clips μ lim) : Prop :=
  (c.session.receives = [] ∧ c.reader = prior) ∨
  (prior = none ∧ ∃ reader, ∃ (v w : Session lim), c.reader = some reader ∧ v.receives = [] ∧
    v.read = .ok (.done w) ∧ c.session.receives = [v.display.size])

private theorem InFold.start {prior : Option (Transfer.Reader μ lim)} {c : Clips μ lim}
    (h : InFold prior c) : InFold prior c.start := by
  cases active : c.reader with
  | some reader => simpa [Clips.start,active] using h
  | none =>
    rcases h with ⟨empty,eq⟩ | ⟨_,_,_,_,open_,_⟩
    · have started := start_exact c
      have missing : prior = none := eq.symm.trans active
      simp only [Started,view,active] at started
      cases waiting : c.waiting.readers with
      | nil =>
        rw [waiting] at started
        simp at started
        exact .inl ⟨by rw [started.1,empty],started.2.1.trans missing.symm⟩
      | cons reader rest =>
        rw [waiting] at started
        cases got : c.session.read with
        | ok answer =>
          cases answer with
          | refused =>
            simp [got] at started
            exact .inl ⟨by rw [started.1,empty],started.2.1.trans missing.symm⟩
          | done v =>
            simp [got] at started
            exact .inr ⟨missing,reader,_,v,started.2.1,empty,got,by
              rw [started.1,Session.read_receives got,empty,List.nil_append]⟩
        | error =>
          simp [got] at started
          exact .inl ⟨by rw [started.1,empty],started.2.1.trans missing.symm⟩
    · rw [active] at open_
      contradiction

private theorem InFold.ask {prior : Option (Transfer.Reader μ lim)} {c : Clips μ lim}
    (h : InFold prior c) (reader : Transfer.Reader μ lim) : InFold prior (c.ask reader) := by
  unfold Clips.ask
  split
  · exact InFold.start h
  · exact h

private theorem InFold.take {prior : Option (Transfer.Reader μ lim)} {c : Clips μ lim}
    (h : InFold prior c) (ledger : Activation.State) (r : Commands.Receipt μ ε) :
    InFold prior (Clips.take ledger c r) := by
  unfold Clips.take
  split
  all_goals first
    | exact h
    | exact h.ask _
    | (simp only [Clips.copy,Session.copyLocated_answer]
       split
       · rename_i v ok
         simpa only [InFold,Session.copy_receives ok] using h
       · exact h
       · exact h)

/-- Each service fold, including an empty fold that progresses a waiting
reader after a bad reply, requests at most one new clipboard pipe. -/
theorem service_receives {u : Session lim} (empty : u.receives = [])
    (s : State σ μ ε ρ lim) (rt : Runtime.State σ μ lim) (records : List (Commands.Receipt μ ε)) :
    let c := service s rt u records
    Pipes s.reader c.session.receives c.reader := by
  unfold service serve
  split
  · exact .inl ⟨empty,.inr rfl⟩
  split
  · exact .inl ⟨empty,.inr rfl⟩
  have fold (c : Clips μ lim) (valid : InFold s.reader c) :
      InFold s.reader (records.foldl (Clips.take (rt.host.route.activation.tick lim rt.host.clock.now)) c) := by
    induction records generalizing c with
    | nil => exact valid
    | cons x xs ih => exact ih _ (valid.take _ x)
  have h := fold (Clips.start {session := u,reader := s.reader,waiting := s.waiting,grant := s.copyGrant})
    (InFold.start (.inl ⟨empty,rfl⟩))
  exact h.imp_left fun same => ⟨same.1,.inl same.2⟩


private theorem controlled_receives {action : μ → Option WindowControls.Action} {v w : Session lim}
    {msgs : List μ} (ok : controlled action v msgs = .ok w) : w.receives = v.receives := by
  unfold controlled at ok
  induction msgs generalizing v with
  | nil => cases ok; rfl
  | cons m ms ih =>
    simp only [List.foldlM_cons,bind,Except.bind] at ok
    split at ok <;> try contradiction
    rename_i u asked
    rw [ih ok]
    split at asked
    all_goals first | exact Session.control_receives asked | (cases asked; rfl)

private theorem prepared_receives {host : HostOutput μ ε} {v : Session lim}
    (ok : beforeServe s rt host = .ok v) : v.receives = s.session.receives := by
  simp only [beforeServe,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | (cases ok; rfl)
    | (cases ok; rw [Session.enqueue_receives ‹_›]; rfl)
    | (cases ok; rw [controlled_receives ‹_›]; rfl)
    | (cases ok; rw [Session.enqueue_receives ‹_›,controlled_receives ‹_›]; rfl)

private theorem yield_receives {outputs : Array (HostOutput μ ε)}
    (ok : yieldTurn s outputs = .ok (t,out)) :
    t.session.receives = if s.disconnected then [] else s.session.receives := by
  simp only [yieldTurn,bind,Except.bind,pure,Except.pure] at ok
  split at ok
  · rename_i gone
    cases ok
    simp [gone,Session.clear_receives]
  rename_i live
  rw [ite_eq_right live]
  split at ok
  · split at ok <;> try contradiction
    cases ok
    exact Session.finish_receives ‹_›
  split at ok
  · split at ok <;> try contradiction
    split at ok <;> try contradiction
    cases ok
    exact (Session.showPointer_receives ‹_›).trans (Session.flush_receives ‹_›)
  · split at ok <;> try contradiction
    cases ok
    exact Session.flush_receives ‹_›


private theorem yield_pipes {outputs : Array (HostOutput μ ε)}
    {prior : Option (Transfer.Reader μ lim)}
    (ok : yieldTurn s outputs = .ok (t,out))
    (before : Pipes prior s.session.receives s.reader)
    (gone : s.disconnected = true → s.reader = prior ∨ s.reader = none) :
    Pipes prior t.session.receives t.reader := by
  rw [yield_receives ok,(yieldTurn_copied ok).2.2.2.1]
  split
  · exact .inl ⟨rfl,gone (by assumption)⟩
  · exact before

private theorem service_gone {u : Session lim} {records : List (Commands.Receipt μ ε)}
    (gone : s.disconnected = true) : (service s rt u records).reader = none := by
  cases enabled : s.cfg.clipboard with
  | false => rw [service_disabled enabled]
  | true =>
    have stop : stopped s rt = true := by simp [stopped,gone]
    rw [service_retired enabled stop]

private theorem commit_pipes {pair : Runtime.State σ μ lim × HostOutput μ ε}
    (ok : commit s pair = .ok (t,out)) (empty : s.session.receives = []) :
    Pipes s.reader t.session.receives t.reader := by
  obtain ⟨next,host⟩ := pair
  replace ok := (commit_settle ok).2
  rw [settle_split] at ok
  simp only [bind,Except.bind] at ok
  split at ok <;> try contradiction
  rename_i u before
  exact yield_pipes ok (service_receives ((prepared_receives before).trans empty) s next host.records)
    fun gone => .inr (service_gone (s := s) (rt := next) (u := u) (records := host.records) gone)

private theorem idle_pipes (ok : yieldTurn s = .ok (t,out)) (empty : s.session.receives = []) :
    Pipes s.reader t.session.receives t.reader :=
  yield_pipes ok (.inl ⟨empty,.inl rfl⟩) fun _ => .inl rfl

/-- Registry discovery never installs a clipboard pipe. -/
theorem start_receives (ok : start p cfg mode epoch asks held = .ok (s,out)) :
    s.session.receives = [] := by
  simp only [start,bind,Except.bind] at ok
  repeat (split at ok <;> try contradiction)
  rename_i initial made
  rw [yield_receives ok]
  exact Session.start_receives made


private theorem resize_pipes
    (ok : resize s = .ok (t,out)) (empty : s.session.receives = []) :
    Pipes s.reader t.session.receives t.reader := by
  simp only [resize,bind,Except.bind] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | (have h := commit_pipes ok empty; exact h)
    | (have h := idle_pipes ok empty; exact h)

private theorem deliver_pipes
    (ok : deliver s = .ok (t,out)) (empty : s.session.receives = []) :
    Pipes s.reader t.session.receives t.reader := by
  simp only [deliver,bind,Except.bind] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | (have h := commit_pipes ok empty; exact h)

private theorem receive_pipes {f : Wire.Frame} {b : Option ByteArray}
    (ok : receive s f b = .ok (t,out)) (empty : s.session.receives = []) :
    Pipes s.reader t.session.receives t.reader := by
  simp only [receive,bind,Except.bind] at ok
  split at ok <;> try contradiction
  rename_i u got
  have empty := (Session.receive_receives got).trans empty
  repeat' split at ok
  all_goals first
    | contradiction
    | (have h := idle_pipes ok empty; exact h)
    | (have h := resize_pipes ok empty; exact h)
    | (have h := deliver_pipes ok empty; exact h)

private theorem inspect_pipes
    (ok : inspect s = .ok (t,out)) (empty : s.session.receives = []) :
    Pipes s.reader t.session.receives t.reader := by
  simp only [inspect,bind,Except.bind] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | (have h := idle_pipes ok empty; exact h)
    | (have h := deliver_pipes ok empty; exact h)
    | (have h := receive_pipes ok empty; exact h)

private theorem proceed_pipes {input : HostInput μ ρ}
    (ok : proceed s input = .ok (t,out)) (empty : s.session.receives = []) :
    Pipes s.reader t.session.receives t.reader := by
  simp only [proceed,bind,Except.bind] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | (have h := commit_pipes ok empty; exact h)
    | (have h := deliver_pipes ok empty; exact h)
    | (have h := inspect_pipes ok empty; exact h)

private theorem accept_pipes {input : HostInput μ ρ}
    (ok : accept s input = .ok (t,out)) (empty : s.session.receives = []) :
    Pipes s.reader t.session.receives t.reader := by
  simp only [accept,bind,Except.bind] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | (have h := idle_pipes ok empty; exact h)
    | (have h := commit_pipes ok empty; exact h)
    | (have h := inspect_pipes ok empty; exact h)

private theorem lose_pipes {input : HostInput μ ρ}
    (ok : lose s input = .ok (t,out)) (empty : s.session.receives = []) :
    Pipes s.reader t.session.receives t.reader := by
  simp only [lose] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | (have h := idle_pipes ok empty; exact h)
    | (have h := commit_pipes ok empty; exact h)

/-- A keymap completes the saved frame in a fresh display buffer. -/
theorem keymap_pipes {bytes : ByteArray} (ok : keymap s bytes = .ok (t,out)) :
    Pipes s.reader t.session.receives t.reader := by
  simp only [keymap,bind,Except.bind] at ok
  repeat (split at ok <;> try contradiction)
  have h := receive_pipes ok rfl
  exact h

/-- After a descriptor is serviced, its frame obeys the same pipe rule. -/
theorem served_pipes (ok : served s = .ok (t,out)) :
    Pipes s.reader t.session.receives t.reader := by
  simp only [served] at ok
  repeat (split at ok <;> try contradiction)
  all_goals have h := receive_pipes ok rfl; exact h

/-- Ending a source that was never selected obeys the same pipe rule. -/
theorem denied_pipes {source : Registry.Handle "wl_data_source"} (ok : denied s source = .ok (t,out)) :
    Pipes s.reader t.session.receives t.reader := by
  unfold denied at ok
  split at ok <;> try contradiction
  dsimp only at ok
  split at ok
  · have h := receive_pipes ok rfl; exact h
  · have h := idle_pipes ok rfl; exact h

/-- A repeat can cause new receipts but cannot restart the current read. -/
theorem repeated_pipes {now : Instant} (ok : repeated s now = .ok (t,out)) :
    Pipes s.reader t.session.receives t.reader := by
  simp only [repeated,bind,Except.bind] at ok
  have empty {u : Session lim} (got : s.session.clear.again now = .ok u) :
      u.receives = [] := (Session.again_receives got).trans rfl
  repeat' split at ok
  all_goals first
    | contradiction
    | (have h := idle_pipes ok rfl; exact h)
    | (have h := idle_pipes ok (empty ‹_›); exact h)
    | (have h := commit_pipes ok (empty ‹_›); exact h)

/-- No display, continuation, disconnect or direct input can replace an
active reader with another pipe. -/
theorem step_pipes {input : HostInput μ ρ} (ok : step s input = .ok (t,out)) :
    Pipes s.reader t.session.receives t.reader := by
  unfold step at ok
  split at ok <;> try contradiction
  dsimp only at ok
  split at ok
  · split at ok <;> try contradiction
    have h := lose_pipes ok rfl
    exact h
  · split at ok
    · have h := proceed_pipes ok rfl
      exact h
    · have h := accept_pipes ok
      cases input <;> exact h rfl

/-- A reply releases the previous reader before a new pipe can start,
including progression of the waiting queue after a refusal or bad bytes.
An unsolicited reply with no open reader emits no receive operation. -/
theorem pasted_pipes {result : Result ByteArray} (ok : pasted s result = .ok (t,out)) :
    Pipes none t.session.receives t.reader ∧
    (s.reader = none → t.reader = none ∧ t.session.receives = []) := by
  simp only [pasted,bind,Except.bind] at ok
  split at ok <;> try contradiction
  split at ok
  · rename_i reader has
    refine ⟨?_,by rw [has]; nofun⟩
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    rename_i rt runtime
    split at ok
    · have h := commit_pipes ok rfl
      exact h
    · exact yield_pipes ok (service_receives (Session.clear_receives s.session) (released s) rt [])
        fun gone => .inr (service_gone (s := released s) (rt := rt) (u := s.session.clear)
          (records := []) gone)
  · rename_i missing
    have noReader := Option.eq_none_iff_forall_ne_some.mpr missing
    have same := yield_receives ok
    have r := (yieldTurn_copied ok).2.2.2.1
    have empty : t.session.receives = [] := by rw [same]; split <;> rfl
    exact ⟨.inl ⟨empty,.inr (r.trans noReader)⟩,fun _ => ⟨r.trans noReader,empty⟩⟩


/-! ## Selection markers on the committed display -/

/-- Mark a successful selection request even when its grant is missing.
The marker is independent of later replacements of the source text. -/
def Service.claim (ledger : Activation.State) (c : Service μ lim) (r : Commands.Receipt μ ε) :
    Option SelectionClaim := do
  let payload ← c.sent ledger r
  let frame ← (c.session.copyLocated payload).2
  return ⟨frame,receiptGrant lim ledger r⟩

/-- The actual accumulator on a prefix of this one report, newest first. -/
def serviceClaims (s : State σ μ ε ρ lim) (rt : Runtime.State σ μ lim) (u : Session lim)
    (rs : List (Commands.Receipt μ ε)) := (serve s rt rs u).claims

/-- Commit installs exactly this batch's claims. -/
theorem Served.claims {host : HostOutput μ ε} {u : Session lim}
    (ok : Served s rt host u t out) : t.claims = serviceClaims s rt u host.records := by
  obtain ⟨_,rfl,_⟩ := yield_exact ok.2
  rfl

theorem serviceClaims_disabled (off : ¬ Available s rt) (u : Session lim)
    (rs : List (Commands.Receipt μ ε)) : serviceClaims s rt u rs = [] := by
  simp only [serviceClaims,serve]
  split
  · rfl
  split
  · rfl
  rename_i enabled active
  exact absurd (by simpa [Available,and_assoc] using And.intro enabled active) off

theorem serviceClaims_start (live : Available s rt) (u : Session lim) :
    serviceClaims s rt u [] = [] := by
  obtain ⟨enabled,connected,open_,active⟩ := live
  simp only [serviceClaims,serve,enabled,connected,open_,active,Bool.not_true,Bool.false_or,
    Bool.false_eq_true,↓reduceIte,List.foldl_nil]
  let c : Clips μ lim := {session := u,reader := s.reader,waiting := s.waiting,grant := s.copyGrant}
  exact congrArg Clips.claims (start_grant c c.grant [])

private theorem take_claims (ledger : Activation.State) (c : Clips μ lim)
    (r : Commands.Receipt μ ε) :
    (c.take ledger r).claims = ((view c).claim ledger r).toList ++ c.claims := by
  have unchanged (reader : Transfer.Reader μ lim) : (c.ask reader).claims = c.claims := by
    have same := congrArg Clips.claims (ask_grant c reader c.grant c.claims)
    exact same
  simp only [Clips.take,Service.claim,Service.sent,attempt,view,bind,Option.bind]
  split <;> rename_i req <;> simp only [req]
  · rfl
  · rename_i payload
    simp only [Clips.copy,Session.copyLocated_answer]
    split <;> rename_i copied <;> rw [copied] <;> try rfl
    simp only
    cases (c.session.copyLocated payload).2 <;> rfl
  · apply unchanged
  · apply unchanged
  · rfl

/-- Position-sensitive update through all decisions, including refused
operations and replacing the payload without another display request. -/
theorem serviceClaims_snoc (live : Available s rt) (u : Session lim)
    (rs : List (Commands.Receipt μ ε)) (r : Commands.Receipt μ ε) :
    let ledger := rt.host.route.activation.tick lim rt.host.clock.now
    serviceClaims s rt u (rs ++ [r]) =
      ((service s rt u rs).claim ledger r).toList ++ serviceClaims s rt u rs := by
  obtain ⟨enabled,connected,open_,active⟩ := live
  simp only [serviceClaims,service,serve,enabled,connected,open_,active,Bool.not_true,Bool.false_or,
    Bool.false_eq_true,↓reduceIte,List.foldl_append,List.foldl_cons,List.foldl_nil]
  exact take_claims ..

private theorem byLast {α : Type} {motive : List α → Prop} (xs : List α)
    (nil : motive []) (append_singleton : ∀ rs x, motive rs → motive (rs ++ [x])) : motive xs := by
  rw [← List.reverse_reverse xs]
  generalize xs.reverse = rest
  induction rest with
  | nil => exact nil
  | cons x rs ih =>
    rw [List.reverse_cons]
    exact append_singleton _ _ ih

/-- Every marker and only a marker generated by service at a receipt
position is present. The entry state uses exactly the preceding receipts. -/
theorem serviceClaims_iff (live : Available s rt) (u : Session lim)
    (rs : List (Commands.Receipt μ ε)) (claim : SelectionClaim) :
    claim ∈ serviceClaims s rt u rs ↔ ∃ pre r post, rs = pre ++ r :: post ∧
      (service s rt u pre).claim (rt.host.route.activation.tick lim rt.host.clock.now) r =
        some claim := by
  induction rs using byLast with
  | nil => simp [serviceClaims_start live]
  | append_singleton rs last ih =>
    rw [serviceClaims_snoc live,List.mem_append,Option.mem_toList,ih]
    constructor
    · rintro (here | ⟨pre,r,post,rfl,found⟩)
      · exact ⟨rs,last,[],rfl,here⟩
      · exact ⟨pre,r,post ++ [last],by rw [List.append_assoc]; rfl,found⟩
    · rintro ⟨pre,r,post,eq,found⟩
      induction post using byLast with
      | nil =>
        obtain ⟨rfl,same⟩ := List.append_inj' eq (by simp)
        cases same
        exact .inl found
      | append_singleton post x _ =>
        rw [← List.cons_append,← List.append_assoc] at eq
        exact .inr ⟨pre,r,post,(List.append_inj' eq (by simp)).1,found⟩

/-- A turn retains at most one payload-free marker per actual report record. -/
theorem Served.claims_bound {host : HostOutput μ ε} {u : Session lim}
    (ok : Served s rt host u t out) : t.claims.length ≤ host.records.length := by
  rw [ok.claims]
  by_cases live : Available s rt
  · generalize host.records = rs
    induction rs using byLast with
    | nil => simp [serviceClaims_start live]
    | append_singleton rs last ih =>
      rw [serviceClaims_snoc live,List.length_append,List.length_append,List.length_singleton]
      have := Option.length_toList_le (o := (service s rt u rs).claim
        (rt.host.route.activation.tick lim rt.host.clock.now) last)
      omega
  · simp [serviceClaims_disabled live]

/-! ## The claimed frame in the bytes that leave the process -/

-- What the service of a report keeps true of its claims, receipt by receipt.
private structure Fine (c : Clips μ lim) : Prop where
  one : c.claims.length ≤ 1
  holds : c.claims ≠ [] → c.session.Holding
  whole : ∀ x ∈ c.claims, DataDevice.Separable lim x.frame c.session.display

private theorem Fine.moved {c d : Clips μ lim} (h : Fine c) (same : d.claims = c.claims)
    (move : d.session = c.session ∨ c.session.read = .ok (.done d.session)) : Fine d := by
  rcases move with eq | read
  · exact ⟨same ▸ h.one,by rw [same,eq]; exact h.holds,by rw [same,eq]; exact h.whole⟩
  · obtain ⟨more,eq⟩ := Session.read_grows read
    exact ⟨same ▸ h.one,fun some_ => (h.holds (same ▸ some_)).read read,fun x m => by
      rw [eq]; exact (h.whole x (same ▸ m)).append more⟩

private theorem begin_moves (c : Clips μ lim) (xs : List (Transfer.Reader μ lim)) (room : xs.length ≤ 16) :
    (c.begin xs room).claims = c.claims ∧ ((c.begin xs room).session = c.session ∨
      c.session.read = .ok (.done (c.begin xs room).session)) := by
  induction xs generalizing c with
  | nil => exact ⟨rfl,.inl rfl⟩
  | cons _ _ ih =>
    unfold Clips.begin
    split
    · rename_i read; exact ⟨rfl,.inr read⟩
    · exact ih (c.refuse _) _
    · exact ih (c.refuse _) _

private theorem Fine.start {c : Clips μ lim} (h : Fine c) : Fine c.start := by
  unfold Clips.start
  split
  · exact h
  · exact h.moved (begin_moves ..).1 (begin_moves ..).2

private theorem Fine.take {c : Clips μ lim} (h : Fine c) (ledger : Activation.State)
    (r : Commands.Receipt μ ε) : Fine (c.take ledger r) := by
  have ask (reader : Transfer.Reader μ lim) : Fine (c.ask reader) := by
    unfold Clips.ask
    split
    · rename_i waiting _
      exact Fine.start (c := {c with waiting}) ⟨h.one,h.holds,h.whole⟩
    · exact ⟨h.one,h.holds,h.whole⟩
  unfold Clips.take
  split
  · exact h
  · rename_i payload _
    simp only [Clips.copy,Session.copyLocated_answer]
    split
    · rename_i session done
      have grows := Session.copy_grows done
      obtain ⟨more,eq⟩ := grows
      have old : ∀ x ∈ c.claims, DataDevice.Separable lim x.frame session.display := fun x m => by
        rw [eq]; exact (h.whole x m).append more
      cases mark : (c.session.copyLocated payload).2 with
      | none => exact ⟨h.one,fun _ => Session.copy_holding done,old⟩
      | some frame =>
        have empty : c.claims = [] := by
          apply Classical.byContradiction
          intro some_
          rw [(h.holds some_).copy done] at mark
          cases mark
        refine ⟨by simp [empty],fun _ => Session.copy_holding done,fun x m => ?_⟩
        rcases List.mem_cons.mp m with rfl | m
        · exact Session.copyLocated_separable done mark
        · exact old x m
    · exact ⟨h.one,h.holds,h.whole⟩
    · exact ⟨h.one,h.holds,h.whole⟩
  · exact ask _
  · exact ask _
  · exact ⟨h.one,h.holds,h.whole⟩

private theorem serve_fine (s : State σ μ ε ρ lim) (rt : Runtime.State σ μ lim)
    (rs : List (Commands.Receipt μ ε)) (u : Session lim) : Fine (serve s rt rs u) := by
  have none_ {c : Clips μ lim} (empty : c.claims = []) : Fine c :=
    ⟨by simp [empty],by simp [empty],by simp [empty]⟩
  unfold serve
  split
  · exact none_ rfl
  split
  · exact none_ rfl
  have start : Fine (Clips.start {session := u,reader := s.reader,waiting := s.waiting,grant := s.copyGrant}) :=
    (none_ rfl).start
  revert start
  generalize Clips.start _ = c
  induction rs generalizing c with
  | nil => exact id
  | cons r rs ih => exact fun h => ih _ (h.take _ r)

/-- What is written after the service of a report only follows it, and the output is the display of the
session. -/
private theorem yield_grows {outputs : Array (HostOutput μ ε)} (live : s.disconnected = false)
    (ok : yieldTurn s outputs = .ok (t,out)) :
    out.display = t.session.display ∧ Session.Grows s.session t.session := by
  simp only [yieldTurn,bind,Except.bind,pure,Except.pure,live,Bool.false_eq_true,ite_false] at ok
  split at ok
  · split at ok <;> try contradiction
    cases ok
    exact ⟨rfl,Session.finish_grows ‹_›⟩
  split at ok
  · split at ok <;> try contradiction
    split at ok <;> try contradiction
    cases ok
    exact ⟨rfl,(Session.flush_grows ‹_›).trans (Session.showPointer_grows ‹_›)⟩
  · split at ok <;> try contradiction
    cases ok
    exact ⟨rfl,Session.flush_grows ‹_›⟩

/-- An output holds at most one selection request with a claim. The frame of the claim is in the bytes
that the driver gets, at exactly the claimed place: later receipts, the publication of an image, the shape
of the pointer and the end of the session only add bytes behind it. Without the frame, all other frames
are still there. -/
theorem Served.claims_display {host : HostOutput μ ε} {u : Session lim}
    (ok : Served s rt host u t out) :
    t.claims.length ≤ 1 ∧ ∀ c ∈ t.claims, DataDevice.Separable lim c.frame out.display := by
  have fine := serve_fine s rt host.records u
  have claims : t.claims = (serve s rt host.records u).claims := ok.claims
  refine ⟨claims ▸ fine.one,fun c m => ?_⟩
  rw [claims] at m
  have live : s.disconnected = false := by
    cases gone : s.disconnected with
    | false => rfl
    | true =>
      have := serviceClaims_disabled (s := s) (rt := rt) (by simp [Available,gone]) u host.records
      simp only [serviceClaims] at this
      rw [this] at m; cases m
  obtain ⟨shown,more,eq⟩ := yield_grows (s := afterServe s rt host u) live ok.2
  rw [shown,eq]
  exact (fine.whole c m).append more

/-- Discovery starts with the first session, and copies nothing. -/
theorem start_copied (ok : Backend.start p cfg mode epoch asks held = .ok (s,out)) :
    ∃ first, Session.start lim cfg.endian cfg.width cfg.height = .ok first ∧
      Copied first s.session [] := by
  simp only [Backend.start,bind,Except.bind] at ok
  repeat (split at ok <;> try contradiction)
  exact ⟨_,by assumption,(yieldTurn_copied ok).1⟩

end History

/-! ## From the bytes to the session (Plan.md §4.10 B-1, review/PLAN.md §8b) -/

/-- The frame comes from a pointer that is not destroyed. Only such a frame goes on with a group. -/
def pointing (s : Session lim) (f : Wire.Frame) : Bool :=
  (s.client.registry.lookup f.objectId).any fun x => x.iface == "wl_pointer" && !x.retired

/-- A step that reads bytes is before the end of the window, and no frame waits for a descriptor. -/
theorem incoming_free {s : State σ μ ε ρ lim} {input : HostInput μ ρ} {x : ByteArray × Nat}
    (inc : s.incoming input = some x) : s.ended = false ∧ s.halted = none := by
  unfold State.incoming at inc
  split at inc
  · cases inc
  · rename_i h
    simp only [Bool.or_eq_true,not_or,Bool.not_eq_true] at h
    exact ⟨h.1,by simpa [State.halted] using h.2⟩

private theorem step_inspect {s : State σ μ ε ρ lim} {input : HostInput μ ρ} {b : ByteArray} {k : Nat}
    (inc : s.incoming input = some (b,k)) :
    step s input = inspect {s with session := s.session.clear,refused := [],buffered := b,offset := k} := by
  unfold State.incoming at inc
  split at inc
  · cases inc
  rename_i live
  simp only [Bool.or_eq_true,not_or,Bool.not_eq_true] at live
  unfold step
  simp only [live.1,live.2,Bool.false_eq_true,ite_false]
  split at inc
  · rename_i busy
    split at inc <;> try contradiction
    rename_i pumped
    split at inc <;> try contradiction
    rename_i pump
    injection inc with inc
    have e1 : s.buffered = b := congrArg Prod.fst inc
    have e2 : s.offset = k := congrArg Prod.snd inc
    subst e1 e2
    simp only [Bool.and_eq_true,Option.isNone_iff_eq_none,List.isEmpty_iff] at pump
    obtain ⟨⟨⟨_,n⟩,c⟩,e⟩ := pump
    have busy : immediate {s with session := s.session.clear,refused := []} = true := busy
    rw [ite_eq_left busy]
    simp only [proceed,n,c,e,List.isEmpty_nil,Bool.not_true,Bool.false_eq_true,ite_false]
  · rename_i free
    have free : ¬ immediate {s with session := s.session.clear,refused := []} = true := free
    split at inc <;> try contradiction
    split at inc <;> cases inc
    rename_i fits
    have room : lim.check .displayReply (s.buffered.size + _) = .ok () := (Limits.check_eq_ok_iff ..).mpr fits
    simp only [free,accept,State.timed,room,bind,Except.bind]
    rfl

private theorem yield_rest {s t : State σ μ ε ρ lim} {outputs : Array (HostOutput μ ε)} {out : Output μ ε}
    (ok : yieldTurn s outputs = .ok (t,out)) : t.unread = s.unread ∧ t.unfinished = s.unfinished ∧
      t.grouped = s.grouped ∧ t.halted = s.halted ∧ t.descriptor = s.descriptor ∧ t.cfg = s.cfg ∧
      out.outputs = outputs := by
  simp only [yieldTurn,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first | contradiction | (cases ok; exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩)

private theorem commit_rest {s t : State σ μ ε ρ lim} {result : Runtime.State σ μ lim × HostOutput μ ε}
    {out : Output μ ε} (ok : commit s result = .ok (t,out)) : t.unread = s.unread ∧
      t.unfinished = s.unfinished ∧ t.grouped = s.grouped ∧ t.halted = s.halted := by
  obtain ⟨rt,host⟩ := result
  replace ok := (commit_settle ok).2
  simp only [settle,bind,Except.bind] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | (have h := yield_rest ok; exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩)

private theorem deliver_rest {s t : State σ μ ε ρ lim} {out : Output μ ε} (ok : deliver s = .ok (t,out)) :
    t.unread = s.unread ∧ t.unfinished = s.unfinished ∧ t.grouped = s.grouped ∧ t.halted = s.halted := by
  simp only [deliver,bind,Except.bind] at ok
  repeat' split at ok
  all_goals first | contradiction | (have h := commit_rest ok; exact h)

private theorem resize_rest {s t : State σ μ ε ρ lim} {out : Output μ ε} (ok : resize s = .ok (t,out)) :
    t.unread = s.unread ∧ t.halted = s.halted := by
  simp only [resize,bind,Except.bind] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | (have h := commit_rest ok; exact ⟨h.1,h.2.2.2⟩)
    | (have h := yield_rest ok; exact ⟨h.1,h.2.2.2.1⟩)

private theorem receive_rest {s t : State σ μ ε ρ lim} {f : Wire.Frame} {b : Option ByteArray}
    {out : Output μ ε} (ok : receive s f b = .ok (t,out)) : t.unread = s.unread ∧ t.halted = s.halted := by
  simp only [receive,bind,Except.bind] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | (have h := yield_rest ok; exact ⟨h.1,h.2.2.2.1⟩)
    | (have h := resize_rest ok; exact h)
    | (have h := deliver_rest ok; exact ⟨h.1,h.2.2.2⟩)

/-- The first step of a connection reads the first bytes from their beginning. -/
theorem start_incoming {p : Program σ μ ε ρ} {cfg : Config μ lim} {mode : Runtime.Mode μ} {now : Instant}
    {s : State σ μ ε ρ lim} {out : Output μ ε} (ok : start p cfg mode now asks held = .ok (s,out)) (b : ByteArray)
    (fits : b.size ≤ lim.displayReply) : s.incoming (.display b) = some (b,0) := by
  simp only [start,bind,Except.bind] at ok
  repeat' split at ok
  all_goals try contradiction
  simp only [yieldTurn,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | (cases ok; simp_all [State.incoming,immediate])

/-- Bytes that arrive while nothing is left to do come behind the unread ones. -/
theorem settled_incoming {s : State σ μ ε ρ lim} (idle : s.settled = true) (b : ByteArray)
    (fits : s.unread.1.size + b.size ≤ lim.displayReply) :
    s.incoming (.display b) = some (s.unread.1 ++ b,s.unread.2) := by
  simp only [State.settled,Bool.and_eq_true,Option.isNone_iff_eq_none,Bool.not_eq_true'] at idle
  have fits : s.buffered.size + b.size ≤ lim.displayReply := fits
  simp [State.incoming,State.unread,idle,fits]

/-- Work that is left from earlier frames keeps the unread bytes as they are. -/
theorem pump_waits {s t : State σ μ ε ρ lim} {out : Output μ ε} (busy : s.unfinished = true)
    (inc : s.incoming (.pump : HostInput μ ρ) = none) (ok : step s .pump = .ok (t,out)) :
    t.unread = s.unread ∧ t.unfinished = true := by
  have busy : s.inspect = true := busy
  unfold step at ok
  split at ok <;> try contradiction
  rename_i live
  dsimp only at ok
  split at ok
  · split at ok <;> contradiction
  rename_i free
  have now_ : immediate {s with session := s.session.clear,refused := []} = true := by simp [immediate,busy]
  have now' : immediate s = true := now_
  rw [ite_eq_left now_] at ok
  simp only [State.incoming,now',ite_true] at inc
  simp only [proceed,bind,Except.bind] at ok
  split at ok
  · split at ok <;> try contradiction
    have h := commit_rest ok
    exact ⟨h.1,h.2.1.trans busy⟩
  split at ok
  · repeat' split at ok
    all_goals first
      | contradiction
      | (have h := commit_rest ok; exact ⟨h.1,h.2.1.trans busy⟩)
  split at ok
  · have h := deliver_rest ok
    exact ⟨h.1,h.2.1.trans busy⟩
  · rename_i _ n _ c e
    refine absurd inc ?_
    have n : s.next = none := Option.eq_none_iff_forall_not_mem.mpr fun _ m => n _ m
    have c : s.confirmation = none := Option.eq_none_iff_forall_not_mem.mpr fun _ m => c _ m
    have e : s.pending.isEmpty = true := by simpa using e
    simp only [Bool.not_eq_true,Option.isSome_eq_false_iff,Option.isNone_iff_eq_none] at live free
    simp [n,c,e,live,free]

/-- What a step does with the bytes that it reads.

* Bytes that are no frame are an error. A frame that is not complete changes nothing else, and its bytes stay.
* If samples of the pointer wait and the frame is not from a live pointer, these samples go first. The frame
  stays unread and has no part in this step.
* Otherwise the session gets this very frame. What it needs is asked first. If the session refuses, that
  error is the result. A frame that needs a descriptor waits for it, and nothing has happened yet. -/
theorem step_reads {s : State σ μ ε ρ lim} {input : HostInput μ ρ} {b : ByteArray} {k : Nat}
    (inc : s.incoming input = some (b,k)) :
    let c := s.session.clear
    match Wire.Frame.scan lim s.cfg.endian b k with
    | .error why => step s input = .error why
    | .ok (.need _) => ∀ t out, step s input = .ok (t,out) →
        t.unread = (b.extract k b.size,0) ∧ t.unfinished = false ∧ out.outputs = #[]
    | .ok (.done f stop) =>
      let rest := if stop < b.size then (b,stop) else ({},0)
      if s.grouped = true ∧ pointing c f = false then
        ∀ t out, step s input = .ok (t,out) →
          t.unread = (b,k) ∧ t.unfinished = true ∧ t.grouped = false ∧ t.halted = none ∧ Answered c t out
      else match c.ancillary f with
        | .error why => step s input = .error why
        | .ok (some what) => ∀ t out, step s input = .ok (t,out) →
            t.halted = some f ∧ t.descriptor = some what ∧ t.unread = rest ∧ out.outputs = #[] ∧
            t.grouped = s.grouped
        | .ok none => match c.receive s.cfg.title s.cfg.appId f none with
          | .error why => step s input = .error why
          | .ok u => ∀ t out, step s input = .ok (t,out) →
              t.unread = rest ∧ t.halted = none ∧ Answered u t out := by
  have none_ : s.held = none := by
    unfold State.incoming at inc
    split at inc
    · cases inc
    · rename_i h; simp at h; exact h.2
  rw [step_inspect inc]
  dsimp only
  cases got : Wire.Frame.scan lim s.cfg.endian b k with
  | error why => simp only [inspect,got,bind,Except.bind]
  | ok res =>
  cases res with
  | need n =>
    intro t out ok
    simp only [inspect,got,bind,Except.bind] at ok
    have h := yield_rest ok
    refine ⟨h.1.trans ?_,h.2.1,h.2.2.2.2.2.2⟩
    unfold State.unread
    dsimp only
    split
    · rename_i z
      rw [show k = 0 by simpa using z,ByteArray.extract_zero_size]
    · rfl
  | done f stop =>
  dsimp only
  have same : ((s.session.clear.client.registry.lookup f.objectId).any
      fun x => x.iface == "wl_pointer" && !x.retired) = pointing s.session.clear f := rfl
  split
  · rename_i waits
    intro t out ok
    have go : (!s.pointerRev.isEmpty && !pointing s.session.clear f) = true := by
      rw [waits.2]; exact (Bool.and_true _).trans waits.1
    simp only [inspect,got,bind,Except.bind,same,go,ite_true] at ok
    have h := deliver_rest ok
    have a := deliver_answered ok
    exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.trans (congrArg _ none_),a⟩
  · rename_i free
    have go : (!s.pointerRev.isEmpty && !pointing s.session.clear f) = false := by
      cases x : pointing s.session.clear f with
      | true => simp
      | false =>
        have : s.grouped = false := by
          cases g : s.grouped with
          | false => rfl
          | true => exact absurd ⟨g,x⟩ free
        exact (Bool.and_true _).trans this
    simp only [inspect,got,bind,Except.bind,same,go,Bool.false_eq_true,ite_false]
    cases asked : s.session.clear.ancillary f with
    | error why => rfl
    | ok what =>
    cases what with
    | some what =>
      intro t out ok
      have h := yield_rest ok
      refine ⟨h.2.2.2.1.trans rfl,h.2.2.2.2.1.trans rfl,h.1.trans ?_,h.2.2.2.2.2.2,h.2.2.1.trans ?_⟩
      · split <;> rfl
      · split <;> rfl
    | none =>
      dsimp only
      cases took : s.session.clear.receive s.cfg.title s.cfg.appId f none with
      | error why =>
        dsimp only
        unfold receive
        split <;> simp only [took,bind,Except.bind]
      | ok u =>
        intro t out ok
        obtain ⟨v,took',a⟩ := receive_turn ok
        have eq : v = u := by
          split at took' <;> (rw [took] at took'; cases took'; rfl)
        subst eq
        have h := receive_rest ok
        refine ⟨h.1.trans ?_,h.2.trans ?_,a⟩
        · split <;> rfl
        · split <;> exact congrArg _ none_

private theorem yield_works {s : State σ μ ε ρ lim} {v : Session lim} (linked : s.connected = true)
    (going : s.exit = none) (sent : s.session.flush = .ok v)
    (shown : s.held = none → ∃ w, v.showPointer = .ok w) :
    ∃ t out, yieldTurn s = .ok (t,out) ∧ t.samples = s.samples ∧ t.halted = s.halted := by
  have linked : s.disconnected = false := by simpa [State.connected] using linked
  simp only [yieldTurn,linked,going,sent,bind,Except.bind,pure,Except.pure,Option.isNone_none,
    Option.isSome_none,Bool.true_and,Bool.false_eq_true,ite_false]
  by_cases idle : (!(s.held.isNone && immediate s) && true && s.held.isNone) = true
  · have free : s.held = none := by
      simp only [Bool.and_eq_true,Option.isNone_iff_eq_none] at idle; exact idle.2
    obtain ⟨w,shown⟩ := shown free
    simp only [idle,ite_true,shown]
    exact ⟨_,_,rfl,rfl,rfl⟩
  · simp only [Bool.not_eq_true] at idle
    simp only [idle,Bool.false_eq_true,ite_false]
    exact ⟨_,_,rfl,rfl,rfl⟩

/-- The program runs, and what this frame did is only kept: a sample of the pointer that has a place in its
group, or no event at all, while no group waits. The other frames go on to the program in the same turn. -/
def State.Kept (s : State σ μ ε ρ lim) (f : Wire.Frame) (u : Session lim) : Prop :=
  s.connected = true ∧ s.ended = false ∧ s.runtime.isSome ∧ u.resize = false ∧
  (pointing s.session f = true ∧ f.opcode ≠ 5 ∧ s.samples.length + u.events.length ≤ lim.eventQueue ∨
    (pointing s.session f = false ∨ f.opcode = 5) ∧ s.grouped = false ∧ u.events = [])

/-- What waits to be sent after the frame can be sent: an image and the shape of the pointer. -/
def Sendable (u : Session lim) : Prop := ∃ v w, u.flush = .ok v ∧ v.showPointer = .ok w

private theorem receive_works {s : State σ μ ε ρ lim} {f : Wire.Frame} {b : Option ByteArray}
    {u : Session lim} (took : s.session.receive s.cfg.title s.cfg.appId f b = .ok u)
    (kept : s.Kept f u) (sent : Sendable u) :
    ∃ t out, receive s f b = .ok (t,out) ∧ t.samples = s.samples ++ u.events ∧ t.halted = s.halted := by
  obtain ⟨linked,going,alive,still,calm⟩ := kept
  have going : s.exit = none := by simpa [State.ended] using going
  obtain ⟨v,w,sent,shown⟩ := sent
  have same : ((s.session.client.registry.lookup f.objectId).any
      fun x => !x.retired && x.iface == "wl_pointer") = pointing s.session f := by
    unfold pointing
    congr 1; funext x; exact Bool.and_comm ..
  have alive : s.runtime.isNone = false := by cases h : s.runtime <;> simp_all
  simp only [receive,took,alive,same,still,bind,Except.bind,Bool.false_and,Bool.false_eq_true,ite_false]
  rcases calm with ⟨p,o,room⟩ | ⟨p,g,quiet⟩
  · have room : lim.check .eventQueue (s.pointerRev.length + u.events.length) = .ok () := by
      refine (Limits.check_eq_ok_iff ..).mpr ?_
      have room : s.samples.length + u.events.length ≤ lim.eventQueue := room
      rw [State.samples,List.length_reverse] at room
      exact room
    rw [ite_eq_left (by simp [p,o])]
    simp only [room]
    obtain ⟨t,out,ok,a,b⟩ := yield_works
      (s := {s with session := u,pointerRev := u.events.reverseAux s.pointerRev}) linked going sent fun _ => ⟨w,shown⟩
    exact ⟨t,out,ok,a.trans (by simp [State.samples]),b⟩
  · rw [ite_eq_right (by rcases p with p | p <;> simp [p])]
    have empty : s.pointerRev = [] := by simpa [State.grouped] using g
    simp only [empty,quiet,List.reverseAux_nil,List.isEmpty_nil,Bool.not_true,Bool.false_eq_true,ite_false]
    obtain ⟨t,out,ok,a,b⟩ := yield_works
      (s := {s with session := u,pending := [],pointerRev := []}) linked going sent fun _ => ⟨w,shown⟩
    exact ⟨t,out,ok,a.trans (by simp [State.samples,empty]),b⟩

/-- A frame that the session accepts is accepted by the step, and its samples join the group. -/
theorem step_accepts {s : State σ μ ε ρ lim} {input : HostInput μ ρ} {b : ByteArray} {k stop : Nat}
    {f : Wire.Frame} {u : Session lim} (inc : s.incoming input = some (b,k))
    (got : Wire.Frame.scan lim s.cfg.endian b k = .ok (.done f stop))
    (free : s.grouped = false ∨ pointing s.session.clear f = true)
    (asked : s.session.clear.ancillary f = .ok none)
    (took : s.session.clear.receive s.cfg.title s.cfg.appId f none = .ok u)
    (kept : s.Kept f u) (sent : Sendable u) :
    ∃ t out, step s input = .ok (t,out) ∧ t.samples = s.samples ++ u.events ∧ t.halted = s.halted := by
  have go : (!s.pointerRev.isEmpty && !pointing s.session.clear f) = false := by
    rcases free with g | p
    · have g : (!s.pointerRev.isEmpty) = false := g
      simp [g]
    · simp [p]
  have same : ((s.session.clear.client.registry.lookup f.objectId).any
      fun x => x.iface == "wl_pointer" && !x.retired) = pointing s.session.clear f := rfl
  rw [step_inspect inc]
  simp only [inspect,got,bind,Except.bind,same,go,Bool.false_eq_true,ite_false,asked]
  split
  · exact receive_works took kept sent
  · exact receive_works took kept sent

/-- A frame that needs a descriptor is kept until it comes. -/
theorem step_halts {s : State σ μ ε ρ lim} {input : HostInput μ ρ} {b : ByteArray} {k stop : Nat}
    {f : Wire.Frame} {what : Ancillary lim} {v : Session lim} (inc : s.incoming input = some (b,k))
    (got : Wire.Frame.scan lim s.cfg.endian b k = .ok (.done f stop))
    (free : s.grouped = false ∨ pointing s.session.clear f = true)
    (asked : s.session.clear.ancillary f = .ok (some what)) (linked : s.connected = true)
    (sent : s.session.clear.flush = .ok v) :
    ∃ t out, step s input = .ok (t,out) ∧ t.halted = some f ∧ t.descriptor = some what := by
  have going : s.exit = none := by
    unfold State.incoming at inc
    split at inc
    · cases inc
    · rename_i h; simp at h; exact h.1
  have go : ¬ (s.grouped = true ∧ pointing s.session.clear f = false) := by
    rintro ⟨a,b⟩; rcases free with g | p <;> simp_all
  have go' : (!s.pointerRev.isEmpty && !pointing s.session.clear f) = false := by
    rcases free with g | p
    · have g : (!s.pointerRev.isEmpty) = false := g
      simp [g]
    · simp [p]
  have same : ((s.session.clear.client.registry.lookup f.objectId).any
      fun x => x.iface == "wl_pointer" && !x.retired) = pointing s.session.clear f := rfl
  have works : ∃ t out, step s input = .ok (t,out) := by
    rw [step_inspect inc]
    simp only [inspect,got,bind,Except.bind,same,go',Bool.false_eq_true,ite_false,asked]
    split
    · obtain ⟨t,out,ok,_⟩ := yield_works (s := {s with
        session := s.session.clear,refused := [],buffered := b,offset := stop,inspect := true
        held := some (f,what)}) linked going sent fun h => by cases h
      exact ⟨t,out,ok⟩
    · obtain ⟨t,out,ok,_⟩ := yield_works (s := {s with
        session := s.session.clear,refused := [],buffered := {},offset := 0,inspect := false
        held := some (f,what)}) linked going sent fun h => by cases h
      exact ⟨t,out,ok⟩
  obtain ⟨t,out,ok⟩ := works
  have r := step_reads inc
  dsimp only at r
  rw [got] at r
  dsimp only at r
  rw [ite_eq_right go,asked] at r
  exact ⟨t,out,ok,(r t out ok).1,(r t out ok).2.1⟩

/-- The bytes of a keymap go to the session with the very frame that waits for them. If it refuses, that
error is the result. A wrong number of bytes is an error, too. -/
theorem keymap_reads {s : State σ μ ε ρ lim} {f : Wire.Frame} {n : Nat} (b : ByteArray)
    (waits : s.halted = some f) (what : s.descriptor = some (.keymap n)) :
    (b.size ≠ n → ∃ why, keymap s b = .error why) ∧
    (b.size = n → match s.session.clear.receive s.cfg.title s.cfg.appId f (some b) with
      | .error why => keymap s b = .error why
      | .ok u => (∀ t out, keymap s b = .ok (t,out) →
            t.unread = s.unread ∧ t.halted = none ∧ Answered u t out) ∧
          ({s with session := s.session.clear}.Kept f u → Sendable u → ∃ t out, keymap s b = .ok (t,out))) := by
  have held : s.held = some (f,.keymap n) := by
    unfold State.halted at waits; unfold State.descriptor at what
    cases h : s.held with
    | none => rw [h] at waits; cases waits
    | some x =>
      obtain ⟨g,d⟩ := x
      rw [h] at waits what
      cases waits; cases what; rfl
  constructor
  · intro ne
    simp only [keymap,held,bind,Except.bind]
    rw [ite_eq_left (by simpa using ne)]
    exact ⟨_,rfl⟩
  · intro eq
    have all : keymap s b = receive {s with session := s.session.clear,refused := [],held := none} f (some b) := by
      simp only [keymap,held,bind,Except.bind]
      rw [ite_eq_right (by simp [eq])]
    rw [all]
    cases took : s.session.clear.receive s.cfg.title s.cfg.appId f (some b) with
    | error why => simp only [receive,took,bind,Except.bind]
    | ok u =>
      refine ⟨fun t out ok => ?_,fun kept sent => ?_⟩
      · obtain ⟨v,took',a⟩ := receive_turn ok
        have eq : v = u := by rw [took] at took'; cases took'; rfl
        subst eq
        exact ⟨(receive_rest ok).1,(receive_rest ok).2,a⟩
      · obtain ⟨t,out,ok,_⟩ := receive_works (s := {s with session := s.session.clear,refused := [],held := none})
          took kept sent
        exact ⟨t,out,ok⟩

/-! ## What a program can make the window keep (Plan.md §4.1 S-7, review/PLAN.md §7b) -/

/-- The commands that wait: their table was full in the last turn. -/
def State.deferred (s : State σ μ ε ρ lim) : List (Cmd μ ε) := s.commands

/-- The messages that found no room in the queue. The next turn brings them back. -/
def State.leftover (s : State σ μ ε ρ lim) : List (Host.Pending μ) := HostInput.leftover s.next

/-- The last output has not been made. A program whose window or connection is gone still runs, until its last
effects are out. After the last output every step is an error. -/
def State.running (s : State σ μ ε ρ lim) : Bool := s.exit.isNone

/-- After the last output a step is an error. -/
theorem step_ended {s : State σ μ ε ρ lim} {i : HostInput μ ρ} (ended : s.running = false) :
    ∃ e, step s i = .error e := by
  have over : s.exit.isSome = true := by unfold State.running at ended; cases h : s.exit <;> simp_all
  exact ⟨_,by unfold step; rw [ite_eq_left over]⟩

/-- The actual end of a turn with this result of the runtime, also when it fails. -/
def Turned (s : State σ μ ε ρ lim) (rt : Runtime.State σ μ lim) (out : HostOutput μ ε)
    (result : Result (State σ μ ε ρ lim × Output μ ε)) : Prop := commit s (rt,out) = result

/-- What a turn does with its result when no limit is in the way. -/
def Settled (s : State σ μ ε ρ lim) (rt : Runtime.State σ μ lim) (out : HostOutput μ ε)
    (result : Result (State σ μ ε ρ lim × Output μ ε)) : Prop := settle s (rt,out) (.count _) = result

/-- The check of the limits comes first in every turn. It is left out for the last output.
A turn over a limit is an error with nothing kept. Any other turn is what it would be without the
check. -/
theorem turn_checked (s : State σ μ ε ρ lim) (rt : Runtime.State σ μ lim) (out : HostOutput μ ε)
    (result : Result (State σ μ ε ρ lim × Output μ ε)) :
    Turned s rt out result ↔
      if out.exit = none then
        (∃ why, Runtime.allow rt out = .error why ∧ result = .error why) ∨
          Runtime.allow rt out = .ok () ∧ Settled s rt out result
      else Settled s rt out result := by
  unfold Turned Settled
  simp only [commit,bind,Except.bind]
  cases last : out.exit <;> simp
  cases Runtime.allow rt out <;> simp [eq_comm]

/-- What a running program keeps is within the limits. -/
def State.Sound (s : State σ μ ε ρ lim) : Prop :=
  s.running = true → ∀ rt, s.runtime = some rt → Runtime.Fits rt s.deferred s.leftover

private theorem sound_ended {s : State σ μ ε ρ lim} (ended : s.exit.isSome = true) : s.Sound := by
  intro use
  cases h : s.exit <;> simp [State.running,h] at use ended

private theorem yield_sound {s t : State σ μ ε ρ lim} {outs : Array (HostOutput μ ε)} {out : Output μ ε}
    (ok : yieldTurn s outs = .ok (t,out)) (h : s.Sound) : t.Sound := by
  obtain ⟨_,rfl,_⟩ := History.yield_exact ok
  exact h

private theorem commit_sound {s t : State σ μ ε ρ lim} {result : Runtime.State σ μ lim × HostOutput μ ε}
    {out : Output μ ε} (ok : commit s result = .ok (t,out)) : t.Sound := by
  obtain ⟨rt,host⟩ := result
  have first := (commit_settle ok).1
  have kept := History.commit_installed ok
  have same : t.exit = host.exit := by
    replace ok := (commit_settle ok).2
    simp only [settle,bind,Except.bind] at ok
    repeat' first
      | contradiction
      | (obtain ⟨_,rfl,_⟩ := History.yield_exact ok; exact rfl)
      | split at ok
  intro use u has
  simp only [State.running,same] at use
  have f := Runtime.allow_fits (first (by simpa using use))
  rw [kept.active] at has
  cases has
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [State.deferred,kept.suffix]; exact f.count
  · rw [State.deferred,kept.suffix]; exact f.bytes
  · rw [History.restored_host]; exact f.activations
  · rw [State.leftover,kept.next,Runtime.continuation_unread]; exact f.messages
  · rw [History.restored_subscriptions]; exact f.subscriptions

private theorem resize_sound {s t : State σ μ ε ρ lim} {out : Output μ ε}
    (ok : resize s = .ok (t,out)) (h : s.Sound) : t.Sound := by
  simp only [resize,bind,Except.bind] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | exact yield_sound ok h
    | exact commit_sound ok

private theorem deliver_sound {s t : State σ μ ε ρ lim} {out : Output μ ε}
    (ok : deliver s = .ok (t,out)) : t.Sound := by
  simp only [deliver,bind,Except.bind] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | exact commit_sound ok

private theorem receive_sound {s t : State σ μ ε ρ lim} {f : Wire.Frame} {b : Option ByteArray}
    {out : Output μ ε} (ok : receive s f b = .ok (t,out)) (h : s.Sound) : t.Sound := by
  simp only [receive,bind,Except.bind] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | exact yield_sound ok h
    | exact yield_sound ok (sound_ended rfl)
    | exact resize_sound ok h
    | exact deliver_sound ok

private theorem inspect_sound {s t : State σ μ ε ρ lim} {out : Output μ ε}
    (ok : inspect s = .ok (t,out)) (h : s.Sound) : t.Sound := by
  simp only [inspect,bind,Except.bind] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | exact yield_sound ok h
    | exact deliver_sound ok
    | exact receive_sound ok h

private theorem proceed_sound {s t : State σ μ ε ρ lim} {input : HostInput μ ρ} {out : Output μ ε}
    (ok : proceed s input = .ok (t,out)) (h : s.Sound) : t.Sound := by
  simp only [proceed,bind,Except.bind] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | exact commit_sound ok
    | exact deliver_sound ok
    | exact inspect_sound ok h

private theorem accept_sound {s t : State σ μ ε ρ lim} {input : HostInput μ ρ} {out : Output μ ε}
    (ok : accept s input = .ok (t,out)) (h : s.Sound) : t.Sound := by
  simp only [accept,bind,Except.bind] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | exact yield_sound ok h
    | exact yield_sound ok (sound_ended rfl)
    | exact commit_sound ok
    | exact inspect_sound ok h

/-- A window starts with nothing that waits. -/
theorem start_sound {p : Program σ μ ε ρ} {cfg : Config μ lim} {mode : Runtime.Mode μ} {now : Instant}
    {t : State σ μ ε ρ lim} {out : Output μ ε} (ok : start p cfg mode now asks held = .ok (t,out)) : t.Sound := by
  intro _ rt has
  rw [(History.waiting_start ok).1.absent] at has
  cases has

/-- Every step keeps the limits. -/
theorem step_sound {s t : State σ μ ε ρ lim} {input : HostInput μ ρ} {out : Output μ ε}
    (ok : step s input = .ok (t,out)) (h : s.Sound) : t.Sound := by
  unfold step at ok
  dsimp only at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | exact proceed_sound ok h
    | (refine accept_sound ok ?_
       cases input <;> exact h)
    | (unfold lose at ok
       split at ok
       · exact commit_sound ok
       · exact yield_sound ok (sound_ended rfl))

/-- So do the turns after a descriptor. -/
theorem keymap_sound {s t : State σ μ ε ρ lim} {bytes : ByteArray} {out : Output μ ε}
    (ok : keymap s bytes = .ok (t,out)) (h : s.Sound) : t.Sound := by
  simp only [keymap,bind,Except.bind] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | exact receive_sound ok h

/-- So do the turns after a descriptor of the clipboard. -/
theorem served_sound {s t : State σ μ ε ρ lim} {out : Output μ ε}
    (ok : served s = .ok (t,out)) (h : s.Sound) : t.Sound := by
  unfold served at ok
  split at ok
  · exact receive_sound ok h
  · exact receive_sound ok h
  · contradiction
  · contradiction

/-- So does the end of a read. -/
theorem pasted_sound {s t : State σ μ ε ρ lim} {result : Result ByteArray} {out : Output μ ε}
    (ok : pasted s result = .ok (t,out)) (h : s.Sound) : t.Sound := by
  simp only [pasted,bind,Except.bind] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | exact yield_sound ok h
    | exact commit_sound ok

/-- So does a repeat of a held key. -/
theorem repeated_sound {s t : State σ μ ε ρ lim} {now : Instant} {out : Output μ ε}
    (ok : repeated s now = .ok (t,out)) (h : s.Sound) : t.Sound := by
  simp only [repeated,bind,Except.bind] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | exact yield_sound ok h
    | exact commit_sound ok

/-- So does the end of a source that was left out. -/
theorem denied_sound {s t : State σ μ ε ρ lim} {source : Registry.Handle "wl_data_source"} {out : Output μ ε}
    (ok : denied s source = .ok (t,out)) (h : s.Sound) : t.Sound := by
  unfold denied at ok
  dsimp only at ok
  repeat' split at ok
  · contradiction
  · exact receive_sound ok h
  · exact yield_sound ok h

/-! ## How much the backend keeps (Plan.md §4.1 S-7, review/PLAN.md §7b) -/

/-- The events of the compositor that the runtime has not got yet. Another group of the pointer may still
grow, see `State.samples`. -/
def State.undelivered (s : State σ μ ε ρ lim) : List Event := s.pending

/-- What the limits allow the backend to keep between two calls: its session, the bytes that are not decoded
yet, the group of the pointer that is still growing, and the events that wait for the runtime. -/
structure State.Modest (s : State σ μ ε ρ lim) : Prop where
  session : s.session.Within (Session.mostChanges lim) (4*(lim.side*lim.side))
  buffered : s.unread.1.size ≤ lim.displayReply
  group : s.samples.length ≤ lim.eventQueue
  pending : s.undelivered.length ≤ lim.eventQueue + max 1 lim.eventQueue

-- The same within a turn, before the image that waits is sent. `n` frames were read in it.
private structure Fed (s : State σ μ ε ρ lim) (n : Nat) : Prop where
  session : s.session.Within n 0
  buffered : s.buffered.size ≤ lim.displayReply
  group : s.pointerRev.length ≤ lim.eventQueue
  pending : s.pending.length ≤ lim.eventQueue + max 1 lim.eventQueue

-- What the host gets with it.
private def Shown (t : State σ μ ε ρ lim) (out : Output μ ε) : Prop :=
  t.Modest ∧ out.display = t.session.display ∧ out.readLimit + t.unread.1.size ≤ lim.displayReply

private theorem Fed.one {s : State σ μ ε ρ lim} (h : Fed s 0) : Fed s 1 :=
  ⟨h.session.mono (Nat.le_succ _) (Nat.le_refl _),h.buffered,h.group,h.pending⟩

private theorem Fed.yield {s t : State σ μ ε ρ lim} {outputs : Array (HostOutput μ ε)} {out : Output μ ε}
    (h : Fed s 1) (ok : yieldTurn s outputs = .ok (t,out)) : Shown t out := by
  have small {u : Session lim} {n b : Nat} (g : u.Within n b) (x : n ≤ 3) (y : b = 0) :
      u.Within (Session.mostChanges lim) (4*(lim.side*lim.side)) :=
    g.mono (Nat.le_trans x (Nat.le_add_right ..)) (by omega)
  have full : lim.displayReply - s.buffered.size + s.buffered.size ≤ lim.displayReply := by
    have := h.buffered; omega
  have closed : 0 + s.buffered.size ≤ lim.displayReply := by rw [Nat.zero_add]; exact h.buffered
  have group : s.samples.length ≤ lim.eventQueue := by
    unfold State.samples; rw [List.length_reverse]; exact h.group
  simp only [yieldTurn,bind,Except.bind,pure,Except.pure] at ok
  split at ok
  · cases ok
    refine ⟨⟨small h.session.clear (Nat.zero_le _) rfl,h.buffered,group,h.pending⟩,rfl,?_⟩
    first | exact full | exact closed | (show (if _ then _ else _) + _ ≤ _; split <;> assumption)
  split at ok
  · split at ok <;> try contradiction
    rename_i done
    cases ok
    refine ⟨⟨small (Session.finish_within h.session done) (by decide) rfl,h.buffered,group,h.pending⟩,rfl,?_⟩
    first | exact full | exact closed | (show (if _ then _ else _) + _ ≤ _; split <;> assumption)
  split at ok
  · split at ok <;> try contradiction
    rename_i flushed
    split at ok <;> try contradiction
    rename_i shown
    cases ok
    have g := Session.showPointer_within (Session.flush_within h.session flushed) shown
    refine ⟨⟨g.mono (Nat.le_refl _) (by omega),h.buffered,group,h.pending⟩,rfl,?_⟩
    first | exact full | exact closed | (show (if _ then _ else _) + _ ≤ _; split <;> assumption)
  · split at ok <;> try contradiction
    rename_i flushed
    cases ok
    have g := Session.flush_within h.session flushed
    refine ⟨⟨g.mono (Nat.le_refl _) (by omega),h.buffered,group,h.pending⟩,rfl,?_⟩
    first | exact full | exact closed | (show (if _ then _ else _) + _ ≤ _; split <;> assumption)

private theorem controlled_within {action : μ → Option WindowControls.Action} {s t : Session lim}
    {msgs : List μ} {n b : Nat} (h : s.Within n b) (ok : controlled action s msgs = .ok t) : t.Within n b := by
  unfold controlled at ok
  induction msgs generalizing s with
  | nil => cases ok; exact h
  | cons m ms ih =>
    simp only [List.foldlM_cons,bind,Except.bind] at ok
    split at ok <;> try contradiction
    rename_i asked
    refine ih ?_ ok
    split at asked
    all_goals first | exact Session.control_within h asked | (cases asked; exact h)

private theorem begin_within (c : Clips μ lim) (readers : List (Transfer.Reader μ lim))
    (room : readers.length ≤ 16) {n b : Nat} (h : c.session.Within n b) :
    (c.begin readers room).session.Within n b := by
  induction readers generalizing c with
  | nil => exact h
  | cons _ _ ih =>
    unfold Clips.begin
    split
    · exact Session.read_within h ‹_›
    · exact ih (c.refuse _) _ h
    · exact ih (c.refuse _) _ h

private theorem start_within (c : Clips μ lim) {n b : Nat} (h : c.session.Within n b) :
    c.start.session.Within n b := by
  unfold Clips.start
  split
  · exact h
  · exact begin_within _ _ _ h

private theorem take_within (ledger : Activation.State) (c : Clips μ lim) (r : Commands.Receipt μ ε)
    {n b : Nat} (h : c.session.Within n b) : (c.take ledger r).session.Within n b := by
  have ask (reader : Transfer.Reader μ lim) : (c.ask reader).session.Within n b := by
    unfold Clips.ask
    split
    · exact start_within _ h
    · exact h
  unfold Clips.take
  split
  · exact h
  · simp only [Clips.copy,Session.copyLocated_answer]
    split
    · exact Session.copy_within h ‹_›
    · exact h
    · exact h
  · exact ask _
  · exact ask _
  · exact h

private theorem serve_within (s : State σ μ ε ρ lim) (rt : Runtime.State σ μ lim)
    (records : List (Commands.Receipt μ ε)) (session : Session lim) {n b : Nat} (h : session.Within n b) :
    (serve s rt records session).session.Within n b := by
  unfold serve
  split
  · exact h
  split
  · exact h
  have first := start_within ({session,reader := s.reader,waiting := s.waiting,grant := s.copyGrant} : Clips μ lim) h
  revert first
  generalize Clips.start _ = c
  dsimp only
  induction records generalizing c with
  | nil => exact id
  | cons r rs ih => exact fun h => ih _ (take_within _ c r h)

private theorem Fed.commit {s t : State σ μ ε ρ lim} {result : Runtime.State σ μ lim × HostOutput μ ε}
    {out : Output μ ε} (h : Fed s 1) (ok : commit s result = .ok (t,out)) : Shown t out := by
  obtain ⟨rt,host⟩ := result
  have finish {w : Session lim} {u : State σ μ ε ρ lim} (ok : yieldTurn u #[passed host] = .ok (t,out))
      (before : w.Within 1 0)
      (made : u.session = (serve s rt host.records w).session) (a : u.buffered = s.buffered)
      (b : u.pointerRev = s.pointerRev) (c : u.pending = [] ∨ u.pending = s.pending) :
      Shown t out := by
    refine Fed.yield ⟨by rw [made]; exact serve_within s rt host.records w before,a ▸ h.buffered,
      b ▸ h.group,?_⟩ ok
    rcases c with c | c <;> rw [c]
    · exact Nat.zero_le _
    · exact h.pending
  have told : (s.session.report host.pointer).Within 1 0 := (h.session.told _ 0).1
  replace ok := (commit_settle ok).2
  simp only [settle,bind,Except.bind] at ok
  repeat' split at ok
  all_goals try contradiction
  all_goals
    refine finish ok ?_ rfl rfl rfl (by first | exact .inl rfl | exact .inr rfl)
    first
      | exact told
      | exact Session.enqueue_within told ‹_›
      | exact controlled_within told ‹_›
      | exact Session.enqueue_within (controlled_within told ‹_›) ‹_›

private theorem Fed.resize {s t : State σ μ ε ρ lim} {out : Output μ ε} (h : Fed s 1)
    (ok : resize s = .ok (t,out)) : Shown t out := by
  simp only [Backend.resize,bind,Except.bind] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | exact h.yield ok
    | (refine Fed.commit ?_ ok; exact ⟨h.session,h.buffered,h.group,h.pending⟩)

private theorem Fed.deliver {s t : State σ μ ε ρ lim} {out : Output μ ε} (h : Fed s 1)
    (ok : deliver s = .ok (t,out)) : Shown t out := by
  have fewer (n : Nat) : (s.pending.drop n).length ≤ lim.eventQueue + max 1 lim.eventQueue := by
    rw [List.length_drop]; exact Nat.le_trans (Nat.sub_le ..) h.pending
  simp only [Backend.deliver,bind,Except.bind] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i e rest has
  have tail : rest.length ≤ lim.eventQueue + max 1 lim.eventQueue := by
    have := h.pending; rw [has] at this; exact Nat.le_of_succ_le this
  repeat' split at ok
  all_goals first
    | contradiction
    | (refine Fed.commit ?_ ok; exact ⟨h.session,h.buffered,h.group,fewer _⟩)
    | (refine Fed.commit ?_ ok; exact ⟨h.session,h.buffered,h.group,tail⟩)

private theorem Fed.receive {s t : State σ μ ε ρ lim} {f : Wire.Frame} {b : Option ByteArray}
    {out : Output μ ε} (h : Fed s 0) (ok : receive s f b = .ok (t,out)) : Shown t out := by
  simp only [Backend.receive,bind,Except.bind] at ok
  split at ok <;> try contradiction
  rename_i u got
  have g : u.Within 1 0 := Session.receive_within h.session got
  have both : (s.pointerRev.reverseAux u.events).length ≤ lim.eventQueue + max 1 lim.eventQueue := by
    rw [List.reverseAux_eq,List.length_append,List.length_reverse]; exact Nat.add_le_add h.group g.events
  have next {c : Option μ} : Fed {s with session := u,pending := s.pointerRev.reverseAux u.events,pointerRev := []
                                         confirmation := c} 1 := ⟨g,h.buffered,Nat.zero_le _,both⟩
  split at ok
  · exact Fed.yield (s := {s with session := u,pointerRev := [],exit := some 0})
      ⟨g,h.buffered,Nat.zero_le _,h.pending⟩ ok
  split at ok
  · split at ok <;> try contradiction
    rename_i fits
    refine Fed.yield (s := {s with session := u,pointerRev := u.events.reverseAux s.pointerRev})
      ⟨g,h.buffered,?_,h.pending⟩ ok
    have := (Limits.check_eq_ok_iff ..).mp fits
    show (u.events.reverseAux s.pointerRev).length ≤ _
    rw [List.reverseAux_eq,List.length_append,List.length_reverse,Nat.add_comm]; exact this
  repeat' split at ok
  all_goals first
    | contradiction
    | exact next.resize ok
    | exact next.deliver ok
    | exact next.yield ok

private theorem Fed.inspect {s t : State σ μ ε ρ lim} {out : Output μ ε} (h : Fed s 0)
    (ok : inspect s = .ok (t,out)) : Shown t out := by
  have tail : (if s.offset == 0 then s.buffered else s.buffered.extract s.offset s.buffered.size).size ≤
      lim.displayReply := by
    have := h.buffered
    split
    · exact this
    · rw [ByteArray.size_extract]; omega
  have group : s.pointerRev.reverse.length ≤ lim.eventQueue + max 1 lim.eventQueue := by
    rw [List.length_reverse]; exact Nat.le_trans h.group (Nat.le_add_right ..)
  simp only [Backend.inspect,bind,Except.bind] at ok
  split at ok <;> try contradiction
  split at ok
  · (refine Fed.yield ?_ ok; exact ⟨h.one.session,tail,h.group,h.pending⟩)
  split at ok
  · (refine Fed.deliver ?_ ok; exact ⟨h.one.session,h.buffered,Nat.zero_le _,group⟩)
  split at ok <;> try contradiction
  split at ok
  · split at ok
    · (refine Fed.yield ?_ ok; exact ⟨h.one.session,h.buffered,h.group,h.pending⟩)
    · (refine Fed.yield ?_ ok; exact ⟨h.one.session,Nat.zero_le _,h.group,h.pending⟩)
  · split at ok
    · (refine Fed.receive ?_ ok; exact ⟨h.session,h.buffered,h.group,h.pending⟩)
    · (refine Fed.receive ?_ ok; exact ⟨h.session,Nat.zero_le _,h.group,h.pending⟩)

private theorem Fed.proceed {s t : State σ μ ε ρ lim} {input : HostInput μ ρ} {out : Output μ ε}
    (h : Fed s 0) (ok : proceed s input = .ok (t,out)) : Shown t out := by
  simp only [Backend.proceed,bind,Except.bind] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | exact h.one.commit ok
    | exact Fed.commit (s := {s with confirmation := none})
        ⟨h.one.session,h.buffered,h.group,h.pending⟩ ok
    | exact h.one.deliver ok
    | exact h.inspect ok

private theorem Fed.accept {s t : State σ μ ε ρ lim} {input : HostInput μ ρ} {out : Output μ ε}
    (h : Fed s 0) (ok : accept s input = .ok (t,out)) : Shown t out := by
  simp only [Backend.accept,bind,Except.bind] at ok
  split at ok
  · split at ok <;> try contradiction
    rename_i fits
    have := (Limits.check_eq_ok_iff ..).mp fits
    (refine Fed.inspect ?_ ok; exact ⟨h.session,by rw [ByteArray.size_append]; exact this,h.group,h.pending⟩)
  all_goals
    repeat' split at ok
  all_goals first
    | contradiction
    | (refine Fed.yield ?_ ok; exact ⟨h.one.session,h.buffered,h.group,h.pending⟩)
    | (refine Fed.commit ?_ ok; exact ⟨h.one.session,h.buffered,h.group,h.pending⟩)

private theorem Fed.lose {s t : State σ μ ε ρ lim} {input : HostInput μ ρ} {out : Output μ ε}
    (h : Fed s 0) (ok : lose s input = .ok (t,out)) : Shown t out := by
  simp only [Backend.lose] at ok
  split at ok
  · (refine Fed.commit ?_ ok; exact ⟨h.one.session,Nat.zero_le _,h.group,h.pending⟩)
  · (refine Fed.yield ?_ ok; exact ⟨h.one.session,Nat.zero_le _,h.group,h.pending⟩)

-- Every call begins with an empty output.
private theorem State.Modest.fed {s : State σ μ ε ρ lim} (h : s.Modest) :
    Fed {s with session := s.session.clear,refused := []} 0 :=
  ⟨h.session.clear,h.buffered,by have := h.group; unfold State.samples at this; rwa [List.length_reverse] at this,
    h.pending⟩

namespace History

/-- The backend starts within its limits. -/
theorem start_modest {p : Program σ μ ε ρ} {cfg : Config μ lim} {mode : Runtime.Mode μ} {now : Instant}
    {s : State σ μ ε ρ lim} {out : Output μ ε} (ok : Backend.start p cfg mode now asks held = .ok (s,out)) :
    s.Modest ∧ out.display = s.session.display ∧ out.readLimit + s.unread.1.size ≤ lim.displayReply := by
  simp only [Backend.start,bind,Except.bind] at ok
  repeat (split at ok <;> try contradiction)
  rename_i first
  exact Fed.yield ⟨(Session.start_within first).mono (Nat.zero_le _) (Nat.le_refl _),Nat.zero_le _,Nat.zero_le _,
    Nat.zero_le _⟩ ok

/-- The backend starts without a seat. -/
theorem start_seat {p : Program σ μ ε ρ} {cfg : Config μ lim} {mode : Runtime.Mode μ} {now : Instant}
    {s : State σ μ ε ρ lim} {out : Output μ ε} (ok : Backend.start p cfg mode now asks held = .ok (s,out)) :
    ∀ seat, s.session.seat = some seat → seat.Small lim := by
  simp only [Backend.start,bind,Except.bind] at ok
  repeat (split at ok <;> try contradiction)
  rename_i first
  intro seat has
  have none_ := (Session.start_desk first).1
  obtain ⟨⟨_,_,run,_,last⟩,_⟩ := yieldTurn_copied ok
  rcases last with rfl | last
  · exact Session.run_seat run (fun _ has => by rw [none_] at has; cases has) seat has
  · rw [Session.finish_seat last] at has; cases has

/-- Every call keeps the backend within its limits, whatever the compositor sends and the program does. The
host gets the output of the session, and room for no more bytes than the decoder can take. -/
theorem invoke_modest {s t : State σ μ ε ρ lim} {out : Output μ ε} (h : s.Modest) :
    (∀ input, Backend.step s input = .ok (t,out) → Shown t out) ∧
    (∀ bytes, Backend.keymap s bytes = .ok (t,out) → Shown t out) ∧
    (Backend.served s = .ok (t,out) → Shown t out) ∧
    (∀ result, Backend.pasted s result = .ok (t,out) → Shown t out) ∧
    (∀ now, Backend.repeated s now = .ok (t,out) → Shown t out) ∧
    ∀ source, Backend.denied s source = .ok (t,out) → Shown t out := by
  have h := h.fed
  refine ⟨fun input ok => ?_,fun bytes ok => ?_,fun ok => ?_,fun result ok => ?_,fun now ok => ?_,
    fun source ok => ?_⟩
  · unfold Backend.step at ok
    split at ok <;> try contradiction
    dsimp only at ok
    split at ok
    · split at ok <;> try contradiction
      exact h.lose ok
    split at ok
    · exact h.proceed ok
    · refine Fed.accept ?_ ok
      unfold State.timed
      split
      · exact ⟨(h.session.told none _).2,h.buffered,h.group,h.pending⟩
      · exact h
  · simp only [Backend.keymap,bind,Except.bind] at ok
    repeat' split at ok
    all_goals first
      | contradiction
      | (refine Fed.receive ?_ ok; exact ⟨h.session,h.buffered,h.group,h.pending⟩)
  · unfold Backend.served at ok
    split at ok
    all_goals first
      | contradiction
      | (refine Fed.receive ?_ ok; exact ⟨h.session,h.buffered,h.group,h.pending⟩)
  · simp only [Backend.pasted,bind,Except.bind] at ok
    split at ok <;> try contradiction
    split at ok
    · split at ok <;> try contradiction
      split at ok <;> try contradiction
      split at ok
      · (refine Fed.commit ?_ ok; exact ⟨h.one.session,h.buffered,h.group,h.pending⟩)
      · (refine Fed.yield ?_ ok; exact ⟨serve_within _ _ _ _ h.one.session,h.buffered,h.group,h.pending⟩)
    · exact h.one.yield ok
  · simp only [Backend.repeated,bind,Except.bind] at ok
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    split at ok
    · split at ok
      · (refine Fed.yield ?_ ok; exact ⟨h.one.session,h.one.buffered,h.one.group,h.one.pending⟩)
      split at ok <;> try contradiction
      rename_i u made
      have g := Session.again_within h.one.session made
      split at ok
      · (refine Fed.yield ?_ ok; exact ⟨g,h.buffered,h.group,h.pending⟩)
      split at ok
      · (refine Fed.yield ?_ ok; exact ⟨g,h.buffered,h.group,h.pending⟩)
      · refine Fed.commit ?_ ok
        refine ⟨g,h.buffered,Nat.zero_le _,?_⟩
        show (List.reverseAux _ u.events).length ≤ _
        rw [List.reverseAux_eq,List.length_append,List.length_reverse]; exact Nat.add_le_add h.group g.events
    · (refine Fed.yield ?_ ok; exact ⟨h.one.session,h.one.buffered,h.one.group,h.one.pending⟩)
  · unfold Backend.denied at ok
    split at ok <;> try contradiction
    dsimp only at ok
    split at ok
    · exact h.receive ok
    · exact h.one.yield ok

end History

/-! ## Keys around a question of the authentication service -/

/-- This event came from the display server: it waits for its turn, or a frame brings it now. -/
def State.Heard (s : State σ μ ε ρ lim) (e : Event) : Prop :=
  e ∈ s.pending ∨ e ∈ s.pointerRev ∨ ∃ frame bytes u,
    s.session.clear.receive s.cfg.title s.cfg.appId frame bytes = .ok u ∧ e ∈ u.events

/-- What a turn gives to the runtime, with its result, and what that does to the keys. `heard` are the events
of the display server, and `ends` the effects that end in this turn. -/
inductive Given (s : State σ μ ε ρ lim) (heard : Event → Prop) (ends : EffectId → Prop) :
    Authentication.Hold → Runtime.State σ μ lim × HostOutput μ ε → Prop where
  /-- The first turn of the program. -/
  | launch (cfg) : Given s heard ends s.keys (s.launch cfg)
  /-- An input that is no event of a device. -/
  | plain (rt i) : (∀ e, i = .native e → ∃ w, e = .window w) →
      Given s heard ends s.keys (s.advance rt i s.commands)
  /-- The end of an effect. -/
  | answer (rt i id now) : (i = .acknowledge id ∨ ∃ r, i = .effectDone id r) → ends id →
      Given s heard ends (s.keys.answered id now) (s.advance rt i s.commands)
  /-- Events of the pointer. -/
  | group (rt raw now) : (∀ e ∈ raw, Authentication.Hold.typed e = false ∧ heard ⟨e,false⟩) →
      Given s heard ends (s.keys.events lim now raw) (s.pointer rt (s.keys.seen lim now raw) s.commands)
  /-- An event that passes. -/
  | passes (rt e now) : heard ⟨e,false⟩ → (s.keys.event lim now e).2 = true →
      Given s heard ends (s.keys.event lim now e).1 (s.advance rt (.native (s.keys.shown e)) s.commands)
  /-- A key or a text that is kept away. The runtime gets an empty input. -/
  | kept (rt e now) : heard ⟨e,false⟩ → (s.keys.event lim now e).2 = false →
      Given s heard ends (s.keys.event lim now e).1 (s.advance rt .pump s.commands)

/-- What a turn did with the keys and the program. -/
def Handed (s : State σ μ ε ρ lim) (heard : Event → Prop) (ends : EffectId → Prop)
    (t : State σ μ ε ρ lim) (out : Output μ ε) : Prop :=
  t.asks = s.asks ∧ ((out.outputs = #[] ∧ t.keys = s.keys) ∨ ∃ keys result,
    Given s heard ends keys result ∧ out.outputs = #[passed result.2] ∧
      t.keys = keys.asked (questions s.asks result.2.records) result.1.host.clock.now)

private theorem yield_hands {s t : State σ μ ε ρ lim} {outputs : Array (HostOutput μ ε)} {out : Output μ ε}
    (ok : yieldTurn s outputs = .ok (t,out)) : t.asks = s.asks ∧ t.keys = s.keys ∧ out.outputs = outputs := by
  simp only [yieldTurn,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | (cases ok; exact ⟨rfl,rfl,rfl⟩)

private theorem commit_hands {s t : State σ μ ε ρ lim} {result : Runtime.State σ μ lim × HostOutput μ ε}
    {out : Output μ ε} (ok : commit s result = .ok (t,out)) :
    t.asks = s.asks ∧ t.keys = s.keys.asked (questions s.asks result.2.records) result.1.host.clock.now ∧
      out.outputs = #[passed result.2] := by
  replace ok := (commit_settle ok).2
  obtain ⟨rt,host⟩ := result
  simp only [settle,bind,Except.bind] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | exact yield_hands ok

private theorem quiet_handed {s : State σ μ ε ρ lim} {heard ends} {u t : State σ μ ε ρ lim} {out : Output μ ε}
    (ok : yieldTurn u = .ok (t,out)) (asks : u.asks = s.asks := by rfl) (keys : u.keys = s.keys := by rfl) :
    Handed s heard ends t out := by
  have h := yield_hands ok
  exact ⟨h.1.trans asks,.inl ⟨h.2.2,h.2.1.trans keys⟩⟩

private theorem given_handed {s : State σ μ ε ρ lim} {heard ends} {u t : State σ μ ε ρ lim}
    {result : Runtime.State σ μ lim × HostOutput μ ε} {out : Output μ ε}
    (ok : commit u result = .ok (t,out)) (given : Given s heard ends u.keys result) (asks : u.asks = s.asks := by rfl) :
    Handed s heard ends t out := by
  have h := commit_hands ok
  exact ⟨h.1.trans asks,.inr ⟨_,_,given,h.2.2,by rw [← asks]; exact h.2.1⟩⟩

private theorem resize_handed {s t : State σ μ ε ρ lim} {out : Output μ ε} {heard ends}
    (ok : resize s = .ok (t,out)) : Handed s heard ends t out := by
  simp only [resize,bind,Except.bind] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | exact quiet_handed ok
    | exact given_handed ok (.launch _)
    | exact given_handed ok (.plain _ _ fun e h => by cases h; exact ⟨_,rfl⟩)

private theorem deliver_handed {s t : State σ μ ε ρ lim} {out : Output μ ε} {ends}
    (ok : deliver s = .ok (t,out)) : Handed s (· ∈ s.pending) ends t out := by
  simp only [deliver,bind,Except.bind] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i e rest head
  change (if History.grouped e then _ else _) = _ at ok
  by_cases first : History.grouped e = true
  · rw [ite_eq_left first] at ok
    refine given_handed ok (.group _ _ _ fun raw mem => ?_)
    obtain ⟨v,here,rfl⟩ := List.mem_map.mp mem
    change v ∈ s.pending.takeWhile History.grouped at here
    have test := List.all_eq_true.mp List.all_takeWhile v here
    have here := (List.takeWhile_sublist _).subset here
    clear mem
    unfold History.grouped at test
    rcases v with ⟨raw,synthetic⟩
    cases raw <;> cases synthetic <;> simp_all [Authentication.Hold.typed]
  rw [ite_eq_right first] at ok
  split at ok
  · rename_i ordinary
    have here : (⟨e.raw,false⟩ : Event) ∈ s.pending := by
      rcases e with ⟨raw,synthetic⟩
      cases synthetic <;> simp_all
    split at ok
    · exact given_handed ok (.passes _ _ _ here ‹_›)
    · exact given_handed ok (.kept _ _ _ here (Bool.eq_false_iff.mpr ‹_›))
  split at ok <;> try contradiction
  refine given_handed ok ?_
  have given := Given.group (s := s) (heard := (· ∈ s.pending)) (ends := ends) ‹_› [] 0 fun _ no => by cases no
  rw [Authentication.Hold.seen_nil] at given
  exact given

/-- The same with weaker conditions, and from a state that differs in nothing that matters here. -/
theorem Handed.mono {s u t : State σ μ ε ρ lim} {out : Output μ ε} {h h' : Event → Prop}
    {e e' : EffectId → Prop} (x : Handed s h e t out) (heard : ∀ v, h v → h' v) (ends : ∀ v, e v → e' v)
    (same : (u.asks,u.keys,u.commands) = (s.asks,s.keys,s.commands) := by rfl)
    (calls : (u.launch,u.advance,u.pointer) = (s.launch,s.advance,s.pointer) := by rfl) : Handed u h' e' t out := by
  simp only [Prod.mk.injEq] at same calls
  obtain ⟨a,b,c⟩ := same
  obtain ⟨d,i,j⟩ := calls
  obtain ⟨asks,x⟩ := x
  refine ⟨asks.trans a.symm,x.imp (fun x => ⟨x.1,x.2.trans b.symm⟩) fun ⟨keys,result,given,shown,eq⟩ =>
    ⟨keys,result,?_,shown,by rw [a]; exact eq⟩⟩
  cases given with
  | launch cfg => rw [← b,← d]; exact .launch _
  | plain rt x plain => rw [← b,← c,← i]; exact .plain _ _ plain
  | answer rt x id now kind here => rw [← b,← c,← i]; exact .answer _ _ _ _ kind (ends _ here)
  | group rt raw now all => rw [← b,← c,← j]; exact .group _ _ _ fun e m => ⟨(all e m).1,heard _ (all e m).2⟩
  | passes rt e now here p => rw [← b,← c,← i]; exact .passes _ _ _ (heard _ here) (by rw [b]; exact p)
  | kept rt e now here p => rw [← b,← c,← i]; exact .kept _ _ _ (heard _ here) (by rw [b]; exact p)

private theorem receive_handed {s t : State σ μ ε ρ lim} {f : Wire.Frame} {b : Option ByteArray} {out : Output μ ε}
    {ends} (ok : receive s f b = .ok (t,out)) (clear : s.session.clear = s.session) :
    Handed s s.Heard ends t out := by
  simp only [receive,bind,Except.bind] at ok
  split at ok <;> try contradiction
  rename_i u got
  have wait (e) (h : e ∈ s.pointerRev.reverseAux u.events) : s.Heard e := by
    rw [List.reverseAux_eq,List.mem_append,List.mem_reverse] at h
    exact h.elim (.inr ∘ .inl) fun h => .inr (.inr ⟨f,b,u,by rw [clear]; exact got,h⟩)
  repeat' split at ok
  all_goals first
    | contradiction
    | exact quiet_handed ok
    | exact (resize_handed (heard := s.Heard) (ends := ends) ok).mono (fun _ => id) (fun _ => id)
    | exact (deliver_handed (ends := ends) ok).mono wait (fun _ => id)

private theorem inspect_handed {s t : State σ μ ε ρ lim} {out : Output μ ε} {ends}
    (ok : inspect s = .ok (t,out)) (clear : s.session.clear = s.session) : Handed s s.Heard ends t out := by
  simp only [inspect,bind,Except.bind] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | exact quiet_handed ok
    | exact (deliver_handed (ends := ends) ok).mono (fun _ h => .inr (.inl (List.mem_reverse.mp h))) (fun _ => id)
    | exact (receive_handed (ends := ends) ok clear).mono (fun _ => id) (fun _ => id)

private theorem proceed_handed {s t : State σ μ ε ρ lim} {input : HostInput μ ρ} {out : Output μ ε} {ends}
    (ok : proceed s input = .ok (t,out)) (clear : s.session.clear = s.session) : Handed s s.Heard ends t out := by
  simp only [proceed,bind,Except.bind] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | exact given_handed ok (.plain _ _ fun e h => by cases h)
    | exact (deliver_handed (ends := ends) ok).mono (fun _ => .inl) (fun _ => id)
    | exact inspect_handed ok clear

private theorem accept_handed {s t : State σ μ ε ρ lim} {input : HostInput μ ρ} {out : Output μ ε}
    (ok : accept s input = .ok (t,out)) (clear : s.session.clear = s.session) :
    Handed s s.Heard (fun id => input = .acknowledge id ∨ ∃ r, input = .effectDone id r) t out := by
  simp only [accept,bind,Except.bind] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | exact quiet_handed ok
    | exact given_handed ok (.plain _ _ fun e h => by cases h; exact ⟨_,rfl⟩)
    | exact given_handed ok (.plain _ _ fun e h => by cases h)
    | exact given_handed ok (.answer _ _ _ _ (.inl rfl) (.inl rfl))
    | exact given_handed ok (.answer _ _ _ _ (.inr ⟨_,rfl⟩) (.inr ⟨_,rfl⟩))
    | exact (inspect_handed ok clear).mono (fun _ => id) (fun _ => id)

/-- `step` gives keys to the program only as `Authentication.Hold` says, and only an input that ends an effect
ends a question. -/
theorem step_handed {s t : State σ μ ε ρ lim} {input : HostInput μ ρ} {out : Output μ ε}
    (ok : step s input = .ok (t,out)) :
    Handed s s.Heard (fun id => input = .acknowledge id ∨ ∃ r, input = .effectDone id r) t out := by
  unfold step at ok
  split at ok <;> try contradiction
  dsimp only at ok
  split at ok
  · repeat' split at ok
    all_goals first
      | contradiction
      | (unfold lose at ok; dsimp only at ok; split at ok
         · exact given_handed ok (.plain _ _ fun e same => by cases same; exact ⟨_,rfl⟩)
         · exact quiet_handed ok)
  split at ok
  · exact (proceed_handed ok rfl).mono (fun _ => id) (fun _ => id)
  · cases input
    case clock now =>
      simp only [accept] at ok
      repeat' split at ok
      all_goals first
        | contradiction
        | exact quiet_handed ok
        | exact given_handed ok (.plain _ _ fun e h => by cases h)
    all_goals exact (accept_handed ok rfl).mono (fun _ => id) (fun _ => id)

/-- The same for a keymap. -/
theorem keymap_handed {s t : State σ μ ε ρ lim} {bytes : ByteArray} {out : Output μ ε}
    (ok : keymap s bytes = .ok (t,out)) : Handed s s.Heard (fun _ => False) t out := by
  simp only [keymap,bind,Except.bind] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | exact (receive_handed ok rfl).mono (fun _ => id) (fun _ => id)

/-- The same after a pipe was used. -/
theorem served_handed {s t : State σ μ ε ρ lim} {out : Output μ ε}
    (ok : served s = .ok (t,out)) : Handed s s.Heard (fun _ => False) t out := by
  unfold served at ok
  split at ok
  all_goals first
    | contradiction
    | exact (receive_handed ok rfl).mono (fun _ => id) (fun _ => id)

/-- The same after a selection was left out. -/
theorem denied_handed {s t : State σ μ ε ρ lim} {source} {out : Output μ ε}
    (ok : denied s source = .ok (t,out)) : Handed s s.Heard (fun _ => False) t out := by
  unfold denied at ok
  split at ok <;> try contradiction
  dsimp only at ok
  split at ok
  · exact (receive_handed ok rfl).mono (fun _ => id) (fun _ => id)
  · exact quiet_handed ok

/-- Text of the clipboard is no text of the keyboard. It passes, whatever is kept away. -/
theorem pasted_handed {s t : State σ μ ε ρ lim} {result : Result ByteArray} {out : Output μ ε}
    (ok : pasted s result = .ok (t,out)) : Handed s s.Heard (fun _ => False) t out := by
  simp only [pasted,bind,Except.bind] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | exact quiet_handed ok
    | exact given_handed ok (.plain _ _ fun e h => by cases ‹Transfer.Reader μ lim› <;> cases h)

/-- A repeat runs the program with the time alone. Its key waits for its turn, like every other. -/
theorem repeated_handed {s t : State σ μ ε ρ lim} {now : Instant} {out : Output μ ε}
    (ok : repeated s now = .ok (t,out)) :
    Handed (s.quieted now) (fun _ => False) (fun _ => False) t out := by
  simp only [repeated,bind,Except.bind] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok
  · split at ok
    · rename_i idle
      exact quiet_handed ok rfl (History.quieted_idle s idle)
    rename_i beats
    split at ok <;> try contradiction
    rename_i u made
    split at ok
    · rename_i none_
      exact quiet_handed ok rfl (History.quieted_again s beats made (History.withheld_nil none_))
    split at ok
    · rename_i away
      exact quiet_handed ok rfl (History.quieted_again s beats made away)
    · rename_i free
      have after := History.quieted_again s beats made (Option.eq_none_iff_forall_ne_some.mpr free)
      have given := Given.plain (s := s.quieted now) (heard := fun _ => False) (ends := fun _ => False)
      exact given_handed ok (by
        show Given _ _ _ (s.keys.rest lim (s.time now)) _
        rw [show s.keys.rest lim (s.time now) = (s.quieted now).keys from after]
        exact given _ _ fun e h => by cases h)
  · rename_i none_
    have idle : s.beat.isNone = true := by
      have : s.runtime = none := Option.eq_none_iff_forall_ne_some.mpr none_
      simp [State.beat,this]
    exact quiet_handed ok rfl (History.quieted_idle s idle)

/-- A repeat runs the program only if its first event passes. -/
theorem repeated_passes {s t : State σ μ ε ρ lim} {now : Instant} {out : Output μ ε}
    (ok : repeated s now = .ok (t,out)) : out.outputs = #[] ∨ ∃ u e, s.session.clear.again now = .ok u ∧ e ∈ u.events ∧
      ((s.keys.rest lim (s.time now)).event lim (s.time now) e.raw).2 = true := by
  simp only [repeated,bind,Except.bind] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | exact .inl (yield_hands ok).2.2
    | skip
  rename_i u made some_ _ free
  cases es : u.events with
  | nil => simp [es] at some_
  | cons e tail =>
    refine .inr ⟨u,e,made,by rw [es]; exact List.mem_cons_self,?_⟩
    have none_ := Option.eq_none_iff_forall_ne_some.mpr free
    simp only [es,List.head?_cons,Option.map_some,Authentication.Hold.withheld] at none_
    split at none_
    · assumption
    · cases none_

/-- A new connection has asked nothing. An earlier one may have (`held`). -/
theorem start_keys {p : Program σ μ ε ρ} {cfg : Config μ lim} {mode : Runtime.Mode μ} {now : Instant}
    {s : State σ μ ε ρ lim} {out : Output μ ε} (ok : start p cfg mode now asks held = .ok (s,out)) :
    s.asks = asks ∧ s.keys = .start held := by
  simp only [start,bind,Except.bind] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | exact ⟨(yield_hands ok).1,(yield_hands ok).2.1⟩

end LeanGtk.Wayland.Backend
