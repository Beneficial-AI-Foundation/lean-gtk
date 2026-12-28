import LeanGtk.Backend.Interface
import LeanGtk.Widgets.WindowControls
import LeanGtk.Backend.Wayland.Session

/-! # Pure Wayland runtime bridge (Plan.md §3.4, §4.10 B-6, B-8, B-9)

Use the frozen interface for fragments and runtime inputs. Consume each
successor's session.operations with the matching display bytes. When
keymapBytes is present, supply exactly that descriptor payload via keymap
before the next normal step. Drain more with pump. On terminal exit or
transport failure disconnect and release all remaining mappings and fds.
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
  private descriptor : Option (Wire.Frame × Nat) := none
  private pending : List Event := []
  private next : Option (HostInput μ ρ) := none
  private commands : List (Cmd μ ε) := []
  private installed : Geometry
  private confirmation : Option μ := none
  private previous : Option (Snapshot.Context lim × LeanGtk.Presentation.Target) := none

/-- Required size of the next keyboard descriptor, independent of which
byte fragment carried the descriptor. No payload is a wire argument. -/
def State.keymapBytes (s : State σ μ ε ρ lim) := s.descriptor.map Prod.snd

/-- The transport has not reported the end of the connection. -/
def State.connected (s : State σ μ ε ρ lim) : Bool := !s.disconnected

private def bad := Error.protocol "Wayland backend"

private def immediate (s : State σ μ ε ρ lim) :=
  s.inspect || !s.pending.isEmpty || s.next.isSome || s.confirmation.isSome

private def yieldTurn (s : State σ μ ε ρ lim) (outputs : Array (HostOutput μ ε) := #[]) :
    Result (State σ μ ε ρ lim × Output μ ε) := do
  let more := s.exit.isNone && s.descriptor.isNone && immediate s
  let idle := !more && s.exit.isNone && s.descriptor.isNone
  -- The shape of the pointer waits until all input that arrived is handled. So it is the newest.
  let session ← if s.disconnected then pure s.session.clear
    else if s.exit.isSome then s.session.finish
    else if idle then do (← s.session.flush).showPointer
    else s.session.flush
  return ({s with session},{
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
    events := routed.events,errors := routed.errors}
  let work := Runtime.update mode p rt incoming commands
  Runtime.finish incoming work (Runtime.publish mode p incoming work)

/-- Start discovery. The program and its first timer epoch start at the
initial acknowledged configure, using the last host clock sample. -/
def start (p : Program σ μ ε ρ) (cfg : Config μ lim) (mode : Runtime.Mode μ := .ordinary)
    (now : Instant := 0) : Result (State σ μ ε ρ lim × Output μ ε) := do
  if lim.eventQueue == 0 || lim.msgsPerFrame == 0 then throw (bad "empty runtime budget")
  let session ← Session.start lim cfg.endian cfg.width cfg.height
  yieldTurn {
    cfg,session,epoch := now,installed := session.geometry
    launch := Runtime.startWith mode p,pointer := pointer mode p
    advance := fun rt e cmds => Runtime.stepWith mode p rt e cmds}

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

private def commit (s : State σ μ ε ρ lim) (result : Runtime.State σ μ lim × HostOutput μ ε) :
    Result (State σ μ ε ρ lim × Output μ ε) := do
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
  let previous := if out.published || rt.closed then none else s.previous
  let (rt,previous) := match previous with
    | some (ctx,t) =>
      if next.isNone then ({rt with cfg.context := ctx,cfg.target := t,beforeScale := none},none)
      else (rt,previous)
    | none => (rt,none)
  let t := {s with
    confirmation := if rt.closing || rt.closed then none else s.confirmation
    session,runtime := some rt,commands := out.retryCommands,pending,next,installed,previous
    wake := out.wakeAt.map (s.epoch + ·),exit := out.exit}
  let external := {out with present := #[],retryCommands := [],retry := [],wakeAt := none,exit := none}
  yieldTurn t #[external]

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
  commit t (s.advance staged (.native (.window (.resized size))) s.commands)

private def deliver (s : State σ μ ε ρ lim) :
    Result (State σ μ ε ρ lim × Output μ ε) := do
  let some rt := s.runtime | throw (bad "input before configure")
  let e :: rest := s.pending | throw (bad "empty delivery")
  if !e.synthetic && (e.raw matches .pointer _ | .scroll _) then
    let group := s.pending.takeWhile fun v =>
      !v.synthetic && (v.raw matches .pointer _ | .scroll _)
    return ← commit {s with pending := s.pending.drop group.length}
      (s.pointer rt (group.map (·.raw)) s.commands)
  if !e.synthetic then return ← commit {s with pending := rest} (s.advance rt (.native e.raw) s.commands)
  let repairs := s.pending.takeWhile (·.synthetic)
  if repairs != Validator.repairs lim rt.host.route.stream then throw (bad "inconsistent cancellation")
  commit {s with pending := s.pending.drop repairs.length} (s.pointer rt [] s.commands)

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
    | some (.keymap n) => yieldTurn {t with descriptor := some (frame,n)}
    -- Nothing copies yet, so no source can be asked. Never take this descriptor for a keymap.
    | some (.sink _) | some .discard => throw (bad "descriptor for a clipboard text")
    | none => receive t frame none

/-- Consume the oldest descriptor exactly once. Always close that fd in
the driver, including on error. Drain the resulting turn like a normal step. -/
def keymap (state : State σ μ ε ρ lim) (bytes : ByteArray) :
    Result (State σ μ ε ρ lim × Output μ ε) := do
  let some (frame,size) := state.descriptor | throw (bad "unexpected descriptor")
  if bytes.size != size then throw (bad "wrong descriptor size")
  receive {state with session := state.session.clear,descriptor := none} frame (some bytes)

-- Go on with work that is left from an earlier input.
private def proceed (s : State σ μ ε ρ lim) (input : HostInput μ ρ) :
    Result (State σ μ ε ρ lim × Output μ ε) := do
  let .pump := input | throw (bad "pump required")
  if let some e := s.next then
    let some rt := s.runtime | throw (bad "continuation without runtime")
    return ← commit s (s.advance rt e s.commands)
  if let some msg := s.confirmation then
    let some rt := s.runtime | throw (bad "confirmation without runtime")
    let offered := Host.enqueue rt.host [msg]
    if !offered.retry.isEmpty then throw (bad "undrained confirmation queue")
    return ← commit {s with confirmation := none}
      (s.advance {rt with host := offered.state} .pump s.commands)
  if !s.pending.isEmpty then return ← deliver s
  inspect s

-- Take a new input. Nothing else is left to do.
private def accept (s : State σ μ ε ρ lim) (input : HostInput μ ρ) :
    Result (State σ μ ε ρ lim × Output μ ε) := do
  match input with
  | .display b =>
    lim.check .displayReply (s.buffered.size + b.size)
    inspect {s with buffered := s.buffered ++ b}
  | .native (.window .disconnected) | .native (.window .closed) =>
    let t := {s with disconnected := input matches .native (.window .disconnected)}
    let some rt := s.runtime | return ← yieldTurn {t with exit := some 0}
    commit t (s.advance rt input s.commands)
  | .native (.window .expose) | .clock _ | .appearance _ | .effectDone .. | .taskDone .. |
      .acknowledge .. | .pump =>
    let some rt := s.runtime | do
      if let .clock now := input then return ← yieldTurn {s with epoch := max s.epoch now}
      if let .pump := input then return ← yieldTurn s
      throw (bad "input before configure")
    let e := match input with
      | .clock now => HostInput.clock (now - s.epoch)
      | _ => input
    commit s (s.advance rt e s.commands)
  | _ => throw (bad "unvalidated host input")

-- The connection is gone while a frame waits for its descriptor.
private def lose (s : State σ μ ε ρ lim) (input : HostInput μ ρ) :
    Result (State σ μ ε ρ lim × Output μ ε) := do
  let t := {s with disconnected := true,descriptor := none,buffered := {},offset := 0,inspect := false}
  let some rt := s.runtime | return ← yieldTurn {t with exit := some 0}
  commit t (s.advance rt input s.commands)

/-- One framed event or runtime budget per turn. A local exposure
invalidates a compositor copy. All pointer, keyboard and geometry samples
must arrive through a checked display frame. -/
def step (state : State σ μ ε ρ lim) (input : HostInput μ ρ) :
    Result (State σ μ ε ρ lim × Output μ ε) :=
  if state.exit.isSome then .error (bad "window has exited")
  else
    let s := {state with session := state.session.clear}
    if s.descriptor.isSome then
      if input matches .native (.window .disconnected) then lose s input
      else .error (bad "descriptor required")
    else if immediate s then proceed s input
    else accept s input

/-- The same transition for wire scripts and the native driver. -/
def interface : Interface (State σ μ ε ρ lim) μ ε ρ := ⟨step⟩

/-! ## What becomes of the pointer -/

/-- The shapes that the runtime reports in a turn. -/
def told (out : Output μ ε) : List PointerShape := out.outputs.toList.filterMap (·.pointer)

/-- The driver may wait for the compositor or the clock now. -/
def Rests (t : State σ μ ε ρ lim) (out : Output μ ε) : Prop :=
  out.more = false ∧ out.exit = none ∧ t.keymapBytes = none ∧ t.connected = true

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
does with the state: `step`, and `keymap` after a descriptor was read. -/
inductive Turns : State σ μ ε ρ lim → List (Output μ ε) → State σ μ ε ρ lim → Prop where
  | refl (s : State σ μ ε ρ lim) : Turns s [] s
  | step {s t u : State σ μ ε ρ lim} {outs : List (Output μ ε)} {out : Output μ ε} (h : Turns s outs t)
      (input : HostInput μ ρ) (ok : Backend.step t input = .ok (u,out)) : Turns s (outs ++ [out]) u
  | keymap {s t u : State σ μ ε ρ lim} {outs : List (Output μ ε)} {out : Output μ ε} (h : Turns s outs t)
      (bytes : ByteArray) (ok : Backend.keymap t bytes = .ok (u,out)) : Turns s (outs ++ [out]) u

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
    simp_all [State.keymapBytes]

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

private theorem commit_answered {s t : State σ μ ε ρ lim}
    {result : Runtime.State σ μ lim × HostOutput μ ε} {out : Output μ ε}
    (ok : commit s result = .ok (t,out)) : Answered s.session t out := by
  obtain ⟨rt,host⟩ := result
  simp only [commit,bind,Except.bind] at ok
  repeat' split at ok
  all_goals try contradiction
  all_goals
    refine yieldTurn_answered ok host.pointer ?_ (by cases host.pointer <;> rfl) ?_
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
      exact h

/-- So is a frame with a descriptor. -/
theorem keymap_turn {s t : State σ μ ε ρ lim} {bytes : ByteArray} {out : Output μ ε}
    (ok : keymap s bytes = .ok (t,out)) : Turn s t out := by
  simp only [keymap,bind,Except.bind] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | (have h := receive_turn ok; exact .inr ⟨_,_,h⟩)

/-- A new connection has the state of a new window. -/
theorem start_cursor {p : Program σ μ ε ρ} {cfg : Config μ lim} {mode : Runtime.Mode μ} {now : Instant}
    {s : State σ μ ε ρ lim} {out : Output μ ε} (ok : start p cfg mode now = .ok (s,out)) :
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

end LeanGtk.Wayland.Backend
