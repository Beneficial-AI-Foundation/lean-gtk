import LeanGtk.Backend.X11.Ids
import LeanGtk.Backend.X11.Sequence

/-! # Resource checks on typed X11 requests (Plan.md §4.10 B-4, B-5)

Operations carry numeric wire IDs. Callers also supply the handles they intend
to use, so a stale generation cannot silently resolve to a newly reused ID.
Creation with ID zero asks for allocation. The guard inspects the final request,
including LISTofVALUE words in [protocol](https://www.x.org/releases/X11R7.7/doc/xproto/x11protocol.html)
mask order. Setup roots, visuals and default colormaps have no local handles.
-/

namespace LeanGtk.X11.Resources
open Wire Ids

/-- The protocol distinguishes DRAWABLE from the individual resource kinds.
Visual IDs are always taken from setup. -/
inductive Role where
  | exactKind (kind : Kind)
  | drawable
  | visual
  deriving DecidableEq, Repr

/-- One actual ID field, including those embedded in masks. -/
structure Operand where
  role : Role
  id : UInt32
  deriving DecidableEq, Repr

/-- A local authority must match both wire number and permitted class. -/
def Operand.matches (o : Operand) (h : Handle) : Bool :=
  h.id == o.id && match o.role with
  | .exactKind k => h.kind == k
  | .drawable => h.kind == .window || h.kind == .pixmap
  | .visual => false

/-- Server exceptions are explicit and disjoint from the client's grant. -/
def Operand.server (o : Operand) (info : Setup.Info) (g : Grant) : Bool :=
  o.id != 0 && !g.accepts o.id && info.screens.any fun screen =>
    match o.role with
    | .exactKind .window | .drawable => screen.root == o.id
    | .exactKind .colormap => screen.defaultColormap == o.id
    | .visual => screen.depths.any fun d => d.visuals.any (fun v => v.id == o.id)
    | _ => false

/-- Allocations and frees are separate from normal references. A window's
parent is also an ordinary window reference. -/
inductive Action where
  | use
  | create (kind : Kind) (id : UInt32) (parent : Option UInt32)
  | destroy (kind : Kind) (id : UInt32)
  deriving DecidableEq, Repr

/-- Complete resource interpretation of an operation. -/
structure Description where
  refs : List Operand
  action : Action := .use
  deriving DecidableEq, Repr

private def ref (k : Kind) (id : UInt32) : Operand := ⟨.exactKind k,id⟩
private def win := ref .window
private def draw (id : UInt32) : Operand := ⟨.drawable,id⟩
private def optional (o : Operand) : List Operand := if o.id == 0 then [] else [o]
private def uses (refs : List Operand) : Description := {refs}
private def newId (k : Kind) (id : UInt32) (refs : List Operand) : Description :=
  ⟨refs,.create k id none⟩
private def free (k : Kind) (id : UInt32) : Description := ⟨[],.destroy k id⟩

private def word (b : ByteArray) (i : Nat) : Option UInt32 :=
  ((Bytes.Reader.ofBytesAt b (4*i)).u32le.toOption).map Prod.fst

private def maskRefs (v : Values) (bits : Nat) (get : Nat → UInt32 → List Operand) :
    Option (List Operand) := do
  guard (v.valid bits)
  let mut idx := 0
  let mut refs := []
  for bit in [:bits] do
    if v.mask.toNat.testBit bit then
      let id ← word v.words idx
      refs := get bit id ++ refs
      idx := idx + 1
  return refs.reverse

private def windowAttrs (v : Values) := maskRefs v 15 fun bit id =>
  match bit with
  | 0 => if id == 1 then [] else optional (ref .pixmap id)
  | 2 => optional (ref .pixmap id)
  | 13 => optional (ref .colormap id)
  | 14 => optional (ref .cursor id)
  | _ => []

private def gcAttrs (v : Values) := maskRefs v 23 fun bit id =>
  match bit with
  | 10 | 11 => [ref .pixmap id]
  | 14 => [ref .font id]
  | 19 => optional (ref .pixmap id)
  | _ => []

private def propertyRole : UInt32 → Option Role
  | 7 => some (.exactKind .colormap)
  | 8 => some (.exactKind .cursor)
  | 17 => some .drawable
  | 18 => some (.exactKind .font)
  | 20 => some (.exactKind .pixmap)
  | 32 => some .visual
  | 33 => some (.exactKind .window)
  | _ => none

-- Predefined XID properties and the ICCCM WM_HINTS structure have known
-- layouts. Other property payloads are application data, opaque to core X11.
private def propertyRefs (lim : Limits) (ty : UInt32) (format : UInt8) (b : ByteArray) :
    Option (List Operand) := do
  if ty == 35 then
    guard (format == 32 && b.size == 36)
    let flags ← word b 0
    let mut refs := []
    for (bit,idx,k) in [(2,3,Kind.pixmap),(3,4,.window),(5,7,.pixmap),(6,8,.window)] do
      if flags.toNat.testBit bit then refs := ref k (← word b idx) :: refs
    return refs
  let some role := propertyRole ty | return []
  guard (format == 32 && b.size % 4 == 0 && b.size / 4 ≤ lim.eventQueue)
  let mut refs := []
  for i in [:b.size / 4] do
    refs := optional ⟨role, ← word b i⟩ ++ refs
  return refs.reverse

private def window (lim : Limits) (op : WindowRequest) : Option Description := do
  match op with
  | .createWindow _ id p _ _ _ _ _ _ visual attrs =>
    return ⟨win p :: optional ⟨.visual,visual⟩ ++ (← windowAttrs attrs), .create .window id (some p)⟩
  | .changeWindowAttributes w attrs => return uses (win w :: (← windowAttrs attrs))
  | .destroyWindow w => return free .window w
  | .destroySubwindows .. | .changeSaveSet .. | .reparentWindow .. => none
  | .getWindowAttributes w | .mapWindow w | .mapSubwindows w | .unmapWindow w
  | .unmapSubwindows w | .circulateWindow _ w | .queryTree w | .deleteProperty w ..
  | .getProperty _ w .. | .listProperties w | .convertSelection w ..
  | .grabKeyboard _ w .. | .queryPointer w => return uses [win w]
  | .configureWindow w mask data =>
    let refs ← maskRefs ⟨mask.toUInt32,data⟩ 7 fun bit id =>
      if bit == 5 then [win id] else []
    return uses (win w :: refs)
  | .getGeometry d => return uses [draw d]
  | .internAtom .. | .getAtomName .. | .getSelectionOwner .. | .ungrabPointer ..
  | .ungrabKeyboard .. | .getInputFocus => return uses []
  | .changeProperty _ w _ ty fmt data =>
    return uses (win w :: (← propertyRefs lim ty fmt data))
  | .setSelectionOwner w .. => return uses (optional (win w))
  | .sendEvent _ dst _ b =>
    guard (b.size == 32 && b[0]? == some 33 && [some (8 : UInt8),some 16,some 32].contains b[1]?)
    let eventWindow ← word b 1
    let atom ← word b 2
    guard (atom != 0)
    return uses (win eventWindow :: (if dst ≤ 1 then [] else [win dst]))
  | .grabPointer _ w _ _ _ confine cursor _ =>
    return uses (win w :: optional (win confine) ++ optional (ref .cursor cursor))
  | .translateCoordinates src dst .. => return uses [win src,win dst]
  | .setInputFocus _ w _ => return uses (if w ≤ 1 then [] else [win w])
  | .createColormap _ id w visual => return newId .colormap id [win w,⟨.visual,visual⟩]
  | .freeColormap id => return free .colormap id

private def graphics (op : GraphicsRequest) : Option Description := do
  match op with
  | .queryKeymap | .queryExtension .. | .getKeyboardMapping .. | .getModifierMapping
  | .noOperation | .bigRequestsEnable .. => return uses []
  | .openFont id _ => return newId .font id []
  | .closeFont id => return free .font id
  | .createPixmap _ id d .. => return newId .pixmap id [draw d]
  | .freePixmap id => return free .pixmap id
  | .createGC id d attrs => return newId .gc id (draw d :: (← gcAttrs attrs))
  | .changeGC id attrs => return uses (ref .gc id :: (← gcAttrs attrs))
  | .copyGC src dst _ => return uses [ref .gc src, ref .gc dst]
  | .setDashes gc .. | .setClipRectangles _ gc .. => return uses [ref .gc gc]
  | .freeGC id => return free .gc id
  | .clearArea _ w .. => return uses [win w]
  | .copyArea src dst gc .. => return uses [draw src, draw dst, ref .gc gc]
  | .putImage _ d gc .. => return uses [draw d,ref .gc gc]
  | .getImage _ d .. | .queryBestSize _ d .. => return uses [draw d]
  | .createCursor id src mask .. =>
    return newId .cursor id (ref .pixmap src :: optional (ref .pixmap mask))
  | .createGlyphCursor id src mask .. =>
    return newId .cursor id (ref .font src :: optional (ref .font mask))
  | .freeCursor id => return free .cursor id
  | .recolorCursor id .. => return uses [ref .cursor id]

-- The server keeps a segment until its detach, independent of any window.
private def shared : Shm.Operation → Description
  | .queryVersion => uses []
  | .attachFd id => newId .segment id []
  | .detach id => free .segment id
  | .putImage p => uses [draw p.drawable,ref .gc p.gc,ref .segment p.segment]

-- An event context belongs to one window. The client ends it before it destroys the window.
private def presented : PresentExt.Operation → Description
  | .queryVersion => uses []
  | .select context window true => newId .context context [win window]
  | .select context window false => ⟨[win window],.destroy .context context⟩
  | .notify n => uses [win n.window]

/-- Inspect the typed operation itself. Reject unknown event layouts and
operations that would invalidate tracked ancestry. -/
def inspect (lim : Limits) : Sequence.Operation → Option Description
  | .window op => if op.valid then window lim op else none
  | .graphics op => if op.valid then graphics op else none
  | .randr _ root _ _ => some (uses [win root])
  | .shm _ op => if op.valid then some (shared op) else none
  | .present _ op => if op.valid then some (presented op) else none
  -- The keyboard is no resource of a client, and no window is named.
  | .xkb _ op => if op.valid then some (uses []) else none
  | .keySymbols .. => some (uses [])

variable {lim : Limits}

/-- Result of a resource-table transition for a single absolute serial. -/
structure Update (lim : Limits) where
  ids : Ids.State lim
  created : Option Handle

/-- An owned parent is recorded by generation. Only server roots and
non-window creates omit it. -/
def Parent (info : Setup.Info) (s : Ids.State lim) (auth : List Handle)
    (id : Option UInt32) (p : Option Handle) : Prop :=
  match id,p with
  | none,none => True
  | some x,none => (win x).server info s.grant
  | some x,some h => h ∈ auth ∧ h.id = x ∧ h.kind = .window
  | _,_ => False

/-- Exact table action behind an operation, including generation and ID agreement. -/
inductive Applied (info : Setup.Info) (s : Ids.State lim) (serial : Nat) (auth : List Handle) :
    Action → Update lim → Prop
  | use {t} (ok : s.use serial auth = .ok t) : Applied info s serial auth .use ⟨t,none⟩
  | create {t h k p parent} (hp : Parent info s auth parent p)
      (ok : s.create serial k auth p = .ok (t,h)) :
      Applied info s serial auth (.create k h.id parent) ⟨t,some h⟩
  | destroy {t h} (owns : h ∈ auth) (ok : s.destroy serial h = .ok t) :
      Applied info s serial auth (.destroy h.kind h.id) ⟨t,none⟩

private def invalid : Error := .invalidArgument "invalid or unsupported X11 resource operand"

private def selectParent (info : Setup.Info) (s : Ids.State lim) (auth : List Handle)
    (parent : Option UInt32) : Result { p // Parent info s auth parent p } :=
  match parent with
  | none => .ok ⟨none, trivial⟩
  | some id =>
    if root : (win id).server info s.grant then .ok ⟨none,root⟩
    else match hit : auth.find? (fun h => h.id == id && h.kind == .window) with
    | none => .error invalid
    | some h =>
      have eq : h.id = id ∧ h.kind = .window := by simpa using List.find?_some hit
      .ok ⟨some h,List.mem_of_find?_eq_some hit,eq⟩

private def applyAction (info : Setup.Info) (s : Ids.State lim) (n : Nat)
    (auth : List Handle) (a : Action) : Result { u // Applied info s n auth a u } :=
  match a with
  | .use =>
    match ok : s.use n auth with
    | .error e => .error e
    | .ok t => .ok ⟨⟨t,none⟩,.use ok⟩
  | .create k id parent =>
    match selectParent info s auth parent with
    | .error e => .error e
    | .ok p =>
      match ok : s.create n k auth p.val with
      | .error e => .error e
      | .ok (t,h) =>
        if eq : h.id = id then
          .ok ⟨⟨t,some h⟩,eq ▸ Applied.create p.property ok⟩
        else .error invalid
  | .destroy k id =>
    match hit : auth.find? (fun h => h.id == id && h.kind == k) with
    | none => .error invalid
    | some h =>
      match ok : s.destroy n h with
      | .error e => .error e
      | .ok t =>
        have eq : h.id = id ∧ h.kind = k := by simpa using List.find?_some hit
        .ok ⟨⟨t,none⟩,eq.1 ▸ eq.2 ▸ Applied.destroy (List.mem_of_find?_eq_some hit) ok⟩

-- An allocation preview only supplies the numeric ID. Discard the preview
-- table and perform the real allocation with every parent and reference.
private def allocate (s : Ids.State lim) (serial : Nat) (k : Kind) : Result UInt32 := do
  let (_,h) ← s.create serial k
  return h.id

private def fill (s : Ids.State lim) (serial : Nat) (op : Sequence.Operation) :
    Result Sequence.Operation := do
  match op with
  | .window (.createWindow d 0 p x y w h b c v a) =>
    return .window (.createWindow d (← allocate s serial .window) p x y w h b c v a)
  | .window (.createColormap a 0 w v) =>
    return .window (.createColormap a (← allocate s serial .colormap) w v)
  | .graphics (.openFont 0 name) => return .graphics (.openFont (← allocate s serial .font) name)
  | .graphics (.createPixmap d 0 src w h) =>
    return .graphics (.createPixmap d (← allocate s serial .pixmap) src w h)
  | .graphics (.createGC 0 src a) =>
    return .graphics (.createGC (← allocate s serial .gc) src a)
  | .graphics (.createCursor 0 src mask a b c d e f x y) =>
    return .graphics (.createCursor (← allocate s serial .cursor) src mask a b c d e f x y)
  | .graphics (.createGlyphCursor 0 src mask sc mc a b c d e f) =>
    return .graphics (.createGlyphCursor (← allocate s serial .cursor) src mask sc mc a b c d e f)
  | .shm e (.attachFd 0) => return .shm e (.attachFd (← allocate s serial .segment))
  | .present e (.select 0 window true) =>
    return .present e (.select (← allocate s serial .context) window true)
  | _ => return op

/-- Tentative request and table. Commit only when the request is queued. -/
structure Prepared (lim : Limits) extends Update lim where
  op : Sequence.Operation

/-- Every numeric operand is either a setup exception or a matching live
generation supplied by the caller. -/
def Authorized (info : Setup.Info) (s : Ids.State lim) (auth : List Handle)
    (o : Operand) : Prop :=
  o.server info s.grant ∨ ∃ h ∈ auth, o.matches h ∧ s.Live h ∧ s.grant.accepts h.id

/-- The submitted operation itself determines all references and the table action. -/
def Checked (info : Setup.Info) (s : Ids.State lim) (serial : Nat)
    (auth : List Handle) (p : Prepared lim) : Prop :=
  (grant info.resourceBase info.resourceMask).toOption = some s.grant ∧
  (∀ h ∈ auth, s.Live h) ∧
  ∃ d, inspect lim p.op = some d ∧ (∀ o ∈ d.refs, Authorized info s auth o) ∧
    Applied info s serial auth d.action p.toUpdate

private def validate (info : Setup.Info) (s : Ids.State lim) (serial : Nat)
    (auth : List Handle) (op : Sequence.Operation) :
    Result { p // Checked info s serial auth p } :=
  if live : auth.all s.live then
   if hg : (grant info.resourceBase info.resourceMask).toOption = some s.grant then
    match desc : inspect lim op with
    | none => .error invalid
    | some d =>
      if good : d.refs.all fun o => o.server info s.grant ||
          auth.any (fun h => o.matches h && s.live h && s.grant.accepts h.id) then
        have refs : ∀ o ∈ d.refs, Authorized info s auth o := by
          simpa only [List.all_eq_true,Bool.or_eq_true,List.any_eq_true,
            Bool.and_eq_true,Ids.State.live_iff,and_assoc,Authorized] using good
        match applyAction info s serial auth d.action with
        | .error e => .error e
        | .ok u => .ok ⟨⟨u.val,op⟩,hg,
          by simpa only [List.all_eq_true,Ids.State.live_iff] using live, d,desc,refs,u.property⟩
      else .error invalid
   else .error invalid
  else .error invalid

/-- Fill zero creation IDs and validate the final typed operation against setup,
the exact authority list and the sequence queue's next absolute serial. -/
def prepare (info : Setup.Info) (s : Ids.State lim) (seq : Sequence.State)
    (op : Sequence.Operation) (auth : List Handle := []) : Result (Prepared lim) := do
  let actual ← fill s seq.next op
  return (← validate info s seq.next auth actual).val

/-- Successful preparation verifies the post-allocation operation. -/
theorem prepare_checked (info : Setup.Info) (s : Ids.State lim) (seq : Sequence.State)
    (op : Sequence.Operation) (auth : List Handle) (p : Prepared lim)
    (ok : prepare info s seq op auth = .ok p) : Checked info s seq.next auth p := by
  simp only [prepare,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i u _
  cases ok
  exact u.property

/-- A single emitted packet. A sync packet never publishes tentative IDs. -/
structure Submitted (lim : Limits) extends Prepared lim where
  sent : Sequence.Sent

/-- Typed encoding selected by the sequence queue. -/
def encoded (lim : Limits) (caps : Request.Caps) : Sequence.Operation → Result ByteArray
  | .window w => w.encode lim caps
  | .graphics g => g.encode lim caps
  | .randr e root v x => RandR.encode lim caps e root v x
  | .shm e x => x.encode lim caps e
  | .present e x => x.encode lim caps e
  | .xkb e x => x.encode lim caps e
  | .keySymbols e .. => XkbMap.encode lim caps e.opcode

/-- A non-barrier sequence commit contains exactly the bytes of its typed operation. -/
theorem packet_ok {seq : Sequence.State} {caps : Request.Caps} {op : Sequence.Operation}
    {tag : Nat} {x : Sequence.Sent} (ok : seq.issue lim caps op tag = .ok (some x))
    (normal : x.entry.sync = false) : encoded lim caps op = .ok x.bytes := by
  unfold Sequence.State.issue at ok
  split at ok <;> try cases ok
  split at ok <;> try cases ok
  split at ok <;> try cases ok
  split at ok
  · split at ok <;> try cases ok
    cases normal
  · split at ok <;> try cases ok
    split at ok <;> try cases ok
    rename_i bytes eq
    cases op <;> exact eq

/-- A submitted packet is the typed operation exposed to the caller. Sync
packets are harmless focus queries, all others carry a real validation. -/
def Submitted.Valid (info : Setup.Info) (s : Ids.State lim) (seq : Sequence.State)
    (caps : Request.Caps) (auth : List Handle) (tag : Nat) (out : Submitted lim) : Prop :=
  seq.issue lim caps out.op tag = .ok (some out.sent) ∧
  out.sent.serial = seq.next ∧ encoded lim caps out.op = .ok out.sent.bytes ∧
  (if out.sent.entry.sync then
    out.ids = s ∧ out.created = none ∧ out.op = .window .getInputFocus
   else Checked info s seq.next auth out.toPrepared)

private def submit (info : Setup.Info) (s : Ids.State lim) (seq : Sequence.State)
    (caps : Request.Caps) (op : Sequence.Operation) (auth : List Handle) (tag : Nat) :
    Result (Option { x // Submitted.Valid info s seq caps auth tag x }) := do
  if seq.locked then return none
  if hb : Sequence.needsBarrier seq lim then
    match ok : seq.issue lim caps (.window .getInputFocus) tag with
    | .error e => throw e
    | .ok none => return none
    | .ok (some x) =>
      have facts := Sequence.State.issue_ok ok
      have sync : x.entry.sync = true := by rw [facts.2.2.2.2.2.2.1, ite_eq_left hb]; rfl
      return some ⟨⟨⟨⟨s,none⟩,.window .getInputFocus⟩,x⟩,ok,facts.1,
        facts.2.2.2.2.2.2.2 sync,by simp [sync]⟩
  else
    match prep : prepare info s seq op auth with
    | .error e => throw e
    | .ok p =>
      match ok : seq.issue lim caps p.op tag with
      | .error e => throw e
      | .ok none => return none
      | .ok (some x) =>
        have facts := Sequence.State.issue_ok ok
        have normal : x.entry.sync = false := by
          rw [facts.2.2.2.2.2.2.1, ite_eq_right hb]
          cases p.op <;> rfl
        return some ⟨⟨p,x⟩,ok,facts.1,packet_ok ok normal,by
          simpa only [normal,Bool.false_eq_true,↓reduceIte] using prepare_checked _ _ _ _ _ _ prep⟩

/-- Submit through the bounded sequence queue. Commit the returned IDs and
sent.state together when queuing sent.bytes. Retry the original request after
a sync reply. A blocked queue returns none and leaves both tables unchanged. -/
def issue (info : Setup.Info) (s : Ids.State lim) (seq : Sequence.State) (caps : Request.Caps)
    (op : Sequence.Operation) (auth : List Handle := []) (tag : Nat := 0) :
    Result (Option (Submitted lim)) := do
  return (← submit info s seq caps op auth tag).map Subtype.val

/-- Validate actual output bytes and distinguish barriers from committed operations. -/
theorem issue_ok (info : Setup.Info) (s : Ids.State lim) (seq : Sequence.State)
    (caps : Request.Caps) (op : Sequence.Operation) (auth : List Handle) (tag : Nat)
    (out : Submitted lim) (ok : issue info s seq caps op auth tag = .ok (some out)) :
    Submitted.Valid info s seq caps auth tag out := by
  simp only [issue,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  rename_i v _
  cases v with
  | none => cases ok
  | some u =>
    cases ok
    exact u.property

/-- The question for an extension, or a request to XKB. They create nothing, so no ID is filled in. -/
def negotiates : Sequence.Operation → Bool
  | .graphics (.queryExtension _) | .xkb .. | .keySymbols .. => true
  | _ => false

private theorem issue_filled {info : Setup.Info} {s : Ids.State lim} {seq : Sequence.State}
    {caps : Request.Caps} {op : Sequence.Operation} {auth : List Handle} {tag : Nat}
    {out : Submitted lim} (ok : issue info s seq caps op auth tag = .ok (some out))
    (normal : out.sent.entry.sync = false) : fill s seq.next op = .ok out.op := by
  simp only [issue,submit,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  rename_i v eq
  cases v with
  | none => cases ok
  | some u =>
    cases ok
    split at eq
    · cases eq
    split at eq
    · split at eq <;> try contradiction
      · cases eq
      · rename_i barrier x sent
        cases eq
        have facts := Sequence.State.issue_ok sent
        rw [facts.2.2.2.2.2.2.1,ite_eq_left barrier] at normal
        cases normal
    · split at eq <;> try contradiction
      rename_i p prep
      split at eq <;> try contradiction
      · cases eq
      · cases eq
        simp only [prepare,bind,Except.bind,pure,Except.pure] at prep
        split at prep <;> try contradiction
        rename_i actual f
        split at prep <;> try contradiction
        rename_i v checked
        cases prep
        have same : v.val.op = actual := by
          unfold validate at checked
          repeat' split at checked
          all_goals first | contradiction | (cases checked; rfl)
        rw [same]
        exact f

/-- Filling creation identifiers does not change the window operation's
opcode. A synchronization packet instead uses GetInputFocus. -/
theorem issue_window_opcode {info : Setup.Info} {s : Ids.State lim} {seq : Sequence.State}
    {caps : Request.Caps} {op : WindowRequest} {auth : List Handle} {tag : Nat}
    {out : Submitted lim} (ok : issue info s seq caps (.window op) auth tag = .ok (some out))
    (normal : out.sent.entry.sync = false) :
    ∃ actual, out.op = .window actual ∧ actual.opcode = op.opcode := by
  have filled (n : Nat) (actual : Sequence.Operation) (f : fill s n (.window op) = .ok actual) :
      ∃ a, actual = .window a ∧ a.opcode = op.opcode := by
    unfold fill at f
    generalize eq : Sequence.Operation.window op = op' at f
    split at f
    case h_10 => cases f; exact ⟨_,eq.symm,rfl⟩
    all_goals
      cases eq <;> try contradiction
    all_goals
      simp only [bind,Except.bind,pure,Except.pure] at f
      split at f <;> cases f
      exact ⟨_,rfl,rfl⟩
  exact filled _ _ (issue_filled ok normal)

/-- A new segment gets its identifier, and the request is otherwise sent as it was given. -/
theorem issue_attach {info : Setup.Info} {s : Ids.State lim} {seq : Sequence.State}
    {caps : Request.Caps} {e : Shm.Extension} {auth : List Handle} {tag : Nat}
    {out : Submitted lim} (ok : issue info s seq caps (.shm e (.attachFd 0)) auth tag = .ok (some out))
    (normal : out.sent.entry.sync = false) : ∃ id, out.op = .shm e (.attachFd id) := by
  have f := issue_filled ok normal
  simp only [fill,bind,Except.bind,pure,Except.pure] at f
  split at f <;> try contradiction
  exact ⟨_,(Except.ok.inj f).symm⟩

/-- Such a request is sent as it was given, and no other request becomes one. -/
theorem issue_negotiates (info : Setup.Info) (s : Ids.State lim) (seq : Sequence.State)
    (caps : Request.Caps) (op : Sequence.Operation) (auth : List Handle) (tag : Nat)
    (out : Submitted lim) (ok : issue info s seq caps op auth tag = .ok (some out))
    (normal : out.sent.entry.sync = false)
    (h : negotiates op = true ∨ negotiates out.op = true) : out.op = op := by
  have filled (n : Nat) (op' : Sequence.Operation) (f : fill s n op = .ok op')
      (h : negotiates op = true ∨ negotiates op' = true) : op' = op := by
    unfold fill at f
    split at f
    case h_10 => cases f; rfl
    all_goals
      simp only [bind,Except.bind,pure,Except.pure] at f
      split at f <;> cases f
      simp [negotiates] at h
  exact filled _ _ (issue_filled ok normal) h

/-- RandR has no resource placeholder. Only a forced synchronization can
replace the requested operation. -/
theorem issue_randr {info : Setup.Info} {s : Ids.State lim} {seq : Sequence.State}
    {caps : Request.Caps} {ext : RandR.Extension} {root : UInt32} {v : Option RandR.Version}
    {op : RandR.Operation} {auth : List Handle} {tag : Nat} {out : Submitted lim}
    (ok : issue info s seq caps (.randr ext root v op) auth tag = .ok (some out))
    (normal : out.sent.entry.sync = false) : out.op = .randr ext root v op :=
  (Except.ok.inj (show (Except.ok (Sequence.Operation.randr ext root v op) : Result _) = .ok out.op from issue_filled ok normal)).symm

/-- Filling an ID placeholder cannot synthesize a RandR operation. -/
theorem issue_randr_source {info : Setup.Info} {s : Ids.State lim} {seq : Sequence.State}
    {caps : Request.Caps} {ext : RandR.Extension} {root : UInt32} {v : Option RandR.Version}
    {op : RandR.Operation} {auth : List Handle} {tag : Nat} {out : Submitted lim}
    {request : Sequence.Operation} (ok : issue info s seq caps request auth tag = .ok (some out))
    (normal : out.sent.entry.sync = false) (h : out.op = .randr ext root v op) :
    request = .randr ext root v op := by
  have f := issue_filled ok normal
  rw [h] at f
  unfold fill at f
  split at f
  case h_10 => exact Except.ok.inj f
  all_goals
    simp only [bind,Except.bind,pure,Except.pure] at f
    split at f <;> cases f

/-- Filling creation IDs preserves the expected reply kind. A displaced
startup operation cannot claim a barrier's GetInputFocus response. -/
theorem issue_reply {info : Setup.Info} {s : Ids.State lim} {seq : Sequence.State}
    {caps : Request.Caps} {op : Sequence.Operation} {auth : List Handle} {tag : Nat}
    {out : Submitted lim} (ok : issue info s seq caps op auth tag = .ok (some out))
    (normal : out.sent.entry.sync = false) : out.sent.entry.reply = (op.pending tag).reply := by
  have actual := (Sequence.State.issue_push (issue_ok _ _ _ _ _ _ _ _ ok).1).2.2 normal
  rw [actual]
  have f := issue_filled ok normal
  unfold fill at f
  split at f
  case h_10 => rw [Except.ok.inj f]
  all_goals
    simp only [bind,Except.bind,pure,Except.pure] at f
    split at f <;> try contradiction
    rw [← Except.ok.inj f]
    rfl


/-- Only void creation requests allocate placeholder IDs. In particular
a non-barrier startup read retains its complete pending entry, including
the opcode and the window to which an error would refer. -/
theorem issue_pending {info : Setup.Info} {s : Ids.State lim} {seq : Sequence.State}
    {caps : Request.Caps} {op : Sequence.Operation} {auth : List Handle} {tag : Nat}
    {out : Submitted lim} {kind}
    (ok : issue info s seq caps op auth tag = .ok (some out))
    (normal : out.sent.entry.sync = false) (typed : (op.pending tag).reply = some kind) :
    out.sent.entry = op.pending tag := by
  rw [(Sequence.State.issue_push (issue_ok _ _ _ _ _ _ _ _ ok).1).2.2 normal]
  have f := issue_filled ok normal
  unfold fill at f
  split at f
  case h_10 => rw [Except.ok.inj f]
  all_goals contradiction

/-- An ownership claim has no generated IDs. The queued bytes encode
exactly the selected window, selection and X server timestamp. -/
theorem issue_owner {info : Setup.Info} {s : Ids.State lim} {seq : Sequence.State}
    {caps : Request.Caps} {auth : List Handle} {tag : Nat} {out : Submitted lim} {w a t}
    (ok : issue info s seq caps (.window (.setSelectionOwner w a t)) auth tag = .ok (some out))
    (normal : out.sent.entry.sync = false) :
    (WindowRequest.setSelectionOwner w a t).encode lim caps = .ok out.sent.bytes := by
  have filled : out.op = .window (.setSelectionOwner w a t) :=
    (Except.ok.inj (show (Except.ok (Sequence.Operation.window (.setSelectionOwner w a t)) :
      Result _) = .ok out.op from issue_filled ok normal)).symm
  have encoded := (issue_ok _ _ _ _ _ _ _ _ ok).2.2.1
  rw [filled] at encoded
  exact encoded

/-- New identifiers do not make a request for a selection. So the packet is one whole request, and it
is SetSelectionOwner only if that was asked for. -/
theorem issue_plain {info : Setup.Info} {s : Ids.State lim} {seq : Sequence.State}
    {caps : Request.Caps} {op : Sequence.Operation} {auth : List Handle} {tag : Nat}
    {out : Submitted lim} (ok : issue info s seq caps op auth tag = .ok (some out))
    (other : op.claims = false) : Sequence.Plain out.sent.bytes := by
  have valid := issue_ok _ _ _ _ _ _ _ _ ok
  refine Sequence.State.issue_plain valid.1 ?_
  by_cases sync : out.sent.entry.sync = true
  · have rest := valid.2.2.2
    rw [ite_eq_left sync] at rest
    rw [rest.2.2]; rfl
  have f := issue_filled ok (by simpa using sync)
  unfold fill at f
  split at f
  case h_10 => rw [← Except.ok.inj f]; exact other
  all_goals
    simp only [bind,Except.bind,pure,Except.pure] at f
    split at f <;> try contradiction
    rw [← Except.ok.inj f]
    rfl

end LeanGtk.X11.Resources
