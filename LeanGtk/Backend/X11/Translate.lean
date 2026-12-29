import LeanGtk.Backend.X11.Client
import LeanGtk.Backend.X11.Keymap
import LeanGtk.Core.Scale
import LeanGtk.Event.Validate
import LeanGtk.Event.Compose
import LeanGtk.Text.Unicode.Utf8

/-! # X11 events at the core boundary (Plan.md §4.10 B-6, §4.6 H-3)

Use the generation-checked Client.Message stream. Core SendEvent packets
never authorize input. WM ClientMessage has its own protocol handler.
The event loop supplies the monotonic clock. Server timestamps are hints for matching
core auto-repeat and measuring tap duration. Host time governs activation.

Losing the keyboard focus ends the pointer stream, and the validator adds the missing
leave (H-3). The pointer may still rest in the window. The server then reports no second
EnterNotify, so the translator enters again, on real pointer input only, as on Wayland.
-/

namespace LeanGtk.X11.Translate
open Wire

/-- The two requests for the initial keymap or after MappingNotify or a notice of XKB.
Tag replies with the current revision and install the pair together. -/
def requests (info : Setup.Info) : List Sequence.Operation :=
  [.graphics (.getKeyboardMapping info.minKeycode (info.maxKeycode - info.minKeycode + 1)),
   .graphics .getModifierMapping]

/-- Where the server last reported the pointer. It is `lapsed` if it is still in the window
but a loss of the keyboard focus has closed the crossing in the validated stream. -/
inductive Presence where
  | away | inside | lapsed
  deriving DecidableEq, Repr, Inhabited

/-- Window-local translation state. Key codes occupy the 256-bit held set. -/
structure State where
  window : Ids.Handle
  scale : Scale := .one
  keymap : Option Keymap := none
  revision : Nat := 0
  held : Nat := 0
  released : Option (UInt8 × UInt32) := none
  /-- Window-local prediction of keys which must not have a printable
  companion. The live editor independently owns the right to commit. -/
  compose : Compose.State := .idle
  /-- A change of the keyboard focus does not move the pointer out of the window. -/
  presence : Presence := .away

/-- Update the whole keyboard mapping atomically. Replies superseded by
another MappingNotify cannot overwrite the latest keyboard. `xkb` says whether the connection
turned XKB on. -/
def State.install (s : State) (info : Setup.Info) (revision : Nat)
    (keys mods : ReplyData) (xkb : Bool := false) : Result State := do
  if revision != s.revision then return s
  let some m := Keymap.ofReplies info.minKeycode info.maxKeycode keys mods xkb
    | throw (.protocol "X11" "invalid keyboard mapping pair")
  return {s with keymap := some m, held := 0, released := none, compose := .idle}

/-- The next translation state and the ordered raw inputs for Runtime.
An empty list still requires observing the refresh flag. -/
structure Batch where
  state : State
  events : List RawEvent := []
  refresh : Bool := false
  /-- Server group/level selection for this physical transition only. -/
  symbol : Option UInt32 := none

/-- End a keymap interval without replacing the newly installed map.
Deferred replay calls this at the original notification boundary. -/
def State.endMapping (s : State) : Batch :=
  {state := {s with held := 0,released := none,compose := .idle},
   events := s.compose.reset.events}

private def logical (scale : Scale) (px : Int) : Len := Len.ofRat ((px : Rat) / scale.factor)

/-- Logical position of a reported device location. -/
def State.position (s : State) (p : EventLocation) : Point :=
  ⟨logical s.scale p.x.toInt,logical s.scale p.y.toInt⟩

-- With XKB on, every state also holds the layout in bits 13 and 14. No modifier has these bits, so
-- the masks of the keymap and the two below skip them. Only `Keymap.select` reads the layout.
private def mods (s : State) (p : EventLocation) : Modifiers :=
  (s.keymap.map fun m => m.modifiers p.state).getD
    {shift := p.state &&& 1 != 0, control := p.state &&& 4 != 0}

private def one (s : State) (event : RawEvent) : Batch :=
  let next := if event.resets then {s with held := 0} else s
  let b := s.compose.feed Keymap.text? event
  {state := {next with released := none, compose := b.state}, events := b.events}

private def pointer (s : State) (p : EventLocation) (action : PointerAction) : Batch :=
  one s (.pointer ⟨action,s.position p,mods s p,some p.time⟩)

private def button (s : State) (p : EventLocation) (b : UInt8) (down : Bool) : Batch :=
  if 4 ≤ b ∧ b ≤ 7 then
    if down then
      let delta : Point := match b with
        | 4 => ⟨0,-48⟩
        | 5 => ⟨0,48⟩
        | 6 => ⟨-48,0⟩
        | _ => ⟨48,0⟩
      one s (.scroll ⟨s.position p,delta,mods s p,false⟩)
    else {state := {s with released := none}}
  else pointer s p (if down then .down b else .up b)

/-- Ordinary presses keep the existing physical and text pair. Local
composition instead reserves the physical key for one atomic editor
transaction. Raw subscribers still see the key, without the composed
value. No trailing commit can be delivered to a different editor. -/
def composeKey (s : State) (k : KeyEvent) : Batch :=
  match s.compose.decideKey k with
  | .pass _ =>
    let text := (Keymap.text? k).toList.map fun value => RawEvent.text (.commit value)
    {state := {s with compose := .idle},events := .key k :: text}
  | .beginEdit next =>
    {state := {s with compose := next},events := [.key {k with composition := .start}]}
  | .hold next =>
    let marker := if k.down && next != .idle then CompositionKey.continuation else .plain
    {state := {s with compose := next},events := [.key {k with composition := marker}]}
  | .commit _ | .cancel =>
    {state := {s with compose := .idle},events := [.key {k with composition := .continuation}]}

/-- A completed sequence cannot leave a second printable event in the
backend queue, even if the runtime must suspend after dispatching the key. -/
theorem composeKey_commit (s : State) (k : KeyEvent) (value : String)
    (done : s.compose.decideKey k = .commit value) :
    (composeKey s k).events = [.key {k with composition := .continuation}] ∧
    (composeKey s k).state.compose = .idle := by
  simp [composeKey,done]

private def key (s : State) (p : EventLocation) (code : UInt8) (down : Bool) : Batch := Id.run do
  let bit := 1 <<< code.toNat
  let wasDown := s.held &&& bit != 0
  let repeated := wasDown || s.released == some (code,p.time)
  let held := if down then s.held ||| bit else s.held - (s.held &&& bit)
  let released := if !down && wasDown then some (code,p.time) else none
  let next := {s with held, released}
  let some (symbol,k) := s.keymap.bind (fun m => m.select code p.state down repeated)
    | return {state := next}
  return {composeKey next k with symbol := some symbol}

-- Real input proves that a lapsed pointer is still here. Like a repair, the enter before it
-- carries no modifiers and no device time.
private def reopen (s : State) (p : EventLocation) (input : State → Batch) : Batch :=
  if s.presence == .lapsed then
    let b := input {s with presence := .inside}
    {b with events := .pointer ⟨.enter,s.position p,{},none⟩ :: b.events}
  else input s

private def core (lim : Limits) (s : State) : EventData → Batch
  | .key down code p true => key s p code down
  | .motion _ p true => reopen s p (pointer · p .move)
  | .button down b p true => reopen s p (button · p b down)
  | .crossing enter detail _ p same _ =>
    if detail == 2 || (enter && !same) then {state := s}
    else pointer {s with presence := if enter then .inside else .away} p
      (if enter then .enter else .leave)
  | .focus incoming _ detail mode =>
    if detail == 2 || mode == 1 || mode == 2 then {state := s}
    else
      let presence := if incoming || s.presence == .away then s.presence else .lapsed
      one {s with presence} (.window (.focus incoming))
  | .map .. => one s (.window .mapped)
  | .unmap .. => one {s with presence := .away} (.window .unmapped)
  | .destroy .. => one {s with presence := .away} (.window .closed)
  | .expose _ _ count | .graphicsExposure _ _ _ count _ =>
    if count == 0 then one s (.window .expose) else {state := s}
  | .configure _ _ _ g _ =>
    let extent := fun n : UInt16 => logical s.scale (min lim.side n.toNat)
    one s (.window (.resized ⟨extent g.width,extent g.height⟩))
  | _ => {state := s}

private def observe (lim : Limits) (s : State) : Client.Message → Batch
  | .window h n e =>
    if e.sent || h != s.window || h.kind != .window || n < h.birth ||
        Client.windowId e.data != some h.id || e.code < 2 || e.code > 34 then
      {state := s}
    else core lim s e.data
  | .mapping _ e =>
    if e.sent || e.code != 34 then {state := s}
    else match e.data with
    | .mapping request .. =>
      if request ≤ 1 then
        let b := s.endMapping
        {b with state := {b.state with keymap := none, revision := s.revision + 1},refresh := true}
      else {state := s}
    | _ => {state := s}
  -- `Client.State.route` has already checked the kind and that the server sent it.
  | .keyboard .. =>
    let b := s.endMapping
    {b with state := {b.state with keymap := none, revision := s.revision + 1},refresh := true}
  | _ => {state := s}

/-- Admit only bounded, valid UTF-8 text. Core X11 contributes one scalar
from the keyboard table, never raw property or ClientMessage bytes. -/
def textOK (lim : Limits) : RawEvent → Bool
  | .text (.commit s) | .text (.preedit s _) =>
    s.utf8ByteSize ≤ lim.paragraphBytes && Utf8.validate (Utf8.encode s)
  | _ => true

/-- Translate one matched message. Send the resulting events through the
runtime's normal native input path, which applies Validator.step. -/
def step (lim : Limits) (s : State) (msg : Client.Message) : Batch :=
  let b := observe lim s msg
  {b with events := (b.events.map (RawEvent.clamp lim)).filter (textOK lim)}

/-- A message ends the use of the key table or leaves it as it is. -/
theorem step_keymap (lim : Limits) (s : State) (msg : Client.Message) :
    (step lim s msg).state.keymap = none ∨ (step lim s msg).state.keymap = s.keymap := by
  have single (s : State) (e : RawEvent) : (one s e).state.keymap = s.keymap := by
    unfold one; dsimp only; split <;> rfl
  have press (s : State) (k : KeyEvent) : (composeKey s k).state.keymap = s.keymap := by
    unfold composeKey; split <;> rfl
  have open_ (s : State) (p) (f : State → Batch) (h : ∀ u : State, (f u).state.keymap = u.keymap) :
      (reopen s p f).state.keymap = s.keymap := by
    unfold reopen; split <;> exact h _
  have btn (s : State) (p b down) : (button s p b down).state.keymap = s.keymap := by
    unfold button; repeat' split
    all_goals first | rfl | exact single ..
  show (observe lim s msg).state.keymap = none ∨ (observe lim s msg).state.keymap = s.keymap
  unfold observe
  repeat' split
  all_goals first
    | exact .inl rfl
    | exact .inr rfl
    | (refine .inr ?_
       unfold core
       repeat' split
       all_goals first
         | rfl
         | exact single ..
         | (refine open_ _ _ _ fun u => ?_; first | exact single .. | exact btn ..)
         | (unfold key; simp only [Id.run,pure]; split <;> first | rfl | exact press ..))

/-- The post-clamp filter never bypasses either coordinate or UTF-8 checks. -/
theorem step_safe (lim : Limits) (s : State) (msg : Client.Message) (e : RawEvent)
    (mem : e ∈ (step lim s msg).events) : e.InRange lim ∧ textOK lim e := by
  obtain ⟨mapped,valid⟩ := List.mem_filter.mp mem
  obtain ⟨raw,_,rfl⟩ := List.mem_map.mp mapped
  exact ⟨RawEvent.clamp_ok _ _,valid⟩

/-- Synthetic X11 input is consumed without changing translation state. -/
theorem sent_window (lim : Limits) (s : State) (h : Ids.Handle) (n : Nat) (e : ServerEvent)
    (sent : e.sent = true) : step lim s (.window h n e) = {state := s} := by
  simp [step,observe,sent]

/-- A synthetic mapping change cannot invalidate a real keyboard. -/
theorem sent_mapping (lim : Limits) (s : State) (n : Nat) (e : ServerEvent)
    (sent : e.sent = true) : step lim s (.mapping n e) = {state := s} := by
  simp [step,observe,sent]

/-- Unrecognized wire codes never become native input. -/
theorem unknown (lim : Limits) (s : State) (h : Ids.Handle) (n : Nat) (e : ServerEvent)
    (bad : e.code < 2 ∨ 34 < e.code) : step lim s (.window h n e) = {state := s} := by
  rcases bad with lo | hi
  · simp [step,observe,lo]
  · simp [step,observe,hi]

/-- While the translator reports the pointer inside, so does the validated stream. -/
def Agrees (s : State) (v : Validator.State) : Prop := s.presence = .inside → v.inside = true

-- Events after which an inside stream is still inside.
private def Keeps (e : RawEvent) : Prop :=
  e.resets = false ∧ ∀ p, e = .pointer p → p.action ≠ .leave

private def Enters (e : RawEvent) : Prop := ∃ p, e = .pointer p ∧ p.action = .enter

-- If the pointer is inside after the batch, it entered first or was inside, and then stayed.
private def Kept (s : State) (b : Batch) : Prop :=
  b.state.presence = .inside →
    ∃ pre rest, b.events = pre ++ rest ∧ (∀ e ∈ rest, Keeps e) ∧
      ((s.presence = .inside ∧ pre = []) ∨ ∃ e, pre = [e] ∧ Enters e)

private theorem clamp_keeps (lim : Limits) (e : RawEvent) (h : Keeps e) : Keeps (e.clamp lim) := by
  obtain ⟨r,l⟩ := h
  cases e with
  | pointer p => exact ⟨rfl,fun q eq => by cases eq; exact l p rfl⟩
  | window w => exact ⟨by cases w <;> first | rfl | exact r,by cases w <;> simp [RawEvent.clamp]⟩
  | _ => exact ⟨rfl,by simp [RawEvent.clamp]⟩

private theorem step_keeps (lim : Limits) (v : Validator.State) (e : RawEvent) (h : Keeps e)
    (i : v.inside = true) : (Validator.step lim v e).state.inside = true := by
  obtain ⟨r,l⟩ := clamp_keeps lim e h
  simp only [Validator.step,r,Bool.false_eq_true,↓reduceIte]
  by_cases ok : v.Allows (e.clamp lim)
  · simp only [ok,↓reduceIte]
    generalize e.clamp lim = e at l
    cases e with
    | pointer p =>
      have := l p rfl
      cases p with
      | mk a => cases a <;> simp_all [Validator.State.advance]
    | _ => exact i
  · simp only [ok,↓reduceIte]
    exact (v.refuse_kept lim _).1.trans i

private theorem step_enters (lim : Limits) (v : Validator.State) (e : RawEvent) (h : Enters e) :
    (Validator.step lim v e).state.inside = true := by
  obtain ⟨⟨a,pos,m,t⟩,rfl,rfl⟩ := h
  cases i : v.inside <;>
    simp [Validator.step,RawEvent.clamp,RawEvent.resets,Validator.State.Allows,
      Validator.State.advance,Validator.State.refuse,i]

private theorem run_keeps (lim : Limits) (es : List RawEvent) (v : Validator.State)
    (i : v.inside = true) (ks : ∀ e ∈ es, Keeps e) :
    (Validator.run lim v es).state.inside = true := by
  rw [Validator.run_state]
  induction es generalizing v with
  | nil => exact i
  | cons e es ih =>
    exact ih _ (step_keeps lim v e (ks e (by simp)) i) fun x hx => ks x (by simp [hx])

private theorem kept_agrees (lim : Limits) (s : State) (v : Validator.State) (b : Batch)
    (h : Agrees s v) (k : Kept s b) :
    Agrees b.state (Validator.run lim v b.events).state := by
  intro here
  obtain ⟨pre,rest,eq,all,⟨held,rfl⟩ | ⟨e,rfl,en⟩⟩ := k here
  · rw [eq]
    exact run_keeps lim rest v (h held) all
  · rw [eq,Validator.run_state]
    have := run_keeps lim rest _ (step_enters lim v e en) all
    rw [Validator.run_state] at this
    exact this

private theorem clamp_all (lim : Limits) (es : List RawEvent) (h : ∀ e ∈ es, Keeps e) :
    ∀ e ∈ (es.map (RawEvent.clamp lim)).filter (textOK lim), Keeps e := by
  intro e mem
  obtain ⟨raw,hr,rfl⟩ := List.mem_map.mp (List.mem_filter.mp mem).1
  exact clamp_keeps lim raw (h raw hr)

private theorem kept_filter (lim : Limits) (s : State) (b : Batch) (k : Kept s b) :
    Kept s {b with events := (b.events.map (RawEvent.clamp lim)).filter (textOK lim)} := by
  intro here
  obtain ⟨pre,rest,eq,all,from'⟩ := k here
  refine ⟨(pre.map (RawEvent.clamp lim)).filter (textOK lim),_,?_,clamp_all lim rest all,?_⟩
  · rw [eq,List.map_append,List.filter_append]
  · rcases from' with ⟨held,rfl⟩ | ⟨_,rfl,p,rfl,en⟩
    · exact .inl ⟨held,rfl⟩
    · exact .inr ⟨RawEvent.clamp lim (.pointer p),rfl,_,rfl,en⟩

private theorem reset_keeps (c : Compose.State) : ∀ e ∈ c.reset.events, Keeps e := by
  intro e mem
  simp only [Compose.State.reset] at mem
  split at mem <;> simp only [List.not_mem_nil,List.mem_singleton] at mem
  subst mem
  exact ⟨rfl,by simp⟩

private theorem one_keeps (s : State) (e : RawEvent) (key : ∀ k, e ≠ .key k) (h : Keeps e) :
    ∀ x ∈ (one s e).events, Keeps x := by
  intro x mem
  simp only [one,Compose.State.feed] at mem
  split at mem
  · exact absurd rfl (key _)
  · rcases List.mem_append.mp mem with m | m
    · exact reset_keeps _ x m
    · rw [List.mem_singleton.mp m]; exact h
  · rw [List.mem_singleton.mp mem]; exact h
  · rw [List.mem_singleton.mp mem]; exact h

private theorem one_presence (s : State) (e : RawEvent) :
    (one s e).state.presence = s.presence := by
  simp only [one]
  split <;> rfl

private theorem composeKey_kept (s : State) (k : KeyEvent) :
    (composeKey s k).state.presence = s.presence ∧ ∀ e ∈ (composeKey s k).events, Keeps e := by
  have key : ∀ k, Keeps (.key k) := fun k => ⟨rfl,by simp⟩
  unfold composeKey
  split
  · refine ⟨rfl,fun e mem => ?_⟩
    rcases List.mem_cons.mp mem with rfl | m
    · exact key _
    · obtain ⟨_,_,rfl⟩ := List.mem_map.mp m
      exact ⟨rfl,by simp⟩
  all_goals exact ⟨rfl,fun e mem => by rw [List.mem_singleton.mp mem]; exact key _⟩

-- Pointer input other than a leave changes neither the presence nor the crossing.
private def Steady (input : State → Batch) : Prop :=
  ∀ s, (input s).state.presence = s.presence ∧ ∀ e ∈ (input s).events, Keeps e

private theorem pointer_steady (p : EventLocation) (a : PointerAction) (ha : a ≠ .leave) :
    Steady (pointer · p a) := fun s =>
  ⟨one_presence _ _,one_keeps s _ (by simp) ⟨rfl,fun q eq => by cases eq; exact ha⟩⟩

private theorem button_steady (p : EventLocation) (b : UInt8) (down : Bool) :
    Steady (button · p b down) := by
  intro s
  dsimp only [button]
  split
  · split
    · exact ⟨one_presence _ _,one_keeps s _ (by simp) ⟨rfl,by simp⟩⟩
    · exact ⟨rfl,by simp⟩
  · exact pointer_steady p _ (by split <;> simp) s

private theorem reopen_kept (s : State) (p : EventLocation) (input : State → Batch)
    (h : Steady input) : Kept s (reopen s p input) := by
  unfold reopen
  split
  · exact fun _ => ⟨[_],_,rfl,(h _).2,.inr ⟨_,rfl,_,rfl,rfl⟩⟩
  · exact fun here => ⟨[],_,rfl,(h s).2,.inl ⟨(h s).1 ▸ here,rfl⟩⟩

private theorem core_kept (lim : Limits) (s : State) (e : EventData) : Kept s (core lim s e) := by
  have same (b : Batch) (hp : b.state.presence = s.presence) (h : ∀ e ∈ b.events, Keeps e) :
      Kept s b := fun here => ⟨[],_,rfl,h,.inl ⟨hp ▸ here,rfl⟩⟩
  have gone (t : State) (ht : t.presence ≠ .inside) (e : RawEvent) : Kept s (one t e) :=
    fun here => absurd ((one_presence t e).symm.trans here) ht
  have quiet : Kept s {state := s} := same _ rfl (by simp)
  have notice (w : WindowEvent) (hw : (RawEvent.window w).resets = false) :
      Kept s (one s (.window w)) :=
    same _ (one_presence _ _) (one_keeps s _ (by simp) ⟨hw,by simp⟩)
  unfold core
  split
  · simp only [key,Id.run,pure]
    split
    · exact same _ (composeKey_kept _ _).1 (composeKey_kept _ _).2
    · exact same _ rfl (by simp)
  · exact reopen_kept s _ _ (pointer_steady _ _ (by simp))
  · exact reopen_kept s _ _ (button_steady _ _ _)
  · rename_i enter detail mode p screen focus
    split
    · exact quiet
    · cases enter
      · exact gone _ (by simp) _
      · exact fun _ => ⟨[_],[],rfl,by simp,.inr ⟨_,rfl,_,rfl,rfl⟩⟩
  · rename_i incoming w detail mode
    split
    · exact quiet
    · cases incoming
      · exact gone _ (by dsimp only; split <;> simp_all) _
      · exact notice _ rfl
  · exact notice _ rfl
  · exact gone _ (by simp) _
  · exact gone _ (by simp) _
  · split
    · exact notice _ rfl
    · exact quiet
  · split
    · exact notice _ rfl
    · exact quiet
  · exact notice _ rfl
  · exact quiet

private theorem observe_kept (lim : Limits) (s : State) (msg : Client.Message) :
    Kept s (observe lim s msg) := by
  have same (b : Batch) (hp : b.state.presence = s.presence) (h : ∀ e ∈ b.events, Keeps e) :
      Kept s b := fun here => ⟨[],_,rfl,h,.inl ⟨hp ▸ here,rfl⟩⟩
  have none : Kept s {state := s} := same _ rfl (by simp)
  unfold observe
  repeat' split
  all_goals first
    | exact none
    | exact core_kept lim s _
    | exact same _ rfl (reset_keeps _)

/-- One message keeps the translator and the validator in agreement about the pointer. -/
theorem step_agrees (lim : Limits) (s : State) (v : Validator.State) (msg : Client.Message)
    (h : Agrees s v) :
    let b := step lim s msg
    Agrees b.state (Validator.run lim v b.events).state :=
  kept_agrees lim s v _ h (kept_filter lim s _ (observe_kept lim s msg))

/-- A real EnterNotify brings the pointer in. -/
theorem step_enter (lim : Limits) (s : State) (n : Nat) (seq : Option UInt16)
    (detail mode : UInt8) (p : EventLocation) (focus : Bool)
    (kind : s.window.kind = .window) (birth : s.window.birth ≤ n)
    (id : p.event = s.window.id) (d2 : detail ≠ 2) :
    (step lim s (.window s.window n
      ⟨7,false,seq,.crossing true detail mode p true focus⟩)).state.presence = .inside := by
  simp [step,observe,kind,Nat.not_lt.mpr birth,Client.windowId,id,core,d2,pointer,one_presence]

/-- A real loss of the keyboard focus is reported alone. It does not send the pointer away. -/
theorem step_blur (lim : Limits) (s : State) (n : Nat) (seq : Option UInt16)
    (detail mode : UInt8) (kind : s.window.kind = .window) (birth : s.window.birth ≤ n)
    (d2 : detail ≠ 2) (m1 : mode ≠ 1) (m2 : mode ≠ 2) :
    let b := step lim s (.window s.window n ⟨10,false,seq,.focus false s.window.id detail mode⟩)
    b.state.presence = (if s.presence = .away then .away else .lapsed) ∧
    b.events = [.window (.focus false)] := by
  constructor
  · simp [step,observe,kind,Nat.not_lt.mpr birth,Client.windowId,core,d2,m1,m2,one_presence]
    split <;> simp_all
  · simp [step,observe,kind,Nat.not_lt.mpr birth,Client.windowId,core,d2,m1,m2,one,
      Compose.State.feed,RawEvent.clamp,textOK]

/-- Real motion of a pointer that has not left reaches the validated stream, after the
missing enter if there is one. -/
theorem step_motion (lim : Limits) (s : State) (v : Validator.State) (n : Nat)
    (seq : Option UInt16) (hint : Bool) (p : EventLocation) (h : Agrees s v)
    (kind : s.window.kind = .window) (birth : s.window.birth ≤ n)
    (id : p.event = s.window.id) (here : s.presence ≠ .away) :
    let b := step lim s (.window s.window n ⟨6,false,seq,.motion hint p true⟩)
    b.state.presence = .inside ∧
    ∃ mods, (Validator.run lim v b.events).events.getLast? =
      some ⟨RawEvent.clamp lim (.pointer ⟨.move,s.position p,mods,some p.time⟩),false⟩ := by
  have moves (v : Validator.State) (inside : v.inside = true) (q : PointerEvent)
      (move : q.action = .move) :
      (Validator.step lim v (RawEvent.clamp lim (.pointer q))).events =
        [⟨RawEvent.clamp lim (.pointer q),false⟩] := by
    have ok : v.Allows (RawEvent.clamp lim (.pointer q)) := by
      simp [RawEvent.clamp,Validator.State.Allows,move,Validator.State.moving,inside]
    simp only [Validator.step,RawEvent.clamp_pointer,ok,↓reduceIte]
    rfl
  have input (t : State) : (step lim t (.window t.window n ⟨6,false,seq,.motion hint p true⟩)) =
      {reopen t p (pointer · p .move) with events :=
        ((reopen t p (pointer · p .move)).events.map (RawEvent.clamp lim)).filter (textOK lim)} ∨
      ¬(t.window.kind = .window ∧ t.window.birth ≤ n ∧ p.event = t.window.id) := by
    by_cases ok : t.window.kind = .window ∧ t.window.birth ≤ n ∧ p.event = t.window.id
    · left
      simp [step,observe,ok.1,Nat.not_lt.mpr ok.2.1,Client.windowId,ok.2.2,core]
    · exact .inr ok
  intro b
  have eq : b = _ := (input s).resolve_right (not_not_intro ⟨kind,birth,id⟩)
  rw [eq]
  cases at' : s.presence with
  | away => exact absurd at' here
  | inside =>
    simp only [reopen,at',beq_iff_eq,reduceCtorEq,↓reduceIte]
    refine ⟨(one_presence _ _).trans at',mods s p,?_⟩
    change (((Validator.step lim v (RawEvent.clamp lim
      (.pointer ⟨.move,s.position p,mods s p,some p.time⟩))).events.reverseAux []).reverse).getLast? = _
    rw [moves v (h at') _ rfl]
    rfl
  | lapsed =>
    simp only [reopen,at',beq_self_eq_true,↓reduceIte]
    refine ⟨one_presence _ _,mods s p,?_⟩
    let enter := RawEvent.clamp lim (.pointer ⟨.enter,s.position p,{},none⟩)
    let first := Validator.step lim v enter
    have inside : first.state.inside = true := step_enters lim v enter ⟨_,rfl,rfl⟩
    change (((Validator.step lim first.state (RawEvent.clamp lim
      (.pointer ⟨.move,s.position p,mods s p,some p.time⟩))).events.reverseAux
        (first.events.reverseAux [])).reverse).getLast? = _
    rw [moves _ inside _ rfl]
    simp [List.reverseAux]

end LeanGtk.X11.Translate
