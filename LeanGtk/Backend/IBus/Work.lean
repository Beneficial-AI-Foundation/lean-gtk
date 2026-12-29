import LeanGtk.Backend.IBus.Adapter
import LeanGtk.Backend.Wayland.XkbKeymap

/-! # Work of the IBus readers (Plan.md §4.7, §4.10 B-6, review/PLAN.md §8c; docs/readers-ibus.md)

The readers of `Wire` and `Adapter` with charges in them. One unit is one byte or character that is looked at, one
element of a list that is passed, or one comparison of a word. A comparison with a fixed string stops at the length of
this string, so it is in the constant. The D-Bus codec has made the values before, and its work is not
counted here. -/

namespace LeanGtk.IBus.Wire
open DBus
open LeanGtk.Wayland (Count)
open LeanGtk.Wayland.Count (tick lump)

/-- `checkString` with charges. Only a text within the limits is searched for NUL. -/
def checkStringW (lim : Limits) (s : String) : Count Unit := do
  tick 2
  lump 0 (lim.check .paragraphBytes s.utf8ByteSize)
  lump 0 (lim.check .displayReply s.utf8ByteSize)
  tick s.utf8ByteSize
  if s.contains '\x00' then throw (bad "embedded NUL")

/-- `Text.decode` with charges: a constant for the fixed form of the value and of each decoration, one pass for
the length of each list, and two over the text. -/
def Text.decodeW (lim : Limits) (v : DBus.Wire.Value) : Count Text := do
  tick 32
  let .variant "(sa{sv}sv)" (.record [.atom (.string "IBusText"),.dict _,.atom (.string s),
      .variant "(sa{sv}av)" (.record [.atom (.string "IBusAttrList"),.dict _,.array xs])]) := v
    | throw (bad "invalid IBusText or IBusAttrList")
  checkStringW lim s
  tick (2*xs.length)
  lump 1 (lim.check .children xs.length)
  lump 1 (lim.check .nodes (10 + 8*xs.length))
  tick s.utf8ByteSize
  let n := s.length
  let mut attrs := []
  for x in xs do
    attrs := (← lump 32 (Attribute.decode n x))::attrs
  tick xs.length
  return ⟨s,attrs.reverse⟩

/-- `cursorOK` with charges. It counts the characters again. -/
def cursorOKW (t : Text) (i : UInt32) : Count Unit := do
  tick (t.text.utf8ByteSize + 1)
  if i.toNat > t.text.length then throw (bad "preedit cursor outside text")

/-- `Context.signal` with charges: six searches in the header fields, the comparison of owner and path, and the text. -/
def Context.signalW (c : Context) (lim : Limits) (m : DBus.Wire.Message) : Count (Option Signal) := do
  tick (64 + 6*m.fields.length + c.owner.utf8ByteSize + c.path.utf8ByteSize)
  if m.kind != 4 || Export.text m 7 != some c.owner || Export.text m 1 != some c.path ||
      Export.text m 2 != some inputContext then return none
  let some member := Export.text m 3 | throw (bad "missing signal member")
  let tag := (Export.text m 8).getD ""
  match member,tag,m.body with
  | "CommitText","v",[t] => return some (.commit (← Text.decodeW lim t))
  | "ShowPreeditText","",[] => return some .showPreedit
  | "HidePreeditText","",[] => return some .hidePreedit
  | "ForwardKeyEvent","uuu",[.atom (.uint32 v),.atom (.uint32 k),.atom (.uint32 s)] =>
    let key : Key := ⟨v,k,s⟩
    discard <| lump 1 key.args
    return some (.forward key)
  | "UpdatePreeditText","vub",[v,.atom (.uint32 i),.atom (.boolean b)] =>
    let t ← Text.decodeW lim v
    cursorOKW t i
    return some (.update ⟨t,i,b,none⟩)
  | "UpdatePreeditTextWithMode","vubu",[v,.atom (.uint32 i),.atom (.boolean b),.atom (.uint32 u)] =>
    let t ← Text.decodeW lim v
    cursorOKW t i
    let mode ← match u with
      | 0 => pure Mode.clear
      | 1 => pure Mode.commit
      | _ => throw (bad "unknown preedit mode")
    return some (.update ⟨t,i,b,some mode⟩)
  | "CommitText",_,_ | "UpdatePreeditText",_,_ | "UpdatePreeditTextWithMode",_,_
  | "ShowPreeditText",_,_ | "HidePreeditText",_,_ | "ForwardKeyEvent",_,_ =>
    throw (bad "invalid signal signature or arguments")
  | _,_,_ => return none

/-- `reply` with charges: four searches in the header fields, and the name of the owner twice. -/
def replyW (owner : String) (serial : UInt32) (sig : String) (m : DBus.Wire.Message) : Count Unit := do
  tick (16 + 4*m.fields.length + 2*owner.utf8ByteSize)
  unless serial != 0 && DBus.Wire.validUniqueName owner && m.kind == 2 &&
      Export.text m 7 == some owner && (Export.text m 8).getD "" == sig do
    throw (bad "unexpected reply")
  let some (.atom (.uint32 n)) := DBus.Wire.Message.lookup m.fields 5 | throw (bad "missing reply serial")
  if n != serial then throw (bad "wrong reply serial")

/-- `created` with charges. Behind the comparison with the stem, at most 45 bytes of the path are read, a few times. -/
def createdW (lim : Limits) (owner : String) (serial : UInt32) (m : DBus.Wire.Message) : Count Context := do
  replyW owner serial "o" m
  lump 256 (contextOf lim owner m.body)

/-- `Context.handled` with charges. -/
def Context.handledW (c : Context) (serial : UInt32) (m : DBus.Wire.Message) : Count Bool := do
  replyW c.owner serial "b" m
  tick 2
  let [.atom (.boolean b)] := m.body | throw (bad "expected handled boolean")
  return b

/-- `Context.acknowledged` with charges. -/
def Context.acknowledgedW (c : Context) (serial : UInt32) (m : DBus.Wire.Message) : Count Unit := do
  replyW c.owner serial "" m
  tick 1
  unless m.body.isEmpty do throw (bad "unexpected arguments in context reply")

/-! ### The same results -/

/-- The counted `checkString` gives what `checkString` gives. -/
theorem checkStringW_result (lim : Limits) (s : String) : (checkStringW lim s).result = checkString lim s := by
  unfold checkStringW checkString
  refine Count.twin_tick (Count.twin_bind rfl fun _ => Count.twin_bind rfl fun _ => Count.twin_tick ?_)
  split <;> rfl

/-- The counted `Text.decode` gives what `Text.decode` gives. -/
theorem Text.decodeW_result (lim : Limits) (v : DBus.Wire.Value) :
    (Text.decodeW lim v).result = Text.decode lim v := by
  unfold Text.decodeW Text.decode
  refine Count.twin_tick ?_
  split
  · refine Count.twin_bind (checkStringW_result ..) fun _ => Count.twin_tick <|
      Count.twin_bind rfl fun _ => Count.twin_bind rfl fun _ => Count.twin_tick <|
      Count.twin_bind (Count.twin_forIn fun _ _ => Count.twin_bind rfl fun _ => rfl) fun _ => rfl
  · rename_i other
    split
    · exact (other _ _ _ _ rfl).elim
    · rfl

/-- The counted `cursorOK` gives what `cursorOK` gives. -/
theorem cursorOKW_result (t : Text) (i : UInt32) : (cursorOKW t i).result = cursorOK t i := by
  unfold cursorOKW cursorOK
  refine Count.twin_tick ?_
  split <;> rfl

/-- The counted `Context.signal` gives what `Context.signal` gives. -/
theorem Context.signalW_result (c : Context) (lim : Limits) (m : DBus.Wire.Message) :
    (c.signalW lim m).result = c.signal lim m := by
  unfold Context.signalW Context.signal
  refine Count.twin_tick ?_
  split
  · rfl
  generalize Export.text m 3 = member
  generalize (Export.text m 8).getD "" = tag
  generalize m.body = body
  cases member with
  | none => rfl
  | some member =>
  dsimp only
  split
  case h_1 => exact Count.twin_bind (Text.decodeW_result ..) fun _ => rfl
  case h_4 v k s => cases h : Key.args ⟨v,k,s⟩ <;> simp only [discard,Functor.discard,Functor.mapConst,Function.comp,h] <;> rfl
  case h_5 => exact Count.twin_bind (Text.decodeW_result ..) fun _ => Count.twin_bind (cursorOKW_result ..) fun _ => rfl
  case h_6 =>
    refine Count.twin_bind (Text.decodeW_result ..) fun _ => Count.twin_bind (cursorOKW_result ..) fun _ => ?_
    split
    · rfl
    · rfl
    · rename_i no yes
      split
      · exact (no rfl).elim
      · exact (yes rfl).elim
      · rfl
  case h_2 | h_3 => rfl
  all_goals
    split <;> first | rfl | (exfalso; simp_all; done) | (exfalso; simp_all; grind)

/-- The counted `reply` gives what `reply` gives. -/
theorem replyW_result (owner : String) (serial : UInt32) (sig : String) (m : DBus.Wire.Message) :
    (replyW owner serial sig m).result = reply owner serial sig m := by
  unfold replyW reply
  refine Count.twin_tick ?_
  generalize DBus.Wire.Message.lookup m.fields 5 = found
  dsimp only
  split
  · split
    · dsimp only
      split <;> rfl
    · rename_i other
      split
      · exact (other _ rfl).elim
      · rfl
  · rfl

/-- The counted `created` gives what `created` gives. -/
theorem createdW_result (lim : Limits) (owner : String) (serial : UInt32) (m : DBus.Wire.Message) :
    (createdW lim owner serial m).result = created lim owner serial m :=
  Count.twin_bind (replyW_result ..) fun _ => rfl

/-- The counted `Context.handled` gives what `Context.handled` gives. -/
theorem Context.handledW_result (c : Context) (serial : UInt32) (m : DBus.Wire.Message) :
    (c.handledW serial m).result = c.handled serial m := by
  unfold Context.handledW Context.handled
  refine Count.twin_bind (replyW_result ..) fun _ => Count.twin_tick ?_
  generalize m.body = body
  split
  · rfl
  · rename_i other
    split
    · exact (other _ rfl).elim
    · rfl

/-- The counted `Context.acknowledged` gives what `Context.acknowledged` gives. -/
theorem Context.acknowledgedW_result (c : Context) (serial : UInt32) (m : DBus.Wire.Message) :
    (c.acknowledgedW serial m).result = c.acknowledged serial m := by
  unfold Context.acknowledgedW Context.acknowledged
  refine Count.twin_bind (replyW_result ..) fun _ => Count.twin_tick ?_
  split <;> rfl

/-! ### Bounds, for success and for failure -/

/-- The bytes of the text in a value of the form of `IBusText`. -/
def bytesOf : DBus.Wire.Value → Nat
  | .variant "(sa{sv}sv)" (.record [.atom (.string "IBusText"),.dict _,.atom (.string s),_]) => s.utf8ByteSize
  | _ => 0

/-- The elements of the list of decorations in a value of the form of `IBusText`. -/
def decorationsOf : DBus.Wire.Value → Nat
  | .variant "(sa{sv}sv)" (.record [_,_,_,.variant "(sa{sv}av)" (.record [_,_,.array xs])]) => xs.length
  | _ => 0

/-- What `Text.decode` may do for this value: a constant, two passes over a text within the limit, and 36 for each
decoration. -/
def Text.budget (lim : Limits) (v : DBus.Wire.Value) : Nat :=
  34 + 2*min (bytesOf v) lim.paragraphBytes + 36*decorationsOf v + 2

private theorem limit_ok {lim : Limits} {k : LimitKind} {n : Nat} {u : Unit} :
    lim.check k n = .ok u ↔ n ≤ lim.get k := Limits.check_eq_ok_iff lim k n

/-- What the counted `checkString` may do, and what is known of an accepted text. -/
theorem checkStringW_pays (lim : Limits) (s : String) : Count.Pays (checkStringW lim s)
    (2 + min s.utf8ByteSize lim.paragraphBytes) (fun _ => s.utf8ByteSize ≤ lim.paragraphBytes) fun _ => 0 := by
  unfold checkStringW
  refine Count.Pays.tick (by omega) (Count.Pays.bind (good := fun _ => s.utf8ByteSize ≤ lim.paragraphBytes)
    (left := fun _ => min s.utf8ByteSize lim.paragraphBytes)
    (Count.Pays.lump (by omega) fun _ ok => ⟨limit_ok.mp ok,by omega⟩) fun _ _ small => ?_)
  refine Count.Pays.bind (good := fun _ => True) (left := fun _ => min s.utf8ByteSize lim.paragraphBytes)
    (Count.Pays.lump (by omega) fun _ _ => ⟨trivial,by omega⟩) fun _ _ _ => ?_
  refine Count.Pays.tick (by omega) ?_
  split
  · exact Count.Pays.throw
  · exact Count.Pays.pure small (by omega)

/-- What the counted `Text.decode` may do, and what is known of an accepted text. -/
theorem Text.decodeW_pays (lim : Limits) (v : DBus.Wire.Value) : Count.Pays (Text.decodeW lim v)
    (Text.budget lim v) (fun t => t.text.utf8ByteSize ≤ min (bytesOf v) lim.paragraphBytes) fun _ => 0 := by
  unfold Text.decodeW Text.budget
  refine Count.Pays.tick (by omega) ?_
  split
  · rename_i s _ xs
    simp only [bytesOf,decorationsOf]
    refine Count.Pays.bind (good := fun _ => s.utf8ByteSize ≤ lim.paragraphBytes)
      (left := fun _ => min s.utf8ByteSize lim.paragraphBytes + 36*xs.length + 2)
      (Count.Pays.mono (checkStringW_pays ..) (by omega) fun _ g => ⟨g,by omega⟩) fun _ _ small => ?_
    refine Count.Pays.tick (by omega) ?_
    refine Count.Pays.bind (good := fun _ => True) (left := fun _ => min s.utf8ByteSize lim.paragraphBytes + 34*xs.length + 1)
      (Count.Pays.lump (by omega) fun _ _ => ⟨trivial,by omega⟩) fun _ _ _ => ?_
    refine Count.Pays.bind (good := fun _ => True) (left := fun _ => min s.utf8ByteSize lim.paragraphBytes + 34*xs.length)
      (Count.Pays.lump (by omega) fun _ _ => ⟨trivial,by omega⟩) fun _ _ _ => ?_
    refine Count.Pays.tick (by omega) ?_
    refine Count.Pays.bind (good := fun _ => True) (left := fun _ => xs.length)
      (Count.Pays.mono (Count.Pays.forIn (inv := fun _ _ => True) (left := fun l _ => 32*l.length + xs.length) trivial
        fun a l b _ => ?_) (by omega) fun _ _ => ⟨trivial,by simp only [List.length_nil]; omega⟩) fun _ _ _ => ?_
    · refine Count.Pays.bind (good := fun _ => True) (left := fun _ => 32*l.length + xs.length)
        (Count.Pays.lump (by simp only [List.length_cons]; omega)
          fun _ _ => ⟨trivial,by simp only [List.length_cons]; omega⟩) fun _ _ _ => ?_
      exact Count.Pays.pure trivial (Nat.le_refl _)
    · exact Count.Pays.tick (by omega) (Count.Pays.pure (by dsimp only; omega) (by omega))
  · exact Count.Pays.throw

/-- What the counted `cursorOK` may do, also when it refuses. -/
theorem cursorOKW_cost (t : Text) (i : UInt32) : (cursorOKW t i).cost = t.text.utf8ByteSize + 1 := by
  unfold cursorOKW
  rw [Count.cost_bind]
  simp only [tick]
  split <;> rfl

/-- What `Context.signal` may do: the envelope, and the text of the first argument with a second count of its characters. -/
def Context.signalBudget (c : Context) (lim : Limits) (m : DBus.Wire.Message) : Nat :=
  68 + 6*m.fields.length + c.owner.utf8ByteSize + c.path.utf8ByteSize +
    (m.body.head?.map fun v => Text.budget lim v + min (bytesOf v) lim.paragraphBytes).getD 0

/-- What the counted `Context.signal` may do, also when it refuses. -/
theorem Context.signalW_cost (c : Context) (lim : Limits) (m : DBus.Wire.Message) :
    (c.signalW lim m).cost ≤ c.signalBudget lim m := by
  have text (v : DBus.Wire.Value) := Text.decodeW_pays lim v
  have cursor (v : DBus.Wire.Value) (i : UInt32) (f : Text → Unit → Count (Option Signal))
      (free : ∀ t u, (f t u).cost = 0) :
      (do let t ← Text.decodeW lim v; let u ← cursorOKW t i; f t u : Count (Option Signal)).cost ≤
        Text.budget lim v + min (bytesOf v) lim.paragraphBytes + 1 := by
    rw [Count.cost_bind]
    obtain ⟨all,ok⟩ := text v
    cases r : (Text.decodeW lim v).result with
    | error => dsimp only; omega
    | ok t =>
      obtain ⟨small,_⟩ := ok t r
      dsimp only at small ⊢
      rw [Count.cost_bind,cursorOKW_cost]
      split
      · rw [free]; omega
      · omega
  unfold Context.signalW Context.signalBudget
  rw [Count.cost_bind]
  dsimp only [tick]
  suffices ∀ x : Count (Option Signal), x.cost ≤ 4 + (m.body.head?.map fun v => Text.budget lim v +
      min (bytesOf v) lim.paragraphBytes).getD 0 → 64 + 6*m.fields.length + c.owner.utf8ByteSize +
      c.path.utf8ByteSize + x.cost ≤ 68 + 6*m.fields.length + c.owner.utf8ByteSize + c.path.utf8ByteSize +
      (m.body.head?.map fun v => Text.budget lim v + min (bytesOf v) lim.paragraphBytes).getD 0 by
    refine this _ ?_
    split
    · exact Nat.zero_le _
    generalize Export.text m 3 = member
    generalize (Export.text m 8).getD "" = tag
    generalize m.body = body
    cases member with
    | none => exact Nat.zero_le _
    | some member =>
    dsimp only
    split
    case h_1 v =>
      rw [Count.cost_bind]
      have := (text v).1
      simp only [List.head?_cons,Option.map_some,Option.getD_some]
      split
      · rw [show ∀ a, (pure a : Count (Option Signal)).cost = 0 from fun _ => rfl]; omega
      · omega
    case h_4 v k s =>
      refine Nat.le_trans ?_ (Nat.le_add_right 4 _)
      have (x : Count (List DBus.Wire.Value)) : (discard x).cost = x.cost := by
        obtain ⟨r,n⟩ := x
        cases r <;> rfl
      rw [Count.cost_bind,this]
      split <;> exact Nat.le_of_ble_eq_true rfl
    case h_5 v i b =>
      simp only [List.head?_cons,Option.map_some,Option.getD_some]
      exact Nat.le_trans (cursor v i (fun t _ => pure (some (.update ⟨t,i,b,none⟩))) fun _ _ => rfl) (by omega)
    case h_6 v i b u =>
      simp only [List.head?_cons,Option.map_some,Option.getD_some]
      refine Nat.le_trans (cursor v i _ fun t _ => ?_) (by omega)
      split <;> rfl
    all_goals exact Nat.zero_le _
  intro x h
  omega

/-- What the counted `reply` may do, also when it refuses. -/
theorem replyW_cost (owner : String) (serial : UInt32) (sig : String) (m : DBus.Wire.Message) :
    (replyW owner serial sig m).cost = 16 + 4*m.fields.length + 2*owner.utf8ByteSize := by
  unfold replyW
  rw [Count.cost_bind]
  dsimp only [tick]
  refine Nat.add_eq_left.mpr ?_
  split
  · split
    · split <;> rfl
    · rfl
  · rfl

/-- After the envelope, an answer costs at most this. -/
theorem answersW_cost (lim : Limits) (c : Context) (owner : String) (serial : UInt32) (m : DBus.Wire.Message) :
    (createdW lim owner serial m).cost ≤ 272 + 4*m.fields.length + 2*owner.utf8ByteSize ∧
    (c.handledW serial m).cost ≤ 18 + 4*m.fields.length + 2*c.owner.utf8ByteSize ∧
    (c.acknowledgedW serial m).cost ≤ 17 + 4*m.fields.length + 2*c.owner.utf8ByteSize := by
  unfold createdW Context.handledW Context.acknowledgedW
  simp only [Count.cost_bind,replyW_cost]
  refine ⟨?_,?_,?_⟩
  · split
    · dsimp only [lump]; omega
    · omega
  · split
    · dsimp only [tick]
      split
      · rw [show ∀ a, (pure a : Count Bool).cost = 0 from fun _ => rfl]; omega
      · rw [show ∀ e, (throw e : Count Bool).cost = 0 from fun _ => rfl]; omega
    · omega
  · split
    · dsimp only [tick]
      split
      · rw [show ∀ a, (pure a : Count Unit).cost = 0 from fun _ => rfl]; omega
      · rw [show ∀ e, (throw e : Count Unit).cost = 0 from fun _ => rfl]; omega
    · omega

end LeanGtk.IBus.Wire

namespace LeanGtk.IBus.Adapter
open LeanGtk.Wayland (Count)
open LeanGtk.Wayland.Count (tick lump)

variable {σ μ : Type} {lim : Limits}

/-- `checkText` with charges: the search for NUL, the count of the characters and the removal of line ends are three
passes. `trial` is the charge for trying the edit, which is work of the editor. -/
def checkTextW (trial : Nat) (input : TextInput lim) (event : TextEvent) : Count TextEvent := do
  let text := match event with
    | .preedit value _ | .commit value | .replace _ value => value
    | .cancel => ""
  tick 2
  lump 0 (lim.check .paragraphBytes text.utf8ByteSize)
  lump 0 (lim.check .displayReply text.utf8ByteSize)
  tick text.utf8ByteSize
  if text.contains '\x00' then throw (.invalidArgument "IBus text contains NUL")
  tick (2*text.utf8ByteSize)
  let event ← match event with
    | .commit value => pure (.commit (Field.singleLine value))
    | .preedit value cursor => do
      if cursor > value.length then throw (.invalidArgument "IBus preedit cursor")
      pure event
    | .replace old value => pure (.replace old (Field.singleLine value))
    | .cancel => pure event
  let _ ← lump trial (input.step event)
  return event

/-- `State.accept` with charges. `look` is the charge for looking up the focused field in the window. The answer
to a key takes the first of the held keys away, which copies the others. -/
def State.acceptW (look trial : Nat) (s : State lim) (owner : WindowRoster.Owner) (w : Runtime.State σ μ lim)
    (out : Service.Output) : Count (State lim × Option Delivery) := do
  let idle := (s,none)
  match out with
  | .key .. => lump (8 + look + s.held) (s.accept owner w out)
  | .text t event =>
    tick (4 + look)
    if !s.live owner w t then return idle
    let some editor := w.host.route.editor | return idle
    return (s,some (.text (← checkTextW trial editor.input event)))
  | .forward t key =>
    tick (4 + look)
    if !s.live owner w t || key.state &&& 0x5f001fff != key.state then return idle
    return (s,some (.synthetic key))

/-- The counted `checkText` gives what `checkText` gives. -/
theorem checkTextW_result (trial : Nat) (input : TextInput lim) (e : TextEvent) :
    (checkTextW trial input e).result = checkText input e := by
  unfold checkTextW checkText
  refine Count.twin_tick (Count.twin_bind rfl fun _ => Count.twin_bind rfl fun _ => Count.twin_tick ?_)
  cases e
  all_goals
    dsimp only
    split
    · rfl
    refine Count.twin_tick ?_
  case preedit =>
    split
    · rfl
    · exact Count.twin_bind rfl fun _ => Count.twin_bind rfl fun _ => rfl
  all_goals exact Count.twin_bind rfl fun _ => Count.twin_bind rfl fun _ => rfl

/-- The counted `State.accept` gives what `State.accept` gives. -/
theorem State.acceptW_result (look trial : Nat) (s : State lim) (owner : WindowRoster.Owner)
    (w : Runtime.State σ μ lim) (out : Service.Output) :
    (s.acceptW look trial owner w out).result = s.accept owner w out := by
  cases out with
  | key => rfl
  | text t e =>
    unfold State.acceptW State.accept
    refine Count.twin_tick ?_
    dsimp only
    split
    · rfl
    cases w.host.route.editor with
    | none => rfl
    | some editor => exact Count.twin_bind (checkTextW_result ..) fun _ => rfl
  | forward =>
    unfold State.acceptW State.accept
    refine Count.twin_tick ?_
    dsimp only
    split <;> rfl

/-- What the counted `checkText` may do, also when it refuses. -/
theorem checkTextW_cost (trial : Nat) (input : TextInput lim) (e : TextEvent) :
    (checkTextW trial input e).cost ≤ 2 + 3*min (content e).utf8ByteSize lim.paragraphBytes + trial := by
  have pays : Count.Pays (checkTextW trial input e)
      (2 + 3*min (content e).utf8ByteSize lim.paragraphBytes + trial) (fun _ => True) fun _ => 0 := by
    unfold checkTextW
    have same : (match e with | .preedit value _ | .commit value | .replace _ value => value | .cancel => "") =
      content e := rfl
    simp only [same]
    refine Count.Pays.tick (by omega) (Count.Pays.bind (good := fun _ => (content e).utf8ByteSize ≤ lim.paragraphBytes)
      (left := fun _ => 3*min (content e).utf8ByteSize lim.paragraphBytes + trial)
      (Count.Pays.lump (by omega) fun _ ok => ⟨limit_ok.mp ok,by omega⟩) fun _ _ small => ?_)
    refine Count.Pays.bind (good := fun _ => True)
      (left := fun _ => 3*min (content e).utf8ByteSize lim.paragraphBytes + trial)
      (Count.Pays.lump (by omega) fun _ _ => ⟨trivial,by omega⟩) fun _ _ _ => ?_
    refine Count.Pays.tick (by omega) ?_
    split
    · exact Count.Pays.fail
    refine Count.Pays.tick (by omega) ?_
    have last (r : TextEvent) : Count.Pays (do let _ ← lump trial (input.step r); return r : Count TextEvent) trial
        (fun _ => True) fun _ => 0 :=
      Count.Pays.bind (good := fun _ => True) (left := fun _ => 0)
        (Count.Pays.lump (Nat.le_refl _) fun _ _ => ⟨trivial,Nat.le_refl _⟩) fun _ _ _ =>
          Count.Pays.pure trivial (Nat.zero_le _)
    have enough : trial ≤ 2 + 3*min (content e).utf8ByteSize lim.paragraphBytes + trial - 2 := by omega
    cases e
    case preedit =>
      dsimp only
      split
      · exact Count.Pays.fail
      · rw [pure_bind]; exact Count.Pays.within (last _) (by omega) fun _ g => g
    all_goals
      dsimp only
      rw [pure_bind]
      exact Count.Pays.within (last _) (by omega) fun _ g => g
  exact pays.1

/-- The bytes of the text that an output brings. -/
def carried : Service.Output → Nat
  | .text _ e => (content e).utf8ByteSize
  | _ => 0

/-- What the counted `State.accept` may do, also when it refuses. -/
theorem State.acceptW_cost (look trial : Nat) (s : State lim) (owner : WindowRoster.Owner)
    (w : Runtime.State σ μ lim) (out : Service.Output) : (s.acceptW look trial owner w out).cost ≤
      8 + look + s.held + 3*min (carried out) lim.paragraphBytes + trial := by
  cases out with
  | key => simp only [State.acceptW,lump]; omega
  | text t e =>
    unfold State.acceptW
    rw [Count.cost_bind]
    dsimp only [tick,carried]
    split
    · rw [show ∀ a, (pure a : Count (State lim × Option Delivery)).cost = 0 from fun _ => rfl]; omega
    cases w.host.route.editor with
    | none =>
      dsimp only
      rw [show ∀ a, (pure a : Count (State lim × Option Delivery)).cost = 0 from fun _ => rfl]; omega
    | some editor =>
      dsimp only
      have := checkTextW_cost trial editor.input e
      rw [Count.cost_bind]
      split
      · rw [show ∀ a, (pure a : Count (State lim × Option Delivery)).cost = 0 from fun _ => rfl]; omega
      · omega
  | forward =>
    unfold State.acceptW
    rw [Count.cost_bind]
    dsimp only [tick]
    split
    all_goals rw [show ∀ a, (pure a : Count (State lim × Option Delivery)).cost = 0 from fun _ => rfl]; omega

end LeanGtk.IBus.Adapter
