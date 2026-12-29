import LeanGtk.Backend.Mac.Ax
import LeanGtk.Backend.Mac.Framing
import LeanGtk.Backend.Mac.Panels
import LeanGtk.Backend.Mac.Event
import LeanGtk.Backend.Mac.Magnify
import LeanGtk.Backend.Mac.Menu

/-! # Opt-in AppKit services (Plan.md §3.4, §3.7, §4.6 H-7, §4.10 B-6/B-9)

Only the serialized worker sends requests. An acknowledgement means the
replacement is installed, or the observer is active with its initial value
queued. An error aborts dispatch. Closing the window must remove both the
menu and observer and discard queued callbacks before the next window.
-/
namespace LeanGtk.Mac.Service

/-- What the macOS driver does for the program besides the window. Each service is off unless the
program sets it here. -/
structure Config (σ μ : Type) where
  /-- The commands of the menu bar with their shortcuts, built together for each published model. With no menu,
  the application's configured routing policy is untouched. -/
  menu : Option (σ → MenuCommands.Table μ) := none
  /-- The heading in the menu bar for the key of a group in `menu`. -/
  title : String → String := id
  /-- Follow the settings of macOS for dark mode, contrast, reduced motion and text size. -/
  appearance : Bool := false
  /-- Publish installed accessibility nodes and accept their checked actions. -/
  accessibility : Bool := false
  /-- Open the clipboard to the program: for copy, cut and paste in text fields, and for
  `Cmd.clipboardRead` and `Cmd.clipboardWrite`. A write still needs a recent user action. When this is off, each
  of them is refused and counted in `Stats.refused`, and a cut still deletes the text in its field. -/
  pasteboard : Bool := false
  /-- Opt into panels by mapping validated results to application messages. -/
  panel : Option (Panels.Completion → μ) := none
  /-- The message for About in the application menu. Without it the row opens the standard panel of macOS. -/
  about : Option μ := none
  /-- The message for a file that the user opened with the app: in the Finder with a double click or Open
  With, or by a drop on the icon of the app. One for each file, in order, after the first frame. The
  `Info.plist` of the app says which types it opens. Without a handler such files are refused and counted.
  It brings no `UserActivation`. -/
  opened : Option (FileDrop.Grant → μ) := none

/-- A single native record, including any bounded LAA1 edit payload. -/
def inputLimit (lim : Limits) (accessibility : Bool) : Nat :=
  if accessibility then min Limits.default.displayReply lim.displayReply else 128

/-- Distinguish variable-size LAA1 actions from the fixed event ABI, even
when an edit request happens to occupy exactly 128 bytes. -/
def isAction (b : ByteArray) : Bool := b.extract 0 4 == "LAA1".toUTF8

/-- AppKit must recheck the packet deadline on the main thread before
writing or presenting. Pasteboard calls return one reply synchronously.
A panel may return zero bytes while pending. Poll only the specified panel
and acknowledge revocation with zero bytes. The reply cap includes framing
and must be applied before copying into Lean. On close, revoke outstanding
panels and invalidate all callbacks before another worker starts. -/
inductive TransferCall where
  | submit (packet : Transfer.Packet)
  | pollPanel (serial : UInt64)
  | revoke (packet : Transfer.Packet)
  /-- The names of the files with this number, dropped or opened, once. The reply is that of `Mac.Files`. -/
  | files (serial : UInt32)

/-- Native copy budget for this exact call, bounded even under relaxed limits. -/
def TransferCall.budget (lim : Limits) (call : TransferCall) : UInt32 := Id.run do
  let payload := match call with
    | .submit p => match p.op with
      | .write => 0
      | .read => min lim.clipboard Limits.default.clipboard
      | .panel _ => min lim.paragraphBytes Limits.default.paragraphBytes
    | .pollPanel _ => min lim.paragraphBytes Limits.default.paragraphBytes
    | .revoke _ => 0
    | .files _ => min lim.clipboard Limits.default.clipboard
  if call matches .revoke _ then return 0
  return (min (32+payload) (min lim.displayReply Limits.default.displayReply)).toUInt32

/-- Lower checked operations to the native ABI without asking C to parse
the LPB1/LPN1 transcript. Only submissions carry payload or deadline. -/
def transfer {m : Type → Type}
    (native : UInt32 → UInt64 → UInt64 → ByteArray → UInt32 → m ByteArray)
    (request : TransferCall) (budget : UInt32) : m ByteArray :=
  match request with
  | .submit p =>
    let op := match p.op with
      | .read => 1
      | .write => 2
      | .panel .openFile => 3
      | .panel .saveFile => 4
      | .panel .directory => 5
    native op.toUInt32 p.serial (p.deadline.getD 0) (p.bytes.extract 32 p.bytes.size) budget
  | .pollPanel serial => native 6 serial 0 .empty budget
  | .revoke p => native 7 p.serial 0 .empty budget
  | .files serial => native 8 serial.toUInt64 0 .empty budget

/-- A checked publication retains native metadata beside the transcript.
The bridge consumes typed rows directly, avoiding a second parser in C. -/
structure Publication where
  bytes : ByteArray
  revision : UInt64
  groups : Array Menu.Group

/-- One operation at a time, with no application pointers or messages. -/
inductive Request where
  | menu (publication : Publication)
  | watchAppearance

/-- LGM1 is the exact Menu.Snapshot.publish packet. LGA1 alone registers
for the initial appearance and subsequent changes until window close. -/
def Request.packet : Request → ByteArray
  | .menu publication => publication.bytes
  | .watchAppearance => "LGA1".toUTF8

/-- Native rows use boxed tuples so the shim needs no Lean structure layout. -/
abbrev Rows := Array (String × Array (String × UInt32 × Bool))

/-- Native registration has revision zero. A positive revision atomically
replaces all groups. The shim returns only a success code or an IO error. -/
def send {m : Type → Type} [Monad m] (native : UInt64 → Rows → m Unit)
    (req : Request) : m ByteArray := do
  match req with
  | .watchAppearance => native 0 #[]
  | .menu p =>
    native p.revision (p.groups.map fun g => (g.title,g.items.map fun i =>
      (if i.hint.isEmpty then i.title else i.title ++ "  " ++ i.hint,i.tag,i.enabled)))
  return .empty

/-- Both operations acknowledge success with zero bytes. No untrusted
result is retained or passed to application code. -/
def Request.check (_ : Request) (bytes : ByteArray) : Result Unit := do
  if bytes.size != 0 then throw (.malformed "AppKit service" 0 "unexpected reply payload")

/-- The only record with tag 23, for About in the application menu: every other byte is zero. -/
def aboutRecord : ByteArray := ⟨#[23] ++ Array.replicate 127 0⟩

/-- The only two records with tag 19, for a change of full screen that is over: 1 if the window has full
screen now and 0 if not, and every other byte is zero. -/
def fullScreenRecord (on : Bool) : ByteArray :=
  ⟨#[19,0,0,0,if on then 1 else 0] ++ Array.replicate 123 0⟩

/-- What a record of tag 19 says. `none` for any other record. -/
def fullScreen? (b : ByteArray) : Option Bool :=
  if b[0]? = some 19 then [true,false].find? (b = fullScreenRecord ·) else none

/-- Records that the window can do without, by their tag. If one is malformed or was not asked for, the
backend counts it as refused and goes on. A bad record of another kind ends the run. -/
def optional (b : ByteArray) : Bool :=
  b.extract 0 4 == ⟨#[23,0,0,0]⟩ || b.extract 0 4 == ⟨#[17,0,0,0]⟩ || b.extract 0 4 == ⟨#[19,0,0,0]⟩ ||
    b.extract 0 4 == ⟨#[22,0,0,0]⟩

/-- The number that the shim sends for a cause. -/
def causeCode : Activation.Cause → UInt32
  | .other => 0
  | .mouse => 1
  | .key => 2

/-- The only record for this choice in the program's menus: tag 17, the item tag, the revision, the
cause in the field `x`, and zero in every other byte. -/
def menuRecord (revision : UInt64) (tag : UInt32) (cause : Activation.Cause) : ByteArray :=
  ((((((Bytes.Writer.empty 128).u32le 17).u32le tag).u32le revision.toUInt32).u32le
    (revision >>> 32).toUInt32).u32le (causeCode cause) |>.zeros 108).bytes

/-- The only record for these settings of the system: tag 18, the bits (1 dark, 2 more contrast, 4 less
motion), the factor of the text in 1/64, and zero in every other byte. -/
def appearanceRecord (bits scale : UInt32) : ByteArray :=
  ((((Bytes.Writer.empty 128).u32le 18).u32le bits).u32le scale |>.u32le 0 |>.append
    ⟨Array.replicate 112 0⟩).bytes

/-- What such a record says. -/
def appearanceOf (bits scale : UInt32) : Appearance where
  dark := bits &&& 1 != 0
  highContrast := bits &&& 2 != 0
  reduceMotion := bits &&& 4 != 0
  textScale := (scale.toNat : Rat) / 64

/-- Checked selection or environment change. Neither is a keyboard or
pointer gesture. A menu choice says what caused it. Ordinary input keeps the original event decoder. -/
inductive Input where
  | event (value : Event)
  | menu (revision : UInt64) (tag : UInt32) {cause : Activation.Cause}
  | appearance (value : Appearance)
  /-- About was chosen in the application menu. -/
  | about
  /-- A change of full screen is over, or it failed. The window has this state now. -/
  | fullScreen (on : Bool)
  /-- Two fingers pinched on a trackpad. -/
  | magnify (report : Magnify.Report)

/-- Extend the 128-byte little-endian event ABI. Tag 17 has a positive
item tag at offset 4, a nonzero u64 revision at 8 and the cause at 16:
0 other, 1 mouse, 2 key. It is one `menuRecord`. Tag 18 has dark,
increased contrast and reduced motion bits (0,1,2) at 4 and a positive
text multiplier in 64ths at 8. Cap it at 8× before layout. Unused bits
and trailing bytes must be zero, even for stale callbacks. Tag 23 is `aboutRecord`, and tag 19 is one of
`fullScreenRecord`. Tag 22 is read by `Magnify.decode`. -/
def decode (lim : Limits) (b : ByteArray) : Result Input := do
  if b.size != 128 then throw (.malformed "AppKit" 0 "expected one event")
  lim.check .displayReply b.size
  let (kind,r) ← (Bytes.Reader.ofBytes b "AppKit").u32le
  if kind == 23 then
    if b = aboutRecord then return .about
    throw (.malformed "AppKit" 4 "reserved bytes of About")
  if kind == 19 then
    let some on := fullScreen? b | throw (.malformed "AppKit" 4 "invalid full screen report")
    return .fullScreen on
  if kind == 22 then return .magnify (← Magnify.decode lim b)
  if kind != 17 && kind != 18 then return .event (← Event.decode lim b)
  let (code,r) ← r.u32le
  let (lo,r) ← r.u32le
  let (hi,r) ← r.u32le
  if kind == 17 then
    let revision := lo.toUInt64 ||| (hi.toUInt64 <<< 32)
    if code == 0 || revision == 0 then throw (.malformed "AppKit" 4 "invalid menu address")
    let (x,_) ← r.u32le
    let some cause := [Activation.Cause.other,.mouse,.key].find? (causeCode · == x)
      | throw (.malformed "AppKit" 16 "unknown cause of a menu choice")
    if b = menuRecord revision code cause then return .menu revision code (cause := cause)
    throw (.malformed "AppKit" 20 "reserved bytes of a menu choice")
  let (reserved,_) ← r.bytesN 112
  if reserved.data.any (· != 0) then throw (.malformed "AppKit" 16 "reserved service bytes")
  if code > 7 || lo == 0 || lo > 512 || hi != 0 then
    throw (.malformed "AppKit" 4 "invalid appearance")
  return .appearance {
    dark := code &&& 1 != 0,highContrast := code &&& 2 != 0,reduceMotion := code &&& 4 != 0
    textScale := (lo.toNat : Rat) / 64}

/-- A record that is read as About is the one record of tag 23. -/
theorem decode_about {lim : Limits} {b : ByteArray} (h : decode lim b = .ok .about) :
    b = aboutRecord ∧ b.size = 128 ∧ b.size ≤ lim.displayReply := by
  have size : aboutRecord.size = 128 := by simp [aboutRecord,ByteArray.size]
  unfold decode at h
  generalize aboutRecord = a at size h ⊢
  simp only [bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at h
  repeat' split at h
  all_goals first
    | contradiction
    | (cases h; done)
    | (rename_i ok _ _ _ _ eq
       exact ⟨eq,eq ▸ size,(Limits.check_eq_ok_iff ..).1 ok⟩)

/-- A record that is read as a menu choice is the one record of this choice. -/
theorem decode_menu {lim : Limits} {b : ByteArray} {revision : UInt64} {tag : UInt32}
    {cause : Activation.Cause} (h : decode lim b = .ok (.menu revision tag (cause := cause))) :
    b = menuRecord revision tag cause ∧ revision ≠ 0 ∧ tag ≠ 0 := by
  unfold decode at h
  generalize aboutRecord = a at h
  simp only [bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at h
  repeat' split at h
  all_goals first
    | contradiction
    | (cases h; done)
    | (rename_i eq
       cases h
       simp_all)

/-- The records that are read as a pinch are exactly those of `Magnify`. -/
theorem decode_magnify (lim : Limits) (b : ByteArray) (r : Magnify.Report) :
    decode lim b = .ok (.magnify r) ↔ b = r.record ∧ 128 ≤ lim.displayReply := by
  constructor
  · intro h
    refine (Magnify.decode_iff lim b r).1 ?_
    unfold decode at h
    generalize aboutRecord = a at h
    generalize fullScreen? b = found at h
    simp only [bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at h
    repeat' split at h
    all_goals first
      | contradiction
      | (cases h; done)
      | (cases h; assumption)
  · intro h
    have read := (Magnify.decode_iff lim b r).2 h
    obtain ⟨rfl,room⟩ := h
    obtain ⟨rest,tag⟩ := r.record_tag "AppKit"
    have size := r.record_size
    generalize r.record = b at *
    have fits : lim.check .displayReply 128 = .ok () := (Limits.check_eq_ok_iff ..).2 room
    simp [decode,size,fits,tag,read,bind,Except.bind,pure,Except.pure]

/-- An event that `Event.decode` reads is never a pinch. -/
theorem decode_event {lim : Limits} {b : ByteArray} {e : Event} (h : decode lim b = .ok (.event e))
    (m : MagnifyEvent) : e.raw ≠ .magnify m := by
  suffices Event.decode lim b = .ok e from Event.decode_plain this m
  unfold decode at h
  generalize aboutRecord = a at h
  generalize fullScreen? b = found at h
  simp only [bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at h
  repeat' split at h
  all_goals first
    | contradiction
    | (cases h; done)
    | (cases h; assumption)

/-- Such a record has the size of every event. -/
theorem fullScreenRecord_size (on : Bool) : (fullScreenRecord on).size = 128 := by
  simp [fullScreenRecord,ByteArray.size]

private theorem fullScreenRecord_first (on : Bool) : (fullScreenRecord on)[0]? = some 19 := by
  rw [getElem?_pos _ _ (by rw [fullScreenRecord_size]; decide)]
  simp [fullScreenRecord,ByteArray.getElem_eq_getElem_data]

private theorem fullScreenRecord_ne : fullScreenRecord false ≠ fullScreenRecord true := by
  intro h
  have g := congrArg (fun b => b.data.toList.drop 4 |>.head?) h
  simp [fullScreenRecord] at g

/-- Exactly the two records of tag 19 are read as reports. -/
theorem fullScreen?_eq (b : ByteArray) (on : Bool) :
    fullScreen? b = some on ↔ b = fullScreenRecord on := by
  constructor
  · intro h
    unfold fullScreen? at h
    split at h
    · simpa using List.find?_some h
    · contradiction
  · rintro rfl
    unfold fullScreen?
    rw [ite_eq_left (fullScreenRecord_first on)]
    have ne := fullScreenRecord_ne
    generalize fullScreenRecord = r at ne ⊢
    cases on <;> simp [ne]

/-- A record that is read as a report of full screen is the one record for this state. -/
theorem decode_fullScreen {lim : Limits} {b : ByteArray} {on : Bool}
    (h : decode lim b = .ok (.fullScreen on)) :
    b = fullScreenRecord on ∧ b.size = 128 ∧ b.size ≤ lim.displayReply := by
  suffices fullScreen? b = some on ∧ b.size ≤ lim.displayReply from
    have e := (fullScreen?_eq _ _).1 this.1
    ⟨e,e ▸ fullScreenRecord_size on,this.2⟩
  unfold decode at h
  generalize aboutRecord = a at h
  generalize fullScreen? b = found at h ⊢
  simp only [bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at h
  repeat' split at h
  all_goals first
    | contradiction
    | (cases h; done)
    | (cases h
       exact ⟨by first | rfl | assumption,by
         have k : lim.check .displayReply b.size = .ok () := by first | assumption | (rename_i u _ _ _ _ _; exact u)
         exact (Limits.check_eq_ok_iff ..).1 k⟩)

set_option maxRecDepth 4000 in
/-- Both records are read, if the limits allow a record of 128 bytes at all. -/
theorem decode_fullScreenRecord (lim : Limits) (on : Bool) (room : 128 ≤ lim.displayReply) :
    decode lim (fullScreenRecord on) = .ok (.fullScreen on) := by
  have size := fullScreenRecord_size on
  have found := (fullScreen?_eq _ on).2 rfl
  have fits : lim.check .displayReply 128 = .ok () := (Limits.check_eq_ok_iff ..).2 room
  have tag : ∃ r, (Bytes.Reader.ofBytes (fullScreenRecord on) "AppKit").u32le = .ok (19,r) := by
    cases on <;> exact ⟨_,rfl⟩
  generalize fullScreenRecord on = b at *
  obtain ⟨r,tag⟩ := tag
  simp [decode,size,fits,tag,found,bind,Except.bind,pure,Except.pure]

/-- Only a record of 128 bytes is read at all, and only if the limits allow one. -/
theorem decode_size {lim : Limits} {b : ByteArray} {input : Input} (h : decode lim b = .ok input) :
    b.size = 128 ∧ 128 ≤ lim.displayReply := by
  unfold decode at h
  generalize aboutRecord = a at h
  generalize fullScreen? b = found at h
  simp only [bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at h
  split at h
  · contradiction
  rename_i size
  have size : b.size = 128 := by simpa using size
  rw [size] at h
  cases fits : lim.check .displayReply 128 with
  | error e => rw [fits] at h; contradiction
  | ok u => exact ⟨size,(Limits.check_eq_ok_iff ..).1 fits⟩

set_option maxRecDepth 4000 in
/-- The one record of About is read, if the limits allow a record of 128 bytes at all. -/
theorem decode_aboutRecord (lim : Limits) (room : 128 ≤ lim.displayReply) :
    decode lim aboutRecord = .ok .about := by
  have size : aboutRecord.size = 128 := by simp [aboutRecord,ByteArray.size]
  have fits : lim.check .displayReply 128 = .ok () := (Limits.check_eq_ok_iff ..).2 room
  obtain ⟨r,tag⟩ : ∃ r, (Bytes.Reader.ofBytes aboutRecord "AppKit").u32le = .ok (23,r) := ⟨_,rfl⟩
  unfold decode
  generalize aboutRecord = b at *
  simp [size,fits,tag,bind,Except.bind,pure,Except.pure]

private def choice (revision : UInt64) (tag : UInt32) (cause : Activation.Cause) : Bytes.Writer :=
  (((((Bytes.Writer.empty 128).u32le 17).u32le tag).u32le revision.toUInt32).u32le
    (revision >>> 32).toUInt32).u32le (causeCode cause)

/-- The records that are read as a choice in a menu are exactly those of the choices whose item tag and
revision are not zero. -/
theorem decode_menu_iff (lim : Limits) (b : ByteArray) (revision : UInt64) (tag : UInt32)
    (cause : Activation.Cause) : decode lim b = .ok (.menu revision tag (cause := cause)) ↔
      b = menuRecord revision tag cause ∧ tag ≠ 0 ∧ revision ≠ 0 ∧ 128 ≤ lim.displayReply := by
  refine ⟨fun h => ?_,?_⟩
  · obtain ⟨same,alive,named⟩ := decode_menu h
    exact ⟨same,named,alive,(decode_size h).2⟩
  · rintro ⟨rfl,named,alive,room⟩
    have last := Bytes.Writer.zeros_spec (choice revision tag cause) 108
    have record : menuRecord revision tag cause = ((choice revision tag cause).zeros 108).bytes := rfl
    have size : (menuRecord revision tag cause).size = 128 := by
      have empty : (Bytes.Writer.empty 128).size = 0 := rfl
      refine last.1.trans ?_
      simp only [choice,Bytes.Writer.size_u32le,empty]
    have e5 := last.2
    rw [← record] at e5
    have fits : lim.check .displayReply 128 = .ok () := (Limits.check_eq_ok_iff ..).2 room
    have found : [Activation.Cause.other,.mouse,.key].find? (causeCode · == causeCode cause) = some cause := by
      cases cause <;> rfl
    unfold decode
    generalize whole : menuRecord revision tag cause = b at *
    unfold choice at e5
    have e4 := (Bytes.Writer.extends_u32le _ _).trans e5
    have e3 := (Bytes.Writer.extends_u32le _ _).trans e4
    have e2 := (Bytes.Writer.extends_u32le _ _).trans e3
    have e1 := (Bytes.Writer.extends_u32le _ _).trans e2
    obtain ⟨r1,t1,f1⟩ := (Framing.Front.start b 128 "AppKit").write32 e1
    obtain ⟨r2,t2,f2⟩ := f1.write32 e2
    obtain ⟨r3,t3,f3⟩ := f2.write32 e3
    obtain ⟨r4,t4,f4⟩ := f3.write32 e4
    obtain ⟨r5,t5,_⟩ := f4.write32 e5
    have join := Framing.halves revision
    generalize revision.toUInt32 = lo at t3 join
    generalize (revision >>> 32).toUInt32 = hi at t4 join
    simp [size,fits,t1,t2,t3,t4,t5,join,named,alive,found,whole,bind,Except.bind,pure,Except.pure]

private theorem zero_bytes {b : ByteArray} (size : b.size = 112) (zero : b.data.any (· != 0) = false) :
    b = ⟨Array.replicate 112 0⟩ := by
  apply ByteArray.ext
  apply Array.ext
  · simpa using size
  · intro i h1 h2
    rw [Array.any_eq_false] at zero
    simpa using zero i h1

/-- The records that are read as settings of the system are exactly those of the three bits and of a factor
from 1/64 to 8. The four settings are those of the record. -/
theorem decode_appearance_iff (lim : Limits) (b : ByteArray) (value : Appearance) :
    decode lim b = .ok (.appearance value) ↔ ∃ bits scale, b = appearanceRecord bits scale ∧ bits ≤ 7 ∧
      1 ≤ scale ∧ scale ≤ 512 ∧ value = appearanceOf bits scale ∧ 128 ≤ lim.displayReply := by
  constructor
  · intro h
    obtain ⟨size,room⟩ := decode_size h
    unfold decode at h
    generalize aboutRecord = a at h
    generalize fullScreen? b = found at h
    simp only [bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at h
    repeat' split at h
    all_goals first | contradiction | (cases h; done) | skip
    rename_i first _ _ _ kind _ _ second _ _ third _ _ fourth choice_ _ _ rest zero range
    simp only [Bool.and_eq_true,bne_iff_ne,ne_eq,not_and,Decidable.not_not,beq_iff_eq] at kind choice_
    replace kind := kind choice_
    simp only [Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq,bne_iff_ne,ne_eq,not_or,Decidable.not_not] at range
    obtain ⟨⟨⟨few,some_⟩,most⟩,none_⟩ := range
    have front := (((Framing.Front.start b 128 "AppKit").read32 first).read32 second).read32 third
    obtain ⟨long,front⟩ := (front.read32 fourth).readBytes rest
    rw [kind,none_,zero_bytes long (by simpa using zero)] at front
    refine ⟨_,_,front.finish ?_,UInt32.not_lt.1 few,?_,UInt32.not_lt.1 most,by cases h; rfl,room⟩
    · rw [front.left,(Bytes.Writer.append_spec ..).1,size]
      have empty : (Bytes.Writer.empty 128).size = 0 := rfl
      simp only [Bytes.Writer.size_u32le,empty]
      simp [ByteArray.size]
    · exact UInt32.not_lt.1 fun l => some_ (UInt32.lt_one_iff.1 l)
  · rintro ⟨bits,scale,rfl,few,low,high,rfl,room⟩
    have fits : lim.check .displayReply 128 = .ok () := (Limits.check_eq_ok_iff ..).2 room
    have pad : (⟨Array.replicate 112 0⟩ : ByteArray).size = 112 := by simp [ByteArray.size]
    have clear_ : (⟨Array.replicate 112 0⟩ : ByteArray).data.any (· != 0) 0
        (⟨Array.replicate 112 0⟩ : ByteArray).size = false := by
      refine Array.any_eq_false.2 fun i h => ?_
      simp
    have e5 : ((((Bytes.Writer.empty 128).u32le 18).u32le bits).u32le scale |>.u32le 0 |>.append
      ⟨Array.replicate 112 0⟩).Extends (appearanceRecord bits scale) := Bytes.Writer.Extends.refl _
    have size : (appearanceRecord bits scale).size = 128 := by
      refine (Bytes.Writer.append_spec _ _).1.trans ?_
      have empty : (Bytes.Writer.empty 128).size = 0 := rfl
      simp only [Bytes.Writer.size_u32le,empty,pad]
    generalize appearanceRecord bits scale = b at *
    generalize (⟨Array.replicate 112 0⟩ : ByteArray) = zeros at *
    have e4 := (Bytes.Writer.append_spec _ zeros).2.1.trans e5
    have e3 := (Bytes.Writer.extends_u32le _ _).trans e4
    have e2 := (Bytes.Writer.extends_u32le _ _).trans e3
    have e1 := (Bytes.Writer.extends_u32le _ _).trans e2
    obtain ⟨r1,t1,f1⟩ := (Framing.Front.start b 128 "AppKit").write32 e1
    obtain ⟨r2,t2,f2⟩ := f1.write32 e2
    obtain ⟨r3,t3,f3⟩ := f2.write32 e3
    obtain ⟨r4,t4,f4⟩ := f3.write32 e4
    obtain ⟨r5,t5,_⟩ := f4.writeBytes e5
    rw [pad] at t5
    have few : ¬ 7 < bits := UInt32.not_lt.2 few
    have high : ¬ 512 < scale := UInt32.not_lt.2 high
    have low : scale ≠ 0 := by rintro rfl; exact absurd low (by decide)
    unfold decode
    simp [size,fits,t1,t2,t3,t4,t5,clear_,few,high,low,bind,Except.bind,pure,Except.pure,appearanceOf]

/-- A record with the tag of a menu choice, of the settings of the system, of full screen or of About is
read as nothing else: not as an event and not as a pinch. -/
theorem decode_kinds {lim : Limits} {b : ByteArray} {input : Input} {k : UInt32} (h : decode lim b = .ok input)
    (tag : b.extract 0 4 = Framing.tag k) (own : k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 23) :
    (∀ e, input ≠ .event e) ∧ ∀ m, input ≠ .magnify m := by
  obtain ⟨size,room⟩ := decode_size h
  have fits : lim.check .displayReply 128 = .ok () := (Limits.check_eq_ok_iff ..).2 room
  obtain ⟨r,read⟩ : ∃ r, (Bytes.Reader.ofBytes b "AppKit").u32le = .ok (k,r) := by
    have ok := (Bytes.Reader.u32le_isOk_iff (.ofBytes b "AppKit")).2
      (by show 4 ≤ b.size - 0; omega)
    cases first : (Bytes.Reader.ofBytes b "AppKit").u32le with
    | error e => rw [first] at ok; contradiction
    | ok p => exact ⟨p.2,by rw [← Framing.tag_inj ((Framing.first_word first).symm.trans tag)]⟩
  unfold decode at h
  generalize aboutRecord = a at h
  generalize fullScreen? b = found at h
  simp only [size,fits,read,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at h
  have about : (∀ e, Input.about ≠ .event e) ∧ ∀ m, Input.about ≠ .magnify m := 
    ⟨fun _ e => (by cases e),fun _ e => (by cases e)⟩
  have full (on) : (∀ e, Input.fullScreen on ≠ .event e) ∧ ∀ m, Input.fullScreen on ≠ .magnify m := 
    ⟨fun _ e => (by cases e),fun _ e => (by cases e)⟩
  have look (v) : (∀ e, Input.appearance v ≠ .event e) ∧ ∀ m, Input.appearance v ≠ .magnify m := 
    ⟨fun _ e => (by cases e),fun _ e => (by cases e)⟩
  have item (r t c) : (∀ e, Input.menu r t (cause := c) ≠ .event e) ∧
    ∀ m, Input.menu r t (cause := c) ≠ .magnify m := 
    ⟨fun _ e => (by cases e),fun _ e => (by cases e)⟩
  rcases own with rfl | rfl | rfl | rfl
  · simp (decide := true) only [↓reduceIte] at h
    repeat' split at h
    all_goals first | (cases h; done) | exact Except.ok.inj h ▸ item ..
  · simp (decide := true) only [↓reduceIte] at h
    repeat' split at h
    all_goals first | (cases h; done) | exact Except.ok.inj h ▸ look _
  · simp (decide := true) only [↓reduceIte] at h
    split at h
    · exact Except.ok.inj h ▸ full _
    · cases h
  · simp (decide := true) only [↓reduceIte] at h
    split at h
    · exact Except.ok.inj h ▸ about
    · cases h

/-- Two choices with the same record are the same choice: menu, item and cause. -/
theorem menuRecord_inj {r r' : UInt64} {t t' : UInt32} {c c' : Activation.Cause}
    (same : menuRecord r t c = menuRecord r' t' c') (named : t ≠ 0 ∧ r ≠ 0) (named' : t' ≠ 0 ∧ r' ≠ 0) :
    r = r' ∧ t = t' ∧ c = c' := by
  have a := (decode_menu_iff .default (menuRecord r t c) r t c).2 ⟨rfl,named.1,named.2,by decide⟩
  have b := (decode_menu_iff .default (menuRecord r t c) r' t' c').2 ⟨same,named'.1,named'.2,by decide⟩
  rw [a] at b
  cases b
  exact ⟨rfl,rfl,rfl⟩

end LeanGtk.Mac.Service
