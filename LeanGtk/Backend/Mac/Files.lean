import LeanGtk.Backend.Mac.Backend

/-! # Files from outside on macOS (Plan.md §4.10 B-1, B-6, §4.11 C-4; docs/requests-plan.md §5.9)

Files reach the program in two ways: dropped on the window, or opened with the app in the Finder.
The names can be longer than an event record, so the shim sends a record with a number and gives the
names when it is asked for that number. This module is pure. It reads both, and says who gets the
files.

**Records.** 128 bytes, little endian, in the layout of `Mac.Event`. All other fields are zero.

| Tag | Fields | Meaning |
|---|---|---|
| 20 | `code` serial, `repeat` 1, `x`, `y` | files were dropped at this place |
| 20 | `code` serial, `repeat` 2 | files were opened with the app |
| 21 | `code` 1, `x`, `y` | files are over the window at this place |
| 21 | `code` 0 | they left the window |

A place is in 1/64 point from the top left of the content, as for pointer events. A serial is not 0.

**Names.** Transfer operation 8 with the serial answers with the 32-byte header of
`Mac.Pasteboard`: the magic `LPF1`, operation 1, status 2 (here they are) or 4 (gone or too large),
the size of the rest, the serial as u64, and a zero u64. The rest is the file URLs in UTF-8, one per
line, each line ended by one line feed, which may be missing after the last. The shim should send
the path form of a URL (`filePathURL`), because `/.file/id=…` hides the name.

**The window.** `Mac.Loop` gives each record of 128 bytes to `notice?` before `Service.decode`, and
counts an error as refused. It deals with a notice when the frame before it is shown.
* `.over`, `.left`: `answer` goes to `lgtk_mac_drag_answer`.
* `.dropped serial place`: it asks for the names of `serial` with at most `budget lim` bytes, gives the
  reply to `receive` with the same serial, and delivers what `message` returns. An error is counted.
  `none` means that no view there takes files, which is not an error.
The shim gives the names once, keeps only those of the last drop, and drops them when the window closes.

**The app.** For `.opened serial` the loop asks in the same way and queues what `opened` returns for the
handler `Mac.Service.Config.opened`. The argument `waiting` is the number of replies already in the
queue, so that queueing them cannot fail. It asks also without a handler: the shim keeps the batches of
files in order and tells of the next one when the names of this one were fetched, so nothing replaces a
batch that waits. At most 64 URLs wait in the shim, from the start of the app and across windows. It
drops what does not fit, and a batch that is gone (status 4) tells of that in its place in the order.

A window that is closing takes nothing. The loop checks that first, as it does for panels.
-/

namespace LeanGtk.Mac.Files
open Bytes

variable {σ μ ε ρ : Type} {lim : Limits}

/-- What the shim reports about files from outside. -/
inductive Notice where
  /-- Files were dropped on the window at this place. -/
  | dropped (serial : UInt32) (place : Point)
  /-- Files were opened with the app. -/
  | opened (serial : UInt32)
  /-- Files are over the window at this place. -/
  | over (place : Point)
  /-- The files that were over the window left it. -/
  | left
  deriving DecidableEq, Repr

private def fields (tag code kind : UInt32) (x y : Int32) : Writer :=
  (((((Writer.empty 128).u32le tag).u32le code).u32le 0).u32le kind).i32le x |>.i32le y

/-- The record of a notice. This is the specification of `notice?`. -/
def Notice.record : Notice → ByteArray
  | .dropped serial p => ((fields 20 serial 1 (.ofInt p.x.units) (.ofInt p.y.units)).zeros 104).bytes
  | .opened serial => ((fields 20 serial 2 0 0).zeros 104).bytes
  | .over p => ((fields 21 1 0 (.ofInt p.x.units) (.ofInt p.y.units)).zeros 104).bytes
  | .left => ((fields 21 0 0 0 0).zeros 104).bytes

/-- A place that fits the fields of a record and lies within the largest window. -/
def InRange (lim : Limits) (p : Point) : Prop :=
  (-2^31 ≤ p.x.units ∧ p.x.units < 2^31 ∧ p.x.units.natAbs ≤ 64 * lim.side) ∧
  (-2^31 ≤ p.y.units ∧ p.y.units < 2^31 ∧ p.y.units.natAbs ≤ 64 * lim.side)

/-- What a notice must satisfy: a serial that is not 0, and a place in range. -/
def Notice.Valid (lim : Limits) : Notice → Prop
  | .dropped serial p => serial ≠ 0 ∧ InRange lim p
  | .opened serial => serial ≠ 0
  | .over p => InRange lim p
  | .left => True

private def bad (pos : Nat) (msg : String) : Error := .malformed "AppKit files" pos msg

private def located (lim : Limits) (x y : Int32) : Result Point := do
  lim.check .side ((max x.toInt.natAbs y.toInt.natAbs + 63) / 64)
  return ⟨⟨x.toInt⟩, ⟨y.toInt⟩⟩

private def meaning (lim : Limits) (tag code kind : UInt32) (x y : Int32) : Result Notice := do
  if tag = 20 then
    if code = 0 then throw (bad 4 "serial")
    if kind = 1 then return .dropped code (← located lim x y)
    if kind = 2 then return .opened code
    throw (bad 12 "kind of files")
  if code = 1 then return .over (← located lim x y)
  if code = 0 then return .left
  throw (bad 4 "drag state")

/-- Read a record with tag 20 or 21. `none` for the records of the other decoders. The record must
be exactly the one of the notice it is read as, so every unused field and byte is zero. -/
def notice? (lim : Limits) (b : ByteArray) : Result (Option Notice) := do
  if b.size ≠ 128 then throw (bad 0 "expected one event")
  let (tag, r) ← (Reader.ofBytes b "AppKit files").u32le
  if tag ≠ 20 ∧ tag ≠ 21 then return none
  let (code, r) ← r.u32le
  let (_, r) ← r.u32le
  let (kind, r) ← r.u32le
  let (x, r) ← r.i32le
  let (y, _) ← r.i32le
  let n ← meaning lim tag code kind x y
  if n.record ≠ b then throw (bad 8 "a field that must be zero")
  return some n

private theorem located_ok {x y : Int32} {p : Point} (h : located lim x y = .ok p) :
    InRange lim p := by
  simp only [located, bind, Except.bind, pure, Except.pure] at h
  split at h <;> try contradiction
  next ok =>
    cases h
    have k := (Limits.check_eq_ok_iff ..).mp ok
    have a := x.toInt_lt; have b := x.le_toInt; have c := y.toInt_lt; have d := y.le_toInt
    simp only [Limits.get] at k
    simp only [InRange]
    omega

private theorem located_of {p : Point} (h : InRange lim p) :
    located lim (.ofInt p.x.units) (.ofInt p.y.units) = .ok p := by
  obtain ⟨⟨a, b, c⟩, d, e, f⟩ := h
  have hx : (Int32.ofInt p.x.units).toInt = p.x.units :=
    Int32.toInt_ofInt_of_le (by simpa using a) (by simpa using b)
  have hy : (Int32.ofInt p.y.units).toInt = p.y.units :=
    Int32.toInt_ofInt_of_le (by simpa using d) (by simpa using e)
  have k : lim.check .side ((max p.x.units.natAbs p.y.units.natAbs + 63) / 64) = .ok () :=
    (Limits.check_eq_ok_iff ..).mpr (by simp only [Limits.get]; omega)
  simp only [located, hx, hy, k, bind, Except.bind, pure, Except.pure]

private theorem meaning_ok {tag code kind : UInt32} {x y : Int32} {n : Notice}
    (h : meaning lim tag code kind x y = .ok n) : n.Valid lim := by
  simp only [meaning, bind, Except.bind, pure, Except.pure] at h
  repeat' split at h
  all_goals first
    | contradiction
    | (cases h; first
        | trivial
        | assumption
        | exact ⟨by assumption, located_ok (by assumption)⟩
        | exact located_ok (by assumption))

private theorem fields_size (tag code kind : UInt32) (x y : Int32) :
    ((fields tag code kind x y).zeros 104).bytes.size = 128 := by
  change ((fields tag code kind x y).zeros 104).size = 128
  rw [(Writer.zeros_spec _ _).1]
  have empty : (Writer.empty 128).size = 0 := rfl
  simp [fields, Writer.size_u32le, Writer.size_i32le, empty]

/-- Every record has 128 bytes. -/
theorem Notice.record_size (n : Notice) : n.record.size = 128 := by
  cases n <;> exact fields_size ..

private theorem notice_fields (tag code kind : UInt32) (x y : Int32) (known : tag = 20 ∨ tag = 21) :
    notice? lim ((fields tag code kind x y).zeros 104).bytes = (do
      let n ← meaning lim tag code kind x y
      if n.record ≠ ((fields tag code kind x y).zeros 104).bytes then
        throw (bad 8 "a field that must be zero")
      return some n) := by
  have size := fields_size tag code kind x y
  have e6 := (Writer.zeros_spec (fields tag code kind x y) 104).2
  generalize ((fields tag code kind x y).zeros 104).bytes = b at size e6
  unfold fields at e6
  have e5 := (Writer.extends_i32le _ y).trans e6
  have e4 := (Writer.extends_i32le _ x).trans e5
  have e3 := (Writer.extends_u32le _ kind).trans e4
  have e2 := (Writer.extends_u32le _ 0).trans e3
  have e1 := (Writer.extends_u32le _ code).trans e2
  have stop : (Reader.ofBytes b "AppKit files").stop = 128 := size
  have start : (Reader.ofBytes b "AppKit files").pos = 0 := rfl
  have empty : (Writer.empty 128).size = 0 := rfl
  have other : ¬(tag ≠ 20 ∧ tag ≠ 21) := by
    rintro ⟨a, b⟩; cases known <;> contradiction
  unfold notice?
  rw [Reader.u32le_write (w := Writer.empty 128) (x := tag) rfl (by rw [stop, empty]; omega) e1]
  simp only [size, ne_eq, not_true_eq_false, ↓reduceIte, bind, Except.bind, pure, Except.pure, other]
  rw [Reader.u32le_write (w := (Writer.empty 128).u32le tag) (x := code)
    (by simp [Reader.advance, start, Writer.size_u32le, empty])
    (by simp [Reader.advance, stop, Writer.size_u32le, empty]) e2]
  dsimp only
  rw [Reader.u32le_write (w := ((Writer.empty 128).u32le tag).u32le code) (x := 0)
    (by simp [Reader.advance, start, Writer.size_u32le, empty])
    (by simp [Reader.advance, stop, Writer.size_u32le, empty]) e3]
  dsimp only
  rw [Reader.u32le_write (w := (((Writer.empty 128).u32le tag).u32le code).u32le 0) (x := kind)
    (by simp [Reader.advance, start, Writer.size_u32le, empty])
    (by simp [Reader.advance, stop, Writer.size_u32le, empty]) e4]
  dsimp only
  rw [Reader.i32le_write (w := ((((Writer.empty 128).u32le tag).u32le code).u32le 0).u32le kind)
    (x := x)
    (by simp [Reader.advance, start, Writer.size_u32le, empty])
    (by simp [Reader.advance, stop, Writer.size_u32le, empty]) e5]
  dsimp only
  rw [Reader.i32le_write
    (w := ((((Writer.empty 128).u32le tag).u32le code).u32le 0).u32le kind |>.i32le x) (x := y)
    (by simp [Reader.advance, start, Writer.size_u32le, Writer.size_i32le, empty])
    (by simp [Reader.advance, stop, Writer.size_u32le, Writer.size_i32le, empty]) e6]

/-- The accepted records are exactly those of the valid notices. -/
theorem notice_iff (lim : Limits) (b : ByteArray) (n : Notice) :
    notice? lim b = .ok (some n) ↔ b = n.record ∧ n.Valid lim := by
  constructor
  · intro h
    simp only [notice?, bind, Except.bind, pure, Except.pure] at h
    repeat' split at h
    all_goals try contradiction
    all_goals cases h
    rename_i same
    exact ⟨(Decidable.not_not.mp same).symm, meaning_ok (by assumption)⟩
  · rintro ⟨rfl, valid⟩
    cases n with
    | dropped serial p =>
      have e : meaning lim 20 serial 1 (.ofInt p.x.units) (.ofInt p.y.units) =
          .ok (.dropped serial p) := by
        simp [meaning, valid.1, located_of valid.2, bind, Except.bind, pure, Except.pure]
      simp only [Notice.record]
      rw [notice_fields _ _ _ _ _ (.inl rfl), e]
      simp [Notice.record, bind, Except.bind, pure, Except.pure]
    | opened serial =>
      have e : meaning lim 20 serial 2 0 0 = .ok (.opened serial) := by
        have : serial ≠ 0 := valid
        simp [meaning, this, pure, Except.pure]
      simp only [Notice.record]
      rw [notice_fields _ _ _ _ _ (.inl rfl), e]
      simp [Notice.record, bind, Except.bind, pure, Except.pure]
    | over p =>
      have e : meaning lim 21 1 0 (.ofInt p.x.units) (.ofInt p.y.units) = .ok (.over p) := by
        simp [meaning, located_of valid, bind, Except.bind, pure, Except.pure]
      simp only [Notice.record]
      rw [notice_fields _ _ _ _ _ (.inr rfl), e]
      simp [Notice.record, bind, Except.bind, pure, Except.pure]
    | left =>
      have e : meaning lim 21 0 0 0 0 = .ok .left := by
        simp [meaning, pure, Except.pure]
      simp only [Notice.record]
      rw [notice_fields _ _ _ _ _ (.inr rfl), e]
      simp [Notice.record, bind, Except.bind, pure, Except.pure]

/-- The lines of a text. A line feed ends a line, and may be missing after the last one. -/
def lines (text : String) : List String :=
  go [] [] text.toList
where
  go (done : List String) (line : List Char) : List Char → List String
    | [] => if line.isEmpty then done.reverse else (.ofList line.reverse :: done).reverse
    | c :: cs => if c = '\n' then go (.ofList line.reverse :: done) [] cs else go done (c :: line) cs

private theorem go_line (cs : List Char) (h : '\n' ∉ cs) (done : List String) (line rest : List Char) :
    lines.go done line (cs ++ '\n' :: rest) =
      lines.go (.ofList (line.reverse ++ cs) :: done) [] rest := by
  induction cs generalizing line with
  | nil => simp [lines.go]
  | cons c cs ih =>
    simp only [List.mem_cons, not_or] at h
    simp [lines.go, Ne.symm h.1, ih h.2]

/-- Names without a line feed come back from their lines, in order. -/
theorem lines_joined (names : List String) (h : ∀ n ∈ names, '\n' ∉ n.toList) :
    lines (.ofList (names.flatMap fun n => n.toList ++ ['\n'])) = names := by
  suffices ∀ done, lines.go done [] (names.flatMap fun n => n.toList ++ ['\n']) =
      done.reverse ++ names by simpa [lines] using this []
  induction names with
  | nil => simp [lines.go]
  | cons n ns ih =>
    intro done
    simp only [List.mem_cons, forall_eq_or_imp] at h
    rw [List.flatMap_cons, List.append_assoc, List.singleton_append, go_line _ h.1, ih h.2]
    simp

/-- The files that a list of URLs names, all or none. Each line must be the URL of a local file with
an acceptable path. The paths are compared with the lines in the end, because `FileDrop.decode`
passes over comments and empty lines. -/
def files (lim : Limits) (b : ByteArray) : Result (FileDrop.Payload lim) := do
  Transfer.check lim .clipboard b.size
  let some text := String.fromUTF8? b | throw (bad 0 "file names that are not UTF-8")
  let payload ← FileDrop.decode lim b
  if payload.files.toList.map (some ·.path) = (lines text).map FileDrop.path? then return payload
  throw (bad 0 "a line that is not a file URL")

/-- The files are those of the lines, in order, and the text was within the limits. -/
theorem files_exact (lim : Limits) (b : ByteArray) (p : FileDrop.Payload lim)
    (h : files lim b = .ok p) :
    b.size ≤ lim.clipboard ∧ b.size ≤ Limits.default.clipboard ∧
    ∃ text, String.fromUTF8? b = some text ∧
      p.files.toList.map (some ·.path) = (lines text).map FileDrop.path? := by
  simp only [files, bind, Except.bind, pure, Except.pure] at h
  split at h <;> try contradiction
  next small =>
    have k : b.size ≤ lim.clipboard ∧ b.size ≤ Limits.default.clipboard := by
      simp only [Transfer.check, bind, Except.bind] at small
      split at small <;> try contradiction
      next first =>
        exact ⟨(Limits.check_eq_ok_iff ..).mp first, (Limits.check_eq_ok_iff ..).mp small⟩
    repeat' split at h
    all_goals first
      | contradiction
      | (cases h; exact ⟨k.1, k.2, _, by assumption, by assumption⟩)

/-- The header of the reply about a serial, with a status and the size of the rest. -/
def header (serial status size : UInt32) : ByteArray :=
  ((((((((Writer.empty 32).u32le 0x3146504c).u32le 1).u32le status).u32le size).u32le serial).u32le
    0).zeros 8).bytes

/-- The most bytes that a reply may have, with its header. -/
def budget (lim : Limits) : UInt32 :=
  (min (32 + min lim.clipboard Limits.default.clipboard)
    (min lim.displayReply Limits.default.displayReply)).toUInt32

/-- The files in the reply to the question for this serial. A reply for another serial is refused,
and so is one that says that the files are gone. -/
def receive (lim : Limits) (serial : UInt32) (b : ByteArray) : Result (FileDrop.Payload lim) := do
  if b.size > (budget lim).toNat then throw (.protocol "AppKit files" "oversized reply")
  if b = header serial 4 0 then throw (.unsupported "files that are gone or too large")
  if b.extract 0 32 ≠ header serial 2 (b.size - 32).toUInt32 then
    throw (.protocol "AppKit files" "not a reply for this serial")
  files lim (b.extract 32 b.size)

/-- What `receive` accepts has the size and the header that were asked for. -/
theorem receive_ok (lim : Limits) (serial : UInt32) (b : ByteArray) (p : FileDrop.Payload lim)
    (h : receive lim serial b = .ok p) :
    b.size ≤ (budget lim).toNat ∧ b.extract 0 32 = header serial 2 (b.size - 32).toUInt32 ∧
      files lim (b.extract 32 b.size) = .ok p := by
  simp only [receive, bind, Except.bind] at h
  repeat' split at h
  all_goals first
    | contradiction
    | exact ⟨by omega, Decidable.not_not.mp (by assumption), h⟩

/-- The budget never passes the limit of a reply, nor the default one. -/
theorem budget_le (lim : Limits) :
    (budget lim).toNat ≤ lim.displayReply ∧ (budget lim).toNat ≤ Limits.default.displayReply := by
  have k := Nat.mod_le (min (32 + min lim.clipboard Limits.default.clipboard)
    (min lim.displayReply Limits.default.displayReply)) (2 ^ 32)
  have e : (budget lim).toNat = _ := UInt32.toNat_ofNat'
  omega

private theorem header_read (serial status size : UInt32) :
    ((Reader.ofBytesAt (header serial status size) 16).u32le).map Prod.fst = .ok serial := by
  let w := (((Writer.empty 32).u32le 0x3146504c).u32le 1).u32le status |>.u32le size
  have ext : (w.u32le serial).Extends (header serial status size) :=
    (Writer.extends_u32le _ 0).trans (Writer.zeros_spec _ 8).2
  have empty : (Writer.empty 32).size = 0 := rfl
  have at16 : w.size = 16 := by simp [w, Writer.size_u32le, empty]
  have big := ext.1
  rw [Writer.size_u32le, at16] at big
  rw [Reader.u32le_write (w := w) (x := serial)
    (by simp only [Reader.ofBytesAt]; omega) (by simp only [Reader.ofBytesAt]; omega) ext]
  rfl

/-- One reply answers the question for one serial only. -/
theorem receive_serial (lim : Limits) (a c : UInt32) (b : ByteArray) (p q : FileDrop.Payload lim)
    (h : receive lim a b = .ok p) (k : receive lim c b = .ok q) : a = c := by
  have e := (receive_ok lim a b p h).2.1.symm.trans (receive_ok lim c b q k).2.1
  have r := header_read a 2 (b.size - 32).toUInt32
  rw [e, header_read] at r
  exact (Except.ok.inj r).symm

/-- The view in front at a place, if it takes files. `answer` and `message` both ask here. -/
def target? (s : Backend.State σ μ ε ρ lim) (place : Point) :
    Option (Route.FileTargets μ lim × Lifecycle.Owner) := do
  let rt := s.runtime
  let targets ← Route.fileTargets (Host.routing rt.cfg.host rt.subscriptions) rt.host.route
  return (targets, ← FileDrop.targetAt targets.tree targets.accepts place)

/-- Whether the view at this place takes files. The handler does not run. -/
def takes (s : Backend.State σ μ ε ρ lim) (place : Point) : Bool := (target? s place).isSome

/-- What to tell the shim after a notice, for the pointer. `none` if the notice asks nothing. -/
def answer (s : Backend.State σ μ ε ρ lim) : Notice → Option Bool
  | .over place => some (takes s place)
  | .left => some false
  | .dropped .. | .opened _ => none

/-- The message for files dropped at this place, if the view there takes files. -/
def message (s : Backend.State σ μ ε ρ lim) (place : Point) (p : FileDrop.Payload lim) :
    Option μ := do
  let (targets, owner) ← target? s place
  targets.deliver ⟨owner, place, p⟩

private theorem target_some {s : Backend.State σ μ ε ρ lim} {place : Point}
    {targets : Route.FileTargets μ lim} {owner : Lifecycle.Owner}
    (h : target? s place = some (targets, owner)) :
    Route.fileTargets (Host.routing s.runtime.cfg.host s.runtime.subscriptions)
      s.runtime.host.route = some targets ∧
    FileDrop.targetAt targets.tree targets.accepts place = some owner := by
  simp only [target?, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨_, a, _, b, rfl, rfl⟩ := h
  exact ⟨a, b⟩

/-- It comes from the handler of the view in front at that place. -/
theorem message_some (s : Backend.State σ μ ε ρ lim) (place : Point) (p : FileDrop.Payload lim)
    (msg : μ) (h : message s place p = some msg) :
    ∃ targets owner handler,
      Route.fileTargets (Host.routing s.runtime.cfg.host s.runtime.subscriptions)
        s.runtime.host.route = some targets ∧
      DragDrop.front targets.tree place = some owner ∧
      targets.accepts owner .files = true ∧ targets.handler owner = some handler ∧
      msg = handler ⟨owner.id, place, p.files⟩ := by
  simp only [message, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨targets, owner⟩, found, h⟩ := h
  obtain ⟨front, accepts, handler, has, e⟩ := targets.deliver_some _ _ h
  exact ⟨targets, owner, handler, (target_some found).1, front, accepts, has, e⟩

/-- A drop has a message exactly where the answer was yes. -/
theorem message_isSome (s : Backend.State σ μ ε ρ lim) (place : Point) (p : FileDrop.Payload lim) :
    (message s place p).isSome = takes s place := by
  unfold message takes
  cases h : target? s place with
  | none => rfl
  | some found =>
    obtain ⟨targets, owner⟩ := found
    have hit := (target_some h).2
    have accepts := (DragDrop.targetAt_some _ _ _ _ _ hit).2
    simp only [Route.FileTargets.accepts, Bool.and_eq_true] at accepts
    simp [bind, Option.bind, Route.FileTargets.deliver, hit, accepts.2]

/-- The messages for files opened with the app, one for each file. `waiting` messages are queued
already, and all must fit together. Without a handler the files are refused. -/
def opened (lim : Limits) (handler : Option (FileDrop.Grant → μ)) (waiting : Nat)
    (p : FileDrop.Payload lim) : Result (List μ) := do
  let some receive := handler | throw (.unsupported "files opened with the app")
  Transfer.check lim .eventQueue (waiting + p.files.size)
  return p.files.toList.map receive

/-- One message for each file, in order, and they fit in the queue. -/
theorem opened_ok (lim : Limits) (handler : Option (FileDrop.Grant → μ)) (waiting : Nat)
    (p : FileDrop.Payload lim) (msgs : List μ) (h : opened lim handler waiting p = .ok msgs) :
    ∃ receive, handler = some receive ∧ msgs = p.files.toList.map receive ∧
      waiting + msgs.length ≤ lim.eventQueue := by
  simp only [opened, bind, Except.bind, pure, Except.pure] at h
  repeat' split at h
  all_goals try contradiction
  rename_i fits
  cases h
  refine ⟨_, rfl, rfl, ?_⟩
  simp only [Transfer.check, bind, Except.bind] at fits
  split at fits <;> try contradiction
  next first => simpa [Limits.get] using (Limits.check_eq_ok_iff ..).mp first

/-- With a handler, files are only refused if the queue has no room for all of them. -/
theorem opened_error (lim : Limits) (receive : FileDrop.Grant → μ) (waiting : Nat)
    (p : FileDrop.Payload lim) (e : Error) (h : opened lim (some receive) waiting p = .error e) :
    min lim.eventQueue Limits.default.eventQueue < waiting + p.files.size := by
  refine Nat.lt_of_not_le fun fits => ?_
  have a : lim.check .eventQueue (waiting + p.files.size) = .ok () :=
    (Limits.check_eq_ok_iff ..).mpr (by simp only [Limits.get]; omega)
  have b : Limits.default.check .eventQueue (waiting + p.files.size) = .ok () :=
    (Limits.check_eq_ok_iff ..).mpr (by simp only [Limits.get]; omega)
  simp only [opened, Transfer.check, a, b, bind, Except.bind, pure, Except.pure] at h
  cases h

end LeanGtk.Mac.Files
