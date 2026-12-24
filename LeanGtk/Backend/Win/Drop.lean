import LeanGtk.Backend.Win.Backend

/-! # Files dropped on a Windows window (Plan.md §4.11 C-4; docs/windows.md)

The shim reports a finished drop with a record of its own, which has the place and a number, and
gives the names when it is asked for that number. The names become file URIs and go through
`FileDrop.decode`, as on X11. In the end they are compared with what was dropped, so that a name is
never changed into the name of another file.
-/

namespace LeanGtk.Win.Drop

variable {σ μ ε ρ : Type} {lim : Limits}

/-- The place of a drop in device pixels, and the number of its names. -/
structure Notice where
  /-- From the left. -/
  x : Int
  /-- From the top. -/
  y : Int
  /-- Which drop. -/
  serial : UInt32
  deriving DecidableEq, Repr

/-- Read a record with tag 16. It has a place and a number, and nothing else. `none` for the records
of the event decoder. -/
def notice? (b : ByteArray) : Result (Option Notice) := do
  if b.extract 0 4 != ⟨#[16, 0, 0, 0]⟩ then return none
  let (r, rest) ← Event.parse b
  if rest.pos != 128 || b.size != 128 || r.code == 0 ||
      r != { tag := 16, code := r.code, x := r.x, y := r.y } then
    throw (.malformed "Win32" 0 "drop record")
  return some ⟨r.x, r.y, r.code⟩

/-- Cut a text at every zero. Each name has one at its end. -/
def split (cs : List Char) : Option (List String) :=
  go [] [] cs
where
  go (done : List String) (name : List Char) : List Char → Option (List String)
    | [] => if name.isEmpty then some done.reverse else none
    | c :: cs =>
      if c = Char.ofNat 0 then go (.ofList name.reverse :: done) [] cs else go done (c :: name) cs

/-- A name with the separator of the toolkit. Windows takes both. -/
def slashes (name : String) : String := .ofList (name.toList.map fun c => if c = '\\' then '/' else c)

private def digit (n : Nat) : Char := if n < 10 then .ofNat (48 + n) else .ofNat (55 + n)

private def escaped (out : String) (b : UInt8) : String :=
  let c := Char.ofNat b.toNat
  if b < 128 && (c.isAlphanum || c == '/' || c == ':' || c == '.') then out.push c
  else ((out.push '%').push (digit (b.toNat / 16))).push (digit (b.toNat % 16))

/-- Whether this is a file on a drive with a letter, such as `C:\\a.txt`. A colon later in the name
would address a part of a file. Names of other computers and of devices are not taken. -/
def onDrive (name : String) : Bool :=
  match name.toList with
  | d :: ':' :: '\\' :: rest => d.isAlpha && !rest.contains ':' && !rest.contains '/'
  | _ => false

/-- The file URI of such a name. -/
def uri (name : String) : String := (slashes name).toUTF8.foldl escaped "file:///"

/-- The files of a drop, all or none. A half of a character makes the name wrong, and so the whole
drop. -/
def files (lim : Limits) (b : ByteArray) : Result (FileDrop.Payload lim) := do
  Mac.Transfer.check lim .clipboard (b.size / 2)
  let text := Clipboard.units b
  if text.dropped != 0 || text.high.isSome then
    throw (.malformed "Win32 drop" 0 "half a character in a name")
  let some names := split text.text.toList | throw (.malformed "Win32 drop" 0 "unfinished name")
  if !names.all onDrive then throw (.unsupported "a file that is not on a drive with a letter")
  let payload ← FileDrop.decode lim ("\r\n".intercalate (names.map uri)).toUTF8
  if payload.files.toList.map (·.nameOn true) = names.map slashes then return payload
  throw (.malformed "Win32 drop" 0 "a name would change")

/-- The files are exactly the dropped ones, in order. -/
theorem files_exact (lim : Limits) (b : ByteArray) (p : FileDrop.Payload lim)
    (h : files lim b = .ok p) :
    ∃ names, split (Clipboard.units b).text.toList = some names ∧
      (Clipboard.units b).dropped = 0 ∧ (Clipboard.units b).high = none ∧
      (∀ n ∈ names, onDrive n = true) ∧
      p.files.toList.map (·.nameOn true) = names.map slashes := by
  simp only [files, bind, Except.bind, pure, Except.pure] at h
  repeat' split at h
  all_goals first
    | contradiction
    | (cases h; simp_all)

/-- The message for files dropped at this place of the content, if the view there takes files. -/
def message (s : Backend.State σ μ ε ρ lim) (n : Notice) (p : FileDrop.Payload lim) : Option μ := do
  let rt := s.runtime
  let targets ← Route.fileTargets (Host.routing rt.cfg.host rt.subscriptions) rt.host.route
  let at' : Point := ⟨Event.length s.decoder.scale n.x, Event.length s.decoder.scale n.y⟩
  targets.deliver ⟨← FileDrop.targetAt targets.tree targets.accepts at', at', p⟩

/-- It comes from the handler of the view in front at that place. -/
theorem message_some (s : Backend.State σ μ ε ρ lim) (n : Notice) (p : FileDrop.Payload lim) (msg : μ)
    (h : message s n p = some msg) :
    ∃ targets owner handler,
      Route.fileTargets (Host.routing s.runtime.cfg.host s.runtime.subscriptions)
        s.runtime.host.route = some targets ∧
      DragDrop.front targets.tree ⟨Event.length s.decoder.scale n.x, Event.length s.decoder.scale n.y⟩ =
        some owner ∧
      targets.accepts owner .files = true ∧ targets.handler owner = some handler ∧
      msg = handler ⟨owner.id, ⟨Event.length s.decoder.scale n.x, Event.length s.decoder.scale n.y⟩,
        p.files⟩ := by
  simp only [message, bind, Option.bind] at h
  split at h <;> try contradiction
  rename_i targets found
  dsimp only at h
  split at h <;> try contradiction
  obtain ⟨front, takes, handler, has, e⟩ := targets.deliver_some _ _ h
  exact ⟨targets, _, handler, found, front, takes, has, e⟩

end LeanGtk.Win.Drop
