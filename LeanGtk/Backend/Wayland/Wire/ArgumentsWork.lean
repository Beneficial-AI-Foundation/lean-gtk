import LeanGtk.Backend.Wayland.Wire.Arguments
import LeanGtk.Backend.Wayland.XkbKeymap

/-! # Work of the argument codec (Plan.md §4.7, §4.10 B-1, review/PLAN.md §8b; docs/readers-wayland.md)

`Arguments.unpack` with charges in it. One unit is one byte that is looked at or copied, one word, one check, or one
step over the list of types or of arguments. -/

namespace LeanGtk.Wayland.Wire.Arguments
open Bytes
open Count (tick lump Pays)

/-- `nonzero` with charges. -/
def nonzeroW (e : Endian) (r : Reader) : Count (UInt32 × Reader) := do
  let (n,next) ← lump 1 (e.read32 r)
  tick 1
  if n == 0 then throw (.malformed "Wayland arguments" r.pos "expected nonzero word")
  return (n,next)

/-- `data` with charges: the copy is charged when the bytes are there. -/
def dataW (r : Reader) (n : Nat) : Count (ByteArray × Reader) := do
  let (b,next) ← lump 1 (r.bytesN n)
  tick n
  let (_,done) ← lump 1 (next.align 4)
  return (b,done)

/-- `text` with charges: the copy, the search for zero and the check of the encoding. -/
def textW (e : Endian) (r : Reader) (nullable : Bool) : Count (Option String × Reader) := do
  let (n,start) ← lump 1 (e.read32 r)
  tick 1
  if n == 0 then
    if nullable then return (none,start)
    throw (.malformed "Wayland arguments" r.pos "null string")
  let (b,after) ← lump 1 (start.bytesN (n.toNat-1))
  tick (3*(n.toNat-1))
  let (z,last) ← lump 1 after.u8
  if z != 0 || b.data.contains 0 then
    throw (.malformed "Wayland arguments" start.pos "invalid string terminator")
  let some s := String.fromUTF8? b | throw (.malformed "Wayland arguments" start.pos "invalid UTF-8")
  let (_,done) ← lump 1 (last.align 4)
  return (some s,done)

/-- `one` with charges. -/
def oneW (e : Endian) (t : ArgType) (slot : Nat) (r : Reader) : Count (Arg × Reader) := do
  tick 1
  match t with
  | .fd => return (.fd slot,r)
  | .string nullable =>
    let (s,next) ← textW e r nullable
    return (.string s,next)
  | .array =>
    let (n,start) ← lump 1 (e.read32 r)
    let (b,next) ← dataW start n.toNat
    return (.array b,next)
  | .dynamicId =>
    let (some name,a) ← textW e r false
      | throw (.malformed "Wayland arguments" r.pos "missing interface")
    tick 1
    if name.isEmpty then throw (.malformed "Wayland arguments" r.pos "empty interface")
    let (version,b) ← nonzeroW e a
    let (id,next) ← nonzeroW e b
    return (.dynamicId name version id,next)
  | .newId =>
    let (id,next) ← nonzeroW e r
    return (.newId id,next)
  | .object nullable =>
    let (id,next) ← if nullable then lump 1 (e.read32 r) else nonzeroW e r
    return (.object id,next)
  | .int | .uint | .fixed =>
    let (x,next) ← lump 1 (e.read32 r)
    return (if t == .int then .int x.toInt32 else if t == .fixed then .fixed x.toInt32 else .uint x,next)

/-- `parse` with charges. -/
def parseW (e : Endian) (s : Schema) (f : Frame) : Count (List Arg × Reader) := do
  tick 2
  if f.objectId != s.objectId || f.opcode != s.opcode then
    throw (.malformed "Wayland arguments" 0 "wrong object or opcode")
  let mut slot := 0
  let mut args := []
  let mut r := Reader.ofBytes f.body "Wayland arguments"
  for t in s.types do
    let (x,next) ← oneW e t slot r
    tick 2
    if t == .fd then slot := slot + 1
    args := x::args
    r := next
  tick s.types.length
  return (args.reverse,r)

/-- `unpack` with charges. The last check goes three times over the arguments and twice over the types. -/
def unpackW (lim : Limits) (e : Endian) (s : Schema) (f : Frame) : Count (List Arg) := do
  lump 6 (f.header.check lim 0)
  tick s.types.length
  lump 1 (lim.check .nodes s.types.length)
  let (args,r) ← parseW e s f
  tick (5*s.types.length + 6)
  if r.pos = f.body.size ∧ args.length = s.types.length ∧ s.slots ≤ args.length ∧
      ordered args s.slots = true ∧ f.objectId = s.objectId ∧ f.opcode = s.opcode then
    return args
  else throw (.malformed "Wayland arguments" r.pos "trailing bytes or invalid arguments")

theorem nonzeroW_result (e : Endian) (r : Reader) : (nonzeroW e r).result = nonzero e r :=
  Count.twin_bind rfl fun _ => Count.twin_tick (Count.twin_ite (fun _ => rfl) fun _ => rfl)

theorem dataW_result (r : Reader) (n : Nat) : (dataW r n).result = data r n :=
  Count.twin_bind rfl fun _ => Count.twin_tick (Count.twin_bind rfl fun _ => rfl)

theorem textW_result (e : Endian) (r : Reader) (nullable : Bool) :
    (textW e r nullable).result = text e r nullable := by
  unfold textW text
  refine Count.twin_bind rfl fun _ => Count.twin_tick <| Count.twin_ite
    (fun _ => Count.twin_ite (fun _ => rfl) fun _ => rfl) fun _ => Count.twin_bind rfl fun got => Count.twin_tick <|
    Count.twin_bind rfl fun _ => Count.twin_ite (fun _ => rfl) fun _ => ?_
  obtain ⟨b,after⟩ := got
  dsimp only
  cases String.fromUTF8? b with
  | none => rfl
  | some => exact Count.twin_bind rfl fun _ => rfl

/-- The counted `one` gives what `one` gives. -/
theorem oneW_result (e : Endian) (t : ArgType) (slot : Nat) (r : Reader) :
    (oneW e t slot r).result = one e t slot r := by
  unfold oneW one
  refine Count.twin_tick ?_
  cases t with
  | fd => rfl
  | string => exact Count.twin_bind (textW_result ..) fun _ => rfl
  | array => exact Count.twin_bind rfl fun _ => Count.twin_bind (dataW_result ..) fun _ => rfl
  | dynamicId =>
    refine Count.twin_bind (textW_result ..) fun x => ?_
    obtain ⟨name,a⟩ := x
    cases name with
    | none => rfl
    | some => exact Count.twin_tick (Count.twin_ite (fun _ => rfl) fun _ =>
        Count.twin_bind (nonzeroW_result ..) fun _ => Count.twin_bind (nonzeroW_result ..) fun _ => rfl)
  | newId => exact Count.twin_bind (nonzeroW_result ..) fun _ => rfl
  | object nullable =>
    cases nullable
    · exact Count.twin_bind (nonzeroW_result ..) fun _ => rfl
    · exact Count.twin_bind rfl fun _ => rfl
  | int | uint | fixed => exact Count.twin_bind rfl fun _ => rfl

/-- The counted `parse` gives what `parse` gives. -/
theorem parseW_result (e : Endian) (s : Schema) (f : Frame) : (parseW e s f).result = parse e s f := by
  unfold parseW parse
  refine Count.twin_tick <| Count.twin_ite (fun _ => rfl) fun _ => Count.twin_bind (Count.twin_forIn fun t b =>
    Count.twin_bind (oneW_result ..) fun _ => Count.twin_tick ?_) fun _ => rfl
  split <;> rfl

private theorem go {α β : Type} {a : α} {g : α → Result β} : ((.ok a : Result α) >>= g) = g a := rfl

/-- The counted `unpack` gives what `unpack` gives. -/
theorem unpackW_result (lim : Limits) (e : Endian) (s : Schema) (f : Frame) :
    (unpackW lim e s f).result = unpack lim e s f := by
  unfold unpackW unpack
  rw [Count.result_bind,Count.result_lump]
  cases f.header.check lim 0 with
  | error => rfl
  | ok =>
    rw [go]
    refine Count.twin_tick ?_
    rw [Count.result_bind,Count.result_lump]
    cases lim.check .nodes s.types.length with
    | error => rfl
    | ok =>
      dsimp only
      rw [Count.result_bind,parseW_result]
      cases parse e s f with
      | error => rfl
      | ok x =>
        rw [go,go]
        refine Count.twin_tick ?_
        dsimp only
        split <;> rfl

/-! ### Bounds, for success and for failure -/

private theorem same {α : Type} {x : Count α} {n m : Nat} {good : α → Prop} {left : α → Nat}
    (h : Pays x n good left) (eq : n = m) : Pays x m good left := eq ▸ h

private theorem word_rest {e : Endian} {r : Reader} {x : UInt32 × Reader} (ok : e.read32 r = .ok x) :
    r.remaining = x.2.remaining + 4 := by
  have step : r.Step 4 x.2 := by
    cases e
    · exact Reader.u32le_step ok
    · exact Reader.u32be_step ok
  have := step.remaining; omega

private theorem align_rest {r : Reader} {x : Unit × Reader} (ok : r.align 4 = .ok x) :
    x.2.remaining ≤ r.remaining := by
  have := (Reader.align_ok (by decide) ok).1.remaining; omega

private theorem nonzeroW_pays (e : Endian) (r : Reader) (k : Nat) :
    Pays (nonzeroW e r) (3*r.remaining + 2 + k) (fun _ => True) (fun x => 3*x.2.remaining + 3 + k) := by
  unfold nonzeroW
  refine Pays.next (by omega) fun x ok => ?_
  have := word_rest ok
  exact Pays.tick (by omega) <| Pays.ite (fun _ => Pays.throw) fun _ => Pays.pure trivial (by dsimp only; omega)

private theorem dataW_pays (r : Reader) (n k : Nat) :
    Pays (dataW r n) (3*r.remaining + 2 + k) (fun _ => True) (fun x => 3*x.2.remaining + k) := by
  unfold dataW
  refine Pays.next (by omega) fun x ok => ?_
  have := (Reader.bytesN_step ok).remaining
  refine Pays.tick (by omega) <| Pays.next (by omega) fun y pad => ?_
  have := align_rest pad
  exact Pays.pure trivial (by dsimp only; omega)

private theorem textW_pays (e : Endian) (r : Reader) (nullable : Bool) (k : Nat) :
    Pays (textW e r nullable) (3*r.remaining + 2 + k) (fun _ => True) (fun x => 3*x.2.remaining + 2 + k) := by
  unfold textW
  refine Pays.next (by omega) fun x ok => ?_
  have := word_rest ok
  refine Pays.tick (by omega) <| Pays.ite (fun _ => Pays.ite
    (fun _ => Pays.pure trivial (by dsimp only; omega)) fun _ => Pays.throw) fun _ => Pays.next (by omega) fun y copy => ?_
  have := (Reader.bytesN_step copy).remaining
  refine Pays.tick (by omega) <| Pays.next (by omega) fun z last => ?_
  have := (Reader.u8_step last).remaining
  refine Pays.ite (fun _ => Pays.throw) fun _ => ?_
  split
  · refine Pays.next (by omega) fun w pad => ?_
    have := align_rest pad
    exact Pays.pure trivial (by dsimp only; omega)
  · exact Pays.throw

private theorem oneW_pays (e : Endian) (t : ArgType) (slot : Nat) (r : Reader) (k : Nat) :
    Pays (oneW e t slot r) (3*r.remaining + 4 + k) (fun _ => True) (fun x => 3*x.2.remaining + 3 + k) := by
  unfold oneW
  refine Pays.tick (by omega) ?_
  cases t with
  | fd => exact Pays.pure trivial (by dsimp only; omega)
  | string =>
    exact Pays.bind (same (textW_pays e r _ (k+1)) (by omega))
      fun x _ _ => Pays.pure trivial (by dsimp only; omega)
  | array =>
    refine Pays.next (by omega) fun x ok => ?_
    have := word_rest ok
    exact Pays.bind (same (dataW_pays x.2 _ (k+12)) (by omega))
      fun x _ _ => Pays.pure trivial (by dsimp only; omega)
  | dynamicId =>
    refine Pays.bind (same (textW_pays e r _ (k+1)) (by omega)) fun x _ _ => ?_
    obtain ⟨name,a⟩ := x
    cases name with
    | none => exact Pays.throw
    | some =>
      refine Pays.tick (by dsimp only; omega) <| Pays.ite (fun _ => Pays.throw) fun _ => ?_
      refine Pays.bind (same (nonzeroW_pays e a k) (by dsimp only; omega)) fun x _ _ => ?_
      exact Pays.bind (same (nonzeroW_pays e x.2 (k+1)) (by omega)) fun y _ _ =>
        Pays.pure trivial (by dsimp only; omega)
  | newId =>
    exact Pays.bind (same (nonzeroW_pays e r (k+1)) (by omega))
      fun x _ _ => Pays.pure trivial (by dsimp only; omega)
  | object nullable =>
    cases nullable
    · exact Pays.bind (same (nonzeroW_pays e r (k+1)) (by omega))
        fun x _ _ => Pays.pure trivial (by dsimp only; omega)
    · refine Pays.next (by omega) fun x ok => ?_
      have := word_rest ok
      exact Pays.pure trivial (by dsimp only; omega)
  | int | uint | fixed =>
    refine Pays.next (by omega) fun x ok => ?_
    have := word_rest ok
    exact Pays.pure trivial (by dsimp only; omega)

/-- What `unpack` may do, also when it refuses: three units for each byte of the body, ten for each type and 19. -/
theorem unpackW_cost (lim : Limits) (e : Endian) (s : Schema) (f : Frame) :
    (unpackW lim e s f).cost ≤ 3*f.body.size + 10*s.types.length + 19 := by
  suffices Pays (unpackW lim e s f) (3*f.body.size + 10*s.types.length + 19) (fun _ => True) (fun _ => 0) from this.1
  unfold unpackW
  refine Pays.next (by omega) fun _ _ => Pays.tick (by omega) <| Pays.next (by omega) fun _ _ => ?_
  refine Pays.bind (good := fun _ => True) (left := fun _ => 5*s.types.length + 6) ?_ fun x _ _ =>
    Pays.tick (Nat.le_refl _) <| Pays.ite (fun _ => Pays.pure trivial (Nat.zero_le _)) fun _ => Pays.throw
  unfold parseW
  refine Pays.tick (by omega) <| Pays.ite (fun _ => Pays.throw) fun _ => ?_
  have start : (Reader.ofBytes f.body "Wayland arguments").remaining = f.body.size := rfl
  refine Pays.bind (same (Pays.forIn (inv := fun _ _ => True)
    (left := fun l b => 3*b.2.2.remaining + 3*l.length + 4 + (6*s.types.length + 6)) trivial fun t l b _ => ?_)
    (by dsimp only; omega)) fun b _ _ =>
    Pays.tick (by omega) (Pays.pure trivial (by omega))
  refine Pays.bind (same (oneW_pays e t _ _ (3*l.length + 3 + (6*s.types.length + 6)))
    (by simp only [List.length_cons]; omega)) fun x _ _ =>
    Pays.tick (by omega) ?_
  dsimp only
  split
  · exact Pays.pure trivial (by dsimp only; omega)
  · exact Pays.pure trivial (by dsimp only; omega)

end LeanGtk.Wayland.Wire.Arguments
