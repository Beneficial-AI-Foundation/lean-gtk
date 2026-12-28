import LeanGtk.Backend.X11.Wire.Types
import Std.Data.TreeSet.Basic

/-! # RandR 1.5 reply bodies shared by session and standalone decoding (Plan.md §4.10 B-1, B-3) -/

namespace LeanGtk.X11.RandR
open Bytes

/-- Server's negotiated version of the extension. -/
structure Version where
  major : UInt32
  minor : UInt32
  deriving DecidableEq, Repr

/-- GetMonitors requires 1.5. A major version change can be incompatible. -/
def Version.supported (v : Version) : Bool := v.major == 1 && v.minor ≥ 5

/-- Expected replies. SelectInput is a void operation. -/
inductive Expected where
  | version
  | monitors
  deriving DecidableEq, Repr

/-- Root-relative geometry in device pixels. Millimeter information may
be unavailable even when the pixel dimensions are valid. -/
structure Monitor where
  name : UInt32
  primary : Bool
  automatic : Bool
  x : Int16
  y : Int16
  width : UInt16
  height : UInt16
  widthMM : UInt32
  heightMM : UInt32
  outputs : Array UInt32 := #[]
  deriving DecidableEq, Repr

/-- One complete active-monitor snapshot. -/
structure Snapshot where
  timestamp : UInt32
  monitors : Array Monitor
  deriving DecidableEq, Repr

/-- Typed reply data, associated with a sequence by the caller. -/
inductive Response where
  | version (v : Version)
  | monitors (snapshot : Snapshot)
  deriving DecidableEq, Repr

private def check (b : Bool) (msg : String) : Decoder Unit := fun r =>
  if b then .ok ((),r) else .error (.malformed r.source r.pos msg)

private def skip (n : Nat) : Decoder Unit := fun r => r.skip n

private def flag : Decoder Bool := do
  let value ← Reader.u8
  check (value ≤ 1) "invalid RandR boolean"
  return value == 1

-- Consume exactly the advertised number of identifiers, in order.
private def identifiers : Nat → Array UInt32 → Decoder (Array UInt32)
  | 0, acc => pure acc
  | n+1, acc => fun r =>
    match r.u32le with
    | .error e => .error e
    | .ok (id,t) =>
      if id == 0 then .error (.malformed t.source t.pos "invalid RandR output")
      else identifiers n (acc.push id) t

private def monitor (left : Nat) : Decoder Monitor := do
  let name ← Reader.u32le
  check (name != 0) "empty monitor atom"
  let primary ← flag
  let automatic ← flag
  let count := (← Reader.u16le).toNat
  check (count ≤ left) "RandR output count exceeds reply"
  let x ← Reader.i16le
  let y ← Reader.i16le
  let width ← Reader.u16le
  let height ← Reader.u16le
  check (width > 0 && height > 0) "inactive RandR monitor"
  let mmX ← Reader.u32le
  let mmY ← Reader.u32le
  let outputs ← identifiers count #[]
  return ⟨name,primary,automatic,x,y,width,height,mmX,mmY,outputs⟩

-- The number of remaining records decreases even for monitors with no outputs.
private def records : Nat → Nat → Array Monitor → Std.TreeSet UInt32 → Bool →
    Decoder (Array Monitor)
  | 0, left, acc, _, _ => do
    check (left == 0) "unused RandR output count"
    return acc
  | n+1, left, acc, names, primary => fun r =>
    match monitor left r with
    | .error e => .error e
    | .ok (m,t) =>
      if names.contains m.name then .error (.malformed t.source t.pos "duplicate RandR monitor")
      else if primary && m.primary then .error (.malformed t.source t.pos "multiple primary monitors")
      else records n (left-m.outputs.size) (acc.push m) (names.insert m.name) (primary || m.primary) t

private def snapshot (lim : Limits) : Decoder Snapshot := do
  let timestamp ← Reader.u32le
  let n := (← Reader.u32le).toNat
  let total := (← Reader.u32le).toNat
  skip 12
  let r ← get
  check (24*n+4*total == r.remaining) "inconsistent RandR reply counts"
  check (n+total ≤ lim.children) "RandR collection limit exceeded"
  let monitors ← records n total #[] {} false
  return ⟨timestamp,monitors⟩

/-- Read the payload after the standard eight-byte X11 reply header. -/
def replyBody (lim : Limits) (kind : Expected) : Decoder Response := do
  match kind with
  | .version =>
    let v := Version.mk (← Reader.u32le) (← Reader.u32le)
    skip 16
    return .version v
  | .monitors => return .monitors (← snapshot lim)

private theorem next_read {α β : Type} {d : Decoder α} {f : α → Decoder β}
    {r s : Reader} {b : β} (ok : (d >>= f) r = .ok (b,s)) :
    ∃ a t, d r = .ok (a,t) ∧ f a t = .ok (b,s) := by
  change (d r).bind (fun p => f p.1 p.2) = _ at ok
  rcases h : d r with e | ⟨a,t⟩ <;> rw [h] at ok
  · contradiction
  exact ⟨a,t,rfl,ok⟩

private theorem checked {b : Bool} {msg : String} {r s : Reader} {u : Unit}
    (ok : check b msg r = .ok (u,s)) : b = true ∧ s = r := by
  unfold check at ok
  split at ok
  · cases ok; exact ⟨by assumption,rfl⟩
  contradiction

private theorem flag_step {r s : Reader} {b : Bool} (ok : flag r = .ok (b,s)) : r.Step 1 s := by
  unfold flag at ok
  replace ok := next_read ok
  obtain ⟨_,_,h,ok⟩ := ok
  replace ok := next_read ok
  obtain ⟨_,_,c,ok⟩ := ok
  obtain ⟨_,rfl⟩ := checked c
  cases ok
  exact Reader.u8_step h

private theorem identifiers_ok {n : Nat} {acc out : Array UInt32} {r s : Reader}
    (ok : identifiers n acc r = .ok (out,s)) :
    r.Step (4*n) s ∧ out.size = acc.size + n := by
  induction n generalizing acc r with
  | zero => cases ok; exact ⟨⟨rfl,rfl,rfl,rfl⟩,rfl⟩
  | succ n ih =>
    simp only [identifiers] at ok
    split at ok
    · contradiction
    rename_i id t h
    split at ok
    · contradiction
    obtain ⟨step,len⟩ := ih ok
    rw [Array.size_push] at len
    rw [show 4*(n+1) = 4 + 4*n by omega]
    exact ⟨Wire.chain (Reader.u32le_step h) step, by omega⟩

private theorem monitor_ok {left : Nat} {m : Monitor} {r s : Reader}
    (ok : monitor left r = .ok (m,s)) :
    r.Step (24 + 4*m.outputs.size) s ∧ m.outputs.size ≤ left := by
  unfold monitor at ok
  replace ok := next_read ok
  obtain ⟨_,_,atom,ok⟩ := ok
  replace ok := next_read ok
  obtain ⟨_,_,c,ok⟩ := ok
  obtain ⟨_,rfl⟩ := checked c
  replace ok := next_read ok
  obtain ⟨_,_,p,ok⟩ := ok
  replace ok := next_read ok
  obtain ⟨_,_,a,ok⟩ := ok
  replace ok := next_read ok
  obtain ⟨_,_,n,ok⟩ := ok
  replace ok := next_read ok
  obtain ⟨_,_,c,ok⟩ := ok
  obtain ⟨limit,rfl⟩ := checked c
  replace ok := next_read ok
  obtain ⟨_,_,x,ok⟩ := ok
  replace ok := next_read ok
  obtain ⟨_,_,y,ok⟩ := ok
  replace ok := next_read ok
  obtain ⟨_,_,w,ok⟩ := ok
  replace ok := next_read ok
  obtain ⟨_,_,h,ok⟩ := ok
  replace ok := next_read ok
  obtain ⟨_,_,c,ok⟩ := ok
  obtain ⟨_,rfl⟩ := checked c
  replace ok := next_read ok
  obtain ⟨_,_,u,ok⟩ := ok
  replace ok := next_read ok
  obtain ⟨_,_,v,ok⟩ := ok
  replace ok := next_read ok
  obtain ⟨_,_,ids,ok⟩ := ok
  cases ok
  obtain ⟨last,len⟩ := identifiers_ok ids
  simp only [len,Array.size_empty,Nat.zero_add]
  open Wire Reader in
    exact ⟨chain (chain (chain (chain (chain (chain (chain (chain (chain (chain
      (u32le_step atom) (flag_step p)) (flag_step a)) (u16le_step n)) (i16le_step x))
      (i16le_step y)) (u16le_step w)) (u16le_step h)) (u32le_step u)) (u32le_step v)) last,
      of_decide_eq_true limit⟩

/-- Total number of identifiers nested in the monitor records. -/
def outputCount (ms : Array Monitor) : Nat := ms.foldl (fun n m => n + m.outputs.size) 0

private theorem records_ok {n left : Nat} {acc out : Array Monitor} {names : Std.TreeSet UInt32}
    {primary : Bool} {r s : Reader} (ok : records n left acc names primary r = .ok (out,s)) :
    r.Step (24*n + 4*left) s ∧ out.size = acc.size + n ∧
      outputCount out = outputCount acc + left := by
  induction n generalizing acc left names primary r with
  | zero =>
    rw [records] at ok
    obtain ⟨_,_,c,rest⟩ := next_read ok
    obtain ⟨zero,rfl⟩ := checked c
    rw [beq_iff_eq] at zero
    subst left
    cases rest
    exact ⟨⟨rfl,rfl,rfl,rfl⟩,rfl,rfl⟩
  | succ n ih =>
    simp only [records] at ok
    split at ok
    · contradiction
    rename_i m t read
    split at ok
    · contradiction
    split at ok
    · contradiction
    obtain ⟨first,bound⟩ := monitor_ok read
    obtain ⟨step,len,total⟩ := ih ok
    rw [Array.size_push] at len
    simp only [outputCount,Array.foldl_push] at total ⊢
    rw [show 24*(n+1) + 4*left = (24 + 4*m.outputs.size) +
        (24*n + 4*(left-m.outputs.size)) by omega]
    exact ⟨Wire.chain first step,by omega,by omega⟩

/-- Bytes from the beginning of the reply through the last output, including all padding. -/
def Response.bytes : Response → Nat
  | .version _ => 32
  | .monitors snap => 32 + 24*snap.monitors.size + 4*outputCount snap.monitors

/-- Fixed fields after the eight-byte envelope, their unused bytes and the
relation between the advertised counts and the actual arrays. -/
def BodyFields (lim : Limits) (r s : Reader) : Expected → Response → Prop
  | .version, .version v =>
    ∃ a b, r.u32le = .ok (v.major,a) ∧ a.u32le = .ok (v.minor,b) ∧ b.skip 16 = .ok ((),s)
  | .monitors, .monitors snap =>
    ∃ a b c d n total, r.u32le = .ok (snap.timestamp,a) ∧ a.u32le = .ok (n,b) ∧
      b.u32le = .ok (total,c) ∧ c.skip 12 = .ok ((),d) ∧
      n.toNat = snap.monitors.size ∧ total.toNat = outputCount snap.monitors ∧
      n.toNat + total.toNat ≤ lim.children ∧ d.remaining = 24*n.toNat + 4*total.toNat ∧
      d.Step d.remaining s
  | .version, .monitors _ | .monitors, .version _ => False

/-- Successful body reads have the requested shape and consume the size of their records. -/
theorem replyBody_fields {lim : Limits} {kind : Expected} {r s : Reader} {reply : Response}
    (ok : replyBody lim kind r = .ok (reply,s)) :
    BodyFields lim r s kind reply ∧ r.Step (reply.bytes - 8) s := by
  cases kind with
  | version =>
    simp only [replyBody] at ok
    obtain ⟨_,a,h1,q⟩ := next_read ok
    obtain ⟨_,b,h2,q'⟩ := next_read q
    obtain ⟨⟨⟩,_,h3,done⟩ := next_read q'
    cases done
    exact ⟨⟨a,b,h1,h2,h3⟩,Wire.chain (Wire.chain (Reader.u32le_step h1)
      (Reader.u32le_step h2)) (Reader.skip_step h3)⟩
  | monitors =>
    simp only [replyBody] at ok
    obtain ⟨_,_,h,done⟩ := next_read ok
    cases done
    unfold snapshot at h
    obtain ⟨_,a,h1,q1⟩ := next_read h
    obtain ⟨n,b,h2,q2⟩ := next_read q1
    obtain ⟨total,c,h3,q3⟩ := next_read q2
    obtain ⟨⟨⟩,d,h4,q4⟩ := next_read q3
    obtain ⟨_,_,h5,q5⟩ := next_read q4
    cases h5
    obtain ⟨_,_,size,q6⟩ := next_read q5
    obtain ⟨sizeEq,rfl⟩ := checked size
    obtain ⟨_,_,budget,q7⟩ := next_read q6
    obtain ⟨fits,rfl⟩ := checked budget
    obtain ⟨_,_,body,q8⟩ := next_read q7
    cases q8
    obtain ⟨step,len,num⟩ := records_ok body
    simp only [Array.size_empty,show outputCount #[] = 0 by rfl,Nat.zero_add] at len num
    have eq := (beq_iff_eq.mp sizeEq).symm
    refine ⟨⟨a,b,c,_,n,total,h1,h2,h3,h4,len.symm,num.symm,of_decide_eq_true fits,eq,?_⟩,?_⟩
    · rw [eq]; exact step
    · have head := Wire.chain (Wire.chain (Wire.chain (Reader.u32le_step h1)
        (Reader.u32le_step h2)) (Reader.u32le_step h3)) (Reader.skip_step h4)
      simp only [Response.bytes,len,num]
      rw [show 32 + 24*n.toNat + 4*total.toNat - 8 = 24 + (24*n.toNat + 4*total.toNat) by omega]
      exact Wire.chain head step

end LeanGtk.X11.RandR
