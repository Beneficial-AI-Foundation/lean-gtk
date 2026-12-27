import LeanGtk.Spec.Correctness.X11Shm
import Tests.Kit.Prop
import Tests.Kit.Suite

/-! # MIT-SHM packets, hostile replies and the segment pool (Plan.md §4.10 B-1, B-2, B-8) -/

namespace Tests.X11.Shm
open LeanGtk LeanGtk.Bytes LeanGtk.X11 LeanGtk.X11.Wire LeanGtk.X11.Shm

private def ext : Extension := ⟨130,65,128⟩
private def caps : Request.Caps := ⟨4096,none⟩
private def lim : Limits := .default

private def put : Put :=
  { drawable := 0x200001, gc := 0x200003, totalWidth := 90, totalHeight := 30, srcX := 1,
    srcY := 2, width := 80, height := 20, x := -3, y := 5, depth := 24, segment := 0x200004,
    offset := 256 }

private def requests : Bool := Id.run do
  let cases : List (Operation × Array UInt8) := [
    (.queryVersion,#[130,0,1,0]),
    (.attachFd 0x200004,#[130,6,3,0,4,0,32,0,1,0,0,0]),
    (.detach 0x200004,#[130,2,2,0,4,0,32,0]),
    (.putImage put,#[130,3,10,0,1,0,32,0,3,0,32,0,90,0,30,0,1,0,2,0,80,0,20,0,253,255,5,0,
      24,2,1,0,4,0,32,0,0,1,0,0])]
  for (op,bytes) in cases do
    let .ok b := op.encode lim caps ext | return false
    if b.data != bytes then return false
    if (Operation.decode lim caps ext b).toOption != some op then return false
    for i in [:b.size] do
      if (Operation.decode lim caps ext (b.extract 0 i)).isOk then return false
  let bad : List Operation := [.attachFd 0,.detach 0,.putImage {put with segment := 0},
    .putImage {put with width := 0},.putImage {put with height := 0},
    .putImage {put with srcX := 11},.putImage {put with srcY := 11},
    .putImage {put with srcX := 65535},.putImage {put with offset := 2},
    .putImage {put with depth := 16}]
  return bad.all fun op => !(op.encode lim caps ext).isOk

private def discovery : Bool :=
  (discover (.extension true 130 65 128)).toOption == some (some ext) &&
  (discover (.extension false 0 0 0)).toOption == some none &&
  !(discover (.extension true 127 65 128)).isOk && !(discover (.extension true 130 63 128)).isOk &&
  !(discover (.extension true 130 128 128)).isOk && !(discover (.extension true 130 65 17)).isOk &&
  !(discover (.atom 1)).isOk && query.fields.data == "MIT-SHM".toUTF8

private def replies : Bool := Id.run do
  let v : Version := ⟨1,1,2,1000,100,2⟩
  let b := (((Writer.empty 32).u8 1).u8 1 |>.u16le 7 |>.u32le 0).bytes ++ v.body.bytes
  let read := fun n b => (Packet.exactBuffer (readVersion lim n) b).toOption
  if b.size != 32 || read 7 b != some v || !v.supported then return false
  if ({v with minor := 1}).supported || ({v with major := 2}).supported then return false
  for i in [:32] do
    if (read 7 (b.extract 0 i)).isSome then return false
  return (read 8 b).isNone && (read 7 (b.push 0)).isNone && (read 7 (b.set! 0 0)).isNone &&
    (read 7 (b.set! 0 65)).isNone && (read 7 (b.set! 4 1 ++ Request.zeros 4)).isNone &&
    (Packet.exactBuffer (readVersion {lim with displayReply := 31} 7) b).toOption.isNone

/-- The 32 bytes of an event as the server writes them. -/
private def packet (code : UInt8) (serial : Nat) (c : Completion) : ByteArray :=
  (((Writer.empty 4).u8 code).u8 0 |>.u16le serial.toUInt16).bytes ++ c.body ext

private def recognise (b : ByteArray) : Option Completion :=
  (ServerEvent.decode lim b).toOption.bind (completion? ext)

private def events : Bool := Id.run do
  let c : Completion := ⟨0x200001,0x200004,0⟩
  let b := packet 65 9 c
  if recognise b != some c then return false
  for i in [:32] do
    if (recognise (b.extract 0 i)).isSome then return false
  -- Synthetic, wrong code, wrong minor opcode, wrong major opcode.
  return [(0,193),(0,66),(8,2),(9,1),(10,131)].all fun (i,x) => (recognise (b.set! i x)).isNone

/-- Any 32 bytes give at most a completion that names what the bytes name. -/
private def noise (xs : List Nat) : Bool :=
  let b := ByteArray.mk (xs.map Nat.toUInt8).toArray
  match recognise b with
  | none => true
  | some c => b[0]? == some 65 && (packet 65 0 c).extract 4 8 == b.extract 4 8 &&
      (packet 65 0 c).extract 12 20 == b.extract 12 20

/-- A sequence state in which any serial from `a` up to `n` is outstanding. -/
private def window (a n : Nat) : Sequence.State :=
  if h : n - a < 65536 then
    ⟨a,List.replicate (n-a) ⟨130,none,0,false,3,none⟩,[],n-a,false,by simp,h⟩
  else {}

private def target (caps : Request.Caps := caps) : Present.Target := ⟨caps,0x200001,0x200003,24,.bgrx⟩

private def upload (x y : Int) (w h seed : Nat) : PresentOp :=
  ⟨⟨x,y,x+w,y+h⟩,.bgrx,⟨(Array.range (4*w*h)).map fun i => (i*31 + i/7 + seed).toUInt8⟩⟩

private def ready (segments : List UInt32) : Option (Pool lim) := do
  let p ← (Pool.create lim ext 16 8 segments).toOption
  let p := segments.foldl (fun p s => p.attach s 1) p
  p.response 2 false

/-- Drive a pool with puts, true completions and hostile events against a simple model: the
list of puts that the server may still be reading. -/
private def simulate (script : List Nat) : Bool := Id.run do
  let some start := ready [11,12,13] | return false
  let mut p := start
  let mut reading : List (UInt32 × Nat) := []
  let mut done : List (UInt32 × Nat) := []
  let mut serial := 70000
  for step in script do
    let arg := step / 8
    match step % 8 with
    | 0 | 1 | 2 =>
      match p.plan (target) (upload 0 0 3 2 arg) with
      | none => if reading.length != 3 then return false
      | some u =>
        if reading.any (·.1 == u.put.segment) then return false
        serial := serial + 1 + arg % 5
        p := p.commit u serial
        reading := reading ++ [(u.put.segment,serial)]
    | 3 | 4 =>
      -- The oldest transfer really finished.
      let r :: rest := reading | continue
      let .ok e := ServerEvent.decode lim (packet 65 r.2 ⟨0x200001,r.1,0⟩) | return false
      p := p.observe (window (r.2-1) serial) e
      reading := rest
      done := r :: done
    | kind =>
      -- Forged by SendEvent, repeated from an old transfer, or with one field wrong.
      let some r := (reading ++ done)[arg % (max 1 (reading ++ done).length)]? | continue
      -- A reused segment may be busy at the shifted serial. That event would be the true one.
      if kind == 7 && arg % 4 == 3 && reading.contains (r.1,r.2+9) then continue
      let c : Completion := ⟨0x200001,r.1,0⟩
      let b := match kind with
        | 5 => packet 193 r.2 c
        | 6 => match done[arg % (max 1 done.length)]? with
          | some old => packet 65 old.2 ⟨0x200001,old.1,0⟩
          | none => packet 193 r.2 c
        | _ => match arg % 4 with
          | 0 => packet 65 r.2 {c with drawable := 5}
          | 1 => packet 65 r.2 {c with segment := 99}
          | 2 => packet 65 r.2 {c with offset := 4}
          | _ => packet 65 (r.2 + 9) c
      let .ok e := ServerEvent.decode lim b | return false
      p := p.observe (window (serial-40) serial) e
    let busy := p.slots.filter (·.phase != .free)
    if busy.length != reading.length then return false
    if !reading.all (fun r => p.slots.any fun s => s.awaits r.2 && s.segment == r.1) then return false
  return true

/-- Shared memory and PutImage packets give the same picture, compared pixel by pixel. -/
private def samePicture (v : List Nat) : Bool := Id.run do
  let [w,h,x,y,cap,seed] := v | return true
  let (w,h) := (w % 9 + 1,h % 7 + 1)
  let (x,y) := ((x : Int) - 8,(y : Int) - 8)
  let t := target ⟨(7 + cap % 60).toUInt16,none⟩
  let t' := {t with caps := ⟨(max 10 t.caps.standard.toNat).toUInt16,none⟩}
  let op := upload x y w h seed
  let some p := ready [11,12] | return false
  let some u := p.plan t' op | return false
  let .ok b := u.request.encode lim t'.caps ext | return false
  let .ok cs := Present.encode lim t op | return false
  let memory := u.bytes ++ Request.zeros (p.bytes - u.bytes.size)
  let before : Spec.X11Screen := fun d a b k => (d.toNat + a.toNat*3 + b.toNat*5 + k).toUInt8
  let a := Spec.x11ShmPutImage lim t'.caps ext (fun s => if s == 11 then memory else {}) before b
  let z := cs.foldl (fun s c => Spec.x11PutImage lim t.caps s c.packet) before
  for i in [:20] do
    for j in [:18] do
      for k in List.finRange 4 do
        let (px,py) := (x - 3 + i,y - 3 + j)
        if a 0x200001 px py k != z 0x200001 px py k || a 7 px py k != before 7 px py k then
          return false
  return true

private def lifecycle : Bool := Id.run do
  let .ok p := Pool.create lim ext 16 8 [11,12] | return false
  let op := upload 0 0 16 8 0
  let fresh := (p.plan target op).isNone && p.detach.isEmpty
  let p := (p.attach 11 5).attach 12 6
  let some half := p.response 5 false | return false
  let some full := p.response 9 false | return false
  let some u := full.plan target op | return false
  let busy := full.commit u 10
  return fresh && (p.response 5 true).isNone && (p.response 6 true).isNone &&
    (p.response 7 true).isSome &&
    half.slots.map (·.phase) == [.free,.attaching 6] && (busy.response 10 true).isNone &&
    (busy.response 11 false).any (·.slots == busy.slots) && busy.detach == [.detach 11,.detach 12] &&
    -- Too large, too far, the wrong format or the wrong byte count: PutImage or its error.
    (full.plan target (upload 0 0 17 8 0)).isNone && (full.plan target (upload 32768 0 1 1 0)).isNone &&
    (full.plan target (upload 0 (-32769) 1 1 0)).isNone && (full.plan target (upload 0 0 0 1 0)).isNone &&
    (full.plan target {op with format := .xrgb}).isNone && (full.plan target {op with bytes := {}}).isNone

private def budgets : Bool :=
  let ok := fun (lim : Limits) w h segs => (Pool.create lim ext w h segs).isOk
  ok lim 3840 2160 [1,2,3] && !ok lim 3840 2160 [1,2,3,4] && !ok lim 3840 2160 [] &&
  !ok lim 3840 2160 [1,1] && !ok lim 3840 2160 [1,0] && !ok lim 0 5 [1] && !ok lim 5 0 [1] &&
  !ok lim 16385 1 [1] && ok lim 16384 16384 [1] && !ok lim 16384 16384 [1,2] &&
  !ok {lim with side := 100} 100 51 [1,2] && ok {lim with side := 100} 100 50 [1,2] &&
  !(Pool.create lim ⟨1,65,128⟩ 5 5 [1]).isOk

/-- Exact packets, refusals, the pool against a model, and pictures against PutImage. -/
def suite : Suite where
  name := "x11.shm"
  run := do
    let a ← expect "exact requests, truncation and invalid fields" requests
    let b ← expect "extension codes and absence" discovery
    let c ← expect "version reply, truncation, wrong sequence and length" replies
    let d ← expect "completion event, truncation, synthetic and foreign events" events
    let e ← Kit.check "arbitrary event bytes" (.bind (.vector 28 (.nat 255)) fun xs =>
      .pure ([65,0,0,0] ++ xs)) noise 300
    let f ← Kit.check "pool against forged, repeated and wrong events" (.listOf 60 (.nat 999))
      simulate 400
    let g ← Kit.check "same picture as PutImage" (.vector 6 (.nat 60)) samePicture 60
    let h ← expect "attach, refusal, detach and transfers that do not fit" lifecycle
    let i ← expect "segment count and byte budget" budgets
    return a+b+c+d+e+f+g+h+i

end Tests.X11.Shm
