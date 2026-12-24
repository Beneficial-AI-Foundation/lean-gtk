import LeanGtk.Backend.X11.Multi
import LeanGtk.Backend.X11.PresentExt
import LeanGtk.View.Primitives
import LeanGtk.View.Builder
import LeanGtk.Widgets.PixelView
import Tests.Kit.Prop
import Tests.Kit.Suite

/-! # Vsync pacing in the X11 loop against a scripted server (Plan.md §4.7 V-9, §4.8 A-4, A-5)

The server executes the client's bytes. It knows the Present extension, keeps its event
contexts, and answers each NotifyMSC when the test says so. Time is simulated: the host sleeps
until the wake-up that the loop asked for or until the server has something to say.
-/

namespace Tests.X11.VsyncLoop
open LeanGtk LeanGtk.Bytes LeanGtk.X11 LeanGtk.X11.Wire

private def lim : Limits := .default
private abbrev Model := Array Nat
private abbrev S := X11.Multi.State Model Nat Nat Nat lim
private def ext : PresentExt.Extension := ⟨140⟩
private def ms : Nat := 1000000
private def interval : Nat := 16639267

private def hello : ByteArray :=
  ⟨#[1,0,11,0,0,0,29,0, 7,0,0,0, 0,0,32,0, 255,255,31,0, 0,0,0,0, 3,0,255,255, 1,1,0,1,
     32,32,8,9, 0,0,0,0, 88,89,90,0, 24,32,32,0,0,0,0,0,
     42,0,0,0, 44,0,0,0, 255,255,255,0, 0,0,0,0, 0,0,0,0,
     0,4,0,3, 16,1,204,0, 1,0,1,0, 53,0,0,0, 0,1,24,1,
     24,0,1,0,0,0,0,0, 53,0,0,0, 4,8,0,1, 0,0,255,0, 0,255,0,0, 255,0,0,0, 0,0,0,0]⟩

private def packet (b : Array UInt8) : ByteArray := ⟨b ++ Array.replicate (32-b.size) 0⟩

/-- Records the published time of every frame. It stops after `last` of them. -/
private def app (last : Nat) (windows : Nat := 1) : Program Model Nat Nat Nat where
  init := (#[],[])
  update t m := (m.push t,[])
  subscriptions m := if m.size < last then [.frames fun f => f.time] else []
  scene m :=
    let picture := fun k => PixelView (.rgb24 ⟨(Array.range 192).map fun i => (i*k + m.size*37).toUInt8⟩ 8 8)
    let main := Window "A" (picture 3)
    -- With three, the first window closes instead of the second.
    if windows == 3 && m.size ≥ 40 then {Window "B" (picture 5) with key := .named "aux"}
    else if windows == 1 || m.size ≥ 40 then main
    else main.addWindow (.named "aux") "B" (picture 5) {initial := some ⟨24,20⟩}

private inductive Refusal where
  | none | absent | version | select | notify
  deriving BEq

/-- How this server behaves. -/
private structure Policy where
  vsync : Bool := true
  refusal : Refusal := .none
  /-- Time between refreshes. -/
  period : Nat := 16666667
  /-- Largest extra delay of an answer. -/
  noise : Nat := 0
  /-- Answers stop after this many. -/
  answers : Nat := 1000000000
  /-- Largest delay of the host's wake-ups. -/
  late : Nat := 0

private structure World where
  policy : Policy
  client : S
  now : Nat := 0
  serial : Nat := 0
  windows : List UInt32 := []
  /-- Event contexts with their windows. -/
  contexts : List (UInt32 × UInt32) := []
  /-- Requests to answer: due time, context, window and serial. -/
  asked : List (Nat × UInt32 × UInt32 × UInt32) := []
  requests : Nat := 0
  answered : Nat := 0
  selects : Nat := 0
  /-- Unread server output. -/
  output : Array ByteArray := #[]
  sent : Array ByteArray := #[]
  /-- Host time of every batch that contained a whole frame. -/
  frames : Array Nat := #[]
  wakes : Array (Option Nat) := #[]
  wake : Option Nat := none
  exit : Option UInt32 := none
  rng : Kit.Rng := Kit.Rng.ofSeed 193

private def World.say (s : World) (b : ByteArray) : World := {s with output := s.output.push b}

private def World.draw (s : World) (bound : Nat) : Nat × World :=
  if bound == 0 then (0,s) else
    let (r,rng) := s.rng.next
    (r.toNat % bound,{s with rng})

private def World.request (s : World) (b : ByteArray) : Option World := do
  let n := s.serial + 1
  let (lo,hi) := (n.toUInt8,(n/256).toUInt8)
  let s := {s with serial := n,sent := s.sent.push b}
  let caps : Request.Caps := ⟨65535,none⟩
  let reply := fun xs : Array UInt8 => s.say (packet (#[1,0,lo,hi] ++ xs))
  match ← b[0]? with
  | 1 =>
    let .createWindow _ id .. ← (WindowRequest.decode lim caps b).toOption | none
    return {s with windows := id :: s.windows}
  | 4 =>
    let .destroyWindow id ← (WindowRequest.decode lim caps b).toOption | none
    guard (s.windows.contains id)
    return {s with windows := s.windows.erase id
                   contexts := s.contexts.filter (·.2 != id)
                   asked := s.asked.filter (·.2.2.1 != id)}
  | 16 => return reply #[0,0,0,0,100+lo]
  | 20 | 43 | 119 => return reply #[]
  | 98 =>
    let .queryExtension name ← (GraphicsRequest.decode lim caps b).toOption | none
    let known := s.policy.refusal != .absent && name == "Present".toUTF8
    return reply (if known then #[0,0,0,0,1,140,0,0] else #[])
  | 101 =>
    return s.say (packet #[1,2,lo,hi,4] ++ (Values.ofList 0 [97,65,98,66]).words)
  | 140 =>
    let refuse := fun (code minor : UInt8) (id : UInt32) => s.say (packet
      (#[0,code,lo,hi] ++ (Fields.w32 id).data ++ #[minor,0,140]))
    match ← (PresentExt.Operation.decode lim caps ext b).toOption with
    | .queryVersion =>
      let v : PresentExt.Version := ⟨if s.policy.refusal == .version then 2 else 1,2⟩
      return s.say (⟨#[1,0,lo,hi,0,0,0,0]⟩ ++ v.body.bytes)
    | .select context window true =>
      guard (s.windows.contains window && !s.contexts.any (·.1 == context))
      if s.policy.refusal == .select then return refuse 10 3 context
      return {s with contexts := (context,window) :: s.contexts,selects := s.selects + 1}
    | .select context window false =>
      guard (s.contexts.contains (context,window))
      return {s with contexts := s.contexts.erase (context,window)}
    | .notify q =>
      guard (q.target == 0 && q.divisor == 1 && q.remainder == 0)
      let s := {s with requests := s.requests + 1}
      if s.policy.refusal == .notify then return s.say (packet
        (#[0,3,lo,hi] ++ (Fields.w32 q.window).data ++ #[2,0,140]))
      -- Nobody listens if the selection was refused.
      let some (context,_) := s.contexts.find? (·.2 == q.window) | return s
      -- The protocol allows many. This client promises to have one at a time.
      guard s.asked.isEmpty
      let (extra,s) := s.draw s.policy.noise
      let due := (s.now / s.policy.period + 1) * s.policy.period + extra
      return {s with asked := [(due,context,q.window,q.serial)]}
  | _ => return s

private def World.batch (s : World) (b : ByteArray) : Option World := do
  let mut s := s
  let mut pos := 0
  for _ in [:b.size] do
    if pos == b.size then return s
    let stop := pos + 4*((← b[pos+2]?).toNat + 256*(← b[pos+3]?).toNat)
    guard (pos < stop && stop ≤ b.size)
    s ← s.request (b.extract pos stop)
    pos := stop
  return s

/-- One input and all its continuations. -/
private def World.input (s : World) (e : X11.Multi.Input Nat Nat) : Option World := do
  let mut s := s
  let mut e := e
  for _ in [:400] do
    let (client,o) ← (X11.Multi.step s.client e).toOption
    guard (o.attach.isEmpty && o.fills.isEmpty && o.outputs.all (·.errors.isEmpty))
    s ← World.batch {s with client} o.display
    if o.uploaded > 0 then s := {s with frames := s.frames.push s.now}
    e := .pump
    if !o.more then return {s with exit := o.exit,wake := o.wakeAt,wakes := s.wakes.push o.wakeAt}
  none

/-- As the native loop: a clock reading comes before the bytes that were read. -/
private def World.read (s : World) (bytes : ByteArray) : Option World := do
  (← s.input (.clock s.now)).input (.display bytes)

private def World.settle (s : World) : Option World := do
  let mut s := s
  for _ in [:200] do
    if s.output.isEmpty || s.exit.isSome then return s
    s ← World.read {s with output := #[]} (s.output.foldl (· ++ ·) .empty)
  none

private def completion (serial : Nat) (context window tag : UInt32) (kind : UInt8 := 1) : ByteArray :=
  let body := PresentExt.Complete.body ⟨kind,0,context,window,tag,0xfedcba9876543210,3⟩
  ⟨#[35,140,serial.toUInt8,(serial/256).toUInt8,2,0,0,0,1,0]⟩ ++ body

private abbrev Fonts := LayoutFonts lim

/-- Sleep until something happens, `count` times or until the application is idle. -/
private def World.live (s : World) (count : Nat) : Option World := do
  let mut s := s
  for _ in [:count] do
    s ← s.settle
    if s.exit.isSome then return s
    let answer := if s.answered < s.policy.answers then s.asked.head? else none
    match answer,s.wake with
    | none,none => return s
    | some (due,context,window,tag),wake =>
      if wake.all (due ≤ ·) then
        s := {s with now := max s.now due,asked := [],answered := s.answered + 1}
        s ← s.read (completion s.serial context window tag)
      else
        let (late,t) := s.draw s.policy.late
        s := {t with now := max s.now (wake.getD 0) + late}
        s ← s.input (.clock s.now)
    | none,some wake =>
      let (late,t) := s.draw s.policy.late
      s := {t with now := max s.now wake + late}
      s ← s.input (.clock s.now)
  return s

private def opening (fonts : Fonts) (policy : Policy) (p : Program Model Nat Nat Nat) :
    Option World := do
  let cfg : X11.Backend.Config Nat lim :=
    {startup := {title := "Test",size := ⟨32,32⟩},fonts,host.interval := interval}
  let (s,_) ← (X11.Multi.start p cfg).toOption
  (← World.read {policy,client := s.pace policy.vsync} hello).settle

private def quit (s : World) : Option World := do
  let t ← (← s.input .quit).settle
  guard (t.exit == some 0 && t.windows.isEmpty && t.contexts.isEmpty)
  return t

private def World.model (s : World) : Model := (s.client.runtime.map (·.state.model)).getD #[]

private def digest (s : World) : UInt64 :=
  mixHash (hash (s.sent.foldl (· ++ ·) .empty)) (mixHash (hash s.wakes.toList)
    (mixHash (hash s.frames.toList) (hash s.model.toList)))

private def isPresent (b : ByteArray) : Bool :=
  b[0]? == some 140 || (GraphicsRequest.decode lim ⟨65535,none⟩ b).toOption.any fun
    | .queryExtension name => name == "Present".toUTF8
    | _ => false

private def run (fonts : Fonts) (policy : Policy) (last : Nat) (windows : Nat := 1) : Option World := do
  let s ← (← opening fonts policy (app last windows)).live (20*last)
  -- The animation has ended: every frame came, nothing is asked and nobody wakes up.
  guard (s.model.size == last && s.wake.isNone && s.output.isEmpty)
  s.model.toList.Pairwise (· ≤ ·) |> decide |> guard
  return s

private def gaps (xs : Array Nat) : List Nat :=
  (List.range (xs.size-1)).map fun i => xs.getD (i+1) 0 - xs.getD i 0

/-- Packets, wake-ups, frames and published times of commit 2aba0b4, before this switch. -/
private def golden : List (Nat × Nat × Nat × UInt64) :=
  [(60,1,0,7611009029055203718),(90,2,0,1070471570625807520),(60,2,5*ms,7655603380365027990),
   (200,2,40*ms,10813063439762029794)]

private def unchanged (fonts : Fonts) : Option Unit := do
  for (last,windows,late,want) in golden do
    let s ← opening fonts {vsync := false,late} (app last windows)
    let t ← quit (← s.live 3000)
    guard (digest t == want && !t.sent.any isPresent)

/-- One frame for each refresh, at every refresh rate up to the shortest frame time, each
published with the time of the host. The timer would give 60.1 in each case. -/
private def displays (fonts : Fonts) : Option Unit := do
  for period in [16666667,ms*1000/144,ms*1000/30,16639267] do
    let s ← run fonts {period} 120
    guard (s.requests ≥ 118 && s.selects == 1)
    guard ((gaps s.frames).drop 5 |>.all fun g => g + ms ≥ period && g ≤ period + ms)
    -- The published steps are the real ones, not steps of the grid.
    guard ((gaps s.model).drop 4 == (gaps s.frames).drop 5)
    let t ← quit s
    guard (t.requests ≤ t.answered + 1)

/-- No extension, another version, a refused selection and a refused request: the connection
stays, every frame comes when the timer gives it, and nothing is tried again. -/
private def refusals (fonts : Fonts) : Option Unit := do
  for windows in [1,2,3] do
    let off ← run fonts {vsync := false} 90 windows
    let same := fun (s : World) => s.frames == off.frames && s.model == off.model
    let absent ← run fonts {refusal := .absent} 90 windows
    guard (same absent && absent.sent.filter (!isPresent ·) == off.sent &&
      (absent.sent.filter isPresent).size == 1)
    let version ← run fonts {refusal := .version} 90 windows
    guard (same version && version.sent.filter (!isPresent ·) == off.sent &&
      (version.sent.filter isPresent).size == 2)
    let select ← run fonts {refusal := .select} 90 windows
    guard (same select && (select.sent.filter isPresent).size ≤ 4)
    let notify ← run fonts {refusal := .notify} 90 windows
    guard (same notify && notify.requests == 1)
    for s in [absent,version] do discard <| quit s
    -- A refused context is unknown to this server, so the final state only has no window.
    for s in [select,notify] do
      let t ← (← s.input .quit).settle
      guard (t.exit == some 0 && t.windows.isEmpty)

/-- Answers that never come, stop coming, or come once a second leave the timer. -/
private def silence (fonts : Fonts) : Option Unit := do
  let off ← run fonts {vsync := false} 120
  let never ← run fonts {answers := 0} 120
  guard (never.frames == off.frames && never.model == off.model && never.requests == 1)
  let slow ← run fonts {period := 1000*ms} 120
  guard (slow.frames == off.frames && slow.model == off.model)
  let stops ← run fonts {answers := 50} 120
  let limit := 3*interval
  guard ((gaps stops.frames).all (· ≤ limit) && ((gaps stops.frames).filter (· > 17*ms)).length ≤ 2)
  -- Afterwards every frame lies on the grid.
  guard ((stops.frames.toList.drop 70).all (· % interval == stops.frames.back?.getD 0 % interval))
  for s in [never,slow,stops] do discard <| quit s

/-- The window that answers closes. The other one is asked from then on. -/
private def roster (fonts : Fonts) : Option Unit := do
  for (windows,selects) in [(2,1),(3,2)] do
    let s ← run fonts {} 120 windows
    guard (s.windows.length == 1 && s.contexts.length == 1 && s.selects == selects)
    guard (s.requests ≥ 116)
    guard ((gaps s.frames).all (· ≤ 3*interval))
    discard <| quit s

/-- A hidden window whose server answers nothing, then shows it and answers again. -/
private def hidden (fonts : Fonts) : Option Unit := do
  let s ← (← opening fonts {} (app 400)).live 100
  let id ← s.windows.head?
  let note := fun (code : UInt8) (s : World) => packet (#[code,0,s.serial.toUInt8,(s.serial/256).toUInt8] ++
    (Fields.w32 id).data ++ (Fields.w32 id).data)
  let s ← s.read (note 18 s)
  let before := s.frames.size
  let t ← World.live {s with policy.answers := 0} 200
  guard (t.frames.size > before + 60 && (gaps t.frames).all (· ≤ 3*interval))
  -- The one request that is still open is answered at last. That is enough.
  let t ← t.read (note 19 t)
  let u ← World.live {t with policy.answers := 1000000} 200
  guard (u.requests > t.requests + 30 && (gaps u.frames).all (· ≤ 3*interval))
  discard <| quit u

@[noinline] private def longAfter : Nat := 5000*ms

/-- Copies, forgeries and completions for others change nothing. An idle client stays asleep
through late answers. -/
private def foreign (fonts : Fonts) : Option Unit := do
  let s ← (← opening fonts {} (app 400)).live 61
  let (_,context,window,tag) ← s.asked.head?
  let link := s.client.vsync
  let ignored := fun (b : ByteArray) => do
    let t ← s.read b
    let v ← t.client.vsync
    guard (some v.state.pacer == link.map (·.state.pacer) && t.requests == s.requests)
  ignored (completion s.serial context window (tag-1))
  ignored (completion s.serial (context+1) window tag)
  ignored (completion s.serial context (window+1) tag)
  ignored (completion s.serial context window tag 0)
  -- With the bit that SendEvent sets.
  ignored ((completion s.serial context window tag).set! 0 163)
  let s ← run fonts {} 60
  let t ← s.read (completion s.serial context window s.requests.toUInt32)
  let t ← t.input (.clock (t.now + longAfter))
  guard (t.wake.isNone && t.requests == s.requests && t.frames == s.frames)

/-- An error that is not about Present still ends the connection. -/
private def strict (fonts : Fonts) : Option Unit := do
  let s ← (← opening fonts {} (app 400)).live 60
  let error := fun major => packet #[0,8,s.serial.toUInt8,(s.serial/256).toUInt8,0,0,0,0,0,0,major]
  guard (s.sent.back?.bind (·[0]?) == some 72)
  guard !(X11.Multi.step s.client (.display (error 72))).isOk
  guard !(X11.Multi.step s.client (.display (error 140))).isOk

/-- Any refresh rate, delay, loss and lateness of the host: all frames come, in time order,
with no gap above the limit, and the animation ends in silence. -/
private def random (fonts : Fonts) (xs : List Nat) : Bool := Option.isSome do
  let [a,b,c,d,e] := (xs ++ [1,2,3,4,5]).take 5 | none
  let policy : Policy := {
    period := (a % 40 + 1)*ms,noise := b % 30 * ms,late := c % 12 * ms,answers := d % 80
    refusal := match e % 9 with | 0 => .absent | 1 => .version | 2 => .select | 3 => .notify | _ => .none}
  let s ← run fonts policy 60 (e % 3 + 1)
  guard ((gaps s.frames).all (· ≤ 3*interval + 24*ms))
  let t ← (← s.input .quit).settle
  guard (t.exit == some 0 && t.windows.isEmpty)

/-- The switch off, displays, every fallback, several windows, hostile events and errors. -/
def suite : Suite where
  name := "x11.vsyncLoop"
  run := do
    let bytes ← IO.FS.readBinFile "assets/fonts/Inter-Regular.ttf"
    let .ok face := Face.parse lim bytes | return ← expect "loop font" false
    let fonts := LayoutFonts.single face
    let a ← expect "switched off: every packet, wake-up and frame as before" (unchanged fonts).isSome
    let b ← expect "one frame per refresh at 30, 60, 60.1 and 144 Hz" (displays fonts).isSome
    let c ← expect "absent, unsupported and refused extension" (refusals fonts).isSome
    let d ← expect "answers that never come, stop or are slow" (silence fonts).isSome
    let e ← expect "several windows, and the asked one closes" (roster fonts).isSome
    let f ← expect "hidden and shown again" (hidden fonts).isSome
    let g ← expect "copies, forgeries and late answers" (foreign fonts).isSome
    let h ← expect "an unrelated error still closes" (strict fonts).isSome
    let i ← Kit.check "random displays and hosts" (.listOf 5 (.nat 9999)) (random fonts) 40
    return a+b+c+d+e+f+g+h+i

end Tests.X11.VsyncLoop
