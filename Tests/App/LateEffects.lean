import LeanGtk.Backend.Mac.Loop
import LeanGtk.Core.Bytes.Writer
import LeanGtk.View.Primitives
import Tests.Kit.Gen
import Tests.Kit.Suite

/-! # Effects that the host answers later (Plan.md §3.4, §4.11 C-2; docs/requests-plan.md §5.6)

The registry against a scripted host and against a naive model, and a window whose program waits for
an answer: the loop then waits exactly as long as without one.
-/

namespace Tests.App.LateEffects
open LeanGtk LeanGtk.Backend.Jobs Tests.Kit

/-- What the host was asked, and the late replies that it holds. -/
private structure Host where
  log : List String := []
  ready : List (EffectId × Option Nat) := []

private abbrev M := StateM Host
private abbrev lim : Limits := {Limits.default with eventQueue := 3}
private abbrev Reg := State Nat Nat Nat Nat lim

private def note (s : String) : M Unit := modify fun h => {h with log := h.log ++ [s]}

/-- Payloads below 10 are answered at once with their double, 10 to 19 without a reply, others later. -/
private def ops : Ops M Nat Nat Nat Nat where
  effect e := do note s!"effect {e}"; return some e
  launch job := do note "launch"; return job ()
  check n := pure (some n)
  cancel n := note s!"cancel {n}"
  defer := some fun id e => do
    note s!"defer {id} {e}"
    return if e < 10 then .now (some (2*e)) else if e < 20 then .now none else .later
  arrived := some do
    let h ← get
    let r :: rest := h.ready | return none
    set {h with ready := rest}
    return some r

private def issue (ops : Ops M Nat Nat Nat Nat) (s : Reg) (c : Command Nat Nat Nat) :
    ExceptT Error M Reg := do
  let work ← ExceptT.mk (pure (s.issue c id))
  (perform ops work : M Reg)

private def ask (s : Reg) (id e : Nat) (owner := 0) : ExceptT Error M Reg :=
  issue ops s (.effect owner id e)

/-- As a loop does after a wake-up: ask until the host has nothing more. -/
private def drain (s : Reg) : Nat → M Reg
  | 0 => pure s
  | n+1 => do
    let work : Work Nat Nat Nat Nat Nat (Reg × Bool) := s.arrive Prod.mk
    let (s,more) ← perform ops work
    if more then drain s n else return s

private def arrivals (s : Reg) (xs : List (EffectId × Option Nat)) : M Reg := do
  modify fun h => {h with ready := h.ready ++ xs}
  drain s 100

private def names (s : Reg) : List String := s.queued.map fun
  | .effect o i r => s!"effect {o} {i} {r}"
  | .task o i x => s!"task {o} {i} {x}"

private def passes (x : ExceptT Error M Bool) : Bool := (x.run.run {}).1.toOption == some true

/-- Late replies, immediate ones and task results leave in the order of their arrival. -/
private def order : ExceptT Error M Bool := do
  let mut s ← ask {} 1 20 7
  s ← ask s 2 21
  if s.pending || s.running || !s.awaiting || s.waiting != [(7,1),(0,2)] then return false
  s ← arrivals s [(2,some 5)]
  s ← issue ops s (.launch 0 1 ⟨fun _ => 9⟩)
  s ← (perform ops (s.probe (ε := Nat) id) : M Reg)
  s ← arrivals s [(1,none)]
  if s.awaiting || s.refused != 0 then return false
  if names s != ["effect 0 2 (some 5)","task 0 1 9","effect 7 1 none"] then return false
  let some (_,t) := s.pop | return false
  let some (_,t) := t.pop | return false
  let t ← ask t 3 4
  return names t == ["effect 7 1 none","effect 0 3 (some 8)"] && !t.awaiting

/-- Unknown ids, second answers and answers for a closed window are counted and change nothing. -/
private def strangers : ExceptT Error M Bool := do
  let mut s ← ask {} 1 20 7
  s ← ask s 2 20 8
  s ← arrivals s [(5,some 1),(1,some 1),(1,some 2)]
  if s.refused != 2 || names s != ["effect 7 1 (some 1)"] || s.waiting != [(8,2)] then return false
  s := s.forget (· == 8)
  s ← arrivals s [(2,some 1)]
  return s.refused == 3 && names s == ["effect 7 1 (some 1)"] && !s.awaiting &&
    s.refusal == some (.notFound "effect waiting for this late reply")

/-- An effect over the budget is counted and finished, and the host does not see it. -/
private def full : ExceptT Error M Bool := do
  let mut s ← ask {} 1 20
  s ← ask s 2 5
  s ← ask s 3 20
  let before := (← getThe Host).log
  s ← ask s 4 20
  if (← getThe Host).log != before || s.refused != 1 || s.waiting != [(0,1),(0,3)] ||
    s.refusal != some (.limitExceeded .eventQueue 4 3) ||
    names s != ["effect 0 2 (some 10)","effect 0 4 none"] then return false
  let some (_,t) := s.pop | return false
  let some (_,t) := t.pop | return false
  let t ← ask t 5 20
  return t.refused == 1 && t.waiting == [(0,1),(0,3),(0,5)]

/-- Without `defer` the old handler is asked, nothing waits, and a full queue is still an error. -/
private def unused : ExceptT Error M Bool := do
  let old := {ops with defer := none,arrived := none}
  let mut s : Reg := {}
  for i in [1,2,3] do s ← issue old s (.effect 0 i 20)
  if s.awaiting || s.deferred || (← getThe Host).log != List.replicate 3 "effect 20" then return false
  let work : Work Nat Nat Nat Nat Nat (Reg × Bool) := s.arrive Prod.mk
  let (t,more) ← (perform old work : M (Reg × Bool))
  if more || names t != names s || t.refused != 0 then return false
  return s.issue (.effect 0 4 20) (fun _ => ()) matches .error (.limitExceeded .eventQueue 4 3)

/-- The end of a run cancels the tasks and asks for nothing else. -/
private def ending : ExceptT Error M Bool := do
  let mut s ← ask {} 1 20
  s ← issue ops s (.launch 0 1 ⟨fun _ => 9⟩)
  modifyThe Host fun _ => {log := [],ready := [(1,some 1)]}
  (s.cleanup ops : M Unit)
  let h ← getThe Host
  return h.log == ["cancel 9"] && h.ready.length == 1

/-! ## A naive model: every effect once, by its number -/

private structure Model where
  waiting : List Nat := []
  queue : List (Nat × Option Nat) := []
  refused : Nat := 0
  late : Bool := false

private def random (seed : Nat) : Bool := Id.run do
  let mut r := Rng.ofSeed seed
  let mut s : Reg := {}
  let mut m : Model := {}
  let mut h : Host := {}
  let mut fresh := 0
  let mut out : List Nat := []
  for _ in [:200] do
    let (op,r1) := Gen.nat 3 r
    let (n,r2) := Gen.nat 29 r1
    r := r2
    if op == 0 then
      let id := fresh
      fresh := fresh+1
      let (next,h1) := (ask s id n).run.run h
      h := h1
      let full := m.waiting.length + m.queue.length ≥ 3
      match next with
      | .error _ =>
        -- After a late answer only a queue full of replies is an error.
        if !full || (m.late && m.queue.length < 3) then return false
        -- The program never hears of it, as the loop would have ended here.
        out := id :: out
      | .ok next =>
        if full && m.queue.length ≥ 3 then return false
        s := next
        if full then m := {m with queue := m.queue ++ [(id,none)],refused := m.refused+1}
        else if n ≥ 20 then m := {m with waiting := m.waiting ++ [id],late := true}
        else m := {m with queue := m.queue ++ [(id,if n < 10 then some (2*n) else none)]}
    else if op == 1 then
      -- Any id: waiting, unknown or answered before.
      let id := if n % 2 == 0 then m.waiting[n / 2 % (m.waiting.length+1)]?.getD n else n
      let (next,h1) := (arrivals s [(id,some n)]).run h
      s := next
      h := h1
      if m.waiting.contains id then
        m := {m with waiting := m.waiting.filter (· != id),queue := m.queue ++ [(id,some n)]}
      else m := {m with refused := m.refused+1}
    else
      match s.pop,m.queue with
      | none,[] => pure ()
      | some (.effect _ id x,next),(j,y) :: rest =>
        if id != j || x != y || out.contains id then return false
        out := id :: out
        s := next
        m := {m with queue := rest}
      | _,_ => return false
    if s.waiting.map Prod.snd != m.waiting || s.refused != m.refused ||
      s.queued.filterMap Reply.effect? != m.queue then return false
  return out.length + m.waiting.length + m.queue.length == fresh

private def seeds (first count : Nat) : IO Nat := do
  for i in [:count] do
    if !random (first+i) then return ← expect s!"random runs (seed {first+i})" false
  return 0

/-! ## In a loop -/

section Window
open LeanGtk.Mac.Loop

private abbrev small : Limits := {Limits.default with paragraphBytes := 1024}
-- Keep large Nat literals in module initializers, including after constant folding.
@[noinline] private def epoch : Nat := 40000000000

private def geometry : ByteArray :=
  ((Bytes.Writer.empty 128).u32le 1 |>.zeros 12 |>.i32le 2048 |>.i32le 2048 |>.zeros 8 |>.u32le 64
    |>.zeros 92).bytes

private structure Screen where
  now : Nat := epoch
  waits : List UInt32 := []
  frames : Nat := 0

/-- One effect at the start, then a timer that draws a frame and another one that quits. -/
private def program : Program Nat Nat Nat Nat where
  init := (0,[.app 1,.after 200000000 1,.after 300000000 2])
  scene n := Window "Late" (Text (toString n))
  update msg n := (n+msg,if msg == 2 then [.quit] else [])

private def screen (jobs : Backend.Jobs.Ops (StateM Screen) Nat Nat Nat Nat) :
    Mac.Loop.Ops (StateM Screen) Nat Nat Nat Nat where
  now := return (← get).now
  openWindow _ _ _ := pure ()
  closeWindow := pure ()
  configure _ := pure ()
  next ms := do
    let s ← get
    set {s with waits := s.waits ++ [ms],now := if s.waits.isEmpty then s.now else s.now + ms.toNat*1000000}
    return if s.waits.isEmpty then some geometry else none
  present _ _ _ := modify fun s => {s with frames := s.frames+1}
  readback _ _ _ := pure .empty
  jobs := jobs

private def quiet : Backend.Jobs.Ops (StateM Screen) Nat Nat Nat Nat where
  effect _ := pure none
  launch _ := pure 0
  check _ := pure none
  cancel _ := pure ()

/-- The waits and the frames of a run that ended well. -/
private def shown (fonts : LayoutFonts small) (jobs : Backend.Jobs.Ops (StateM Screen) Nat Nat Nat Nat) :
    Option (List UInt32 × Nat) := Id.run do
  let cfg : Config Nat small := {backend := {fonts,controlMotion := false},size := ⟨32,32⟩}
  let .ok first := (start program cfg : Result (Mac.Loop.State Nat Nat Nat Nat Nat small)) | return none
  let mut s := first
  let mut h : Screen := {}
  for _ in [:100] do
    let (turn,next) := (Mac.Loop.perform (screen jobs) s).run h
    h := next
    match turn with
    | .error _ => return none
    | .ok (.inl stats) => return if stats.code == 0 && stats.refused == 0 then some (h.waits,h.frames) else none
    | .ok (.inr t) => s := t
  return none

/-- A waiting effect neither stops the window nor wakes it. An answer at once through `defer` is the
same as one through `effect`. -/
private def window (fonts : LayoutFonts small) : Bool :=
  let plain := shown fonts quiet
  let now := shown fonts {quiet with defer := some fun _ _ => pure (.now none)}
  let later := shown fonts {quiet with defer := some fun _ _ => pure .later}
  -- The first wait is for the size of the window, and the second one only delivers the empty reply.
  plain.any (fun (waits,frames) => frames == 2 && now == plain &&
    later == some (waits.eraseIdx 1,frames) && waits.length == 4)

end Window

/-- Order, refusals, the budget, hosts without late answers, and the wait of a loop. -/
def suite : Suite where
  name := "app.lateEffects"
  run := do
    let bytes ← IO.FS.readBinFile "assets/fonts/JetBrainsMono-Regular.ttf"
    let .ok face := Face.parse small bytes | return ← expect "font" false
    let fonts := LayoutFonts.single face
    let a ← expect "replies leave in the order of arrival" (passes order)
    let b ← expect "unknown, repeated and forgotten ids are refused" (passes strangers)
    let c ← expect "an effect over the budget is counted and finished" (passes full)
    let d ← expect "a host without late answers" (passes unused)
    let e ← expect "the end of a run" (passes ending)
    let f ← seeds 23600 300
    let g ← expect "a waiting effect does not change the waits of the loop" (window fonts)
    return a+b+c+d+e+f+g

end Tests.App.LateEffects
