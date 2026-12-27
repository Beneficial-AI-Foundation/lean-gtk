import LeanGtk.Backend.Headless

/-! # Deterministic input recording and replay (Plan.md §3.3, §5.9, §9)

Record external inputs once. Regenerate retries, lifecycle messages and command
decisions from the program. Check every budget, including boot, unchanged
publications and non-drawing steps. Every raw event is kept as it was sent, a
pinch (`RawEvent.magnify`) too, so replay repairs it again. No opaque application closure is compared.
-/

namespace LeanGtk.Headless

variable {σ μ ε ρ : Type} {lim : Limits}

/-- An exact observable transcript, independent of the program's message type. -/
structure Sample where
  clock : Instant
  title : String
  focus : Option NodeId
  published : Bool
  pixels : Option (Nat × Nat × ByteArray)
  uploads : Array (IRect × PixelFormat × ByteArray)
  display : ByteArray
  events : List Event
  errors : List Error
  processed : Nat
  retries : Nat × Nat
  effects : Array EffectId
  tasks : Array TaskId
  cancelled : List TaskId
  blocked : List Nat
  frame : Bool
  wakeAt : Option Instant
  exit : Option UInt32
  pointer : Option PointerShape := none
  deriving BEq

/-- Compare full premultiplied surfaces as well as actual transfer rectangles. -/
def Step.sample (s : Step μ ε) : Sample :=
  let o := s.output
  { clock := s.time, title := s.title, focus := s.focus, published := o.published
    pixels := s.surface.map fun b => (b.w,b.h,b.bytes)
    uploads := o.present.map fun op => (op.rect,op.format,op.bytes)
    display := o.display, events := o.events, errors := o.errors, processed := o.processed.length
    retries := (o.retry.length,o.retryCommands.length)
    effects := o.effects.map Prod.fst, tasks := o.tasks.map Prod.fst
    cancelled := o.cancelTasks, blocked := o.blockedSlots
    frame := o.frame, wakeAt := o.wakeAt, exit := o.exit
    pointer := o.pointer }

/-- Boot is sample zero. Subsequent samples include every internal continuation. -/
structure Trace (μ ρ : Type) where
  inputs : Array (HostInput μ ρ) := #[]
  samples : Array Sample := #[]

/-- Start recording from the actual initial presentation. -/
def Trace.initial (m : Machine σ μ ε lim) : Trace μ ρ :=
  {samples := m.steps.map Step.sample}

/-- Append one input and its entire ordered sequence of observations. -/
def Trace.push (trace : Trace μ ρ) (input : HostInput μ ρ) (m : Machine σ μ ε lim) :
    Trace μ ρ :=
  {inputs := trace.inputs.push input, samples := trace.samples ++ m.steps.map Step.sample}

/-- Run a raw host script, retaining input values and every frame for replay. -/
def record (p : Program σ μ ε ρ) (cfg : Runtime.Config μ lim)
    (inputs : Array (HostInput μ ρ)) (mode : Runtime.Mode μ := .ordinary) :
    Result (Machine σ μ ε lim × Trace μ ρ) := do
  let mut m ← start p cfg mode
  let mut trace : Trace μ ρ := .initial m
  for event in inputs do
    m ← send p m event mode
    trace := trace.push event m
  return (m,trace)

private def verify (samples : Array Sample) (offset : Nat) (steps : Array (Step μ ε)) :
    Result Nat := do
  let mut i := offset
  for actual in steps do
    if samples[i]? != some actual.sample then
      throw (.malformed "headless trace" i "runtime observation differs")
    i := i + 1
  return i

/-- Compare every sample on replay. Reject missing, divergent or extra steps.
The returned machine supports further typed assertions on the final model. -/
def Trace.replay (trace : Trace μ ρ) (p : Program σ μ ε ρ) (cfg : Runtime.Config μ lim)
    (mode : Runtime.Mode μ := .ordinary) : Result (Machine σ μ ε lim) := do
  let mut m ← start p cfg mode
  let mut i ← verify trace.samples 0 m.steps
  for event in trace.inputs do
    m ← send p m event mode
    i ← verify trace.samples i m.steps
  if i != trace.samples.size then throw (.malformed "headless trace" i "extra observations")
  return m

end LeanGtk.Headless
