import LeanGtk.App.Runtime
import LeanGtk.Graphics.Png.Encode

/-! # Display-free host (Plan.md §3.3, §4.7 V-5/V-9/V-10, §5.9)

The caller chooses the fonts, viewport and virtual clock samples. A round
contains one external input and every runtime continuation it caused, including
lifecycle messages. Tasks and effects stay as data until the caller supplies
a completion. The continuation limit also makes cyclic application callbacks
fail explicitly instead of hanging a test.
-/

namespace LeanGtk.Headless

variable {σ μ ε ρ : Type} {lim : Limits}

/-- A step's host transcript and the entire front on publication, even if the
backend received no damaged rectangles. -/
structure Step (μ ε : Type) where
  output : HostOutput μ ε
  time : Instant
  title : String
  focus : Option NodeId
  surface : Option Surface

/-- State at a yield to the external host. Keep the unissued command suffix
with its producer until a subsequent completion or clock sample frees space. -/
structure Machine (σ μ ε : Type) (lim : Limits) where
  state : Runtime.State σ μ lim
  pending : List (Cmd μ ε)
  steps : Array (Step μ ε)

/-- Read the actual displayed front, including unchanged pixels. -/
def Machine.surface (m : Machine σ μ ε lim) : Result Surface := do
  let some b := m.state.front | throw (.notFound "headless window")
  return b.surface

/-- Encode a complete displayed image for a byte-for-byte golden assertion. -/
def Machine.png (m : Machine σ μ ε lim) : Result ByteArray := do
  Png.encode (← m.surface)

/-- Collect the program-visible and backend-visible result of one budget. -/
def observe (s : Runtime.State σ μ lim) (out : HostOutput μ ε) : Step μ ε :=
  ⟨out,s.host.clock.now,s.title,s.host.route.focus,
    if out.published then s.front.map (·.surface) else none⟩

private def settle (mode : Runtime.Mode μ) (p : Program σ μ ε ρ)
    (first : Runtime.State σ μ lim × HostOutput μ ε) : Result (Machine σ μ ε lim) := do
  let mut result := first
  let mut steps := #[observe first.1 first.2]
  for _ in [:lim.eventQueue] do
    let some event := Runtime.continuation (ρ := ρ) result.1 result.2
      | return ⟨result.1,result.2.retryCommands,steps⟩
    result := Runtime.stepWith mode p result.1 event result.2.retryCommands
    steps := steps.push (observe result.1 result.2)
  if (Runtime.continuation (ρ := ρ) result.1 result.2).isSome then
    throw (.limitExceeded .eventQueue (lim.eventQueue + 1) lim.eventQueue)
  return ⟨result.1,result.2.retryCommands,steps⟩

/-- Launch a program and process its initial lifecycle batch. -/
def start (p : Program σ μ ε ρ) (cfg : Runtime.Config μ lim)
    (mode : Runtime.Mode μ := .ordinary) : Result (Machine σ μ ε lim) :=
  settle mode p (Runtime.startWith mode p cfg)

/-- Send one external input and drain all work for that input in order. -/
def send (p : Program σ μ ε ρ) (m : Machine σ μ ε lim) (event : HostInput μ ρ)
    (mode : Runtime.Mode μ := .ordinary) : Result (Machine σ μ ε lim) :=
  settle mode p (Runtime.stepWith mode p m.state event m.pending)

end LeanGtk.Headless
