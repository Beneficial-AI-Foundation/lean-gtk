import LeanGtk.App.Capabilities
import LeanGtk.App.History

/-! # What leaves a turn of a program (Plan.md §4.9 X-6, §4.11 C-5, review/PLAN.md §4a)

`LoginObserver` is everything that an entry of a window history (`Windows.History.Entry`) shows to
somebody outside the program and its driver, as docs/login-observer.md lists it. Two runs look the same
to him if their entries have equal observations, one after the other. So the length of the trace and the
kind of each call are compared as well.

Four things are left out on purpose, and docs/login-observer.md calls them trusted:

* the **messages**. The observer sees how many there were.
* the **validated events** (`Windows.Output.events`). No loop reads them (`docs/probes/login-observer.lean`).
* the machine itself, except for the accessibility trees, the request in the clipboard slot and whether
  another turn follows.
* the **content of a request that he could not see at all**. `Request.other` keeps its class. In a run of
  the sign-in program with its profile there is no such request (`login_channels`).

No running code uses this module.
-/

namespace LeanGtk

open Windows WindowRoster

namespace LoginObserver

/-- What a request shows. Functions and the values of the program are left out, and so is the content of
the classes that the sign-in program must not have. Those appear as `other`. -/
inductive Request where
  | scheduled (due : Instant)
  | focus (id : NodeId)
  | scrollTo (request : ScrollMotion.Request)
  | fieldPaste (ticket : Nat)
  | closeWindow
  | quit
  | denied (reason : Error)
  | other (kind : Capability)
  deriving DecidableEq

/-- What this request shows. -/
def Request.of {μ ε : Type} : Commands.Request μ ε → Request
  | .scheduled due => .scheduled due
  | .focus id => .focus id
  | .scrollTo r => .scrollTo r
  | .fieldPaste ticket => .fieldPaste ticket
  | .closeWindow => .closeWindow
  | .quit => .quit
  | .denied reason => .denied reason
  | .app _ _ => .other .appEffect
  | .task _ _ => .other .task
  | .privileged _ op => .other (Capability.privileged op)
  | .clipboardRead _ => .other .clipboardRead
  | .announce _ => .other .announcement

/-- The kind of a call, and for a refused one the reason. -/
inductive Call where
  | start
  | step
  | resume
  | host
  | rejected (reason : Option Error)
  deriving DecidableEq

/-- The kind of this stage. A drop that nobody takes has no reason. -/
def Call.of {μ ε ρ : Type} {lim : Limits} : History.Stage μ ε ρ lim → Call
  | .start _ => .start
  | .step _ _ => .step
  | .resume _ => .resume
  | .host _ => .host
  | .rejected (.input _ e) | .rejected (.clipboard _ _ e) | .rejected (.paste _ _ e) => .rejected (some e)
  | .rejected (.drop _ _) => .rejected none

/-- A picture for a window: the changed rectangles with their pixels, and what the window system is told. -/
structure Picture where
  owner : Owner
  title : String
  options : WindowOptions
  present : List (IRect × PixelFormat × ByteArray)
  focus : Option NodeId
  deriving DecidableEq

/-- The whole of a frame. -/
def Picture.of (f : Windows.Frame) : Picture :=
  ⟨f.owner,f.title,f.options,f.present.toList.map fun p => (p.rect,p.format,p.bytes),f.focus⟩

end LoginObserver

/-- What one entry of a history shows. -/
structure LoginObserver where
  /-- What the host called, and why it was refused. -/
  call : LoginObserver.Call
  /-- The number of messages that the program took. -/
  processed : Nat
  /-- Pictures, titles, options and focus. -/
  frames : List LoginObserver.Picture
  /-- The accessibility tree of every open window, with the policy that is configured. -/
  trees : List (Owner × Option A11y.Tree)
  /-- Every decision about a request, in order. -/
  records : List (Owner × LoginObserver.Request)
  /-- The request that waits for the clipboard. -/
  slot : Option (Owner × LoginObserver.Request)
  /-- Tasks that are no longer wanted. -/
  cancelled : List (Owner × TaskId)
  /-- Windows that open. -/
  added : List Owner
  /-- Windows that close. -/
  removed : List Owner
  /-- New shapes of the pointer. -/
  pointers : List (Owner × PointerShape)
  /-- All errors, in full. -/
  errors : List Error
  /-- Those that are refusals. -/
  refused : List Error
  /-- When the program wants its next turn. -/
  plan : Scheduler.Plan
  /-- The status with which the program ends. -/
  exit : Option UInt32
  /-- Another turn follows at once. -/
  busy : Bool
  deriving DecidableEq

namespace LoginObserver

variable {σ μ ε ρ : Type} {lim : Limits}

/-- The requests of a list, each with its window. -/
def requests (xs : List (Owner × Commands.Receipt μ ε)) : List (Owner × Request) :=
  xs.map fun x => (x.1,.of x.2.request)

/-- What this output of a turn shows, with the call and the machine after it. -/
def look (call : Call) (out : Windows.Output μ ε) (m : Machine σ μ ε ρ lim) : LoginObserver where
  call
  processed := out.processed.length
  frames := out.frames.toList.map Picture.of
  trees := m.state.roster.owners.map fun o => (o,m.state.windows[o]?.bind (·.accessibility))
  records := requests out.records.toList
  slot := (requests m.clipboard.toList).head?
  cancelled := out.cancelTasks.toList
  added := out.added
  removed := out.removed
  pointers := out.pointers
  errors := out.errors.toList
  refused := out.refused.toList
  plan := out.plan
  exit := out.exit
  busy := m.busy

/-- What this entry shows. A call without a turn has no output, but it can change the machine. -/
def observe (e : History.Entry σ μ ε ρ lim) : LoginObserver :=
  look (.of e.stage) (e.report?.getD {}) e.result

/-- The errors that are no refusals. A native driver ends with the first one. -/
def failures (o : LoginObserver) : List Error :=
  Commands.failures o.errors
    ((o.records.filterMap fun x => match x.2 with | .denied e => some e | _ => none) ++ o.refused)

/-- The observer sees with which error a driver ends. -/
theorem look_failures (call : Call) (out : Windows.Output μ ε) (m : Machine σ μ ε ρ lim) :
    (look call out m).failures = out.failures := by
  have denied (xs : List (Owner × Commands.Receipt μ ε)) :
      ((requests xs).filterMap fun x => match x.2 with | .denied e => some e | _ => none) =
        Commands.denials (xs.map Prod.snd) := by
    simp only [requests,Commands.denials,List.filterMap_map]
    congr 1
    funext x
    obtain ⟨o,c,r⟩ := x
    cases r <;> rfl
  simp only [failures,look,denied]
  rfl

end LoginObserver
end LeanGtk
