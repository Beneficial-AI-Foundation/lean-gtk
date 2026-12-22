import LeanGtk.App.Cmd
import LeanGtk.Audio.Request

/-!
# Sound in an application (Plan.md §5.10, §4.11 C-2, §4.15 M-9)

An app asks for sound with values of `Audio.Request`, carried in its own effect type by one
constructor, `| audio (r : Audio.Request)`. This module has the small pure pieces around it:

* `Player` names one stream: the constructor, the id, the format and the buffering. Its
  functions are the commands about that stream, for `Program.init` and `Program.update`.
* `reply` is a `Program.onEffect` that turns each `Status` into a message, and
  `Status.failure?` reads the reason of a failure.
* `route` interprets effects: sound requests by one handler, all others by the app's own.
  It works in any monad and does nothing by itself. In a native program the sound handler is
  `Driver.Audio.Session.handle`; `silent` is the handler of a program without sound.
* `requests` lists the sound requests among commands, for tests with `LeanGtk.Test.Audio`.

Nothing here hides an effect. Every command of a `Player` is `Cmd.app` of the app's own
constructor (`Player.command_is_app`), so an app can still prove which effects it emits (C-2).
-/

namespace LeanGtk.Audio

/-- One sound stream as an app sees it: how its requests become effects of the app, its id,
its format and its buffering. -/
structure Player (ε : Type) where
  /-- The constructor of the app's effect type that carries sound requests. -/
  effect : Request → ε
  /-- The stream. Two players of one app need different ids. -/
  id : StreamId := 0
  /-- The format of the bytes given to `write`. -/
  spec : Spec := {}
  /-- Latency target, cap of the queue and overflow policy. -/
  cfg : StreamConfig := {}

namespace Player

variable {μ ε : Type}

/-- Open the stream. Answered with a `Status`. -/
def start (p : Player ε) : Cmd μ ε := .app (p.effect (.start p.id p.spec p.cfg))

/-- Queue interleaved bytes: a whole number of frames in the format `p.spec`. -/
def write (p : Player ε) (pcm : ByteArray) : Cmd μ ε := .app (p.effect (.write p.id pcm))

/-- Hold the stream, or let it go on with `false`. What is queued stays queued. -/
def pause (p : Player ε) (paused : Bool := true) : Cmd μ ε :=
  .app (p.effect (.pause p.id paused))

/-- Let a held stream go on. -/
def resume (p : Player ε) : Cmd μ ε := p.pause false

/-- Drop what is queued, for example when a game is reset. -/
def flush (p : Player ε) : Cmd μ ε := .app (p.effect (.flush p.id))

/-- Set the gain in units of 1/65536: 65536 is unity and 0 is silence. -/
def gain (p : Player ε) (q16 : Nat) : Cmd μ ε := .app (p.effect (.gain p.id q16))

/-- Set the volume in percent of the original sound, at most 100. -/
def volume (p : Player ε) (percent : Nat) : Cmd μ ε := p.gain (min percent 100 * 65536 / 100)

/-- Ask for the `Status`. -/
def query (p : Player ε) : Cmd μ ε := .app (p.effect (.query p.id))

/-- End the stream: after what is queued has been played, or at once with `false`. Answered
with a `Status`. -/
def stop (p : Player ε) (drain : Bool := true) : Cmd μ ε := .app (p.effect (.stop p.id drain))

/-- Every command of a player is an effect of the app that carries one request about the
player's own stream (C-2). -/
theorem command_is_app (p : Player ε) (pcm : ByteArray) (paused drain : Bool) (n : Nat) :
    ∀ c ∈ ([p.start, p.write pcm, p.pause paused, p.resume, p.flush, p.gain n, p.volume n,
        p.query, p.stop drain] : List (Cmd μ ε)),
      ∃ r : Request, r.id = p.id ∧ c = .app (p.effect r) := by
  intro c hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with h | h | h | h | h | h | h | h | h <;> subst h <;> exact ⟨_, rfl, rfl⟩

end Player

/-- A `Program.onEffect` for a program whose only answers are those of the sound session:
each `Status` becomes a message. -/
def reply {μ : Type} (message : Status → μ) : EffectId → Status → Option μ :=
  fun _ status => some (message status)

/-- Why the stream failed, if it did. A failed stream goes on in silence, so an app may show
the reason and need do nothing else. -/
def Status.failure? (s : Status) : Option String :=
  match s.state with
  | .failed reason => some reason
  | _ => none

/-- An effect handler made of two: `sound` gets the requests that `request?` finds, and `app`
gets every other effect. `answer` puts a `Status` into the app's type of answers. -/
def route {m : Type → Type} [Functor m] {ε ρ : Type} (request? : ε → Option Request)
    (answer : Status → ρ) (sound : Request → m (Option Status)) (app : ε → m (Option ρ))
    (effect : ε) : m (Option ρ) :=
  match request? effect with
  | some r => Option.map answer <$> sound r
  | none => app effect

/-- The sound handler of a program without sound. Every request is acknowledged and none is
answered. It needs no sound session, so none is opened (C-0). -/
def silent {m : Type → Type} [Pure m] : Request → m (Option Status) := fun _ => pure none

/-- The sound requests among commands, in order. -/
def requests {μ ε : Type} (request? : ε → Option Request) (cmds : List (Cmd μ ε)) :
    List Request :=
  cmds.filterMap fun
    | .app e => request? e
    | _ => none

end LeanGtk.Audio
