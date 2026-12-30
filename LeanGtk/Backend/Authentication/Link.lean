import LeanGtk.Backend.Authentication.Polkit

/-! # The adapter for polkit on a bus connection (Plan.md §4.10 B-1, B-3; docs/authentication.md)

`Polkit` decides, `DBus.Pump` reads and writes. Every byte of the bus goes through the bounded decoder of
the pump before `Polkit` sees a message. An error of the connection ends the connection and the open request, never
the program. This file is pure: a driver moves the bytes and tells the time. -/

namespace LeanGtk.Authentication
open DBus

namespace Link
variable {lim : Limits}

/-- The pump as a pipe: messages of the bus come out, commands go in, and the serials that these were given are
the model. -/
abbrev Wire (lim : Limits) := Pump.State (List (UInt32 × UInt32)) (Array Pump.Command) Session.Event lim

/-- How the pump is used. -/
def pipe (address : Address) : Pump.Config (List (UInt32 × UInt32)) (Array Pump.Command) Session.Event where
  address
  initial := []
  startup _ me := .ok ⟨[],#[],#[.registered me]⟩
  receive _ e := .ok ⟨[],#[],#[e]⟩
  application _ commands := .ok ⟨[],commands,#[]⟩
  issued given tag serial := given ++ [(tag,serial)]

/-- The adapter and its connection, if there is one. -/
structure State (lim : Limits) where
  private mk ::
  adapter : Polkit.State lim
  wire : Option (Wire lim)

/-- No connection yet. -/
def State.initial : State lim := ⟨.initial,none⟩

/-- What a driver tells. -/
inductive Input where
  /-- A connection to this address is open, for this user. -/
  | opened (address : Address) (user : UInt32)
  /-- What the socket did, or `Pump.Input.pump`. -/
  | bytes (input : Pump.Input (Array Pump.Command))
  /-- The connection failed or stalled. -/
  | broken
  | adapter (input : Polkit.Input)

/-- Several steps of the adapter, with everything that the application is told. The bus decides how many. -/
def steps (cfg : Config) (p : Polkit.Place) (s : Polkit.State lim) (inputs : List Polkit.Input) :
    Polkit.State lim × List Report :=
  inputs.foldl (fun (s,reports) i =>
    let (next,out) := s.step cfg p i
    (next,reports ++ Polkit.Moment.reports ⟨s,p,i,out⟩)) (s,[])

private def lose (cfg : Config) (p : Polkit.Place) (s : State lim) : State lim × List Report :=
  let (adapter,told) := steps cfg p s.adapter [.lost]
  (⟨adapter,none⟩,told)

/-- Give the waiting commands to the pump when it can take them, and tell the adapter their serials. -/
def flush (cfg : Config) (p : Polkit.Place) (s : State lim) : State lim × List Report :=
  match s.wire with
  | none => (s,[])
  | some w =>
    if w.canSubmit && !s.adapter.queue.isEmpty then
      match Pump.step w (.application s.adapter.queue.toArray) with
      | .error _ => lose cfg p s
      | .ok out =>
        let (adapter,told) := steps cfg p s.adapter.flushed (out.state.model.map fun x => .issued x.1 x.2)
        (⟨adapter,some out.state⟩,told)
    else (s,[])

/-- The part of a step before the commands are written. -/
def receive (cfg : Config) (p : Polkit.Place) (s : State lim) : Input → State lim × List Report
  | .opened address user => match s.wire,Pump.start lim (pipe address) user with
    | none,.ok w => ({s with wire := some w},[])
    | _,_ => (s,[])
  | .broken => lose cfg p s
  | .adapter i =>
    let (adapter,told) := steps cfg p s.adapter [i]
    ({s with adapter},told)
  | .bytes i => match s.wire with
    | none => (s,[])
    | some w => match Pump.step w i with
      | .error _ => lose cfg p s
      | .ok out =>
        let (adapter,told) := steps cfg p s.adapter (out.messages.toList.map .event)
        if out.state.closed then
          let (s,more) := lose cfg p ⟨adapter,none⟩
          (s,told ++ more)
        else (⟨adapter,some out.state⟩,told)

/-- One step. The notices are for the application, the oldest first. -/
def State.step (cfg : Config) (p : Polkit.Place) (s : State lim) (i : Input) : State lim × List Report :=
  let (s,told) := receive cfg p s i
  let (s,more) := flush cfg p s
  (s,told ++ more)

/-- A session on a connection, with everything that the application was told. The bytes are arbitrary. -/
inductive Run (cfg : Config) : List Report → State lim → Prop where
  | start : Run cfg [] .initial
  | turn {told s} (before : Run cfg told s) (p : Polkit.Place) (i : Input) :
      Run cfg (told ++ (s.step cfg p i).2) (s.step cfg p i).1

/-- All that the adapter told. -/
def told (log : List (Polkit.Moment lim)) : List Notice := log.flatMap (·.output.told)

/-- The same with the reasons for the host. -/
def reported (log : List (Polkit.Moment lim)) : List Report := log.flatMap (·.reports)

theorem reported_told (log : List (Polkit.Moment lim)) : (reported log).map (·.notice) = told log := by
  simp [reported,told,List.map_flatMap,Polkit.Moment.reports_told]

private def Backed (cfg : Config) (notices : List Report) (s : Polkit.State lim) : Prop :=
  ∃ log, Polkit.Run cfg log s ∧ notices = reported log

private theorem steps_backed {cfg : Config} (p : Polkit.Place) (inputs : List Polkit.Input) :
    ∀ {notices} {s : Polkit.State lim}, Backed cfg notices s →
      Backed cfg (notices ++ (steps cfg p s inputs).2) (steps cfg p s inputs).1 := by
  intro notices s h
  suffices ∀ (s : Polkit.State lim) more, Backed cfg (notices ++ more) s →
      let r := inputs.foldl (fun (s,reports) i =>
        let (next,out) := s.step cfg p i
        (next,reports ++ Polkit.Moment.reports ⟨s,p,i,out⟩)) (s,more)
      Backed cfg (notices ++ r.2) r.1 from this s [] (by simpa using h)
  induction inputs with
  | nil => intro s more h; exact h
  | cons i rest ih =>
    rintro s more ⟨log,run,eq⟩
    exact ih _ _ ⟨_,run.turn p i,by simp [reported,← List.append_assoc,eq]; rfl⟩

private theorem lose_backed {cfg : Config} (p : Polkit.Place) {notices} {s : State lim}
    (h : Backed cfg notices s.adapter) :
    Backed cfg (notices ++ (lose cfg p s).2) (lose cfg p s).1.adapter := steps_backed p [.lost] h

private theorem receive_backed {cfg : Config} (p : Polkit.Place) (i : Input) {notices} {s : State lim}
    (h : Backed cfg notices s.adapter) :
    Backed cfg (notices ++ (receive cfg p s i).2) (receive cfg p s i).1.adapter := by
  have same : Backed cfg (notices ++ []) s.adapter := by simpa using h
  cases i with
  | opened address user => simp only [receive]; split <;> exact same
  | broken => exact lose_backed p h
  | adapter i => exact steps_backed p [i] h
  | bytes i =>
    simp only [receive]
    split
    · exact same
    split
    · exact lose_backed p h
    · rename_i out _
      have next := steps_backed p (out.messages.toList.map .event) h
      split
      · have := lose_backed (s := ⟨_,none⟩) p next
        simpa [List.append_assoc] using this
      · exact next

private theorem flush_backed {cfg : Config} (p : Polkit.Place) {notices} {s : State lim}
    (h : Backed cfg notices s.adapter) :
    Backed cfg (notices ++ (flush cfg p s).2) (flush cfg p s).1.adapter := by
  have same : Backed cfg (notices ++ []) s.adapter := by simpa using h
  unfold flush
  split
  · exact same
  split
  · split
    · exact lose_backed p h
    · obtain ⟨log,run,eq⟩ := h
      exact steps_backed p _ ⟨log,run.flush,eq⟩
  · exact same

/-- Whatever the bus sends, the application is told what a session of the adapter tells. So its evidence and the
guarantees of the protocol hold for a driver that uses `State.step`. -/
theorem Run.adapter {cfg : Config} {notices : List Report} {s : State lim} (run : Run cfg notices s) :
    ∃ log, Polkit.Run cfg log s.adapter ∧ notices = reported log := by
  induction run with
  | start => exact ⟨[],.start,rfl⟩
  | turn _ p i ih =>
    have := flush_backed p (receive_backed p i ih)
    simpa [State.step,List.append_assoc,Backed] using this

end Link
end LeanGtk.Authentication
