import LeanGtk.Backend.Mac.Loop

/-! # Files dropped on a macOS window or opened with the app (Plan.md §4.10 B-1, B-6, §4.11 C-4)

The names of the files come from the shim, which is not trusted. These statements say what the
program can get from them, and that the pointer tells the truth about a drop. The last five are about
the loop. What AppKit and the shim do with an answer, and which place and names they report, is trusted.
-/

namespace LeanGtk.Spec
open Mac

/-- PRIMARY SPEC
C-4. The program gets exactly the files that the reply of the shim lists, in the same order, or
nothing at all. The reply has the header for the serial that was asked for, the rest is UTF-8 text,
and each line of it is the URL of a local file whose path is the path of the file at the same
position. No line is passed over, not even an empty one or a comment. -/
def mac_files_exact : Prop :=
  ∀ (lim : Limits) (serial : UInt32) (b : ByteArray) (p : FileDrop.Payload lim),
    Files.receive lim serial b = .ok p →
    b.extract 0 32 = Files.header serial 2 (b.size - 32).toUInt32 ∧
    ∃ text, String.fromUTF8? (b.extract 32 b.size) = some text ∧
      p.files.toList.map (some ·.path) = (Files.lines text).map FileDrop.path?

/-- SECONDARY SPEC
C-4. The lines of a text are what one expects: names without a line feed, written one after the
other with a line feed after each, come back unchanged and in order. -/
def mac_files_lines : Prop :=
  ∀ names : List String, (∀ n ∈ names, '\n' ∉ n.toList) →
    Files.lines (.ofList (names.flatMap fun n => n.toList ++ ['\n'])) = names

/-- PRIMARY SPEC
C-4. A reply that is accepted for one serial is refused for every other one, so the names of one
drop cannot be taken for those of another. -/
def mac_files_serial : Prop :=
  ∀ (lim : Limits) (asked other : UInt32) (b : ByteArray) (p : FileDrop.Payload lim),
    Files.receive lim asked b = .ok p → other ≠ asked →
    ∀ q, Files.receive lim other b ≠ .ok q

/-- PRIMARY SPEC
C-4. The message for files dropped on the window comes from the handler of the view that is in front
at the place of the drop, and only if this view takes files. It carries that place and exactly the
decoded files. -/
def mac_files_target : Prop :=
  ∀ (σ μ ε ρ : Type) (lim : Limits) (s : Mac.Backend.State σ μ ε ρ lim) (place : Point)
    (p : FileDrop.Payload lim) (msg : μ), Files.message s place p = some msg →
    ∃ targets owner handler,
      Route.fileTargets (Host.routing s.runtime.cfg.host s.runtime.subscriptions)
        s.runtime.host.route = some targets ∧
      DragDrop.front targets.tree place = some owner ∧ targets.accepts owner .files = true ∧
      targets.handler owner = some handler ∧ msg = handler ⟨owner.id, place, p.files⟩

/-- PRIMARY SPEC
C-4. The answer for the pointer and the drop agree. In the same state and at the same place, the
answer is yes exactly if dropped files give a message, whatever the files are. When the files leave
the window the answer is no. -/
def mac_files_answer : Prop :=
  ∀ (σ μ ε ρ : Type) (lim : Limits) (s : Mac.Backend.State σ μ ε ρ lim),
    (∀ (place : Point) (p : FileDrop.Payload lim),
      Files.answer s (.over place) = some (Files.message s place p).isSome) ∧
    Files.answer s .left = some false

/-- PRIMARY SPEC
C-4. Files opened with the app give one message each, in the order of the list, made by the handler
of the program. They fit in the event queue together with the messages that wait there. A program
without a handler gets nothing. -/
def mac_files_opened : Prop :=
  ∀ (μ : Type) (lim : Limits) (handler : Option (FileDrop.Grant → μ)) (waiting : Nat)
    (p : FileDrop.Payload lim) (msgs : List μ), Files.opened lim handler waiting p = .ok msgs →
    ∃ receive, handler = some receive ∧ msgs = p.files.toList.map receive ∧
      waiting + msgs.length ≤ lim.eventQueue

/-- PRIMARY SPEC
B-1, B-6. The records about files that are accepted are exactly the 128-byte records of the valid
notices. So the serial is not 0, the place is at most `Limits.side` pixels from the corner in each
direction, the kind is a known one, and every field and byte that a notice does not use is zero. -/
def mac_files_notice : Prop :=
  ∀ (lim : Limits) (b : ByteArray) (n : Files.Notice),
    (Files.notice? lim b = .ok (some n) ↔ b = n.record ∧ n.Valid lim) ∧ n.record.size = 128

/-- PRIMARY SPEC
B-1, B-6. Whatever the shim answers, an accepted reply is within the limit for replies and its text
within the limit for the clipboard, also if the program chose larger limits than the default ones.
It gives at least one file and at most `Limits.children`, their paths together are within the limit
for the clipboard, and each path is absolute and has none of the forbidden parts and characters. -/
def mac_files_bounded : Prop :=
  ∀ (lim : Limits) (serial : UInt32) (b : ByteArray) (p : FileDrop.Payload lim),
    Files.receive lim serial b = .ok p →
    b.size ≤ min lim.displayReply Limits.default.displayReply ∧
    b.size - 32 ≤ min lim.clipboard Limits.default.clipboard ∧
    0 < p.files.size ∧ p.files.size ≤ lim.children ∧
    (p.files.toList.map (·.path.utf8ByteSize)).sum ≤ lim.clipboard ∧
    ∀ g ∈ p.files, FileDrop.validPath g.path = true

/-- PRIMARY SPEC
C-4, B-6. The loop asks for the names of a drop only when this drop was reported and the frame of the
program is shown, and it asks for its number. Whatever the reply is, the drop is then done, so a report
gives at most one delivery. A reply that is refused, or a host that has no names to give, is counted and
the loop goes on with the same program. If the names are good and the view at the place of the report takes
files, the program afterwards is the one that got the message of this view, once. If no view there takes
files, nothing changes. -/
def mac_drop_followed : Prop :=
  ∀ (σ μ ε ρ τ : Type) (lim : Limits) (s : Mac.Loop.State σ μ ε ρ τ lim) (t : Instant)
    (serial cap : UInt32) (resume : Option ByteArray → Result (Mac.Loop.State σ μ ε ρ τ lim)),
    s.plan t = .ok (.files serial cap resume) →
    ∃ place b, s.notice = some (.dropped serial place) ∧ s.program = some b ∧ s.owed = none ∧
      cap = Files.budget lim ∧ (∀ reply n, resume reply = .ok n → n.notice = none) ∧
      (∀ reply, (∀ bytes p, reply = some bytes → Files.receive lim serial bytes ≠ .ok p) →
        ∃ n, resume reply = .ok n ∧ n.program = some b ∧ n.stats.refused = s.stats.refused + 1) ∧
      ∀ bytes p, Files.receive lim serial bytes = .ok p →
        (Files.message b place p = none →
          ∃ n, resume (some bytes) = .ok n ∧ n.program = some b ∧ n.stats = s.stats) ∧
        ∀ msg, Files.message b place p = some msg → ∀ n, resume (some bytes) = .ok n →
          ∃ out, b.deliver msg = .ok out ∧ n.program = some out.1

/-- PRIMARY SPEC
C-4. What the loop tells the shim for the pointer is the answer of the program whose frame is shown, for
the record that was reported last: yes exactly if the window is not closing and the view at that place
takes files. Each record is answered once, and an answer that the host cannot give does not end the run. -/
def mac_drag_answered : Prop :=
  ∀ (σ μ ε ρ τ : Type) (lim : Limits) (s : Mac.Loop.State σ μ ε ρ τ lim) (t : Instant) (takes : Bool)
    (resume : Bool → Result (Mac.Loop.State σ μ ε ρ τ lim)),
    s.plan t = .ok (.dragAnswer takes resume) →
    ∃ n b, s.notice = some n ∧ s.program = some b ∧ s.owed = none ∧
      takes = (!b.runtime.closed && !b.runtime.closing && Files.answer b n == some true) ∧
      ∀ told, ∃ next, resume told = .ok next ∧ next.notice = none

/-- PRIMARY SPEC
B-6. The loop never fails on a record about files. A good one is noted. A bad one is counted, with its
reason, and changes neither the program nor what was noted. Any other record is left to its own decoder. -/
def mac_files_noted : Prop :=
  ∀ (σ μ ε ρ τ : Type) (lim : Limits) (s : Mac.Loop.State σ μ ε ρ τ lim) (record : ByteArray),
    match Files.notice? lim record with
    | .ok none => s.note record = none
    | .ok (some n) => ∃ next, s.note record = some next ∧ next.notice = some n ∧
        next.program = s.program ∧ next.stats = s.stats
    | .error e => ∃ next, s.note record = some next ∧ next.notice = s.notice ∧
        next.program = s.program ∧ next.stats = s.stats.refuse [e]

/-- PRIMARY SPEC
C-4, B-6. The loop asks for the names of files opened with the app only when such files were reported, for
their number, and when the frame of the program is shown and its window is not closing. Whatever the reply
is, the loop goes on with the same program, and the report is done, so it counts once. Either every file has
its message, made by the handler of the program, behind the messages that wait already, in the order of the
list. Or no message is added and one refusal is counted. This happens only if the reply is refused, the
program has no handler, or the queue has no room for all the files. -/
def mac_opened_followed : Prop :=
  ∀ (σ μ ε ρ τ : Type) (lim : Limits) (s : Mac.Loop.State σ μ ε ρ τ lim) (t : Instant)
    (serial cap : UInt32) (resume : Option ByteArray → Result (Mac.Loop.State σ μ ε ρ τ lim)),
    s.plan t = .ok (.opened serial cap resume) →
    ∃ b, s.notice = some (.opened serial) ∧ s.program = some b ∧ s.owed = none ∧
      (b.runtime.closed || b.runtime.closing) = false ∧ cap = Files.budget lim ∧
      ∀ reply, ∃ n, resume reply = .ok n ∧ n.notice = none ∧ n.program = some b ∧
        ((∃ bytes p receive, reply = some bytes ∧ Files.receive lim serial bytes = .ok p ∧
            b.services.opened = some receive ∧ n.queued = s.queued ++ p.files.toList.map receive ∧
            n.queued.length ≤ lim.eventQueue ∧ n.stats = s.stats) ∨
          (n.queued = s.queued ∧ n.stats.refused = s.stats.refused + 1 ∧
            ∀ bytes p receive, reply = some bytes → Files.receive lim serial bytes = .ok p →
              b.services.opened = some receive →
              min lim.eventQueue Limits.default.eventQueue < s.queued.length + p.files.size))

/-- PRIMARY SPEC
C-4. The messages that wait, among them those for opened files, reach the program in order and each once.
Whatever the host answers, one turn of the loop does one of three things to them. It puts some behind them.
Or it gives the first one to the program and takes it off in the same step. Or it drops them, but only when
the window closes or the program quits. -/
def mac_messages_kept : Prop :=
  ∀ (σ μ ε ρ τ : Type) (lim : Limits) (s : Mac.Loop.State σ μ ε ρ τ lim) (t : Instant)
    (act : Mac.Loop.Action μ ε ρ τ (Result (Mac.Loop.State σ μ ε ρ τ lim))), s.plan t = .ok act →
    act.Every fun r => ∀ n, r = .ok n →
      (∃ more, n.queued = s.queued ++ more) ∨
      (∃ msg rest b out, s.queued = msg :: rest ∧ n.queued = rest ∧ s.program = some b ∧
        b.deliver msg = .ok out ∧ n.program = some out.1) ∨
      (s.ending = true ∧ n.queued = [])

end LeanGtk.Spec
