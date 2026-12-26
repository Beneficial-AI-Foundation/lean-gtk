import LeanGtk.Backend.Mac.Files

/-! # Files dropped on a macOS window or opened with the app (Plan.md §4.10 B-1, B-6, §4.11 C-4)

The names of the files come from the shim, which is not trusted. These statements say what the
program can get from them, and that the pointer tells the truth about a drop.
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

end LeanGtk.Spec
