import LeanGtk.Backend.X11.Segments

/-! # What the X11 connection keeps (Plan.md §4.1 S-7, review/PLAN.md §7b)

Beside its queues (`Stability/DisplayBounds`) the connection keeps tables that the server, other programs or
the input method filled: the keys, the monitors, contents of transfers, windows that take files and cursors.

Some parts need no statement, since their types have a fixed size: the settings (three optional Booleans and
one number), the watch on their owner, the size hints of a window (72 bytes) and one drag with its last
position. The reply to the setup and the icons come once, at the start. A title is the text of the declared
window, not a copy. -/

namespace LeanGtk.Spec
open X11 X11.Multi

/-- PRIMARY SPEC
S-7. After every finite run of the X11 loop, from every start, while the connection lives: the key table has at
most `displayReply` bytes, counted as on the wire, the answers from which the next one is made at most twice as
many, and the monitors at most `displayReply`. All windows use the one key table of the connection. At most
`eventQueue` keys of windows are remembered against a second opening. -/
def x11_tables_bounded : Prop :=
  ∀ (σ μ ε ρ : Type) (lim : Limits) (s t : State σ μ ε ρ lim) reports,
    Kept.Opened s → Turns s reports t → t.halted = false → ∀ wire, t.session = some wire →
      wire.keyBytes ≤ lim.displayReply ∧ wire.answerBytes ≤ 2*lim.displayReply ∧
      wire.monitorBytes ≤ lim.displayReply ∧ wire.OneTable ∧ wire.remembered ≤ lim.eventQueue

/-- The contents of transfers in a session: texts that this program offers, asks for or has received, what it
writes for other programs, and the names of dropped files. -/
def x11Contents {lim : Limits} (wire : MultiSession.State lim) : List ByteArray :=
  wire.selections.contents ++ wire.client.peers.contents ++ wire.drops.contents

/-- PRIMARY SPEC
S-7. In every state of a session there are at most eight byte strings with contents of transfers, each of
at most `clipboard` bytes. A second request of another program while one is served gets a refusal and no copy.
Some of the eight may be the same object, so this counts each of them more than once and never too little. -/
def x11_contents_bounded : Prop :=
  ∀ (lim : Limits) (wire : MultiSession.State lim),
    (x11Contents wire).length ≤ 8 ∧ (∀ b ∈ x11Contents wire, b.size ≤ lim.clipboard) ∧
    ((x11Contents wire).map (·.size)).sum ≤ 8*lim.clipboard

/-- PRIMARY SPEC
S-7. In every state of a session at most `eventQueue` windows ask for dropped files, and the marks for that on
the server are at most as many. At most `eventQueue` windows can receive a drag. -/
def x11_drop_windows_bounded : Prop :=
  ∀ (lim : Limits) (wire : MultiSession.State lim),
    wire.drops.advertised ≤ 2*lim.eventQueue ∧ wire.client.xdnd.targets ≤ lim.eventQueue

/-- PRIMARY SPEC
S-7. After every finite run of the X11 loop, from every start, the connection has at most one cursor for each of
the thirteen shapes, and remembers the shape of at most `children` windows. -/
def x11_cursors_bounded : Prop :=
  ∀ (σ μ ε ρ : Type) (lim : Limits) (s t : State σ μ ε ρ lim) reports,
    Kept.Opened s → Turns s reports t →
    (t.pointer.cursors.map (·.1)).Nodup ∧ t.pointer.cursors.length ≤ 13 ∧
    t.pointer.views.length ≤ lim.children

/-- PRIMARY SPEC
S-7. Whatever the input method sends, and also when it is slow or gone, at most `eventQueue` keys wait for its
decision and at most twice `eventQueue` texts and decisions wait for the windows. -/
def x11_input_method_bounded : Prop :=
  ∀ (σ μ ε ρ : Type) (lim : Limits) (s : State σ μ ε ρ lim) ime, s.inputMethod? = some ime →
    ime.undecided ≤ lim.eventQueue ∧ ime.undelivered ≤ 2*lim.eventQueue

end LeanGtk.Spec
