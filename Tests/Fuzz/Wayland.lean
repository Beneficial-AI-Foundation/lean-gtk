import Tests.Fuzz.Wayland.Session

/-!
# The fuzz target `wayland` (Plan.md §4.10 B-1 to B-9, §9)

`lake exe fuzz wayland [cases [seed [start]]]`. Three kinds of cases take turns, so that a case is
still a function of the seed and its number only:

* `Tests/Fuzz/Wayland/Wire.lean`: streams of messages for `Arguments.scan`;
* `Tests/Fuzz/Wayland/Keymap.lean`: keymap files for `XkbKeymap.decode`, and all their keys;
* `Tests/Fuzz/Wayland/Session.lean`: whole conversations with a program on `Backend.step`, with the
  clipboard in `Tests/Fuzz/Wayland/Clipboard.lean`.

Every second reader and the model are in those files. They call no decoder of the library.
-/

namespace Tests.Fuzz.Wayland

/-- The results of the three kinds of cases. -/
structure Stats where
  /-- Streams of messages. -/
  wire : Wire.Stats := {}
  /-- Keymaps. -/
  keymaps : Keymap.Stats := {}
  /-- Conversations. -/
  sessions : Session.Stats := {}
  deriving Repr

/-- Every outcome of every kind was reached. -/
def Stats.covered (s : Stats) (count : Nat) : Bool :=
  s.wire.cases + s.keymaps.cases + s.sessions.cases == count && s.wire.covered s.wire.cases &&
    s.keymaps.covered s.keymaps.cases && s.sessions.covered s.sessions.cases

/-- One case, a function of the seed and its number only. A failure comes reduced. -/
def trial (from_ : Session.Prepared) (seed index : Nat) (stats : Stats) : Except String Stats := do
  match index % 3 with
  | 0 =>
    let wire ← Common.trial Wire.gen Wire.Case.bytes Wire.Case.shrink Wire.Case.check {}
      seed index stats.wire
    return { stats with wire }
  | 1 =>
    let keymaps ← Common.trial Keymap.gen Keymap.Case.bytes Keymap.Case.shrink Keymap.Case.check {}
      seed index stats.keymaps
    return { stats with keymaps }
  | _ =>
    let sessions ← Common.trial Session.gen (Session.Case.bytes from_) Session.Case.shrink
      (Session.Case.check from_) {} seed index stats.sessions
    return { stats with sessions }

end Tests.Fuzz.Wayland
