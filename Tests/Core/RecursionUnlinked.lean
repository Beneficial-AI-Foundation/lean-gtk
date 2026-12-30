import LeanGtk.Dev.Preview
import LeanGtk.Dev.Stateful
import LeanGtk.Dev.StorableDerive
import LeanGtk.Dev.ViewMacros
import LeanGtk.Driver.App
import LeanGtk.Driver.Assets
import LeanGtk.Driver.Audio
import LeanGtk.Driver.AudioSession
import LeanGtk.Driver.DeviceAudio
import LeanGtk.Driver.Authentication
import LeanGtk.Driver.Display
import LeanGtk.Driver.Fonts
import LeanGtk.Driver.Late
import LeanGtk.Driver.Mac
import LeanGtk.Driver.MacAudio
import LeanGtk.Driver.Posix
import LeanGtk.Driver.Run
import LeanGtk.Driver.Shm
import LeanGtk.Driver.Wayland
import LeanGtk.Driver.Win
import LeanGtk.Driver.WinAudio
import LeanGtk.Driver.Worker
import LeanGtk.Driver.WriteHistory
import Tests.Kit.DeepCalls
import Tests.Kit.DeepControl

/-! # Loops of the drivers (Plan.md §4.1 S-4, S-6, review/PLAN.md §7c, 7c.rec.app)

The lists of `Tests/Core/Recursion.lean` for the modules that the test program does not link: the drivers of all
systems and the tools for a developer. No program and no suite imports this file, because the C code of the macOS driver
exists only there. `lake build Tests` checks it. The suite `core.recursion` reads the imports above and fails if a
new module below `LeanGtk/` is neither here nor in its own lists. So each module has a line of its own. -/

namespace Tests.Core.RecursionUnlinked

-- `Driver.Audio.serve` calls itself for the time of a connection. A session is told to connect at most twice in its life
-- (`pulse_loop_connects`), so there are at most three levels. `DeviceAudio.step` runs `Audio.Mac.run`, at most
-- three levels of replies (`sound_reply_rounds_suffice`). `Posix.withAll` holds three sockets.
#guard (deepCalls% [LeanGtk.Driver]).2 == ["Driver.Audio.serve","Driver.DeviceAudio.step","Driver.Posix.withAll"]
#guard (deepCalls% [LeanGtk.Driver]).1 > 1000

/-- Loops that run as long as the program or the session does. The last action of a round is the next round, and
the compiler makes a jump of it. `Driver.drive` is the loop of every window system. `run` of a driver has it in
its own code. The two `serve` are the threads of sound, and the two of `Hall` are that of authentication. -/
private def forever : List String := ["Driver.Audio.serve","Driver.Authentication.Hall.converse",
  "Driver.Authentication.Hall.work","Driver.DeviceAudio.serve","Driver.Mac.run",
  "Driver.Wayland.run","Driver.Win.run","Driver.drive"]

#guard forever.all (tailLoops% [LeanGtk.Driver]).contains
-- Without the thread of sound none of them calls itself in another way.
#guard forever.all fun f => f == "Driver.Audio.serve" || !(deepCalls% [LeanGtk.Driver]).2.contains f
-- The control: the reader does not take a planted recursion for a loop.
#guard (tailLoops% [Tests.Kit.DeepControl]).contains "Tests.Kit.DeepControl.loops"
#guard !(tailLoops% [Tests.Kit.DeepControl]).contains "Tests.Kit.DeepControl.adds"

-- The commands for a developer run in the editor, on a view that the developer wrote.
#guard (deepCalls% [LeanGtk.Dev]).2 == []

end Tests.Core.RecursionUnlinked
