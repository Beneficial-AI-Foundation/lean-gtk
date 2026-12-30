import LeanGtk.App.EmbedHistory
import LeanGtk.Backend.Mac.TransferHistory
import LeanGtk.Backend.Wayland.LoopHistory
import LeanGtk.Backend.Win.TransferHistory
import LeanGtk.Driver.App
import LeanGtk.Driver.Mac
import LeanGtk.Driver.Wayland
import Tests.Kit.ProfileUses

/-! # Only X11 knows a restricted profile (Plan.md §4.11 C-1, review/PLAN.md §2c)

This file does not compile if a native driver or the embedding uses a profile. No program and no suite
imports it: it needs the drivers of all systems, and the C code of the macOS driver cannot be linked on
another one. `lake build Tests` checks it. -/

namespace Tests.App.NativeProfiles

/-- The declarations of the other drivers that mention a profile, a scoped session or a clipboard grant. -/
private def native : Nat × List String := profileUses% [LeanGtk.Driver.Mac, LeanGtk.Backend.Mac,
  LeanGtk.Driver.Win, LeanGtk.Backend.Win, LeanGtk.Driver.Wayland, LeanGtk.Backend.Wayland]
private def embedding : Nat × List String := profileUses% [LeanGtk.App.Embed, LeanGtk.App.EmbedHistory]
private def x11 : Nat × List String := profileUses% [LeanGtk.Driver.Run, LeanGtk.Backend.X11.Host]

-- An entry point of a native driver that takes a profile, used or not, is found here.
#guard native.1 ≥ 40
#guard native.2 == []
-- Of the embedding only the refusal does.
#guard embedding.1 ≥ 2 && !embedding.2.isEmpty
#guard embedding.2.all ("LeanGtk.Embed.startRestricted".isPrefixOf ·)
-- The control: the same scan finds the launch that has a profile.
#guard ["LeanGtk.Driver.runRestricted","LeanGtk.Driver.XHost.connectRestricted"].all x11.2.contains

end Tests.App.NativeProfiles
