import LeanGtk.App.EmbedHistory
import LeanGtk.Backend.Mac.TransferHistory
import LeanGtk.Backend.Wayland.LoopHistory
import LeanGtk.Backend.Win.TransferHistory
import LeanGtk.Driver.App
import LeanGtk.Driver.Mac
import LeanGtk.Driver.Wayland
import LeanGtk.View.Primitives
import Tests.Kit.ProfileUses
import Tests.Kit.Suite

/-! # Where a restricted application cannot start (Plan.md §4.11 C-1, review/PLAN.md §2c)

Only the X11 connection of Linux has a path for a profile. The ordinary clipboard paths of the other drivers,
with stale and revoked requests, are tested in `Tests/Mac/Transfers`, `Tests/Win/Clipboard` and
`Tests/Wayland/Clipboard`. -/

namespace Tests.App.RestrictedTargets
open LeanGtk Windows.Restricted

private def program : Program Nat Nat Empty Unit where
  init := (0,[.clipboardRead String.length])
  update n s := (s+n,[])
  scene _ := Window "Restricted" (Text "Text")

private def grants (cs : List Capability) : Result Profile :=
  profile ⟨[.display,.scheduling,.shutdown] ++ cs⟩

/-- The error of a launch through the real entry point. No case can reach a display, because the
configuration asks for shared memory, which the restricted X11 host refuses before it looks for one. -/
private def launch (cs : List Capability) (adapter : PlatformCapability.Target) : IO (Option String) := do
  let .ok p := grants cs | return none
  try
    discard <| Driver.runRestricted p program {sharedMemory := true} (adapter := adapter)
    return none
  catch e => return some (toString e)

private def refusal : String := toString (Error.unsupported "restricted applications require Linux X11")

/-- Whether each adapter is refused as such. X11 on Linux is the control: it gets as far as the check of its
own configuration. This catches a launch that ignores the adapter, and a refusal of everything. -/
private def launches (linux : Bool) : IO Bool := do
  let mut good := true
  for t in [PlatformCapability.Target.macX11,.linuxWayland,.appKit,.win32,.embedded,.headless,.unsupported] do
    good := good && (← launch [.clipboardRead,.fieldPaste] t) == some refusal
  let x11 ← launch [.clipboardRead,.fieldPaste] .linuxX11
  return good && x11.isSome && (x11 != some refusal) == linux

/-- Whether an embedded start with these commands makes a session, with and without a profile. The ordinary
start is the control: it hands the read to the host, and the host can answer it as it likes. This catches a
restricted start that falls back to the ordinary one. -/
private def embeds (font : Face .default) (cs : List Capability) : Option (Bool × Bool) := do
  let p ← (grants cs).toOption
  let cfg : LeanGtk.Runtime.Config Nat .default :=
    {context := {fonts := .single font,constraints := .tight ⟨120,60⟩},target := {w := 120,h := 60}}
  let restricted := Embed.startRestricted p program cfg 0 [.clipboardRead String.length]
  let (s,out) := Embed.start program cfg 0 [.clipboardRead String.length]
  let [.clipboardRead _] := out.ops | none
  let (answered,_) ← (s.step (.clipboardReply 7)).toOption
  -- Nobody asks any more, and the message still arrives.
  let (again,_) ← (answered.step (.clipboardReply 7)).toOption
  return (restricted.isOk,answered.state.model == 7 && again.state.model == 14)

/-- The declarations of the other drivers that mention a profile, a scoped session or a clipboard grant. -/
private def native : Nat × List String := profileUses% [LeanGtk.Driver.Mac, LeanGtk.Backend.Mac,
  LeanGtk.Driver.Win, LeanGtk.Backend.Win, LeanGtk.Driver.Wayland, LeanGtk.Backend.Wayland]
private def embedding : Nat × List String := profileUses% [LeanGtk.App.Embed, LeanGtk.App.EmbedHistory]
private def x11 : Nat × List String := profileUses% [LeanGtk.Driver.Run, LeanGtk.Backend.X11.Host]

/-- Every declaration that starts with one of these names is allowed, and nothing else. -/
private def only (allowed : List String) (found : Nat × List String) (modules : Nat) : Bool :=
  found.1 ≥ modules && found.2.all fun n => allowed.any (·.isPrefixOf n)

def suite : Suite where
  name := "app.restrictedTargets"
  run := do
    let a ← expect "a restricted launch for another adapter is refused as such"
      (← launches System.Platform.isLinux)
    let bytes ← IO.FS.readBinFile "assets/fonts/JetBrainsMono-Regular.ttf"
    let .ok font := Face.parse .default bytes | return ← expect "embedding font" false
    let b ← expect "no embedded session under a profile, and an ordinary one takes any answer"
      ([[],[.clipboardRead],[.clipboardRead,.clipboardWrite,.fieldPaste]].all
        fun cs => embeds font cs == some (false,true))
    -- Catches an entry point of a native driver that takes a profile, used or not.
    let c ← expect s!"no native driver knows a profile: {native.2.take 5}" (only [] native 40)
    let d ← expect s!"only the refusal of the embedding does: {embedding.2.take 5}"
      (only ["LeanGtk.Embed.startRestricted"] embedding 2 && !embedding.2.isEmpty)
    -- The control: the same scan finds the launch that has a profile.
    let e ← expect "the scan finds the X11 launch" (!only [] x11 2 &&
      ["LeanGtk.Driver.runRestricted","LeanGtk.Driver.XHost.connectRestricted"].all x11.2.contains)
    return a+b+c+d+e

end Tests.App.RestrictedTargets
