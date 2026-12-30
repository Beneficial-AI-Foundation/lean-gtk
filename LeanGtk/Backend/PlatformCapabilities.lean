import LeanGtk.Backend.X11.Host

/-! # Platform operations (Plan.md §3.4, §4.11 C-0, C-5, review/PLAN.md §1a)

These classes cover host work outside application commands. The inventory describes
driver entry points, even when an operation depends on a peer or an input event.
It grants no authority. An external host, an effect interpreter and the native
implementation each need separate review. See docs/native-calls.md for Linux Hello.
-/

namespace LeanGtk

/-- Native services and startup resources, independent of application requests. -/
inductive PlatformCapability where
  | startup
  | displaySetup
  | displayEnvironment
  | authorityEnvironment
  | authorityFile
  | sharedMemory
  | receivedDescriptors
  | bundledFonts
  | fontDirectory
  | settings
  | desktopBus
  | inputMethod
  | accessibility
  | sound
  | cleanup
  deriving DecidableEq, Repr

namespace PlatformCapability

/-- Platform and entry point together. X11 on another OS cannot select Linux policy. -/
inductive Target where
  | linuxX11
  | macX11
  | linuxWayland
  | appKit
  | win32
  | embedded
  | headless
  | unsupported
  deriving DecidableEq, Repr

/-- Default means the ordinary driver can use the resource, even conditionally.
Optional needs a separate setting, service grant or sound session. Supplied means
the caller provides the data or controls the operation outside this driver.
Unavailable describes this path only. -/
inductive Availability where
  | byDefault
  | optional
  | supplied
  | unavailable
  deriving DecidableEq, Repr

private def x11 (sharing directory : Availability) : PlatformCapability → Availability
  | .startup | .displaySetup | .displayEnvironment | .authorityEnvironment | .authorityFile
  | .bundledFonts | .settings | .cleanup => .byDefault
  | .sharedMemory => sharing
  | .receivedDescriptors => .unavailable
  | .fontDirectory => directory
  | .desktopBus | .inputMethod | .accessibility | .sound => .optional

/-- Classify the platform side of Driver.run, the explicit native loops and
pure hosts. Shared memory denotes protocol file descriptors for frames, excluding
AppKit's local reusable surfaces. Settings means desktop preferences, excluding
monitor geometry and keyboard maps. IME access includes ordinary nonsecure editors.
Windows publishes UI Automation on demand. AppKit requires a service grant.
Wayland receives keymap descriptors and takes caller-supplied fonts. -/
def availability : Target → PlatformCapability → Availability
  | .linuxX11 => x11 .byDefault .optional
  | .macX11 => x11 .unavailable .unavailable
  | .linuxWayland => fun
    | .startup | .displaySetup | .sharedMemory | .receivedDescriptors | .cleanup => .byDefault
    | .bundledFonts => .supplied
    -- The buses only for a host that grants authentication (docs/authentication.md).
    | .sound | .desktopBus => .optional
    | .displayEnvironment | .authorityEnvironment | .authorityFile | .fontDirectory
    | .settings | .inputMethod | .accessibility => .unavailable
  | .appKit => fun
    | .startup | .displaySetup | .inputMethod | .cleanup => .byDefault
    | .bundledFonts => .supplied
    | .settings | .accessibility | .sound => .optional
    | .displayEnvironment | .authorityEnvironment | .authorityFile | .sharedMemory
    | .receivedDescriptors | .fontDirectory | .desktopBus => .unavailable
  | .win32 => fun
    | .startup | .displaySetup | .bundledFonts | .inputMethod | .accessibility
    | .cleanup => .byDefault
    | .settings | .fontDirectory | .sound => .optional
    | .displayEnvironment | .authorityEnvironment | .authorityFile | .sharedMemory
    | .receivedDescriptors | .desktopBus => .unavailable
  | .embedded => fun
    | .startup | .displaySetup | .displayEnvironment | .authorityEnvironment | .authorityFile
    | .sharedMemory | .receivedDescriptors | .bundledFonts | .fontDirectory | .settings
    | .desktopBus | .inputMethod | .accessibility | .sound | .cleanup => .supplied
  | .headless => fun
    | .bundledFonts => .supplied
    | .startup | .displaySetup | .displayEnvironment | .authorityEnvironment | .authorityFile
    | .sharedMemory | .receivedDescriptors | .fontDirectory | .settings | .desktopBus
    | .inputMethod | .accessibility | .sound | .cleanup => .unavailable
  | .unsupported => fun
    | .startup | .displaySetup | .displayEnvironment | .authorityEnvironment | .authorityFile
    | .sharedMemory | .receivedDescriptors | .bundledFonts | .fontDirectory | .settings
    | .desktopBus | .inputMethod | .accessibility | .sound | .cleanup => .unavailable

/-- Upper inventory for XHost.connect on Linux for the actual configuration and
channel, excluding arbitrary callbacks, separate audio sessions and native internals.
A generic desktop grant may supply an accessibility bridge. IBus may fall back after
a failed connection. Both still count as requests for the second socket. -/
def linuxX11 {σ μ ε : Type} (cfg : Driver.Config) (channel : Driver.XHost.Channel σ μ ε) :
    PlatformCapability → Bool
  | .startup | .displaySetup | .bundledFonts | .settings | .cleanup => true
  | .displayEnvironment => cfg.display.isNone
  | .authorityEnvironment => cfg.authority.isNone
  | .authorityFile => cfg.authority != some ""
  | .sharedMemory => cfg.sharedMemory
  | .fontDirectory => cfg.fontDirectory.isSome
  | .receivedDescriptors | .sound => false
  | .desktopBus => match channel with
    | .display => false
    | .desktop _ | .ibus .. => true
  | .inputMethod => match channel with
    | .ibus .. => true
    | .display | .desktop _ => false
  | .accessibility => match channel with
    | .desktop _ => true
    | .display | .ibus .. => false

/-- Reject a restricted Hello launch on every other target. Passing this check
only selects the candidate backend. The trusted driver must establish the target
and enforce the application and platform policy before starting the host. -/
def checkHelloTarget : Target → Except Target Unit
  | .linuxX11 => .ok ()
  | t@(.macX11) | t@(.linuxWayland) | t@(.appKit) | t@(.win32)
  | t@(.embedded) | t@(.headless) | t@(.unsupported) => .error t

end PlatformCapability
end LeanGtk
