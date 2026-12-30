# Trusted authentication

This page specifies [requirement 5](../review/PLAN.md#5-trusted-authentication): an application asks a service of the
operating system to authenticate the user, and gets one of five outcomes. The toolkit never sees the credential.

**Status on 2026-12-30.** The pure protocol is written, proved and tested ([`App/Authentication`](../LeanGtk/App/Authentication.lean)).
**No driver uses it.** No program can authenticate anybody with this toolkit yet, and no real service was asked. That is
row 5c. Everything below about a service comes from its documentation and source, not from a run.

**What it does not prevent.** A malicious application can draw a window that looks like the prompt and ask for the
password there. Nothing in the toolkit or in the service stops that. The claim covers only what the user types into the prompt of the service.

## The choice

**polkit on Linux, with the agent inside GNOME Shell, in a Wayland session.** On every other system the answer is
`unavailable`. There is no fallback to a password field in the application, ever.

| Candidate | What the application gets | Who draws the prompt | Toolkit has | New trusted code | Real test here |
|---|---|---|---|---|---|
| **polkit** | Two booleans and a small map of texts | The *agent* of the session. GNOME: the compositor itself | D-Bus client and wire decoder | The system bus address, one adapter, checks of the session. No C for the protocol | **Likely** for service, agent and PAM in a container. The GNOME prompt is uncertain. See [below](#can-it-be-tested-here) |
| Desktop portal | No portal authenticates the local user. The one for credentials is experimental, and only for web credentials | A program behind the portal | Portal client | – | No |
| LocalAuthentication, macOS | Success or an error | The system. Not reviewed, see below | AppKit shim | New Objective-C code and callbacks | No: needs a Mac with a person or an enrolled finger |
| `UserConsentVerifier`, Windows | One value of seven | The system. The pages read do not say in which process | Win32 shim | WinRT calls and an asynchronous result in C | No: needs Windows with a configured Hello |
| `CredUIPromptForWindowsCredentials` | **The credential itself**, as a buffer | The system | Win32 shim | – | Ruled out |
| PAM in the process | **The password**: the program must supply the conversation | The application | – | – | Ruled out |

Reasons for polkit: its answer cannot carry a credential, its sender is authenticated by the message bus, the text of the prompt comes
from an installed file and not from the application, it needs the least new trusted code, and it is the only one with a chance of a real run in this environment.

What was read for the others:

* Portals: the list of interfaces of xdg-desktop-portal has nothing for local authentication.
  [`experimental.Credential`](https://github.com/flatpak/xdg-desktop-portal/blob/main/data/org.freedesktop.portal.experimental.Credential.xml):
  "Currently the only supported credential type is WebAuthn credentials."
* Windows: [`UserConsentVerifier`](https://github.com/MicrosoftDocs/winrt-api/blob/docs/windows.security.credentials.ui/userconsentverifier.md)
  "performs a verification", with the results `Verified`, `DeviceNotPresent`, `NotConfiguredForUser`, `DisabledByPolicy`, `DeviceBusy`,
  `RetriesExhausted` and `Canceled`. The pages promise nothing about isolation of the prompt.
  [CredUI](https://github.com/MicrosoftDocs/sdk-api/blob/docs/sdk-api-src/content/wincred/nf-wincred-creduipromptforwindowscredentialsw.md)
  returns "the credential BLOB", which another call converts "to string representations of the credentials".
* macOS: the pages of Apple could not be opened from here (HTTP 403), only extracts of a search. So nothing about it is claimed.

## What polkit promises

The sources are the `main` branches of [polkit](https://github.com/polkit-org/polkit) and [GNOME Shell](https://github.com/GNOME/gnome-shell)
on 2026-12-30. The packages of Debian 13 are older (polkit 126, GNOME Shell 48): 5c must repeat the check on the versions that it pins.

| Promise | Source |
|---|---|
| The call is `CheckAuthorization(subject, action, details, flags, cancellation id)`. The answer is `(bba{ss})`: authorized, challenge possible, details | [interface](https://github.com/polkit-org/polkit/blob/main/data/org.freedesktop.PolicyKit1.Authority.xml) |
| The flag that permits a prompt, `AllowUserInteraction`, "SHOULD be passed ONLY if the event that triggered the authorization check is stemming from an user action" | the same |
| The password is checked by a helper, not by the agent: "The polkit-agent-helper-1 binary performs the privileged credential verification on behalf of the agent" | [polkit(8)](https://github.com/polkit-org/polkit/blob/main/docs/man/polkit.xml) |
| Only that helper can say that the user passed: `AuthenticationAgentResponse2` "will fail unless a sufficiently privileged caller invokes it" | interface |
| An ordinary application cannot put its own text into the prompt: a caller may check a process of the same user "but not if details are passed (otherwise you'd be able to spoof the dialog)" | [authority](https://github.com/polkit-org/polkit/blob/main/src/polkitbackend/polkitbackendinteractiveauthority.c) |
| The user dismissed the prompt: the details have `polkit.dismissed` | the same |

**Three traps**, all from that source:

1. *Authorized does not mean authenticated.* A rule of the administrator can answer yes without a prompt, user 0 is always authorized, and an
   action with `auth_self_keep` answers yes for some minutes after one prompt. So the adapter first asks **without**
   interaction and goes on only if the answer is "challenge possible". If it is "authorized" already, nobody was asked, and the outcome is
   `unavailable`. A rule that changes between the two calls is not noticed. The installed action should use `auth_self` or `auth_admin`, not a `_keep` form.
2. *Any process of the same user can register an agent for our process*, and polkit prefers that one to the agent of the session.
3. *The answer does not name the action.* It belongs to a call only through the D-Bus serial and the sender. See [the adapter](#what-5c-needs).

`success` therefore means: polkit authorized this purpose for this process after a challenge. It does not say who the user is.

## Data flow

```text
 user ── keys ──▶ ┌───────────────────────────────────────┐
                  │ compositor process: GNOME Shell       │
                  │   polkit agent: draws the prompt,     │──(3) password──▶ ┌─────────────────────┐
                  │   holds the typed password            │                  │ polkit-agent-helper │──▶ PAM
                  └──────▲───────────────────────▲────────┘                  │ privileged          │
                         │(2) begin: action,     │                           └──────────┬──────────┘
      Wayland: keys only │    cookie             │ Wayland: windows                     │(4) yes, cookie
      while focused      │                       │                                      ▼
                         │                       │        ┌──────────────────────────────────────┐
                         └───────────────────────┼────────│ polkitd: actions and rules, by root  │
                                                 │        └──────────▲───────────────┬───────────┘
 ┌───────────────────────────────────────────────┼──────┐            │(1) action     │(5) two booleans,
 │ application process                           │      │            │    number     │    details
 │  ┌─────────────┐ Effect.ask ┌─────────────────┴────┐ │       ┌────┴───────────────▼────┐
 │  │ program     │───────────▶│ toolkit: protocol,   │◀┼──────▶│ system bus: writes the  │
 │  │ (pure Lean) │◀───────────│ adapter, D-Bus client│ │       │ address of every sender │
 │  └─────────────┘  Outcome   └──────────────────────┘ │       └─────────────────────────┘
 └──────────────────────────────────────────────────────┘
```

The password is on path (3) only. Nothing on (1), (5) or in the application process has a place for it. The cookie of (2) and (4) does not reach the application either.

## Isolation, point by point

"Holds" means: the source that was read says so, and nothing was run. It is always under the assumptions of [the next section](#assumptions).

| Could it see what the user types into the prompt? | GNOME Shell on Wayland | A shared X11 session |
|---|---|---|
| **The application itself** | No. The prompt is an actor of the compositor with a modal grab ([`main.js`](https://github.com/GNOME/gnome-shell/blob/main/js/ui/main.js): `global.stage.grab`). A Wayland client gets keys only while its own surface has the focus. It can see *that* it lost the focus, and when | **Yes.** Any X11 client can watch all keys of the session |
| **Another program** | The same, also for programs under Xwayland | **Yes** |
| **An input method** | The entry has the purpose *password*, and GNOME Shell then turns IBus off ([`keyboard.js`](https://github.com/GNOME/gnome-shell/blob/main/js/ui/status/keyboard.js)). **Exception:** if every configured input source is one of IBus, the source returns before that, and IBus stays on. Then the input method is trusted | Not reviewed |
| **A screen reader** | Mutter gives its interface for watching keys only to the owner of `org.gnome.Orca.KeyboardMonitor` ([`meta-a11y-manager.c`](https://github.com/GNOME/mutter/blob/main/src/backends/meta-a11y-manager.c)). A screen reader that the user started is trusted. On the session bus any process of the user could try to take that name | Yes |
| **A screen capture** | Yes, but the entry shows dots, unless the user turns on "show password". The screenshot service of the shell answers two named callers only. Screen casts go through the portal for a sandboxed program. An unsandboxed one can talk to Mutter directly: no check was found in the files read | Yes |
| **A clipboard reader** | The dialog puts nothing on the clipboard. If the user *pastes* a password into it, that text was on the clipboard before, and whoever could read it there still can | The same |
| **Input capture and remote desktop** (portals, Mutter) | Not reviewed. A remote session that the user allowed sees and controls everything | – |
| **A debugger, `/proc`, extensions of the shell** | A process of the same user without a sandbox may attach to the shell or install an extension. This defeats every row above | The same |

## Assumptions

The claim rests on these, and no theorem covers them:

1. The kernel, polkitd, its helper, PAM, the system bus and GNOME Shell with its extensions are correct and not replaced.
2. No hostile process runs as the same user outside a sandbox. Such a process could register an agent of its own, attach to
   the shell or answer as the user. **An application that is itself hostile native code is such a process**, unless it is sealed as in
   [restricted-linux.md](restricted-linux.md). For a hostile *Lean program* `Program σ μ ε ρ` the host is honest, and the claim applies.
3. The installed action and the rules of the administrator ask for a real authentication.
4. The agent that answers is that of the shell. polkit does not tell a caller which agent it used.
5. The input method and the screen reader that the user chose are trusted.
6. The user can tell the real prompt from an imitation. Nothing here helps with that.
7. The time of the answer and the loss of focus are visible to the application. How long the user typed can so be estimated.

## Where the answer is "unavailable"

* Every X11 session, and the X11 driver also under Xwayland: it cannot show that its session is not shared.
* Wayland compositors other than GNOME Shell. With KDE Plasma, for example, the agent is a program of its own beside the compositor: possible later, but not reviewed.
* macOS, Windows, the headless and the embedded driver.
* No system bus, no polkitd, no agent (polkit then answers "challenge possible" and shows nothing), an action that is not installed.
* A process of user 0, because polkit authorizes it without asking.
* A session where the check of 5c cannot show that the compositor is GNOME Shell.

The program gets the same `unavailable` in all these cases. The host sees a typed reason.

## The protocol

[`App/Authentication`](../LeanGtk/App/Authentication.lean) has the five states idle, outstanding, completed, cancelled and expired.

* **Scope.** A request has a number that is never used again, its window (key and birth, so a window that was closed and
  opened again is another one), the purpose, the service, the address of the process behind it, our own address and a deadline.
* **What is accepted.** A reply that agrees in all of them, while the window lives, before the deadline and on the same connection. The first one ends the request.
* **What is rejected**, each with a typed reason for the host: `unsolicited`, `origin`, `service`, `application`, `purpose`, `replay`,
  `duplicate`, `ownerGone`, `late`, `malformed`. A reply from a wrong origin changes nothing. A malformed reply from the right one
  ends the request as `unavailable`, because D-Bus gives no second one.
* **What the program sees.** `Outcome`: `success`, `refused`, `cancelled`, `unavailable`, `expired`. No constructor has a field, so
  there is no place for an address, a handle, a credential or an error text. A notice tells the host which effect it answers.
* **Memory.** At most one request in the whole application. Its texts have at most `Limits.commandBytes` bytes, by a proof field. A finished state keeps one number.

### Decisions

* **A press of the user is needed**, and one press opens one prompt. polkit asks for this (see above). A prompt also takes the
  keyboard from all windows, and a program that could show it at any moment could wear the user down. The press must be on the record of the asking window (`Activation.State`), as for the clipboard (C-1).
* **No new command.** An `Effect` travels as an application effect, `Cmd.app`. So no statement about `Cmd`, `Privileged` or
  `Capability` changes. A program whose effect type has no place for `Authentication.Effect` cannot ask, by its type. A restricted profile without `appEffect` stops
  the effect before the host sees it. A host that lists no purpose in `Config.purposes`, the default, never sends anything. The price: `Capability` has no class of its own for authentication.
* **A refused request is told at once** as `unavailable`, so a program never waits for nothing. Whether another request was open, or the press was too old, only the host learns.
* **Expired is an outcome of its own.** It carries nothing secret, and a program may want to say "try again".

### What is proved

[`Security/AuthSession`](../LeanGtk/Spec/Security/AuthSession.lean), for every finite run from the start with any inputs:

| Name | In short |
|---|---|
| `auth_reply_once` | At most one outcome for each request, exactly one when it no longer waits, and nothing after it. A session with a success exists |
| `auth_owner_live` | Success only for an accepted reply, and an accepted reply fits the request in every field, in time, with a live window |
| `auth_press_once` | One press opens at most one prompt, only for listed purposes |
| `auth_request_served` | An ordinary request in any reachable free session is sent, and its approval succeeds |

These are statements about the pure function `step`. They apply to a program only when a driver passes every request and reply through it (5c).

## What 5c needs

1. **Late replies in the Wayland driver.** The prompt lasts for seconds. `Driver.Late` works on X11, Windows and macOS, but
   [not on Wayland](safety.md), and Wayland is the only place where this service is supported. **This comes first.**
2. **The system bus.** The D-Bus client takes an explicit address and authenticates with the user number, so the socket
   `/run/dbus/system_bus_socket` needs no new protocol code. It has to be opened beside the session bus.
3. **The adapter**, pure, in `Backend/Authentication`:
   * resolve `org.freedesktop.PolicyKit1` to its unique name, and end the request when the owner changes;
   * use our own unique name as the subject (`system-bus-name`), so no process number can be reused;
   * ask twice as in trap 1, the second time with the request number as cancellation id, and call `CancelCheckAuthorization` for `Output.abort`;
   * map: authorized → `approved`; `polkit.dismissed` → `dismissed`; not authorized → `refused`; challenge still possible → `unavailable`;
     an error reply → `unavailable`; anything else → `malformed`. The texts of the details and errors stop here.
   * fill `Reply` honestly. Origin is the sender that the bus wrote, `application` the destination of the message. **Purpose and number are not in the reply of polkit**: they come from the table of open
     calls, by serial. The checks of the protocol then repeat what the client did, and the proof of 5c must cover that table.
4. **The check of the session**: a Wayland connection whose peer (`SO_PEERCRED`) is the process that owns `org.gnome.Shell` on the session bus. Anything else is `unavailable`. This may need one small native call.
5. **An installed action file**, owned by root. Without it polkit answers with an error, which gives `unavailable`.

## Can it be tested here?

The environment is an AArch64 container (Debian 13, user 1000, `sudo` and a private Docker daemon). There is no system bus, no
polkitd and no systemd as first process. Nothing was installed or started for this page, except one look into the
image `ubuntu:24.04` that was already here: root inside, no `no_new_privs`, PAM present, no D-Bus and no polkit.

| Part | Possible? | Needs |
|---|---|---|
| **A. Service.** Real polkitd, real helper, real PAM, a real agent, a disposable user, a canary as its password | **Likely, not tried** | Packages `polkitd` and `dbus`, and the text agent `pkttyagent` (as far as known part of `polkitd` in Debian; check first), in a throwaway container. Root *inside* it: to install the action, add the user and start a private system bus and polkitd. No `--privileged` expected. The container must not set `no-new-privileges`, because the helper is set-user-ID |
| **B. Prompt.** GNOME Shell as compositor and agent | **Uncertain** | `gnome-shell`, `mutter` and a real login session: the agent registers for the logind session of the shell. So systemd as first process in a container with more rights, and `gnome-shell --headless`. Keys would come through the remote desktop interface of Mutter |
| **C. Isolation** against other clients, an input method, a screen reader and capture | Only with B | The same |

Part A works without a login session, because `pkttyagent --process` registers for one process, and an action with `allow_any` = `auth_self` applies to a
process outside a session. It needs a way to get the packages: a build of an image with network access, once, with pinned versions.

**What A would show, and what not.** A shows the adapter, one true success after a real password, and that the canary is not in callbacks and logs.
In A the prompt is on a terminal that the test holds. So **A says nothing about the isolation of the prompt**, and the
production check of the session must refuse this setup: the test needs an explicit switch of the host. If only A
passes, row 5c.live may claim a real service, and the isolation stays an assumption from the review above.
