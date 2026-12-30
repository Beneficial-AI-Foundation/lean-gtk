# Trusted authentication

This page specifies [requirement 5](../review/PLAN.md#5-trusted-authentication): an application asks a service of the
operating system to authenticate the user, and gets one of five outcomes. The toolkit does not see what the user types into the prompt.

**Status on 2026-12-30.** The protocol and the adapter for polkit are written, proved and tested, and the Wayland driver uses
them if the host asks for it ([how](#how-to-use-it)). It got a real success and real refusals from polkit 126 with PAM and a real password,
in [a container](#the-test-with-the-real-polkit), and also through [the prompt of the real GNOME Shell](#the-test-with-the-prompt-of-gnome-shell), without a
screen. While that prompt was open the window got no input. If the prompt goes away while the user types, the driver
[keeps the rest from the program](#keys-after-a-prompt), until the user presses a button of the pointer or types nothing for 2 seconds. **That has limits**: a longer pause, a second
window in another thread and other programs.

**What it does not prevent.** A malicious application can draw a window that looks like the prompt and ask for the
password there. Nothing in the toolkit or in the service stops that. The claim covers only what the user types into the prompt of the service.

## The choice

**polkit on Linux, with the agent inside GNOME Shell, in a Wayland session.** On every other system the answer is
`unavailable`. There is no fallback to a password field in the application, ever.

| Candidate | What the application gets | Who draws the prompt | Toolkit has | New trusted code | Real test here |
|---|---|---|---|---|---|
| **polkit** | Two booleans and a small map of texts | The *agent* of the session. GNOME: the compositor itself | D-Bus client and wire decoder | The system bus address, one adapter, checks of the session. No C for the protocol | **Done**, in a container: [service and PAM](#the-test-with-the-real-polkit), [the prompt](#the-test-with-the-prompt-of-gnome-shell) |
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

## How to use it

**The host** gives the Wayland driver a `Grant`: which effects of the program are requests, what an outcome is for the program,
and the purposes that may be asked for. A purpose is the name of an action of polkit.

```lean
inductive Request where
  | auth (e : Authentication.Effect)
  | save

inductive Reply where
  | auth (o : Authentication.Outcome)
  | saved

def door : Authentication.Door Request Reply where
  config := {patience := 120000000000, purposes := [⟨"org.example.app.pay"⟩]} -- two minutes
  effect := fun | .auth e => some e | _ => none
  outcome := .auth

-- On Wayland. `handler` never sees a request.
Driver.Wayland.run program config handler (authentication := some {door with})
-- With every other driver: `unavailable` at once.
Driver.run program {} (door.elsewhere handler)
```

**The program** asks with the press that it got: `.app (.auth (.ask ⟨purpose,token⟩))`, and hears the outcome in `onEffect`. It can take the request back
with `.withdraw`. `scripts/authentication-fixtures/Client.lean` is a complete program.

**The application installs** one file as root, `/usr/share/polkit-1/actions/org.example.app.policy`. Its package does that. The toolkit
installs nothing, and without the file every request gives `unavailable`. `scripts/test-auth.sh` uses exactly this example:

```xml
<?xml version="1.0" encoding="UTF-8"?>
<!DOCTYPE policyconfig PUBLIC "-//freedesktop//DTD PolicyKit Policy Configuration 1.0//EN"
  "http://www.freedesktop.org/standards/PolicyKit/1/policyconfig.dtd">
<policyconfig>
  <vendor>Example</vendor>
  <action id="org.example.app.pay">
    <description>Pay with Example</description>
    <message>Authentication is required to pay with Example</message>
    <defaults>
      <allow_any>no</allow_any>
      <allow_inactive>no</allow_inactive>
      <allow_active>auth_self</allow_active>
    </defaults>
  </action>
</policyconfig>
```

* `auth_self` asks for the password of the user, `auth_admin` for that of an administrator. **Not `yes`, and no form with `_keep`**: with them
  polkit says yes without a prompt, and the adapter then answers `unavailable`.
* `allow_any` and `allow_inactive` are `no`: a program outside an active login session, for example over ssh, gets `refused` without a prompt.
* `<message>` is the text of the prompt. The application cannot change it when it asks.
* No service, no daemon, no set-user-ID program and no rule file is needed.

**What to know before use:**

* **Success is a hint for the program itself.** It protects what the program does next in its own process. It does not give the process any right, and a
  service with rights must ask polkit itself.
* **A press just after the start gets `unavailable`.** The check of the compositor and the connection need a moment after the window
  opens. The program can offer the request again.
* **One connection for each run.** If the system bus restarts, every later request gets `unavailable` until the program is started again.
* **The host can learn why** a request was unavailable, the program cannot. `Grant.report` gets [the reason](#the-reason-for-the-host).
* **After every request the window gets no keys**, from the request until its end, and then until the user presses a button of the pointer in it or types nothing
  for 2 seconds ([`Limits.promptQuiet`](#keys-after-a-prompt)). That is so after a success too. Do not ask for a key as the next step, and give the user a
  button that withdraws the request: Escape does not reach the program.
* **In that time there are no modifiers.** Control or Shift with a click or a scroll acts as if it was not held, also for the click that brings the keys back.
* **The next run begins without keys** if the window closes before that time is over. The host has nothing to set for it.
* `Grant.buses` can name two other buses. That is for tests: who made them decides about the answer.

## What polkit promises

The sources are the `main` branches of [polkit](https://github.com/polkit-org/polkit) and [GNOME Shell](https://github.com/GNOME/gnome-shell)
on 2026-12-30. The packages of Debian 13 are older (polkit 126, GNOME Shell 48). [Polkit](#the-test-with-the-real-polkit) and [GNOME Shell](#the-test-with-the-prompt-of-gnome-shell) of these were run.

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
3. *The answer does not name the action.* It belongs to a call only through the D-Bus serial and the sender. See [the adapter](#the-adapter-and-the-driver).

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

The first row was [measured](#the-test-with-the-prompt-of-gnome-shell) with GNOME Shell 48.7. The others say what the source says, and nothing was run for them. All is under the assumptions of [the next section](#assumptions).

| Could it see what the user types into the prompt? | GNOME Shell on Wayland | A shared X11 session |
|---|---|---|
| **The application itself** | **Not while the prompt is open. After it has gone the window gets the keys, and [the driver keeps them from the program](#keys-after-a-prompt), until a press of the pointer or 2 seconds without a key.** The prompt is an actor of the compositor with a modal grab ([`main.js`](https://github.com/GNOME/gnome-shell/blob/main/js/ui/main.js): `global.stage.grab`). A Wayland client gets keys only while its own surface has the focus. It can see *that* it lost the focus, and when | **Yes.** Any X11 client can watch all keys of the session |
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
   [restricted-linux.md](restricted-linux.md). For a hostile *Lean program* `Program σ μ ε ρ` the host is honest, and the claim applies **with one
   exception**: it can end the prompt while the user types, and if the user then stops for 2 seconds and goes on, [it gets the rest](#keys-after-a-prompt).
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
* A session where [the check](#the-check-of-the-session) cannot show that the compositor is GNOME Shell.

The program gets the same `unavailable` in all these cases.

### The reason for the host

On Wayland the host can pass a function `report : EffectId → Reason → IO Unit` in the `Grant`, for a log or a message of its own. It is called once
for each `unavailable`, in the thread of the service, after the outcome was handed over. `Reason.word` is a short text of a reason.

| [`Reason`](../LeanGtk/Backend/Authentication/Reason.lean) | When |
|---|---|
| `service starting` | The check of the compositor, the connection or the search for polkit has not finished |
| `service session` | The session bus could not be asked, or did not answer within its time |
| `service compositor` | The session bus answered, and nothing shows that the compositor is GNOME Shell |
| `service bus`, `service lost` | The system bus could not be reached, or its connection ended before this request |
| `service noPolkit` | Nobody has the name of polkit |
| `request why` | The protocol refused it: `purpose`, `noPress`, `pressSpent`, `busy`, `ownerGone`, `tooLarge` |
| `alreadyAuthorized` | polkit said yes and asked nobody |
| `noAgent` | The user could be asked, but no agent does it |
| `error name` | polkit answered with an error. `org.freedesktop.PolicyKit1.Error.Failed` was seen for an action that is not installed |
| `undelivered name` | The bus answered instead of polkit |
| `malformed` | The answer has another form, or contradicts itself |
| `interrupted`, `disconnected` | polkit, or the connection to the system bus, went away while the request was open |

* **The only text of another process is the name of an error**: at most 255 bytes, of letters, digits, `_` and dots, or it is left out. The message
  beside it is dropped. Whoever answers can choose the name, so it is a hint and no evidence.
* **What the toolkit does not control:** the host can tell its program what it likes. The reason says something about the machine, so a host that
  does not trust its program should not pass it on.
* The other drivers have no `Grant`. A host that uses `Door.elsewhere` knows the reason: this driver has no service.

## The protocol

[`App/Authentication`](../LeanGtk/App/Authentication.lean) has the five states idle, outstanding, completed, cancelled and expired.

* **Scope.** A request has a number that is never used again, its window (key and birth, so a window that was closed and
  opened again is another one), the purpose, the service, the address of the process behind it, our own address and a deadline.
* **What is accepted.** A reply that agrees in all of them, while the window lives, before the deadline and on the same connection. The first one ends the request.
* **What is rejected**, each with a typed reason (`Decision`): `unsolicited`, `origin`, `service`, `application`, `purpose`, `replay`,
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
* **A refused request is told at once** as `unavailable`, so a program never waits for nothing. Whether another request was open, or the press was too old, only the host can learn.
* **Expired is an outcome of its own.** It carries nothing secret, and a program may want to say "try again".

### What is proved

[`Security/AuthSession`](../LeanGtk/Spec/Security/AuthSession.lean), for every finite run from the start with any inputs:

| Name | In short |
|---|---|
| `auth_reply_once` | At most one outcome for each request, exactly one when it no longer waits, and nothing after it. A session with a success exists |
| `auth_owner_live` | Success only for an accepted reply, and an accepted reply fits the request in every field, in time, with a live window |
| `auth_press_once` | One press opens at most one prompt, only for listed purposes |
| `auth_request_served` | An ordinary request in any reachable free session is sent, and its approval succeeds |

[`Security/AuthKeys`](../LeanGtk/Spec/Security/AuthKeys.lean) has the statements about [the keys after a prompt](#keys-after-a-prompt).

These are statements about the pure function `step`. The next section says how they reach the driver.

## The adapter and the driver

```text
 Driver.Wayland.run ──effects, presses, closing──▶ Desk ─▶ Link ─▶ Polkit ─▶ Authentication.step
        ▲                                           │      bytes    table of the open question
        └── late answer ◀── Door.reply ◀── Told ◀───┘
```

* [`Polkit`](../LeanGtk/Backend/Authentication/Polkit.lean), pure. It finds the address of polkit, asks twice as in trap 1, and cancels
  the prompt when the request ends in another way. The answer of polkit names neither action nor request, so both come from the **open question**, which
  the adapter finds by the serial. The subject is our own address on the bus, so no process number can be reused.
* [`Link`](../LeanGtk/Backend/Authentication/Link.lean) and [`Desk`](../LeanGtk/Backend/Authentication/Desk.lean), pure: the bytes of the
  connection through the bounded D-Bus client, and the window, the presses and the time.
* [`Driver/Authentication`](../LeanGtk/Driver/Authentication.lean): one thread, sockets and a mutex. It sleeps while a prompt is open.

| polkit says | To the first question, without a prompt | To the second one |
|---|---|---|
| authorized | `unavailable`: nobody was asked | `success` |
| not authorized, challenge possible | the second question follows | `unavailable`: no agent |
| not authorized, with `polkit.dismissed` | as without it | `cancelled` |
| not authorized | `refused` | `refused` |
| an error | `unavailable` | `unavailable` |
| another form, or authorized together with one of the other two | `unavailable` | `unavailable`, and the prompt is cancelled |

The texts of details and errors stop in the adapter. A new owner of the name, the loss of the bus, a closed window and the deadline end the request.

### The check of the session

The driver compares two numbers of a process: the one behind the Wayland socket of this window (`SO_PEERCRED`, one new native call), and the one that the
session bus gives for the owner of `org.gnome.Shell`. They must be equal, the user must be ours, and the bus must also give our own number
correctly, because in a container it may count in another way. Before a yes the system bus is not even opened.

**The check stops honest mistakes, not a hostile process of the same user.** It shows that one process has our window and the name of the shell. It
does not show that the program in that process is GNOME Shell, or that polkit will ask this agent: such a process can take the name while no
shell runs, or register an agent of its own. That is assumption 2 and 4. If the process that began to listen has
ended and its number was given to another one, the comparison is with the wrong process; GNOME Shell listens itself and lives as long as the session.

### What is proved for them

[`Security/AuthAdapter`](../LeanGtk/Spec/Security/AuthAdapter.lean), for every finite session and any bytes:

| Name | In short |
|---|---|
| `auth_adapter_evidence` | A success only at a well-formed "authorized" from the address that owns the name of polkit, addressed to us, on the serial of the second question of the open request, after a "challenge possible" to the first one. A session with a success exists |
| `auth_adapter_protocol` | What a driver fetches from `Desk` is the beginning of the outcomes of one session of `Authentication.step`, in order. So the statements about the protocol hold for it |
| `auth_adapter_question` | A question that permits a prompt waits only after that answer to the first one |
| `auth_adapter_elsewhere` | Without a yes of the check nothing is asked and a request gets `unavailable`, and `Door.elsewhere` gives the same |
| `auth_adapter_reason` | `Desk` has a reason for the host exactly when the outcome is `unavailable`. What `Door.reply` gives depends on the outcome alone, so no reason reaches the program that way. The name of an error is checked. **Not stated:** that the reason is the true one. That is tested |
| `auth_compositor_same` | What a yes of the check compared |

**By type:** `Door.reply` needs a `Told`, and only `Desk.next` makes one. `Door.outcome` is a function that the host wrote itself, so the host could call it
with any outcome: it is trusted. **Not proved:** the driver itself, that is, that its thread gives `Desk` the true time, the true presses and the bytes in order.

### What was tested

Against **mocks**, each fault beside the same session without it. [The next part](#the-test-with-the-real-polkit) is the one with the real polkit.

* `backend.authentication`: about forty sessions as bytes, the check of the compositor, and every reason, beside sessions that have none.
* `scripts/test-authentication.sh`: the real driver, a private compositor and private buses of the real `dbus-daemon`, with a mock of polkit. Every row
  of the table, [the keys after a request](#keys-after-a-prompt) with and without a pointer, a wrong sender, serial and form, the end and return of polkit, the end of the bus, the time-out, withdrawal, a closed
  window, and four sessions where polkit must hear nothing. The host gets the expected reasons in order, and the program prints only `unavailable`.
* `backend.auth-elsewhere` and one case in the loops of X11, macOS, Windows and Wayland: `unavailable` without a grant, and the handler of the program is not called.
* `backend.auth-reach`: the compiled code of the adapter and the driver reaches no view, text field or login form, so there is no way to a password field in the process.

## The test with the real polkit

`scripts/test-auth.sh` runs the compiled Wayland driver with the fixed addresses of `Buses.system` in a throwaway container of Debian 13. The
versions are in `scripts/authentication-fixtures/packages.txt`, polkit is 126-2. Run on 2026-12-30 on AArch64, all cases as expected.

| Real | Stand-in, made by the test |
|---|---|
| polkitd, its set-user-ID helper, PAM, the system bus with its policy | The compositor and the owner of `org.gnome.Shell`: one Python process. So the check of the session says yes to a process that is **not** GNOME Shell |
| The [example file](#how-to-use-it) of this page, unchanged | The files of logind that make the user's session active on a seat |
| The text agent `pkttyagent`, on a terminal that the test holds | The agent that dismisses. It says what an agent says when the user closes the prompt |
| A user made for the run, with a random password | |

| Case | The program gets | polkit said |
|---|---|---|
| The right password | `success` | challenge possible, then authorized |
| A wrong password | `refused`, after 2 s | not authorized. `pkttyagent` tries once |
| The user closes the prompt | `cancelled` | not authorized, `polkit.dismissed` |
| No agent | `unavailable` | challenge possible, twice |
| An action with `yes` | `unavailable` | authorized at once |
| An action that is not installed | `unavailable` | the error `PolicyKit1.Error.Failed` |
| The program is not in an active login session | `refused`, without a prompt | not authorized: `allow_any` of the example is `no` |
| Nobody types | `expired`, and the prompt is cancelled | not authorized, too late |
| The program withdraws, or its window closes | `cancelled`, and the prompt is cancelled | the same |
| polkitd ends during the prompt | `unavailable`. After its return the next request succeeds | nothing. The bus says that no answer will come |
| The agent ends during the prompt | `refused` | not authorized, **as after a wrong password** |

The host got these reasons, in this order: `noAgent`, `alreadyAuthorized`, `error` with the name above, `interrupted`, and `service noPolkit` for a
request while polkitd was away.

**The password** was searched in all pages of the client: while the prompt was open, after the success and at the end. It was also searched in the
environment and the output of the client, in the log of polkitd, in the record of the system bus and in every other file that the container wrote.
It was searched whole, by halves, backwards and in UTF-16 and UTF-32, and not found. Three other secrets that the client was given on purpose were found
each time. This covers the pages of these moments, not a copy that was overwritten between them.

**Where the real service differs from what was assumed:**

* A dismissal says "challenge *not* possible" beside `polkit.dismissed`. The mock had said "possible". The adapter reads both.
* polkit still answers a question that was cancelled. The adapter ignores this answer.
* When polkitd ends, it gives up its name first. Then the policy of the system bus refuses our cancellation, and the bus answers the open question with `NoReply`.
* An agent that crashes looks like a wrong password. Nothing in the answer tells them apart.

**What this does not show:** anything about the prompt of GNOME Shell. That is [the next test](#the-test-with-the-prompt-of-gnome-shell).

The script needs Docker with the cgroup driver `cgroupfs`, and once a network for `--image`. The test itself has no network, runs without
`--privileged` and takes about 20 s. Without Docker or the image it says `SKIPPED` and ends with 77. It is run by hand, not in the gate:
Debian removes old versions from its servers, so the pinned image cannot be made for ever.

## The test with the prompt of GNOME Shell

`scripts/test-auth.sh --shell` does the same with GNOME Shell 48.7 of Debian 13, without a screen. Run on 2026-12-30 on AArch64.

![The prompt of GNOME Shell over the window of the test](authentication-prompt.png)

**Real now:** the compositor, the owner of `org.gnome.Shell`, the agent and its prompt, and systemd-logind. The keys and the pointer come from the remote desktop
interface of Mutter, so they take the way of input devices inside the shell. **Stand-ins that remain:** the file that describes the user's session to
logind, and the word `active` in logind's file about the user. Without systemd as the first process nobody writes them.

**The check of the session says yes for the real shell.** The process behind the Wayland socket, the owner of `org.gnome.Shell` and GNOME Shell are one
process, also without a screen. This is a shell that the test started itself, not one that systemd started for a desktop login.

| Case | The program gets |
|---|---|
| The right password | `success` |
| A wrong password | **Nothing.** The shell shows "Sorry, that didn't work" and asks again by itself. The right one after it gives `success`, Escape gives `cancelled` |
| Escape | `cancelled` |
| The program withdraws | `cancelled`, and the prompt goes away |
| The window closes | The prompt goes away |

So with GNOME Shell a wrong password alone does not give `refused`. The test tried one before the right one. By its source the shell sets no limit.

**What the window hears.** `strace` recorded the Wayland socket of the client, and the test reads every event of an input device out of it. So this is what the driver
got, not only what the program was told.

| When | Events |
|---|---|
| Control, before the first prompt and after the last | The key and its release, the pointer with its motion, the button and its release |
| The prompt opens | `pointer.leave`, `keyboard.leave` |
| **The prompt is open:** the same key, the same pointer and button, right and wrong passwords | **None** |
| The prompt has gone | `keyboard.enter`, `pointer.enter`. After a success it can say that Enter is still held, and then that it was released |

The password was searched as in the other test, also while it stood in the prompt: in the pages of the client, on its sockets and in every file. It was not found, and the
three controls were.

The rest of this record is in [the next section](#keys-after-a-prompt).

### How it runs, and what it does not show

It needs no more rights than the first test: no `--privileged`, no device, no network. `--shell --image` loads about 290 MB, 453 pinned packages, and takes 1.2 GB of
disk. A run takes about 90 s. It is not in the gate, for the same reasons.

It shows nothing about an input method, a screen reader, a screen capture or another program, about X11 programs beside it, about other versions of the shell, or
about a real keyboard below Mutter. A program that asks right after the login can get `refused`: polkit 126 wants the user `active`, and logind says `opening` first.

## Keys after a prompt

The shell gives the keyboard back at once when the prompt goes, also in the middle of a password. So the Wayland driver keeps keys from the program. The rule
is [`Authentication.Hold`](../LeanGtk/Backend/Authentication/Hold.lean), one for all windows of a run and for every end of a request.
It also goes over from one run of the driver to the next.

* **It begins** in the turn in which the request leaves the program, before the driver sends it.
* **What it drops:** presses, repeats, text and unfinished text of an input method. Nothing of it comes later. A release passes only if the program got the
  press. So no key hangs, and the program does not see the release of the last key of a password. The pointer passes, and so does a text that the program pastes.
* **A key that is held** gives the program no turn while its repeats are dropped, so its frames do not show that a letter is held and not Shift. The loop still wakes for
  each repeat until the release, because each one starts the 2 seconds anew. If the program had got the press, the repeats go on when keys pass again.
* **What it changes:** an event that passes has no modifiers. Shift that is held for a capital letter of the password would otherwise be in every motion of the
  pointer and every step of the wheel. A release that passes has the character of its press, because the layout gives another one with Shift. The press of the pointer
  that ends this time has no modifiers either: the keys that are down then can still be those of the password. So Control with that click is a plain click.
* **After it** the next event has the modifiers that are down at that moment. If Shift is still held or Caps Lock was switched, the program sees that then. It is the state of
  the keyboard after the user came back with a press of the pointer, or after 2 seconds without a key. It does not say which keys were typed, how many or when. Only that Caps Lock
  is on, perhaps since the prompt, is a fact from that time, and every window that gets the keyboard is told it.
* **It never ends while a request is open.** After that, one of two things ends it: the user presses a button of the pointer in the window, or for
  `Limits.promptQuiet`, **2 seconds**, no key came while the window had the keyboard and nothing was left to read. The program can do neither. A second request
  makes it longer.
* **Why 2 seconds:** the gaps between the keys of a password are well below one second for most people, and who has no pointer has to wait this long.
  It is a judgement and not a measurement. A host can raise it for people who type slowly.
* **Without a request nothing changes.**

| How the request ends | Keys are held back afterwards | Tested with |
|---|---|---|
| The program withdraws | Yes | GNOME Shell |
| The deadline | Yes | GNOME Shell |
| An answer: `success`, `refused`, `cancelled` | Yes. After a success the user notices it only by typing at once | the mock and polkit. `success` and `cancelled`: GNOME Shell too |
| The agent, polkitd or the bus ends, or nobody took the request | Yes | the mock and polkit. The bus: the mock |
| The window closes, or the run ends by an error | Yes, in the next run of the same process, and in the one after it if nobody was done | GNOME Shell and the mock. The error: the mock |

**With GNOME Shell** (`scripts/test-auth.sh --shell`) 76 letters are typed for the prompt, and it goes away in the middle:

| Case | Letters that reach the window | Letters that the program gets |
|---|---|---|
| Control: `promptQuiet` of one nanosecond, the program withdraws | the last 50 to 52 | **All of them** |
| The program withdraws | the last 49 to 52 | 0 |
| The deadline of 2 seconds | the last 63 to 65 | 0 |
| Control: one nanosecond, the window closes and a new run opens another | the last 49 to 52 | **All of them**, or all but the first |
| The window closes and a new run opens another | the last 49 to 52 | 0 |

After the withdrawal and in the new run the program got a key again after waiting. After the deadline, and in a later new run, it got one after a press of the
pointer.

**From one run to the next.** The driver has one reference for the whole process ([`Driver/Wayland`](../LeanGtk/Driver/Wayland.lean)). It says that keys have to be
kept away, and has two counts of runs. There is no key, no text and no request in it. It is set before a question is sent and when a run ends too early or by an error
after a question. Only a run that ended in order after the user was done takes it back, and only if no other run is open and none set it in between. The time between the two runs
does not count.

**What is proved**, for every finite run, from both beginnings (`Hold.start`), as a first run and as one after a run that ended too early:

| Name | In short |
|---|---|
| `auth_keys_kept` | A request starts it. While it lasts no press, repeat or text passes, and a release only for a press that the program got |
| `auth_modifiers_kept` | While it lasts two events that differ only in the modifiers look the same to the program, also the press that ends it |
| `auth_keys_end` | It ends only without an open request, by a press of the pointer or by the quiet time after the last key |
| `auth_keys_back` | Both ways work, and the next press passes |
| `auth_keys_unasked`, `auth_keys_released` | In a process in which nobody asked everything passes. No key hangs |
| `wayland_keys_kept` | The Wayland backend keeps this rule in every run, for all events that its runtime handles. None of them has a modifier while a request is open, or before a press of the pointer has come |
| `auth_result_only` | Two sessions whose users type different things into the prompt: the program observes the same in both, if the outcome and its time are the same |
| `auth_session_backend` | Every run of the Wayland backend is a run of the sessions that `auth_result_only` compares |
| `auth_delivery_only` | In one state of the backend, other keys may wait for the program than do. If `Hold` keeps them away, all outputs are the same |

`auth_result_only` assumes that the service and the system isolate the prompt while it is open. Equal in both sessions, so public, are the time of the outcome and
the number, the times and the kind (key or text) of the keys that come to the window afterwards. Its [text](../LeanGtk/Spec/Privacy/AuthObservation.lean) lists what
it does not cover.

**Not proved:** that the system tells the driver the truth about what is left to read, that the shell gives the keyboard to its prompt, and that the driver takes
the right effects for requests. For that it uses the same `Door` that sends them. The reference between two runs is `IO` and only tested.

**Not proved either: two streams of bytes with different keys.** `auth_delivery_only` begins after the decoder, with one state of the connection. For the bytes one would
have to show for the seat, the session and the whole backend, and for frames that are cut at any byte, that they use the code of a key and the modifiers only to make
events. Three things of a key that is kept away do stay there:

* **Its serial.** If the program copies in that time, the request to the compositor has the serial of the last key. The compositor made that number itself, and no output
  for the program has it.
* **The modifiers and the lock keys** that are down. The program sees them with the first event after that time.
* **Which key is held.** Its repeats start the 2 seconds anew. Shift does not repeat, so with it the time can be over earlier.

**What stays open:**

* **A longer pause.** Who stops for more than 2 seconds in the middle of a password after the prompt has gone, and then goes on, types into the program.
  The same is true for a press of the pointer in between.
* **A second window in another thread.** Two runs at the same time are possible, and the mock test has them. A run that begins while the other one has asked begins without keys. **One that was
  open before does not learn of the request.** If it gets the keyboard when the prompt goes, its program gets the rest. That is by reading the code; this case was not tried.
  A `Program` alone cannot open a second window.
* **Another program.** If the window closes or the program ends, the shell gives the keyboard to another window. Nothing here can stop that.
* **X11, macOS and Windows** have no prompt of this kind here. A request gives `unavailable`, and no key is held back.
