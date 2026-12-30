# Hosting a LeanGtk window in an application effect system

Use `LeanGtk.App.Embed` when the host already owns a display surface, an
event loop and a reference monitor. The adapter handles one ordinary
single-window `Program Model Msg Fx Reply`. It needs no LeanGtk driver.
The host supplies decoded events, fonts, window dimensions and a monotone
clock. It receives pixels and typed requests.

## Keep the application's operation language

In a safe-pdf style host, let `Fx` describe requests such as rendering a
page or saving through a grant. Emit `Cmd.app fx` from the update function.
Translate that value into the host's own `Op` and let its usual monitor
authorize and interpret it in `App`. Keep the GUI adapter pure. The same
pattern works when the host's operation language has a different result
type for each operation. Package the result in a tagged `Reply` before
returning it to the session.

Here is a generic handler for one operation. Supply the host monad as
`M`, its monitored submission function as `submit`, and its trusted
desktop bridge as `desktop`. Both functions should enqueue work and route
completions back to the event loop.

<!-- code: Tests/Docs/Embedding.lean#dispatch -->
```lean
import LeanGtk.App.Embed

open LeanGtk

/-- Send an application effect to the monitor and everything else to the desktop. -/
def dispatch {M : Type → Type} {Msg Fx : Type}
    (submit : EffectId → Fx → M Unit)
    (desktop : Embed.Op Msg Fx → M Unit)
    (op : Embed.Op Msg Fx) : M Unit :=
  match op with
  | .app id fx => submit id fx
  | other => desktop other
```

No safe-pdf checkout or package dependency is required. This is an
adapter pattern for the host's interpreter. The toolkit cannot prove that
the supplied interpreter enforces the host's own policy.

## Drive one session

1. Create a fresh model and startup commands. Call
   `Embed.startChecked program cfg model commands`. It gives
   `.ok (session, batch)`, or the limit error of step 5 and no session.
   `Embed.start` gives the pair without the question. If its commands are
   over a limit, every later step fails until the end.
   Both use `Runtime.startOwned`. It skips `program.init`, so supply
   every startup command explicitly. Avoid keeping the model in a captured
   closure. Use well-formed limits and configure the font context, logical
   constraints and target pixel size for the window.
2. Consume the returned batch once. Present its damaged rectangles, handle
   diagnostics and blocked timer slots, and dispatch `batch.ops` in order.
   Apply `cancelTasks` even if a task was just scheduled. Treat `published`
   as a new committed scene even if no pixels changed. If `session.state.accessibility` is `none`, the window has no view, for
   example after a password field had to go and the next view could not be drawn. Then clear your accessibility tree too. Retain the latest
   session alone. Never dispatch its `deferred` suffix yourself.
3. If `batch.exit` is present, finish cleanup. Otherwise, while
   `session.more` is true, call `session.step .resume` and process its
   batch using the same rules. Each call consumes at most one runtime
   message budget. Yield to the host scheduler between budgets if needed.
   Queue external arrivals in the host until the continuation is drained.
4. Once idle, honor frame demand and `wakeAt` on the session's monotone
   nanosecond timeline. Submit `.clock now` when due. Always submit
   `.clock now` with a fresh reading before `.native e` for a pointer event
   (see "Protected buttons" below). Submit `.native e`
   for a decoded input from the trusted host event source, `.appearance a`
   for preferences or `.scale s` for a density change. Never fabricate
   user activation from document data. Do not spin on blocked commands.
   A completion, acknowledgement or timer can free capacity.
5. Every successful step returns `.ok (next, batch)`. A call in the wrong
   order returns `.error` without consuming input. Keep the original
   session and event, correct the ordering and retry.
   `.error (.limitExceeded kind n bound)` with the kind `commands`,
   `commandBytes`, `activations` or `nodes` means that the program asked for
   more than the session may keep. See the next section.

## Limits of a session, and limits of the host

A session keeps some things between two calls, and it bounds them itself.
Before a turn is kept, `Session.step` and `Embed.startChecked` ask five questions:

| Kept in the session | Limit | Default |
| --- | --- | --- |
| Commands that wait, with those that this turn decided | `Limits.commands` | 65 536 |
| Bytes of text in them | `Limits.commandBytes` | 64 MiB |
| Live user activations | `Limits.activations` | 65 536 |
| Messages that found no room in the queue of the session | `Limits.nodes` | 1 048 576 |
| Subscriptions, with the shortcuts of a `.commands` (`Sub.total`) | `Limits.nodes` | 1 048 576 |

A turn over a limit is an error. Nothing is cut, nothing is handed out, and you
still have the session from before. The drivers of the toolkit treat this as the
end of the program, and so may you.

- If you had submitted fresh input, the same input fails again until something else has
  made room: the end of a task, the answer to an effect, a timer, or for the
  activations a later `.clock`. You may submit those first and retry. Or submit
  `.native (.window .closed)` and drain the end. It is asked like any other input, so it
  is refused if the last commands of the program do not fit either. Then drop the session.
- If you had submitted `.resume`, `session.more` is still true. So no other input is
  accepted, and the same `.resume` fails again. Cancel your tasks and drop the
  session.

A turn with the exit code is never refused. So the last output cannot fail for a limit.
Every other turn is asked, also after `.closed` or `.disconnected`: answers to effects
can still come then, and a program could answer each with more commands.
`Session.ended` tells whether the exit code is out. Drop the session then.

`embed_step_admission`, `embed_backlog_bounded`, `embed_lists_bounded` and
`embed_backlog_progress` in `LeanGtk.Proofs` state this for every run of a session.

The session cannot see what the host keeps. The host must bound this itself:

- **Its queue of external arrivals**, which grows while `session.more` is true.
  Pointer moves may be joined (see "Protected buttons" for the condition).
  Presses, releases and keys may not be dropped.
- **Its own copies of `batch.ops`.** One batch has at most `Limits.commands`
  operations, and one more for a paste. The session holds at most
  `Limits.eventQueue` tasks and as many effects without an answer. But an
  operation without an answer (`.clipboardRead`, `.fieldPaste`,
  `.privileged` and `.announce`) leaves the session at once, and the next turn may bring
  as many again. If your desktop is slower than the program, limit what
  waits for it and refuse the rest. An unanswered read does no harm.
- **Replies.** Take one reply for each task and effect. A reply to an unknown identifier does
  nothing, but it waits in your queue.
- **Texts of the clipboard**, by `Clipboard.decode lim`. A `.clipboardReply message`
  is a value of the program, whose size the session cannot measure.
- **Batches and pixels.** `batch.present` belongs to the host after the
  call. Copy it to the window or drop it. Do not collect batches.
- **Startup.** The commands and the model that you pass exist before the check.
  The shortcuts of the runtime configuration are never counted.
- **Work of the program.** One call of `update` or of the scene runs to its end. No limit
  stops it or measures the model, an effect or what a function has captured.

## Protected buttons

A protected button takes a press only after the pointer has rested on it for
`Limits.secureDelay`. [protected-buttons.md](protected-buttons.md) says how an
application protects a button; here the setting is `routing.secure` in the `host`
of the runtime's configuration. The session has no clock of its own. It counts the rest
from the last `.clock` input, so the rule is as good as these readings:

- Read the monotone clock when a pointer event arrives, submit `.clock now`,
  and then submit the event. Do this for each move, crossing, scroll and press.
  Several events that arrived together may share one reading.
- Without this a press can come too early. Example: the last reading was 0 ms.
  The pointer reaches the button at 600 ms and the host sends no reading. The
  host then sends 610 ms and a press. The session sees a rest of 610 ms, but
  the real rest was 10 ms.
- A press counts as made when you read it. If it waited while your program was
  busy, the session cannot know that. The drivers for X11, Wayland,
  Windows and macOS check the time stamps of the display for this
  (`Spec.press_made`, `Spec.native_press_made`). A session does not.
- If the host skips waiting pointer samples, it must first ask
  `Runtime.Latency.allowed` and must call `Runtime.Latency.interrupt` after
  the skip. A session does not skip any by itself.

- A press that lasts `Limits.secureHold` (10 s) is cancelled by the `.clock` reading
  that reaches the limit. So submit a reading before the release too, or a longer
  press still counts. The limit is one of the deadlines of the session.

`Spec.secure_press_reachable_single` and `Spec.secure_hold_reachable_single` state
what is proved. Their times are the readings that the host submitted, not real time.

## Complete operations

| Operation | Host responsibility |
| --- | --- |
| `.app id fx` | Authorize the requested action. Return `.effectDone id reply` for a result, including a typed refusal, or `.acknowledge id` for a one-way effect. Either retires the slot. |
| `.task id job` | Schedule the pure computation `job.run ()` and submit `.taskDone id msg`. Respect cancellations. |
| `.privileged token action` | Honor host policy and current activation deadlines before any external action. Reject unsupported operations. A dialog request alone grants no file access. |
| `.clipboardRead k` | Validate and bound the text under host policy. Submit `.clipboardReply (k text)` only for an authorized, still-live read. |
| `.fieldPaste ticket` | The user pressed the paste key in a text field. Validate and bound the text as for `.clipboardRead` and submit `.pasteReply ticket text`. See below. |
| `.announce text` | Send permitted announcements to the accessibility bridge. |

Keep task and effect identifiers in separate tables scoped to the session.
Discard late callbacks from destroyed windows. For example, after an
`.app 0 renderPage` request, submit `.effectDone 0 (.rendered key image)`
to the originating session. The program's `onEffect` converts the reply
to a message. Its update should check the page generation before installing
the image. Use application effects for host-specific dialog replies or
other services that need typed completion.

## Copy, cut and paste in a text field

A text field with the keyboard handles Control+C, Control+X and Control+V
itself, or the same keys with Command. Copy and cut arrive as
`.privileged token (.clipboardWrite text)`, like a copy by the program.
Paste arrives as `.fieldPaste ticket`. Its text goes back to the field and
not to the program, so there is no message to make. This function answers
both kinds of read from the bytes of the clipboard. It also needs
`import LeanGtk.App.Clipboard`.

<!-- code: Tests/Docs/Embedding.lean#paste -->
```lean
/-- The answer to an operation that reads the clipboard. `none` if the operation reads nothing, or
if the bytes are no valid UTF-8 or longer than `lim.clipboard`. -/
def clipboardAnswer {Msg Fx Reply : Type} (lim : Limits) (bytes : ByteArray)
    (op : Embed.Op Msg Fx) : Option (Embed.Input Msg Reply) :=
  match op, Clipboard.decode lim bytes with
  | .clipboardRead reply, .ok payload => some (.clipboardReply (reply payload.text))
  | .fieldPaste ticket, .ok payload => some (.pasteReply ticket payload.text)
  | _, _ => none
```

Submit the answer with `session.step` once `session.more` is false. The
field inserts the text in the place of its selection as one undo step, and
the program hears the new text through the field's `onChange` message. A
text that does not fit is refused as a whole, with the reason in
`batch.errors`.

You may answer later, or never. An unanswered paste is in nobody's way: the
window goes on as usual, and the next press asks again with a new ticket. A
late answer does nothing if the field has lost the keyboard or is gone, if a
composition is open, or if a newer paste took its place. A second answer to
the same ticket does nothing either (`LeanGtk.Proofs.field_paste_stale`). A
host that ignores the operation loses only the paste.

A `match` on all cases of `Embed.Op` or `Embed.Input` needs the new case.

## No restricted applications

A session cannot run under a restricted profile. `Embed.startRestricted` takes one and always returns
`Error.unsupported`, so there is no session, no picture and no operation. The reason is the answer to
`.clipboardRead k`: the host makes a message from the text, and the session cannot check that this message
belongs to a live grant or was made from the text of that read. `LeanGtk.Proofs.embed_restricted_refused`
states both. `Embed.start` is for applications that the host trusts with its answers. Do not call it in place
of a refused start.

Use `Driver.runRestricted` for a restricted application. It runs on Linux X11 only. For any other host or
adapter (`.win32`, `.appKit`, `.linuxWayland`, `.embedded`) it fails before it opens a window or runs the
program (`Driver.runRestricted_refused`).

## What C-0 covers

`LeanGtk.Proofs.embedded_footprint` relates startup and accepted steps to
the native runtime. It checks the closed batch constructor, empty wire
output, retained state and exact retry suffixes. `embedded_effects`
proves that application effect IDs and payloads are the ordered projection
of the runtime's decisions. `embed_field_paste_asks` and
`embed_field_paste_reply` say the same of a paste into a text field: the
operation appears exactly for the request, with its ticket, and the answer
reaches the runtime with the same ticket and text. Denied commands produce diagnostics. The host
does not receive a second effect array to dispatch.

The repository's hygiene and capability scans check toolkit code. Audit
the host's display bridge, effect interpreter, task runner and input
provenance separately in the host project. The executable example in
`Tests/App/Embed.lean` uses a private model and exercises command pressure,
refusal, completion routing and continuation ordering without a display.
