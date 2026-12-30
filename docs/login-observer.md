# Who learns what about a password

This is the specification for [section 4](../review/PLAN.md#4-password-confidentiality) of the verification
campaign (X-6, C-5). It was written before the proofs. It says what an observer of a sign-in program sees,
what he may learn from it, and which of this is proved, tested or open. The program is
[App/Login.lean](../LeanGtk/App/Login.lean). The observer is
[App/LoginObserver.lean](../LeanGtk/App/LoginObserver.lean). The tests are in [Tests/App/Login.lean](../Tests/App/Login.lean)
and [Tests/App/LoginObserver.lean](../Tests/App/LoginObserver.lean).

**The claim that the milestone aims at:**

> Somebody who sees everything on the list below learns after every input how many characters the password
> field shows and where the caret stands. He learns the number, order and kind of the inputs, and whether the
> check accepted the password. He does not learn which characters were typed.

This is **not yet proved** for a whole run. L1 to L4 are repaired, with the rest that L4 names below. L5 is open.

## Leaks found

L1 to L4 have a test in the suite `app.login.channels` that fails with the old code.

| | What was visible | Repair |
|---|---|---|
| L1 | Control with an arrow key stopped at the words of the password. The caret showed where letters end and punctuation or spaces begin. | Repaired in `Route.editKey`: for a secret these keys go to its beginning and end. |
| L2 | A typed space scrolled the page if the field was inside a `ScrollView`. This showed the place of each space, and the field could lose the keyboard. Ordinary fields had the same fault. | Repaired in `Route.keys`: Space never scrolls while a field has the keyboard. |
| L3 | An edit that leaves the text as it was sent no message to the program, and only one window was drawn instead of all. Whoever may type could select one character of a saved password, type a guess and see whether it was right, one character after the other. | Repaired in `Route.changed` and `Route.pasted`: the editor of a secret reports every insertion, deletion, undo and redo, also one that finds nothing to do. Movements of the caret report nothing. So the message follows from the key alone. |
| L4 | The limit of a text counts bytes. Of two passwords with equally many characters one fitted and the other did not. The error named the exact number of bytes, and an error of typed text ended a native driver. | Repaired up to the rest below: public limits on the number of characters and on the bytes of one, one fixed error, and no driver ends with it. |
| L5 | **Open.** `Windows.Input.assist` can set the value of a password field. If the new value is the text that the field holds, the editor stays, with its caret and its undo history. Any other value gives a new editor with the caret at the end. So one attempt shows whether a guess for the whole password is right. | Not repaired. No bridge reaches it: AT-SPI, AppKit and UI Automation refuse to set a password (`AtSpi/Interfaces`, `Mac/Ax`). A host of its own that calls `assist` does. No test in the suite yet. |

The repairs of L3 and L4 are in [Event/SecretInput.lean](../LeanGtk/Event/SecretInput.lean) and hold for editors of
secrets only. An ordinary field still reports changes only, and still gives the error with its numbers.

**The limits of a secret.** A secret has at most `Limits.secretLength` characters (16 384) and no character of more than
`Limits.secretCharacterBytes` bytes (1 024). The product is `Limits.paragraphBytes`, so the limit on the bytes of
the text never decides (`secret_edit_class`). Every refusal is `Error.secretRefused`. A deletion, undo or redo is never
refused.

**What remains of L4:**

* One character of more than 1 024 bytes, such as a letter with hundreds of accents, is refused by itself. An
  observer who sees the refusal of a short text learns that there was such a character. The relation of 4b has to
  assume that no character is so large, or that both runs have one at the same input.
* Unfinished text of an input method has the same limits. Its length is not shown, so a refusal tells that it had
  more than 16 384 characters. A field for a secret is not offered to an input method.
* A program that lowers `paragraphBytes` alone gets the old limit on bytes back, though not the number. The product of
  the two limits of a secret must stay within `paragraphBytes`.
* A program that itself puts more than 16 MiB into the field gets no editor for it. This depends on the bytes. If such
  a text is set while the field has the keyboard, the error comes from the new view and is a failure.
* A new value that comes through `Windows.Input.assist` (`setValue`) is checked by `paragraphBytes` only, and one that is
  too long is dropped without a message. No bridge of the toolkit sends one for a password (L5).
* `UITest` stops at every error, also at a refusal. This is about tests, not about a running program.

Not a leak of the field, but a trap for programs:

* **An empty text is not a cleared field.** If the user deletes everything and the program then sets the text to
  "", the editor stays, and Control+Z brings the password back. A program must give the field a new identity
  (`.id`). `Login.Public.field` does this.
* **The bullets have a limit too.** A bullet takes three bytes. If a program lowers `paragraphBytes` below three times
  `secretLength`, the editor accepts a password whose picture is refused, and this error ends a native driver. It
  depends on the number of characters alone, so it tells nothing secret. The default limits leave room.
* **A shortcut on a plain letter** works while a password field has the keyboard, so its effect shows the letter.
  The sign-in program has no shortcuts. The same holds for `Sub.rawKeys` and `Sub.activated`.

## What is public

| Public | Why |
|---|---|
| The number of characters shown, after every input | The field draws one bullet for each. A character is an extended grapheme cluster. |
| Caret and selection, counted in characters | They are drawn. |
| How an edit changes the number | An accent typed after its letter adds no bullet. Deleting what stands between two halves of a flag joins them. So an observer who sees the inputs can tell that there **was** a combining mark. This is part of "the number after every input" and is not hidden. |
| The number, order and kind of the inputs | Every input is a turn of the runtime. Shift and a dead key are inputs of their own, so somebody who counts turns learns where a capital letter was typed. Somebody who sees only the screen does not. |
| Copy, cut and paste keys, and that a paste arrived | The request for a paste goes to the display server. |
| The answer of the check, once for each attempt | This is the purpose of the program. Each answer also excludes or confirms one password. |
| That an edit was refused | It depends on the number of characters, except for one character that is too large by itself (L4). |

**Secret:** the characters, their byte lengths, their widths and directions, their classes (letter, digit, space),
whether two of them are equal, and whether the password equals an earlier one.

## The channels

"Equal" means: equal in two related runs. "Absent" means: does not occur with `Login.profile`. "Trusted" means:
holds the secret, and must be shown to reach none of the other lines.

### Inside the process

| Channel | Where | What of the secret it has today | Rule and evidence |
|---|---|---|---|
| Messages (`text.set`) | `SecureField`, `Route.changed`, `Route.pasted`, `Windows.Output.processed` | The whole text. In general a program can send it anywhere (`review/Boundary.lean`). | Trusted. `Login.Msg.typed` wraps it as `Secret`. The **number** of messages reaches the loops (X11 asks whether `processed` is empty): equal, since L3 is repaired (`secret_typed`, `field_paste_once`; keys are tested). [A check](probes/login-observer.lean) lists who reads the messages. On Wayland `Config.controls` gives the messages to a function of the host. The host of this program must leave it out. |
| Model | `Login.Model.secret` | The whole text | Trusted. `Login.step_public`: the public part depends on it only through the check. |
| Retained view | `Handlers.secretInput`, a function in `State.tree`, `Route.State.root`, `State.declared` | The whole text | Trusted. All other properties are masked: `secret_values`, `Secret.field_props`. |
| Editor and undo history | `Route.State.editor` | Every former text, up to `Limits.undo` steps | Trusted. Every command records a step, also one that changes nothing, so the number of steps is public. It goes when the field loses the keyboard or its identity. |
| Composition and dead keys | `TextInput.composition`, `Editor.compose` | Unfinished text. No field of one line draws it. | Trusted. Preedit is not in the picture, so its length is not visible either. |
| Pressed keys | `Route.State.stream` | The key that is held now | Trusted. It goes with the release. |
| Validated events | `Windows.Output.events` | Keys and texts | Trusted: in this library only functions that serve statements read it, and no driver does. [A check](probes/login-observer.lean) goes through all definitions and finds planted readers. What an embedding host does with it is its own matter. |
| Rest of an input | `Machine.todo`, message queue | Messages with the text | Trusted, empty after the last turn of an input. |
| Logical histories | `Windows.History`, `X11/History` | Everything | Exist in proofs only. No production code writes them. |
| Selection by pointer | `Route.cursor` | Nothing: it uses the bullets | Equal |
| Caches of text, layout and layers, the last picture | `Runtime.Cache`, `Text/Fast`, `Graphics/Fast` | Nothing: their keys are masked text and display lists | Equal, follows from equal views |

### Out of a turn

| Channel | Where | What of the secret it shows today | Rule and evidence |
|---|---|---|---|
| Whole pictures | `Frame.present` | The number of characters | Equal. `secret_fields` for the field alone. The whole window with other controls: 4b.frame. |
| Partial pictures | `Presentation.present`, `Graphics/Damage` | The changed rectangle, from two display lists | Equal, since both lists are. Tested. |
| Which windows are drawn | `Output.frames` | Was L3 | Equal. Tested. |
| Titles and window options | `Frame.title`, `Frame.options` | Nothing in this program | Equal. The title depends on `Public` alone. |
| Windows added and removed | `Output.added`, `Output.removed` | Nothing | Equal |
| Pointer shape | `Output.pointers` | Nothing. It is the text beam over the whole field. | Equal |
| Focus | `Frame.focus` | Was L2 | Equal |
| Default accessibility | `A11y.derive` | One bullet for each character | Equal. `secret_fields`, `secret_values`. |
| Configured accessibility | `accessibilityLabel`, `accessibilityValue`, focus and protection policy | An own value is ignored for this role (`secure_value`). An own label is public text of the program. | Equal. `State.accessibility` uses the configured policy, `secret_fields` only the default one: 4b.frame. |
| Bridges for screen readers | AT-SPI, AppKit, UIA | Bullets. AT-SPI gives no caret and no selection for this role and refuses a value that is not bullets. | Equal, as functions of the tree. Only reviewed, not proved. |
| Errors | `Output.errors`, `Output.failures` | Was L4 | Equal, up to the rest of L4: one error (`secret_typed`), and never a failure (`secret_refusal_harmless`) |
| Refusals and denied receipts | `Output.refused`, `Output.records` | Was L4 for a paste. A denied command carries its class and no text (`Restricted.denial`). | Equal, up to the rest of L4 (`field_paste_refused`) |
| Diagnostics | `SecureField.debug`, `Stats.refusal` | Bullets; was L4 | Equal, up to the rest of L4. There is no log of events. |
| Frame requests, timers, wake times | `Output.plan` | Nothing in this program: it has no subscription and no animation | Equal |
| Number of turns | `resume` until not busy | The number of messages, so it was L3 | Equal |
| Termination | `Output.exit`, first failure | Was L4 | Equal |

### Requests to the outside

| Channel | Rule for `Login.profile` | Evidence |
|---|---|---|
| Write to the clipboard | Absent, for two reasons | `field_copy_secret`, `secret_copy`; class not granted |
| Primary selection | Absent. No code of the runtime offers it for a selection in a field. | Review; the class would be the same |
| Paste | Public request. The answer is a secret input. | `field_paste_private`, `field_paste_once`, `profile_paste_input`, `profile_paste_completion` |
| Read by the program | Absent | Class not granted; `profile_clipboard_callback` |
| Drag, URI, notification, dialog, announcement | Absent | Class not granted; `login_channels` for whole runs, `x11_profile_prefix_allowed` |
| Application effects, tasks, files, sound | Absent: the type of effects is `Empty`, and tasks are not granted | `login_channels`, and the types |
| Commands of the program | Absent: `update` returns no command | `login_no_commands` |
| Input methods | A secret editor is not offered to one | `mac_input_public`, `win_input_public`, `ibus_adapter_checked`. The Wayland backend has no input method. |

## The secret inputs

| Input | May differ in related runs | Must be the same |
|---|---|---|
| `text (.commit _)` | the text | the window |
| `text (.preedit _ _)`, `text (.replace _ _)` | text and cursor | the window |
| `key` of a character or of Space, without Control, Alt or Meta | the character, the physical key, Shift as a modifier | press or release, repeat, the part in a dead-key sequence |
| `pasted` | the text | window and ticket |
| `assist` with a new value for the field | the value | the request |
| everything else | nothing | everything |

This holds **only while the password field has the keyboard**. On a button, Space presses and "x" does not. So the
relation on inputs needs the public state. An input for any other view has to be the same in both runs.

The validator remembers which physical keys are held, and treats a second press of a held key in another way than a
press of a new one. So the physical keys of the two runs have to correspond one to one while they are held.

## What section 4 can claim, and what it cannot

**Section 4** is about a trusted program: it is the verified one, and the runtime and the driver run it as it is
written. It shows that this program and the toolkit have no channel that depends on the characters.

**Section 5** is needed for a program that is not trusted. `SecureField` gives the text to its program. Nothing here
keeps a program from sending it away, and `Login.Secret` does not do so either: a private constructor is a help for
the reader, not a boundary.

**Excluded, whatever is proved:**

* Physical time: how long a turn takes, and when keys are pressed. The time between keys is known to say something
  about them. The model has only the times that the host gives.
* The content of memory, swap space and core dumps. "Forgotten" means that no value of the state holds the text.
  Lean does not overwrite memory that it frees.
* The input pipeline of the system. On X11 every client can watch the keyboard and read the clipboard. A compositor
  sees all keys.
* An input method or a screen reader that is not trusted and sees keys in another way.
* The clipboard before the paste, and its history.
* The check itself. It gets the text. Its time and its own effects are its own matter.
* Somebody who looks at the keyboard.

## What exists and what is missing

| Part | Has | Missing |
|---|---|---|
| One edit | `secret_edit_class`, `secret_typed`, `secret_refusal_harmless`, `field_paste_once`, `field_paste_refused` | messages of the keys for deletion, undo and redo: tested only |
| One field, one picture | `secret_fields`, `secret_values` | the configured accessibility, other controls beside it |
| No copy | `secret_copy`, `field_copy_secret`, `scoped_copy_secret` | – |
| Requests by class | `profile_*`, `launch_handoff_allowed`, and for the sign-in program `login_channels` | – |
| The observer | `observe`, `login_observer_complete`, `login_observer_trusted` | – |
| One update | `Login.step_public`, `forgets`, `signOut_forgets` | – |
| The editor in two runs | – | equal caret, count and success for related edits (4b.edit) |
| One turn of the runtime | – | `login_public_step` |
| A whole run | `Windows.History.Run` gives the runs | `login_public_trace` |

After sign-out the **model** is that of a program that never had a password, up to the number of the field
(`signOut_forgets`). The **state of the runtime** is not equal to one that never had it: identities, the serial
numbers of user actions and the clock have moved on. These are public. The test takes every text that can still be
reached through views, editor and history, and finds none.

## The observer

`LoginObserver.observe` gives what one entry of a history shows. It has the pictures, titles, window options and errors
in full, the accessibility trees with the configured policy, every request with its content, and the kind of
the call with the reason for a refused one. Runs are compared entry by entry, so their length counts, and the exit
status and the errors show how a run ends (`look_failures`).

It leaves out the messages except for their number, the events, and the state of the machine that the lines "trusted"
name. `login_observer_complete` says that nothing else is missing from an output. Of a request that the sign-in program
cannot have it keeps the class alone (`Request.other`), and `login_channels` says that none occurs in a run.

The tests plant a leak in each channel and look for it: a title, an error, only the number in an error, a
scheduled action, the number of messages, a second window that shows the secret, a window that opens, the end of the
program, and a refused request.

**The observer sees one process from the driver's side.** What the backend makes of an output, such as the requests to the
display server, is not in it. The check above shows that no driver looks at the events. How the visible parts of an
output become requests is reviewed, not proved.

## Proposed types for 4b

```lean
/-- What an edit does to the visible part of a text. Defined with `TextBuffer.apply`, so it speaks about
the reference editor and not about an output of the runtime. -/
structure Shape where
  count : Nat
  anchor : Nat
  caret : Nat
  fits : Bool

/-- The inputs of the table above. The first argument says whether the password field has the keyboard. -/
inductive Input.Related : Bool → Windows.Input Msg Unit → Windows.Input Msg Unit → Prop

/-- Equal public parts, and equal shapes of the editors and of all steps of their undo histories. -/
structure Related (m n : Windows.Machine Model Msg Empty Unit lim) : Prop

def login_public_step : Prop :=
  -- related machines, related inputs, equal shapes of the edit, equal answers of the check:
  -- both steps succeed or both fail with the same error, the observations are equal, and the
  -- new machines are related. The same for `resume` and each host change.

def login_public_trace : Prop :=
  -- two values of `Windows.History.Run (some Login.profile) (Login.program account check)` with pairwise
  -- related inputs and equal answers have `es.map observe = fs.map observe`.
```

* The relation assumes something about **inputs** (equal shapes), and nothing about outputs. For texts of printable
  ASCII characters within the limit the shape depends on the lengths alone. This gives the example that
  related and different inputs exist.
* `Shape` has no field "the text has changed". It would hide a return of L3.
* `check` is the same function in both runs. The runs need equal answers at every `submit`, not equal passwords.
* Turns without a visible result stay in the trace. This is stricter, and is the reason why the number of inputs
  is public.
* The order is: 4b, 4b.edit, 4b.frame, 4b.step, 4c.
