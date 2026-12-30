# Who learns what about a password

This is the specification for [section 4](../review/PLAN.md#4-password-confidentiality) of the verification
campaign (X-6, C-5). It was written before the proofs. It says what an observer of a sign-in program sees,
what he may learn from it, and which of this is proved, tested or open. The program is
[App/Login.lean](../LeanGtk/App/Login.lean). The observer is
[App/LoginObserver.lean](../LeanGtk/App/LoginObserver.lean). The tests are in [Tests/App/Login.lean](../Tests/App/Login.lean),
[Tests/App/LoginObserver.lean](../Tests/App/LoginObserver.lean), [Tests/App/LoginRelation.lean](../Tests/App/LoginRelation.lean),
[Tests/App/LoginFrame.lean](../Tests/App/LoginFrame.lean) and [Tests/App/LoginOrigin.lean](../Tests/App/LoginOrigin.lean).

**The claim that the milestone aims at:**

> Somebody who sees everything on the list below learns after every input how many characters the password
> field shows and where the caret stands. He learns the number, order and kind of the inputs, and whether the
> check accepted the password. He does not learn which characters were typed.

One thing more is public: whether a limit in **bytes** refused a paste or a single character, because two texts with equally many
characters can differ in that. With the default limits this concerns only pastes that the field refuses anyway, and single
characters of more than 1,024 bytes.

This is proved for whole runs of two launches on X11, the ordinary one and the restricted one that allows kinds of requests
(`login_public_trace`, see "A whole run"). It is **not proved** for the other launches, among them the default restricted one. L1 to
L8 are repaired, with the rest that L4 names below.

## Leaks found

L1 to L4 have a test in the suite `app.login.channels` that fails with the old code. L6 and L7 have one in `app.login.relation`, L8 has one
in `x11.scopedClipboard`, `wayland.clipboard` and `win.clipboard`, and `app.old-view` tests their repairs, L6 for every kind of field.

| | What was visible | Repair |
|---|---|---|
| L1 | Control with an arrow key stopped at the words of the password. The caret showed where letters end and punctuation or spaces begin. | Repaired in `Route.editKey`: for a secret these keys go to its beginning and end. |
| L2 | A typed space scrolled the page if the field was inside a `ScrollView`. This showed the place of each space, and the field could lose the keyboard. Ordinary fields had the same fault. | Repaired in `Route.keys`: Space never scrolls while a field has the keyboard. |
| L3 | An edit that leaves the text as it was sent no message to the program, and only one window was drawn instead of all. Whoever may type could select one character of a saved password, type a guess and see whether it was right, one character after the other. | Repaired in `Route.changed` and `Route.pasted`: the editor of a secret reports every insertion, deletion, undo and redo, also one that finds nothing to do. Movements of the caret report nothing. So the message follows from the key alone. |
| L4 | The limit of a text counts bytes. Of two passwords with equally many characters one fitted and the other did not. The error named the exact number of bytes, and an error of typed text ended a native driver. | Repaired up to the rest below: public limits on the number of characters and on the bytes of one, one fixed error, and no driver ends with it. |
| L5 | `Windows.Input.assist` could set the value of a password field. If the new value was the text that the field held, the editor stayed, with its caret and its undo history. Any other value gave a new editor with the caret at the end. So one attempt showed whether a guess for the whole password was right. | Repaired in `A11y.supports`: a field for a secret does not offer `setValue`. The request is refused for every value alike, and the program stays as it was (`secret_assist`). No bridge reached it before: AT-SPI, AppKit and UI Automation refuse to set a password. A host of its own that calls `assist` could. |
| L6 | If the program could not make its windows after an edit, the old ones stayed on the screen, with the password from before the edit. The next picture, for a caret that moved or an exposed window, compared the text of the editor with it. If they were equal the editor stayed, and otherwise it was made anew with the old password and the caret at the end. So whoever wrote over one character of a password saw whether it was the same one. The sign-in program did this if the title "Welcome, …" was longer than `Limits.paragraphBytes`. Any program with a `SecureField` whose `scene` can fail did it too. | Repaired in `Route.present`: only a view that the program has made after its last message may replace the text of an editor (`Runtime.Renewal`). An older view is drawn, but nothing is compared with it: from one view to the next it keeps every editor, in every run of every program (`editor_kept`). The next view that the program can make gives the field its text again. An editor that is made while an old view is on the screen is L7. |
| L7 | A view that cannot be made leaves the old one on the screen, also if only this window was too large to draw. If the password field then lost the keyboard and got it back, its new editor began with the password of the old view. The next view that could be made compared the two. If they were equal the editor stayed, with its caret and its undo history, and otherwise it was made anew with the caret at the end. So again it showed whether the program's password was still the old one. | Repaired in `Route.present`: the router knows that the view on the screen is out of date (`State.behind`), and marks each editor that is made from it (`Editor.stale`). The next new view makes a marked editor of a secret again, without a comparison, whatever was typed since. Nothing but such a view removes the mark. This holds in every run of every program (`editor_renewed`). |
| L8 | If the text of a paste was too long for the clipboard, the refusal named its size in bytes. With the number of characters, which is public, that tells how many of them are outside ASCII. The reason was in the receipts of the output and in `Stats.refusal`. This was so on X11, for every kind of launch, on Wayland and on Windows. | Repaired where the loops report it: when the read for a text field fails, for whatever reason, the reported reason is the fixed `Clipboard.noText`, as it was on macOS before (`x11_paste_silent`, `wayland_paste_checked`, `win_field_paste_read`, `mac_pasteboard_caller`). It is so for all fields. |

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
* `UITest` stops at every error, also at a refusal. This is about tests, not about a running program.

**What a user can meet while an old view is shown.** After a view that failed, a field that keeps the keyboard shows what was
typed. A field that is left and entered again shows the text of the old view, so a password field has the old number of
bullets, and typing goes on from that text. The program gets the result as an ordinary edit. This was so before the repair,
and ordinary fields do the same. The next new view then gives the field the text that the program has. A password field also
loses its undo history there and has the caret at the end. An ordinary field keeps both if its text is that of the program.

**When no old view is left.** After a logout whose view cannot be drawn, for example in a window that is too large for a picture,
the old view still had the password, and so had its editor with the undo history. Nobody could see it, but it stayed until the next
picture. Now the old view is withdrawn if a password field of it is not in the new one: only its picture is left
(`presentation_withdrawn`). This is not done after a declaration that is refused, because then nobody knows which fields the
program still has. So a program whose windows are refused after a sign-in keeps the password in the old view until the next
declaration that is accepted (a test in `app.login.trace`). A logout does not end like this: the program can declare its windows
then in every run (`Login.logout_declared`, a lemma), so afterwards the machine has no password (`login_logout_forgets`).

**Every place that reads the text of a view.** L6 and L7 were two cases of one fault: something read a view that was older than
the program's text. This list was made by reading `Route`, `Host`, `Runtime` and `Windows` for every use of the text of a
view or of a declaration. It is not a theorem. The private text of a `SecureField` (`Handlers.secretInput`) is read at one
place only, `Route.syncEditor`. All others see the bullets.

| Place | Can the view be older than the program's text? | What an observer sees then |
|---|---|---|
| A new view goes to the router (`Route.present`, `syncEditor`) | Yes, if the program could not declare its windows. | Nothing: such a view is compared with no editor (L6). A new view is compared with unmarked editors only (L7). |
| A field gets the keyboard, by Tab, a click, a command or a screen reader (`focusAt`, `requestFocus`) | Yes, until the next new view. | The field shows the old number of bullets and has its caret at their end. Both are public. The editor is marked (L7). |
| The same view loses and regains the keyboard within one input | No. The machine takes no input while messages wait. In a driver for one window this is the duty of the caller (`Runtime.continuation`). | – |
| Undo and redo | They read the editor alone. Its history begins with the text of the view from which it was made. | In a marked editor undo stops at the old text. Its number of characters is public. |
| A click or a drag puts the caret (`cursor`, `dragSelection`) | Yes. The place is looked up in the bullets of the view on the screen, not in the text of the editor. | The caret follows from the point and the two numbers of characters. |
| Copy, cut and paste | They read the editor alone. A field for a secret offers no copy and no cut. | As with a new view |
| Messages that come back or wait (`Host.offer`, `.retry`) | They carry the text of the editor at the time of the edit and the handler of the view of that time. | Their number. The program ignores an edit of a field that has gone. |
| Drag and drop | What is dragged is the text that a view offers for it, never the text of a field. Yes, it can be old. | A `SecureField` offers none. |
| The new tree is compared with the last one, for animations (`Snapshot`, `Transactions`) | Yes, always: this is its purpose. | It compares the bullets. The private text is a function and is not compared. |
| Accessibility tree and actions (`A11y.describe`, `Windows.Input.assist`) | Yes. A screen reader hears the view and not the editor. An action is refused if the description of the view has changed since. | The number of bullets. A `SecureField` cannot be set (L5). |
| Fields with several lines (`syncMultiline`, `EditorInput`) | Yes, as for a field with one line. While the text of the editor differs from that of the old view, keys that need its lines, such as the arrows, are refused with "stale editor layout". | This is no field for a secret. |

**Looked for and not found: a picture between an edit and its message.** The editor is compared with the text of the
program when a window is drawn. If a window were drawn while the text of an edit still waits (more messages than
`Limits.msgsPerFrame`, or a full queue), the editor would stay for one password and be made anew for another. This does
not happen: a turn that leaves work ends before it draws (`Windows.resume`), and a window with a waiting message is
such work. A test runs two passwords with one message for each turn and three foreign messages before each edit.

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
| Pressed keys | `Route.State.keyboard` | Nothing: only the Enter or Space that pressed a control, never a key for the field | Equal |
| Validated events | `Windows.Output.events` | Keys and texts | Trusted: in this library only functions that serve statements read it, and no driver does. [A check](probes/login-observer.lean) goes through all definitions and finds planted readers. What an embedding host does with it is its own matter. |
| Rest of an input | `Machine.todo`, message queue | Messages with the text | Trusted, empty after the last turn of an input. |
| Logical histories | `Windows.History`, `X11/History` | Everything | Exist in proofs only. No production code writes them. |
| Selection by pointer | `Route.cursor` | Nothing: it uses the bullets | Equal |
| Caches of text, layout and layers, the last picture | `Runtime.Cache`, `Text/Fast`, `Graphics/Fast` | Nothing: their keys are masked text and display lists | Equal, follows from equal views |

### Out of a turn

| Channel | Where | What of the secret it shows today | Rule and evidence |
|---|---|---|---|
| Whole pictures | `Frame.present` | The number of characters | Equal. `secret_fields` for the field alone, `login_frame_next` for a whole window with all other controls. |
| Partial pictures | `Presentation.present`, `Graphics/Damage` | The changed rectangle, from two display lists | Equal (`login_frame_next`) |
| Which windows are drawn | `Output.frames` | Was L3 | Equal. Tested. |
| Titles and window options | `Frame.title`, `Frame.options` | Nothing in this program | Equal (`login_frame_views`). The title depends on `Public` alone. |
| Windows added and removed | `Output.added`, `Output.removed` | Nothing | Equal |
| Pointer shape | `Output.pointers` | Nothing. It is the text beam over the whole field. | Equal for related machines (`login_frame_now`) |
| Focus | `Frame.focus` | Was L2 | Equal for related machines (`login_frame_now`) |
| Default accessibility | `A11y.derive` | One bullet for each character | Equal. `secret_fields`, `secret_values`. |
| Configured accessibility | `accessibilityLabel`, `accessibilityValue`, focus and protection policy | An own value is ignored for this role (`secure_value`). An own label is public text of the program. | Equal with every policy that does not look at the private text (`login_frame_now`). |
| Bridges for screen readers | AT-SPI, AppKit, UIA | Bullets. AT-SPI gives no caret and no selection for this role and refuses a value that is not bullets. | Equal, as functions of the tree. Only reviewed, not proved. |
| Errors | `Output.errors`, `Output.failures` | Was L4 | Equal, up to the rest of L4: one error (`secret_typed`), and never a failure (`secret_refusal_harmless`) |
| Refusals and denied receipts | `Output.refused`, `Output.records` | Was L4 and L8 for a paste. A denied command carries its class and no text (`Restricted.denial`). | Not equal if only one of the two pasted texts is above `Limits.clipboard` in bytes: then only that one is refused, and this is public (see below). If both or neither are above, equal up to the rest of L4 (`field_paste_refused`, `x11_paste_silent`). |
| Diagnostics | `SecureField.debug`, `Stats.refusal` | Bullets; was L4 and L8 | As for the refusals, whose number and first reason `Stats` has. There is no log of events. |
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
| `text (.commit _)` | the text | the window, and the number of characters and the caret after it |
| `text (.preedit _ _)` | text and cursor | the window, and whether the field takes it |
| `text (.replace _ _)` | both texts. A field for a secret ignores them. | the window |
| `key` of a character or of Space, without Control, Alt or Meta | the character, the physical key, Shift as a modifier | press or release, repeat, the part in a dead-key sequence and the kind of step it makes there |
| `key` for Backspace or Delete | nothing | everything, and the number of characters after it |
| `pasted` | the text | window and ticket, whether it is above `Limits.clipboard`, and the number of characters after it |
| `assist` with a new value for the field | nothing: the value does not matter, as every value is refused (L5) | everything |
| a message that the host itself brings (`service`, `taskDone`, an answer from the clipboard, a drop) | nothing | everything. If it is an edit of the password, its text is that of both editors or of neither (`Login.Fits`). The program has no task, effect or drop, so its host has no reason to bring one. |
| everything else | nothing | everything |

This holds **only while the password field has the keyboard**. On a button, Space presses and "x" does not. So the
relation on inputs reads the focus from the machine (`Login.typing`). An input for any other view has to be the same
in both runs. There are two exceptions. The release of a key that types may differ also after the focus has moved.
And an answer to a paste that nobody waits for any more may have any text.

**What is assumed.** Two lines above speak about the number of characters **after** an edit: one for an insertion
(`Shape.insert`) and one for a deletion (`Shape.delete`). Both are assumptions about the reference editor
`TextBuffer.apply`, and not about an output of the runtime. They do not follow from the lengths of the texts, because an
accent joins the letter before it. They say what the observer learns from an edit. For texts of **plain** characters
(`PlainChar`: joins no neighbour, ends no line) both hold as soon as the lengths are equal, up to the limits
(`login_relation_plain`). The 95 printable ASCII characters are plain, by the same statement. The proof goes through the
tables of Unicode once ([Text/Unicode/TableFacts.lean](../LeanGtk/Text/Unicode/TableFacts.lean)).

**A paste above the limit of the clipboard** (`Limits.clipboard`, in bytes) is refused and visible as such. So of two
long texts with equally many characters one may be refused and the other not. With a limit of 40 bytes, 30 letters "x" are
pasted and 30 letters "é" are refused. This remains public. What the refusal no longer tells is the size, nor whether
the text was too long, was no UTF-8, came too late or did not come (L8).

* The price is that a developer does not learn from `Stats` or a log why a paste into a field failed. A read or a copy that
  the program asks for keeps its exact reason.
* A paste that never reaches the clipboard has a reason of its own: a launch without the right to paste, or on Wayland no
  selection. That was decided before there was a text. A text that came and that the field refuses gives
  `Error.secretRefused`, so an observer can tell the limit of the clipboard from the limits of the field.
* `login_public_trace` is about the entries of the `Windows` runtime. A read that fails on the wire gives no such entry with
  a reason. The X11 loop puts the refusal in front of the receipts of the output afterwards (`Multi.State.clipboard`,
  `Multi.State.grant`), so that statement does not cover it. `x11_paste_silent` does, for one step of the loop. That
  the loop passes these receipts on as they are is tested, not proved.
* The end of a transfer is a time. A read has `Limits.activationWindow`, 5 seconds, from the press of the key. An owner of the clipboard
  that sends a long text slowly in parts can pass this time where a shorter text does not. So the time of the answer, and whether it is a
  refusal, can depend on the number of bytes. This is physical time, which is excluded below.

**Physical keys.** The validator remembers pressed buttons of the pointer and no keys. One key alone is remembered, the
Enter or Space that pressed a control (`Route.State.keyboard`), until its release. So the physical keys of the two runs
need not correspond. A key may differ only if no control waits for its release.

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
| One field, one picture | `secret_fields`, `secret_values` | – |
| All windows, one moment and one picture | `login_frame_now`, `login_frame_next`, `login_frame_views`, `login_frame_settings` | – |
| No copy | `secret_copy`, `field_copy_secret`, `scoped_copy_secret` | – |
| Requests by class | `profile_*`, `launch_handoff_allowed`, and for the sign-in program `login_channels` | – |
| The observer | `observe`, `login_observer_complete`, `login_observer_trusted` | – |
| One update | `Login.step_public`, `forgets`, `signOut_forgets` | – |
| Two runs | `login_relation_start`, `login_relation_focus`, `login_relation_reflexive`, `login_relation_plain`, `login_answers` | – |
| The editor in two runs | `secret_pair_edits`, `secret_pair_messages`: equal caret, count, success and number of messages, for every step of the undo history | – |
| The host between two turns | `login_step_changes`, `login_changes_exact`: every `History.Change` | – |
| The steps around a window | `login_step_accept`, `login_step_declare`, `login_step_commands`, `login_step_close` | – |
| One window in a turn | `login_step_window`, `login_step_level`, `login_step_end`, `login_step_telling`, `login_step_publish`; their conditions for every run: `login_step_run`, `login_step_shown`, `login_step_drawable` | – |
| What one run keeps | `login_origin`, `login_origin_needed`, `login_origin_settings`: in every machine of a run only the password field sends an edit of the password | that a waiting edit has the text of the editor; that the editor holds no line ends |
| One turn of the runtime | `login_public_step`: `step` and `resume` | the launches that are not covered (see below) |
| A whole run | `login_public_trace`, `login_trace_inputs` | the launches that are not covered (see below) |
| The machine after a logout | `login_logout_forgets`, `login_signOut_forgets` | what the pointer holds and running transitions: tested only |

After sign-out the **model** is that of a program that never had a password, up to the number of the field
(`signOut_forgets`). The **state of the runtime** is not equal to one that never had it: identities, the serial
numbers of user actions and the clock have moved on. These are public.

**The machine after a logout** (`login_logout_forgets`, `login_signOut_forgets` in
[Spec/Privacy/LoginLogout.lean](../LeanGtk/Spec/Privacy/LoginLogout.lean)). In every ordinary or class-only run, as soon as the
machine waits for an input again, no text of the password is in the model, in the password fields of the declaration and of the
views, or in an editor with its history and composition. No message waits, and the clipboard slot has at most a request to paste. The
same holds after "Cancel" while nobody is signed in. The statement does **not** cover:

* the picture on the screen, which may show the old bullets until the next one;
* what the pointer holds or is over. It has handlers and at most the message of a button, and none with typed text. This was read and
  tested, not proved;
* transitions that still run, and labels and handlers other than those of the password field;
* the default restricted launch on X11 with a grant for each transfer, Wayland, a host with one window, and an application that is
  ending;
* the memory of the process: what is freed is not overwritten.

The test `app.login.trace` also walks through the whole memory of the machine after each way out, in all three launches on X11, and
finds no text of the password. It checks that real runs meet the conditions of the two statements.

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

## The relation of two runs

[App/LoginRelation.lean](../LeanGtk/App/LoginRelation.lean) and [Event/SecretShape.lean](../LeanGtk/Event/SecretShape.lean)
have the definitions. No running code uses them.

* `Login.Related m n`: the two machines differ in the characters of the password alone. The secret can be in the
  model, in the views that are kept, in the editor, and in messages or a paste that wait. The views are equal after
  bullets have been put in the place of the private text. The editors have equal outlines: the number of characters, the
  caret and the selection, for the text and for every step of the undo history. Everything else is equal,
  also what the definition does not name (`rest`).
* `Login.Input.Related m n i j`: the table above. `Login.Change.Related` is the same for what the host does between two
  turns.
* `Login.answers check model messages`: what the check says at each attempt. Two runs need **equal answers at every
  attempt**. They need not have equal passwords, and the two checks may be different functions. This is stronger than a
  theorem for one check, and it speaks about these runs and not about all texts.

One clause of `Login.Related` is not obvious. The runtime keeps an editor if its text is that of the new view, and
else makes a new one with the caret at the end. So the relation asks whether the editor is up to date in both runs or in
neither (`settled`). It asks nothing about a marked editor (L7), because the next new view makes that one again in both runs.
Two alike machines have equal marks (`Editor.Alike.stale`). All this is part of the relation, and every turn keeps it
(`login_public_step`).

## What two related machines show

[App/LoginFrame.lean](../LeanGtk/App/LoginFrame.lean) has the definitions and
[Spec/Privacy/LoginFrame.lean](../LeanGtk/Spec/Privacy/LoginFrame.lean) the statements.

* **Now** (`login_frame_now`): the title, the picture, the focus, the accessibility tree and the shape of the pointer are
  equal for each window.
* **Next** (`login_frame_next`): the publisher draws both windows. The changed rectangles have equal places and equal
  pixels, for a part of the window, for the whole and in full screen. If a view cannot be drawn, neither can the other.
  This is about what is drawn. The focus and the state of the router after the publication belong to 4b.host.
* **All views of the program** (`login_frame_views`): only the private text of the password field differs. So the
  statement before it applies to both windows of the program.

The reason is a general one and not a property of this program. Layout, paint, animation, scrolling and
accessibility never read the private text of a view. For each of them a lemma `…_cover` says so for any view, beside the
function itself. Only the router reads it, when it makes the editor.

### What the host must leave out

**Settings.** The configuration of the host has functions that get a whole view, with the private text in it, and others
that get keys, texts or messages. `Login.Quiet` lists what they must not do. The ordinary configuration is quiet
(`login_origin_settings`).

| Setting | Rule | What a test sees without it |
|---|---|---|
| `focusable`, `accept` (`Login.Discreet`) | do not look at the private text | the focus in the accessibility tree at once, or after the next click |
| `recognizers`, `onGesture` | do not look at the private text, and send no edit of the password | a click tells the program about the password |
| `handler`, `keyReply` | are the ordinary ones. They get every new text and every key that the field leaves. | a new text or Escape does something for one password alone |
| `shortcuts` | none on a key that types without Control, Alt or Meta | the letter of the shortcut shows itself |
| messages of `shortcuts` and `activated` | are no edit of the password | the edit suits one of the two editors |

`Quiet` also asks for an empty list of subscriptions in the settings. The runtime does not read that list, so no test
can show a need. It is there because the statement about the settings speaks of all their messages.

**Messages.** The host can bring messages of its own: `service`, `taskDone`, an answer from the clipboard, a drop. An
edit of the password among them must have the text of both editors or of neither (`Login.Fits`). Otherwise the next
picture keeps the editor with its caret in one run and makes a new one in the other. A test shows this. For
`login_origin` it is enough that such an edit is for the main window and for a field that has existed.

## What one run keeps

[App/LoginOrigin.lean](../LeanGtk/App/LoginOrigin.lean) has the definitions and
[Spec/Privacy/LoginOrigin.lean](../LeanGtk/Spec/Privacy/LoginOrigin.lean) the statements.

The editor of a field of one line has a text without line ends, now and in every step of its undo history. This holds for
every program and every window ([Spec/Correctness/SingleLine.lean](../LeanGtk/Spec/Correctness/SingleLine.lean)). So the
field sends exactly the text of the editor, and two editors with equal outlines give messages with equal numbers of
characters.

`Login.Related` compares two machines. It does not say that a run of the program reaches them. If all windows of two related
machines hear one more subscription, they are still related (`login_origin_needed`). If this subscription sends
`typed 0 "abc"` for some key, the observer sees a difference after this key, because the text suits one of the two
editors. A test runs this.

`login_origin` closes this gap for one run alone, with quiet settings. In every machine of the run, each view that is kept or
declared is a password field of the main window with the handlers of the program, or it has no private text and sends no
edit. Each waiting message is no edit, or one from the main window for a field that has existed. No subscription, timer or
setting sends any other. The general part is for any program (`Windows.History.Run.every` in
[App/Origin.lean](../LeanGtk/App/Origin.lean)).

## What one turn does, and what of it can be seen

This is the checklist for the proof of a turn (4b.host and 4b.turn) and for an audit. It has every part of `Host` and
`Runtime` that a turn runs, in the order in which it runs. "Lemma" names the theorem about two runs that covers the row, or says **open**
and which task has it. A row stays here also if nothing covers it in the end.

**The sign-in program has two windows, so its turns are those of `Windows`** and not `Runtime.stepWith`. A turn of `Windows` uses
the parts below. The result will not speak about a program with one window in the driver for a single window: three functions of
that driver, `Runtime.finish`, `Runtime.allow` and `Runtime.permit`, are not covered.

| # | What happens | Where | What an observer can see of it | Lemma |
|---|---|---|---|---|
| 1 | The input gets its window. The shared timers and frames see the clock. | `Windows.accept`, `Host.clock` | errors, wake-up time | `Host.clock`: `Host.clock_alike`, in `login_step_window`. `Windows.accept`: `login_step_accept`, for every kind of input |
| 2 | The window gets the model and the next serial number for a user action. | `Machine.single` | nothing at once | `Login.Related.single`, in `login_step_window` |
| 3 | A drag that waits goes to the router. | `Runtime.State.dispatchHost` | nothing | `Runtime.dispatchHost_alike`, in `login_step_window` |
| 4 | A new scale becomes messages about the new size. | `Runtime.State.heed` | the number of messages, one error with a fixed text | `Runtime.heed_alike`, in `login_step_window` |
| 5 | The input is done: an event, the answer to a paste, the clock, the answer to a task or an effect, the appearance, messages that come back. | `Host.input` | errors, refusals, focus, shape of the pointer, the request for a paste | `Host.input_alike` and `Login.intake_alike`, in `login_step_window`. The router's part is `login_route`. |
| 5a | A cut that the profile forbids is done without the edit, in place of row 5. | `Restricted.cutInput` | as row 5 | `Windows.Restricted.cutInput_alike`, in `login_step_window` |
| 6 | New messages go into the queue. What finds no room goes back. | `Host.offer` | the number of turns. The limit counts messages, not bytes. | `Host.offer_alike`, in `login_step_window` |
| 7 | Timers and frames | `Host.reconcile`, `Host.due`, `Host.clock` | wake-up time, one error with the number of timers that found no room | `Host.clock_alike`, in `login_step_window` |
| 8 | One portion of messages is taken. Messages of views that have gone are dropped. | `Host.drain`, `Portion.messages` | the number of messages | `Host.drain_alike` and `Host.messages_alike`, in `login_step_window` |
| 9 | The program takes them. An attempt asks the check. | `Snapshot.fold`, `Login.step` | the answer of the check, by the next picture | `Login.steps_alike` and `Login.model_secret`, in `login_step_window`. Both ask for equal answers of the check. |
| 10 | Commands. This turn has none of the program. What copy and cut ask for waits for row 16. | `Commands.run` | receipts, clipboard | `Runtime.update_alike`, in `login_step_window`. That none waits after the messages: `login_step_commands` |
| 11 | Drags that commands start | `Runtime.update` (`stageDrags`) | errors | `Runtime.update_alike`, in `login_step_window` |
| 12 | Animations and scrolling. This reads the kind of the events, not their keys or texts. | `Runtime.animate`, `ScrollMotion.State.update`, `Output.applyTo` | wake-up time, the next picture, errors | `Runtime.update_alike`, in `login_step_window` |
| 13 | Size, scale, appearance, a request to close | `Runtime.window`, `Runtime.update` (`scaleContext`) | size, end of the window, the next picture | `Runtime.update_alike`, in `login_step_window` |
| 14 | What makes a new picture necessary: messages, hover, focus | `Runtime.update` (`dirty`) | whether a picture comes | `Runtime.update_alike`, in `login_step_window` |
| 15 | After rows 5 to 9 the last waiting edit of the password has the text of the editor (`Login.settled`). | `Route`, `Login.latest` | nothing at once. If it failed, the caret would show it in the next picture. | `login_step_level`, for every input. `login_step_run` and `login_step_shown` prove its conditions for every run. That no later input brings an edit: `Login.Reached.sole`. The editor of a window that this turn does not serve: `Login.staged_related`. A screen reader's press is a waiting message, and its focus comes with the publication (`login_step_publish`). |
| 16 | The commands that wait are carried out. | `Windows.flush` | receipts, errors, the request for the clipboard. The limit counts the bytes of texts that commands contain. | `login_step_commands`: there are none, so nothing is done. The second flush, when the last window has closed, has none either (`Windows.publication_whole`, in `login_public_step`). |
| 17 | The new declaration: which windows open, close and stay | `Windows.decide`, `arrange`, `register` | windows, errors of a declaration | `login_step_declare`. The shared timers and frames: `Windows.registering_alike`, a lemma. |
| 18 | A window ends. | `Runtime.shutdown`, `Host.close` | cancelled tasks, errors, the number of turns | `Runtime.shutdown_alike`, in `login_step_end`. The router's part is `login_route`. |
| 19 | A declaration was refused, and the old view stays. | `Runtime.State.keepView` | nothing new is drawn | `Runtime.keepView_alike`, in `login_step_end` |
| 19a | A new view without the old password field cannot be drawn, so the old one is withdrawn. | `Runtime.withdrawFrame`, `Route.withdraw` | no focus, nothing for a screen reader, one error, cancelled tasks, messages of views that go | `Runtime.withdrawFrame_related`, in `login_step_publish`. What is left: `presentation_withdrawn` |
| 20 | A window is drawn and its view goes to the router. | `Runtime.publishWindow` | picture, title, focus, accessibility, errors, cancelled tasks, messages of views that appear | `login_step_publish`, with all of `Runtime.Publication` (`Runtime.publishWindow_related`). The picture alone: `login_frame_next`. That the turn draws the same windows in both runs is row 17, and all windows together are `Login.publishes`, in `login_public_step`. |
| 21 | The editor of the password stays or is made anew (`Route.State.keepsText`, `Login.settled`). | `Host.present` | caret and selection in the next picture | `login_step_publish`: in both runs or in neither, before and after the publication. `login_step_drawable` proves its conditions about one window for every run. |
| 22 | The next wake-up | `Runtime.schedule`, `Host.plan`, `Windows.finish` | wake-up time, whether a picture is wanted, the end of the program | `Runtime.schedule_alike`, in `login_step_end`, for one window. The rest: `login_step_close`. The time of the router is in `login_route`. |
| 23 | Shape of the pointer, requests for a paste | `Windows.point`, `Windows.ask` | both | `login_step_close`. The shape for alike windows is in `login_frame_now`. |
| 24 | Limits for the whole turn | `Machine.allow`, `Machine.permit` | an error that contains a number: of commands, their bytes, user actions, or waiting messages | `login_step_close`: the same answer, with the same number. The lemma for each number is in `LeanGtk/App/LoginTurn/Machine.lean` (`weight_alike`, `activations_alike`, `unread_alike`, `subscribed_alike`). |

**Limits in bytes.** Three can meet the password. The limits for a text and for the clipboard (`paragraphBytes`, `clipboard`) end
in the one fixed error `secretRefused`. The third is about a text that the program itself puts into the field. This is the
known rest of L4, and belongs to row 20.

## Which launches are covered

No executable of this repository starts the sign-in program. The tests run it without a display, as an ordinary program and
with `Login.profile`. A user of the library can start it in these ways:

| Launch | Runtime | Covered by the statements about runs |
|---|---|---|
| X11, ordinary (`App.run`) | `Windows.History.Run` without a profile | yes |
| X11, restricted by kinds of requests (`.classOnly`) | `Windows.History.Run` with a profile | yes |
| X11, restricted, **the default** (`App.runRestricted`), also in the sandbox | `Windows.Restricted.Scoped`, a grant for each transfer of the clipboard | **no** |
| Windows and macOS (AppKit) | They refuse a program with several windows, and this one declares two. | nothing runs |
| Wayland, embedded, without a display with one window | `Runtime`, for one window | **no** |

"Statements about runs" are `login_origin`, `login_route_run`, `login_step_telling`, `login_public_step` and `login_public_trace`. The
statements about one call, one window or two machines hold for each machine with their conditions, whatever launched it.

The default launch cannot simply be mapped to a run of `Windows`. The sign-in program has no clipboard commands, but its field
takes pastes, and `Login.profile` allows them. There the default launch goes another way: the request becomes a grant, a second
request is dropped from the input, and a grant that ends takes back the request of the field.

## One call of the runtime

`login_public_step` ([Spec/Privacy/LoginStep.lean](../LeanGtk/Spec/Privacy/LoginStep.lean)) puts the rows of the table together.
Two runs have reached related machines and get related inputs, and the check gives equal answers in this call. Then `step`
fails in both with the same error or succeeds in both, the observer sees the same, and the machines are related again. The same
holds for `resume`.

Only one window can hold an edit of the password that waits (`Login.Reached.sole`). So the editor of a window that a turn does
not serve stays in step too.

**Where this differs from section 4 of review/PLAN.md:**

1. `Login.Brings` is an extra restriction on the host.
2. A run is asked of both machines (`Login.Reached`); the plan speaks only of two related states.
3. The default restricted launch (4b.scoped), Wayland and single-window hosts are not covered.
4. Equal answers of the check are assumed. The plan allows this as the authorized release.
5. Length and number of edits are public. The plan asks us to say so.
6. The launch and the length of a run are in `login_public_trace` (next section). Clearing at logout is in
   `login_logout_forgets`. The program that mirrors the secret and the runs of `Tests/App/SecretTrace.lean` are parts of 4c of their own.

The conditions on a window (`Login.Drawable`, `Login.Shown`, no edit in a timer) are not assumptions of the statement. They are
proved for every run.

## A whole run

`login_public_trace` ([Spec/Privacy/SecretTrace.lean](../LeanGtk/Spec/Privacy/SecretTrace.lean)) compares two finite runs from the launch
on, call by call. The lists of what `LoginObserver.observe` shows are equal. A launch that fails, fails in both with the same error.

* **What two calls must have in common** (`Login.Together`) is about what the host tries, and not about what comes of it. That a call is
  refused in both runs or in neither is a result. The number of calls is the same, and is public.
* **The answers of the check** must not contradict each other: in one call the first answer is equal to the first, and so on
  (`Login.Agree`). Nothing is asked about texts that nobody hands in. Each attempt has its own answer. After a logout, a new session
  may have another password in each run, under the same rule. From the first answer that differs, nothing is said.
* **It is about different passwords** (`login_trace_inputs`): while the password field has the keyboard and holds plain characters, two
  plain texts with the same number of characters may stand for each other. That the program takes such edits is tested on real
  runs (`app.login.trace`) and not proved.
* **Not said:** what the X11 loop adds to the reports of the runtime. If the read for a paste fails on the wire, the loop puts the
  refusal in front of the receipts. `x11_paste_silent` says for one step of the loop that this refusal does not depend on why the read
  failed. That it stays so in the output of a whole run is tested (`x11.scopedClipboard`), not proved. That the read failed is public.
* **Said elsewhere:** what the machine still holds after a logout (`login_logout_forgets`). That is about the machine and not about what
  is seen.

## Planted faults

Each fault was put into the code, in a copy, and taken out again. The statements stayed as they are. In "Proof" is the first one that
no longer builds. `login_public_step` and `login_public_trace` come after it, so they do not build either. (After `login_no_commands` they do
not come. There `Login.tells` is the one that stops them.) In "Test" are the checks that fail.

| Fault | Proof | Test |
|---|---|---|
| **Mirror.** The second window shows the password. | `Login.scene_alike` | `app.login.trace`: "every call shows the same", all four pairs, all three launches |
| **Title.** A space at its end if the password has an "a". | `Login.scene_alike` | the same check, in the three pairs where only one text has an "a" |
| **Error.** `TextInput.guarded` passes on the error of the ordinary edit. | `TextInput.guarded_error`; without it `TextInput.Alike.preedit`, `Route.native_typed`, and then `paste_guarded` | `app.login.channels`: "a refusal tells the number of characters only" and "a refusal of a secret is no failure". `app.login.trace`: only the pair "a full field" |
| **Schedule.** `Route.deadline` wakes the window half a second later if the password has an "a". | `Route.deadline_alike` | `app.login.channels`: "selection, copy, undo, …" and "no request from outside sets a secret". `app.login.trace`: three pairs |
| **Effect.** The command `announce "weak"` if the password has an "a". | `login_no_commands`, `Login.tells` | `app.login.trace`: three pairs |
| **Effect with the password as its content**, after every message. | `login_no_commands`, `Login.tells` | `app.login.trace`: "no request is hidden from the comparison", all four pairs, all three launches. The comparison itself notices nothing |
| **Leak in the default restricted launch.** `Scoped.available` refuses the paste into the field if the password has an "a". | **none, the whole library builds** | `app.login.trace`: "every call shows the same" and "the runs did what they are for", three pairs, only "restricted with grants" |

What this shows, and what it does not:

* **The effect with the password as its content is what the observer cannot see.** He keeps only the class of such a request (`LoginObserver.Request.other`), so
  both runs look the same to him. It is `login_no_commands` and `login_channels` that exclude it, and not the comparison of two runs.
  The suite looks for such requests in each run by a check of its own, which was added after this fault.
* **The last row is the open gap of "Which launches are covered".** No statement about two runs covers the default restricted launch, so a
  leak there leaves `login_public_trace` true and proved. The runs of `app.login.trace` are all that notices it, for the inputs they have.
* **A proof that breaks is no evidence of a leak by itself.** Four harmless twins were planted too. A title that depends on
  `Public.failed` builds. A fixed text in the second window leaves `scene_alike` as it is, and breaks lemmas about the shape of that window. A
  harmless command breaks the same two proofs as the leak, because they forbid every command. A wake-up that depends only on whether
  the editor holds a secret breaks `deadline_alike`, which has to be proved again then. `app.login.trace` passes with all of them.
* `app.login.channels` has a program of its own. It notices faults of the toolkit, and none of the sign-in program.
* To run the suites with the fault "error", the first three proofs in its row were set aside in the copy.

## What the relation is

* The relation assumes something about **inputs**, and nothing about outputs.
* `Shape` has no field "the text has changed". It would hide a return of L3.
* A turn needs related machines, and each of them must be one that a run with quiet settings reaches (`login_origin`).
* **A waiting edit has the text of the editor.** `settled` compares the editor with the secret that the model will have
  when all waiting messages have arrived (`Login.latest`). It follows the step of the program, so an edit of an older field
  counts for nothing. `login_step_level` proves that every input keeps this, with one portion of
  messages after it. Tab, the pointer and events of the window may give the keyboard to the password field. Then the editor begins
  with the text on the screen, so this has to be the text of the program, or the route knows that it is behind (`Login.Shown`).
  `login_step_publish` proves that the publication of a window keeps it. `login_public_step` puts them together for a whole turn.
* **What a turn asks of one machine holds in every run** (`login_step_run`, 4b.host.run). No command waits and no window hears a
  subscription. Every waiting message reaches the program: it may belong to a view, as the one of a button that a screen reader
  presses, but that view is still there. The field with the keyboard is the one whose edits the program takes, or the secret is
  about to be empty. The host must bring no edit of the password by itself, as the message of a service, of a task or of the
  clipboard (`Login.Brings`). The answer to a paste into a field is not meant; that text is an input and may differ. Until a view could be
  withdrawn, a test showed that this is needed: with a view that failed, such an edit gave the program a secret for a field that
  the screen did not have yet. Now the old view goes, and it is not known whether the condition is still needed. `login_step_level` asks of the later inputs that they bring no edit. What a publication
  leaves is none (`login_step_publish`).
* **What the publisher knows of a window** (`Login.Drawable`). The declaration is that of the program, and a window that is up to
  date shows the private text of now. This holds in every run (`login_step_drawable`, 4b.host.drawable), ordinary or with a
  restricted profile, but the default restricted launch on X11 is not covered. A test looks at the text on the screen after every
  call of real runs. One case needed a repair: a limit refuses the declaration, and then the host closes a window and opens it
  again. The new window gets the old declaration, with the old password in bullets. It now has the mark of the other windows
  (`Windows.aged`), so its next new view makes the editor anew. No difference between two passwords of one length was found
  there before the repair either.
* **The router** (4b.route, [App/LoginRoute.lean](../LeanGtk/App/LoginRoute.lean)): two alike routes stay alike. This is
  proved for the answer to a paste (`login_route_paste`), a text event (`login_route_text`), a key (`login_route_keys`), a
  refused cut (`login_route_refused_cut`), a request for the focus (`login_route_request_focus`), the clock and the time of
  the next wake-up (`login_route_time`), the pointer (`login_route_pointer`), a new view (`login_route_present`), a new scale
  (`login_route_rescale`) and the end of a window (`login_route_close`). `login_route` puts them together for one call of the
  router by its host, with several native events at once, and says that the routes are ready for the next call after it. The
  one about a new view asks that the editor of the password stays in both runs or in neither (`Route.State.keepsText`),
  but only for a view that the program has made after its last message. An older view compares nothing (L6), and a
  marked editor of a secret counts as one that does not stay (L7). `login_step_publish` shows that the condition
  follows from `settled` when a window is drawn. The statements about text and keys ask that an editor of one line is there only while a text field has the
  keyboard. `single_line_seated` proves this for every run.
* The statement about keys asks for two more things (`State.Fielded`). A view with an editor of one line has none of
  several lines, and a password field has no handler for taps. Otherwise Space would press the field and a letter would
  not. `login_route_run` proves this for every run. It uses two facts: an editor of one line belongs to a text field, and
  each view on the screen has the kind and the handlers that the program declared (`App/Natures.lean`).
* Turns without a visible result stay in the trace. This is stricter, and is the reason why the number of inputs
  is public.
* The order is: 4b, 4b.edit, 4b.frame, 4b.change, 4b.inv, 4b.line, 4b.route, 4b.host, 4b.turn, 4c.
