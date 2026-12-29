# IBus reader contracts for text, keys and replies

This is the specification and caller audit for [8c](../review/PLAN.md#8-protocol-readers), covering B-1,
B-6 and I-6 where applicable. The section "Format" was written from the IBus protocol (the interface
`org.freedesktop.IBus.InputContext` and the serialization of `IBusSerializable`, version 1.5) before the
decoders were read. The sections after it compare the implementation with it. The format was then checked against the C sources of IBus.

IBus is D-Bus on a private bus. The bytes of a message are framed by D-Bus, so no reader here is
incremental: it gets whole messages whose body already fits its signature.

## Format

Integers are those of D-Bus. A **character** is a Unicode code point. All positions of IBus count
characters, not bytes and not UTF-16 units. The end of a range is exclusive.

### Serialized objects

An IBus object is a variant that holds a structure. The structure starts with the name of the type and a
dictionary of attachments.

| Object | Signature | Fields after name and attachments |
|---|---|---|
| `IBusText` | `(sa{sv}sv)` | text, variant with an `IBusAttrList` |
| `IBusAttrList` | `(sa{sv}av)` | array of variants, each an `IBusAttribute` |
| `IBusAttribute` | `(sa{sv}uuuu)` | type, value, start, end |

| Attribute type | Value |
|---|---|
| 1 underline | 0 none, 1 single, 2 double, 3 low, 4 error |
| 2 foreground, 3 background | colour 0xRRGGBB |
| 4 hint (since 1.5.33) | a role that the panel or the client maps to a colour |

* The text is UTF-8 without NUL, which D-Bus already requires of every string.
* A range is meant to satisfy start ≤ end ≤ number of characters. libibus does not check this when it reads.
* Attachments are open: a reader ignores keys it does not know.

### Signals of an input context

Interface `org.freedesktop.IBus.InputContext`, path of the context.

| Signal | Body | Meaning |
|---|---|---|
| `CommitText` | `v` text | Insert the text |
| `UpdatePreeditText` | `vub` text, cursor, visible | Replace the preedit. The cursor counts characters, from 0 to their number |
| `UpdatePreeditTextWithMode` | `vubu`, the last is the mode at focus loss: 0 clear, 1 commit | The same |
| `ShowPreeditText`, `HidePreeditText` | empty | Change only the visibility |
| `ForwardKeyEvent` | `uuu` keyval, keycode, state | The client handles this key itself. The keycode is that of evdev. State bit 30 is a release |
| `DeleteSurroundingText` | `iu` offset, length in characters | Only for a client that announced surrounding text |

Other signals (auxiliary text, lookup table, properties) belong to a panel. A client that did not announce the
capability ignores them.

### Methods and replies

| Call | Arguments | Reply |
|---|---|---|
| `CreateInputContext` on `/org/freedesktop/IBus`, interface `org.freedesktop.IBus` | `s` name | `o` path of the context |
| `ProcessKeyEvent` | `uuu` | `b`, true if the engine took the key |
| `SetCapabilities` `u`, `SetCursorLocation` `iiii`, `FocusIn`, `FocusOut`, `Reset` | | empty |

A reply belongs to a call by its serial. A signal belongs to a context by its path, and is genuine only from the
owner of `org.freedesktop.IBus`.

### Address

The address is a D-Bus address in `IBUS_ADDRESS`, or in a file of the user's configuration folder named after
machine, host and display. The exchange on the connection is that of D-Bus: authentication, then `Hello`.

The application passes this address to `runWithIBus`. lean-gtk reads neither the variable nor the file.

## From the socket to the window

| Step | Code | What must hold |
|---|---|---|
| Read | [Host](../LeanGtk/Backend/X11/Host.lean) reads at most `readLimit` bytes. The limit is 0 while an output waits | A clock runs between readiness and use |
| Frame | `Session.State.feed` finds one whole message (`Message.scan`) | The rest of the bytes stays unread |
| Envelope | [Session](../LeanGtk/Backend/DBus/Session.lean) and [Client](../LeanGtk/Backend/DBus/Client.lean) | A signal has a sender written by the bus and matches a subscribed rule. An answer has the serial of an open call |
| Service | [Service.receive](../LeanGtk/Backend/IBus/Service.lean) | Not disabled, a field has the focus, the context exists and has confirmed the capabilities, and its owner is the sender |
| Reader | `Context.signal`, `Text.decode` in [Wire](../LeanGtk/Backend/IBus/Wire.lean) | Path, interface, member, signature, form and limits |
| Queue | [InputMethod](../LeanGtk/Backend/X11/InputMethod.lean) | One output per turn, before any other transport work |
| Adapter | `State.accept` in [Adapter](../LeanGtk/Backend/IBus/Adapter.lean) | The ticket is that of now, the field still has the focus, and the edit is possible |
| Window | `Multi.State.run` hands the event to the live window (`DeliveryRoute.current`) | |

A ticket is a generation and a field. Each change of the focused field raises the generation, so an old ticket never
becomes valid again.

## Where the implementation differs from the format

Stricter. Each of these is an error, and an error ends the use of IBus on this connection (next section):

* An unknown type of decoration, or a value that the table above does not name. This is so although
  decorations are not drawn. A new type in a later IBus would therefore end the use of IBus until it is added here.
* A colour above 0xFFFFFF. The GTK client of IBus masks the high byte instead.
* A range with start > end or an end behind the text. libibus does not check a range when it reads. An end of −1 does not
  reach the wire, since `ibus_text_append_attribute` replaces it by the length first.
* A cursor behind the last character. libibus clients pass it on.
* A mode at focus loss other than 0 and 1.
* State bits of a key outside 0x5F001FFF.
* One of the six signals with another signature or number of arguments, or without a member.
* A context path that is not `/org/freedesktop/IBus/InputContext_` and a number from 1 to 2³¹ − 1 without leading zeros.

More tolerant, without effect:

* Attachments of all three objects are ignored. D-Bus has checked their form.
* Other members of the interface are ignored, among them `DeleteSurroundingText`. Surrounding text is never announced.
* Signals of other senders, paths and interfaces are ignored.

The mode at focus loss is read, but the composition is always dropped when the field loses the focus.
Line ends in a committed text become what a field of one line allows. A forwarded key inserts its character if it is
a press without Ctrl, Alt, Super, Hyper or Meta. It never becomes a native key and starts no shortcut.

## Limits

| What | Limit |
|---|---|
| Bytes of a text | `Limits.paragraphBytes` and `Limits.displayReply` |
| Decorations n | n ≤ `Limits.children` and 10 + 8n ≤ `Limits.nodes` |
| Bytes, nodes and depth of the whole message, with attachments | the D-Bus codec |
| Bytes of a context path | `Limits.displayReply`, and 10 behind the fixed part |
| Held keys | `Limits.eventQueue`, with three places kept free |

`Text.decode` earlier wrote the value again through the D-Bus codec and read it back. This is gone: every value that
comes from a message has passed the codec, and only a value made by hand in Lean could differ, in its attachments.
`Text.encode` still does it.

## Failure

* Foreign or unread signals, and anything for an old ticket, change nothing and are no error.
* A malformed signal or answer ends the service: no context, no composition, no held key. Held keys go back to the
  application in their order, a composition is cancelled, and the connection is dropped with the diagnostic "offline".
  Typing goes on locally. There is no new connection by itself.
* A text that does not suit the editor of now (for example, the field would exceed its limit) also ends the
  connection. It is not inserted in part.
* A broken frame, a timeout or the end of the stream do the same.

## Theorems

All in [Spec/Stability/IBusText](../LeanGtk/Spec/Stability/IBusText.lean).

| Theorem | Content |
|---|---|
| `ibus_text_bounded` | `Text.decode` accepts exactly the written forms within the limits. Ranges are inside the text, on boundaries |
| `ibus_signal_checked` | The same for signals, with sender, path, interface, member, signature and cursor. What is ignored |
| `ibus_reply_checked` | The same for the three kinds of answers |
| `ibus_signal_origin` | From the start of a connection: text and keys come only from one whole, accepted message for the context of now |
| `ibus_signal_refused` | What an accepted, a malformed and a foreign signal do to the service |
| `ibus_adapter_checked` | `State.accept` delivers exactly for a live ticket and a suitable edit |
| `ibus_text_delivery` | The same up to the window, for all states that the X11 host reaches. Stale outputs are dropped |
| `ibus_ticket_retired` | A ticket that was left is never current again |
| `ibus_reader_work`, `ibus_adapter_work` | Counted readers with the same results, and their bounds |

What they do not say: that the daemon or the bus is honest, that a whole run with a delivery exists (the kernel cannot
evaluate the D-Bus codec, so deliveries are shown by the suites `ibus.wire`, `ibus.service` and `x11.input-method`), and what the D-Bus codec,
the search for the focused field and the trial of an edit cost. The last two are parameters of `ibus_adapter_work`.

A held key is not given back if the engine used it for a text that the field then refuses: the program cannot tell whether the key
already had its effect, so it does not replay it. `Tests/IBus/AdapterStream` fixes this behaviour.

## Variants without a test at the time of the proofs

All of these have tests since the rows 8c.Wire.test and 8c.Adapter.test:

* A second reader of attachments that are not empty, in each of the three objects.
* Every proper prefix of a preedit message, and every split of a commit message in two reads, through `Pump.step`.
* A cursor or range that is right in UTF-8 bytes or UTF-16 units but too large in characters, with text outside the BMP,
  and combining characters where a position is inside a grapheme.
* Exactly n and n + 1 for `children`, `nodes`, `displayReply` and `paragraphBytes`.
* Each of the bits outside 0x5F001FFF alone. Hint values 7, 8, 255, 256 and 257.
* Missing member, missing signature field, wrong kind of message with the right body.
* An answer with serial 0, of another owner, of an old call, and one that comes twice.
* A malformed signal between a held key and its answer: the key must come back once.
* A signal for the old context after a change of field and back to the same field.
* A window that is closed between the queue and `drain`. A commit that exceeds the field.
