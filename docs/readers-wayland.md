# Wayland reader contracts for the keymap and the seat

This is the specification and caller audit for [8b](../review/PLAN.md#8-protocol-readers)
at 41e614a, covering B-1, B-6 and B-7 where applicable. It is a reading of the code. The
statements called *proposed* below were neither elaborated nor proved then. They are proved now.

The format comes from `wayland.xml` of libwayland 1.23.1 (`wl_seat`, `wl_pointer`, `wl_keyboard`,
all at version 9 there), the [wire format](https://wayland.freedesktop.org/docs/book/Protocol.html#wire-format)
and the [XKB text format v1](https://xkbcommon.org/doc/current/keymap-text-format-v1-v2.html).
The last two are the pages that the code cites. Neither was fetched for this audit: what is said about
them rests on the module docs, the codecs and the fixtures. Limits, admission rules and fallbacks are the
profile of this toolkit. Length arithmetic uses natural numbers.

## Expected format

### Envelope

A message is two words in host byte order, then whole argument words. Word one is the object, not
zero. Word two has the size in bytes in its high half and the opcode in its low half. The size
counts the header, is a multiple of four and at least 8, so at most 65,532. An `fd` argument has no
bytes in the message: it is the next descriptor of the connection's own queue. Descriptors and
bytes may arrive in different reads. An `array` is a length in bytes, the bytes and padding to
four. A `string` also counts its terminating zero. `fixed` is signed, in 1/256.

### Events

The client binds `wl_seat` at version 5. So it may be sent only what version 5 has.

| Object, opcode | Arguments in order | Meaning and range |
|---|---|---|
| `wl_seat` 0 `capabilities` | uint mask | The complete set: 1 pointer, 2 keyboard, 4 touch. |
| `wl_seat` 1 `name` | string | UTF-8, not null. |
| `wl_pointer` 0 `enter` | uint serial, object surface, fixed x, y | Surface-local coordinates. No other surface has the pointer. |
| `wl_pointer` 1 `leave` | uint serial, object surface | The surface that had it. |
| `wl_pointer` 2 `motion` | uint time, fixed x, y | Milliseconds, unknown base, wraps. |
| `wl_pointer` 3 `button` | uint serial, uint time, uint button, uint state | Linux `BTN_*` code. State 0 released, 1 pressed. |
| `wl_pointer` 4 `axis` | uint time, uint axis, fixed value | Axis 0 vertical, 1 horizontal. A distance. |
| `wl_pointer` 5 to 8 | none; uint source; uint time, uint axis; uint axis, int steps | `frame`, `axis_source`, `axis_stop`, `axis_discrete`. |
| `wl_keyboard` 0 `keymap` | uint format, fd, uint size | Format 0 no keymap, 1 XKB v1. Size in bytes. |
| `wl_keyboard` 1 `enter` | uint serial, object surface, array keys | One word per key that is down. No other surface has the focus. |
| `wl_keyboard` 2 `leave` | uint serial, object surface | Resets keys, modifiers and group. |
| `wl_keyboard` 3 `key` | uint serial, uint time, uint key, uint state | evdev code. Add 8 for XKB. Only with a focus, and only if it changes the state of the key. |
| `wl_keyboard` 4 `modifiers` | uint serial, depressed, latched, locked, group | Allowed without a focus. |
| `wl_keyboard` 5 `repeat_info` | int rate, int delay | Keys per second and milliseconds. Neither negative. Rate 0 turns repeats off. |

### Keymap

The file holds at least `size` bytes. For format 1 the first `size` bytes are a null-terminated
string in the XKB v1 text format. The recipient may map it, and has to use a private mapping from version 7 on.
The profile asks for more: at most 256 KiB, valid UTF-8, exactly one zero, and that one last.

### What must be refused

A null or unknown sender; a wrong size or alignment; missing or trailing argument bytes; a null
surface or string; text that is not UTF-8; an array of keys that is not whole words; negative
repeat values; a second `enter` without `leave`; a descriptor where none belongs, or none where one
does; a payload of another length than announced; a malformed keymap. A limit must be checked before
the memory is taken. An event for an object that the client has destroyed is legal and is dropped.
Unknown opcodes and codes give nothing (B-6).

## From the socket to `State.receive`

| Boundary | Behavior |
|---|---|
| `lgtk_wl_recv` in [lgtk_wl.c](../c/lgtk_wl.c), `lgtk_wl_lean_recv` | One `recvmsg` of 1 to 65,536 bytes and at most 28 queued descriptors. Truncated or foreign control data closes the endpoint. The answer has the bytes and the depth of the whole queue. |
| `State.recv` in [Loop](../LeanGtk/Backend/Wayland/Loop.lean) | Refuses a depth above 28 or below the known one, and more bytes than asked for. Bytes staged and buffered stay within `displayReply`. |
| `Backend.step`, private `accept` and `inspect` in [Backend](../LeanGtk/Backend/Wayland/Backend.lean) | Check `displayReply` before appending. [Frame.scan](../LeanGtk/Backend/Wayland/Wire/Frame.lean) reads one frame. For a partial frame it keeps the bytes and changes nothing else. A full one moves the cursor by exactly its size. |
| `Session.ancillary`, `Session.keymapSize` in [Session](../LeanGtk/Backend/Wayland/Session.lean) | Decide from the object table whether the frame needs a descriptor, also for a destroyed keyboard. Check the announced size against `displayReply` and 262,144. The frame is then `held`: no other frame is read. |
| `Loop.State.plan`, action `take` | Waits for a descriptor for at most 10 s (`fdUntil`). Checks 262,144 again, so the conversion to `UInt32` is exact. |
| `lgtk_wl_lean_take`, `lgtk_wl_take_bytes` | Always consume and close one descriptor. A length of zero reads nothing. Otherwise the file must be regular, on tmpfs and at least as long as announced. `pread` copies exactly that many bytes from offset 0. An early end is an error. |
| `Backend.keymap` | Refuses bytes of another size than the held frame announced. |
| `Session.receive` | Compares the size again, then `Client.State.receive` finds the sender. Events of destroyed objects end here. Core and shell events do not reach the seat. |
| `Seat.State.receive` in [Seat](../LeanGtk/Backend/Wayland/Seat.lean) | The reader below. `Session` passes a lookup that always answers the only window. The seat checks that answer itself. |
| `Session.install`, `Backend.receive`, `Loop.State.install` | Bound the events, commit seat and object table together, collect pointer events up to `wl_pointer.frame`. |

All descriptors of one connection share a queue. If the compositor adds one to a message that has
none, a later keymap gets the wrong file. No client can notice that. The compositor only harms its
own data, and the size and format checks still apply.

## The readers

| Entry point | Production | Bounds before memory | Consumption | After a refusal |
|---|---|---|---|---|
| `Wire.Arguments.unpack` | Every event below | Header, number of arguments. Strings and arrays are copied within the frame. | Whole body, or an error. | No value. |
| `Seat.State.keymapSize` | **No.** Only [the seat suite](../Tests/Wayland/Seat.lean) calls it. `Session.keymapSize` does this work. | Size limits. | — | — |
| `Seat.State.receive`, keymap | Yes | Size limits in private `keymapHeader`, then equal length, then decoding. | Frame and payload. | No `Output`. |
| `Seat.State.receive`, enter | Yes | Whole words, then `eventQueue`, before the table is built. | One word per key, by a bounded loop. | No `Output`. |
| `Seat.State.receive`, other events | Yes | `eventQueue` before a new pressed key, `paragraphBytes` for its text, and private `Output.check` at the end. | Fixed fields. | No `Output`. |
| `XkbKeymap.decode` | Yes, only from there | `displayReply`, 262,144, then in the tokenizer 256 bytes per word and 65,536 tokens, 16 brackets, 8 levels, 4 groups. | All bytes: text, one zero, one top declaration. | No map. |
| `Seat.State.again` | Yes, for a repeat | `paragraphBytes`, `eventQueue`. | Reads no bytes. | No `Output`. |

**Refusal.** All of these are pure and return `Except`. An error has no successor, so nothing is
half done. Any error ends the run: `Loop.perform` returns it, the driver throws it and runs `cleanup`, and
the endpoint closes its descriptors. There is no recovery from a keymap that the profile does not
support. Frames before the bad one have had their own turns, and their events may have been delivered.

**Termination.** All readers are total. Token loops are folds. `arguments` in the decoder is a
structural tail call. A held frame ends with its descriptor, a lost connection or the deadline. The
last needs a host clock that advances and a `poll` that returns.

## Differences between format and code

None of these changes a requirement. Numbers 1 to 4 need a decision before the statements are fixed.
The recommendation is to keep the code and to state the profile.

1. **Unknown keymap format.** Every format but 1 counts as "no keymap". The protocol has only 0 and 1.
   Nothing tests format 2.
2. **Zeros at the end.** A string followed by more zeros is still null-terminated. The decoder
   refuses it, because the text may not contain a zero.
3. **Storage.** The protocol asks for a descriptor that can be mapped. The shim takes tmpfs only
   (`ENOTSUP` otherwise). A nonzero size with format 0 is read from the file, too.
4. **Strictness ends the program.** Comments, includes, `xkb_geometry`, more than 8 levels, names of
   keys with more than four characters, codes outside 8 to 4095 and symbols for an alias are refused, and
   the run ends.
5. **Longer files.** Announced must be at most available, not equal. What follows is never read.
6. **Forbidden but harmless events** are ignored: a key without focus or without a change, an `enter`
   or `leave` for another surface, a second `name`, states above 1, unknown buttons and axes, opcodes of later versions. For these
   opcodes the arguments are not looked at. Known opcodes have their arguments checked even if the event is ignored.
7. **A seat below version 5** is not bound, so there is no input. The default repeat of 25 per second
   after 660 ms therefore only covers a compositor that has not sent `repeat_info` yet.
8. **Units.** `fixed` becomes 1/64 pixel by division by four, rounded down. A scroll of 1/256 to 3/256
   is nothing, and one of −1/256 to −3/256 is −1/64. Coordinates are then clamped to `side`.
9. **Duplicate keys in `enter`** are refused. The protocol says nothing about them.
10. **Modifiers.** The usual evdev bits are assumed. The keymap's own assignment is not read. A group
    other than 0 gives no key.
11. **Repeat rates** above 200 per second count as 200.

## Proved and tested today

| Subject | Theorems |
|---|---|
| Frames and arguments | `wayland_frame_progress`, `wayland_codec_progress` (cursor, partial input, exact body), `wayland_frame_roundtrip`, `wayland_codec_roundtrip` |
| Objects | `wayland_registry_ids`, `wayland_registry_retirement`, `wayland_registry_bind`; in the code `Client.State.receive_external`, `Client.State.receive_sender`, `Client.State.presentable_ok` |
| Seat, in its module | `delivery_bounds` (part of every `Delivery`), `State.receive_followed` (hover and enter serial), `State.receive_serial`, `State.receive_held`, `State.receive_spares`, `State.again_exact`, `State.again_sound`, `State.again_later` |
| Pointer enter | `wayland_cursor_enter`, `wayland_cursor_loop` |
| Repeat (phase 25) | `wayland_key_repeat_exact`, `wayland_key_repeat_wakes`, `wayland_key_repeat_interval` for the timer; `wayland_repeat_held`, `wayland_repeat_quiet`, `wayland_repeat_waits` for seat, session, backend and loop |
| Descriptors | `wayland_descriptor_once`; in the code `Backend.Running.keymap` (held frame, equal length, same payload), `Loop.Callback.factor` (an error is passed on) |

Tests: suites `wayland.xkb`, `wayland.seat`, `wayland.keyrepeat`, `wayland.session`
and `wayland.loop`; `fuzz wayland` with a second keymap reader and a model of the seat; the C tests
`WaylandTransport.c`, `WaylandLean.c` and `ShimPaths.c`; `scripts/test-wayland-driver.sh`.

**Done since then**, in `Spec/Stability/WaylandInputReaders.lean`: an accepted keymap (`wayland_keymap_accepted`,
`wayland_keymap_checked`), its bytes in every phase (`wayland_keymap_framed`), delivered events and their frames
(`seat_event_checked`, `seat_event_delivered`), capabilities and `repeat_info` (`seat_state_checked`), and the work
bounds ([Work](#work)). So nothing of the following paragraph is open any more. It is the state at 41e614a.

**Open at 41e614a.** No theorem says anything about an accepted keymap. None relates a delivered pointer, key or
focus event to the arguments of its frame, except for the pointer enter and the repeat. None states
what capabilities do to the devices. There are no work bounds. `Running.keymap` assumes a running
program, but the first keymap usually comes before the first configure; `Waiting.keymap` covers that
phase without naming the payload. `repeat_info` itself is linked to the timer only through the code of the seat:
the theorems about the seat say which key may repeat, not that rate and delay are those of the last event.

## Proposed statements

All of them are proved now, under these names or those of the section before. The text is the proposal, and
`Spec/Stability/WaylandInputReaders.lean` has the statements as they are.

They belong in `Stability/WaylandInputReaders`. Existing names: `Seat.State.receive`, `Seat.Lookup`,
`Seat.Output`, `Seat.Delivery`, `Client.State.presentable`, `Registry.State.resolve`,
`Wire.Arguments.unpack`, `Wire.Frame.header`, `Wire.Frame.Header.Valid`, `RawEvent.clamp`,
`RawEvent.InRange`, `XkbKeymap.decode`, `XkbKeymap.translate`, `XkbKeymap.events`, `XkbKeymap.repeats`,
`Backend.State.descriptor`, `Backend.keymap`, `Session.receive`. **New** names: `Sender`, `State.sender`,
`Sender.Live`, `Sender.types`, `State.begun`, `State.Means`, `State.Repair`. They go into `Seat.lean`,
because `State.held`, `beginStep`, `target`, `fixed`, `mods` and `button` are private there.

`State.sender s f` asks keyboard, pointer and seat in this order, like the code. `Sender.types who op`
is the table of events above, `none` for other opcodes. `State.begun s c` is the state after `beginStep`:
without a hover or focus whose window is no longer presentable.

```lean
def seat_event_checked : Prop :=
  ∀ {lim : Limits} (s : Seat.State) (c : Client.State lim) (lookup : Seat.Lookup)
    (f : Wire.Frame) (payload : Option ByteArray) (now : Nat) (o : Seat.Output lim),
    s.receive c lookup f payload now = .ok o →
    f.header.Valid lim ∧ (c.registry.resolve s.seat).isSome ∧
    ∃ who args, s.sender f = some who ∧ who.Live s c.registry ∧
      (payload.isSome = true ↔ who = .keyboard ∧ f.opcode = 0) ∧
      (match who.types f.opcode with
        | some ts => Wire.Arguments.unpack lim c.registry.endian ⟨f.objectId,f.opcode,ts⟩ f = .ok args
        | none => args = []) ∧
      ∀ d ∈ o.deliveries, d.events ≠ [] ∧ (c.presentable d.surface).isSome ∧
        ∀ e ∈ d.events, e.raw.InRange lim ∧
          if e.synthetic then (s.begun c).Repair lim d.surface e
          else ∃ raw, (s.begun c).Means c lookup who f.opcode args d.surface raw ∧
            e.raw = raw.clamp lim
```

`Repair` says that the surface has the pointer and that `e` is in `Validator.repairs lim` of the seat's
stream. `Means` holds in these cases only. `t` is the begun state, `h` the surface of the delivery.

| Sender, opcode | Condition | Raw event |
|---|---|---|
| pointer 0 | `t.hover = none`, `lookup id = some h`, `h.id = id` | enter at the rounded coordinates, modifiers of `t` |
| pointer 1 | `t.hover = some h`, `h.id = id`, no button held | leave at the last place, no modifiers |
| pointer 2 to 4 | `t.hover = some h` | motion; down or up for a known button and state ≤ 1; scroll for axis ≤ 1 |
| pointer 2 to 4 | also: the crossing of the stream is closed | first an enter at the last place |
| keyboard 1 | `t.focus = none`, `lookup id = some h`, `h.id = id` | focus gained |
| keyboard 2 | `t.focus = some h`, `h.id = id` | focus lost |
| keyboard 3 | `t.focus = some h`, a keymap, state ≤ 1, the key changes | a member of `map.events t.modifiers code (state == 1)` |
| seat 0 | mask without 2, `t.focus = some h` | focus lost |

This is soundness of what is delivered. It must come with a positive statement, so that a reader that
refuses all cannot satisfy it: for keyboard 1 and 3 and pointer 0 and 3, for a well-formed frame of a live
sender, under these conditions and within the limits, `receive` succeeds and delivers the event. It needs
three more conditions, because the validator drops what does not fit the stream: for pointer 0 the stream is
closed (`depart` leaves it so, but the type `State` does not say it), for pointer 3 the button changes its
state, and for keyboard 3 `map.events` is not empty. Two parts complete the row:

* **Capabilities.** After an accepted `capabilities` with mask `m`, `o.state.pointer.isSome` is
  `m &&& 1 != 0` and `o.state.keyboard.isSome` is `m &&& 2 != 0`. No other frame changes the two.
* **Repeat.** After an accepted `repeat_info`, `o.state.repeats` is `(s.begun c).repeats.info rate delay`
  with both numbers from the frame and not negative.

```lean
def wayland_keymap_checked : Prop :=
  (∀ (lim : Limits) (b : ByteArray) (map : XkbKeymap), XkbKeymap.decode lim b = .ok map →
    b.size ≤ lim.displayReply ∧ b.size ≤ 262144 ∧
    (∃ text : String, b = text.toUTF8.push 0 ∧ '\x00' ∉ text.toList) ∧
    (∀ code, map.repeats code = true → code.toNat ≤ 4087) ∧
    ∀ state code down again key, map.translate state code down again = some key →
      state.group = 0 ∧ code.toNat ≤ 4087 ∧ key.physical = code ∧ key.down = down) ∧
  ∀ {lim : Limits} (s : Seat.State) (c : Client.State lim) (lookup : Seat.Lookup)
    (f : Wire.Frame) (payload : Option ByteArray) (now : Nat) (o : Seat.Output lim),
    s.receive c lookup f payload now = .ok o → s.sender f = some .keyboard → f.opcode = 0 →
    ∃ format size b, payload = some b ∧
      Wire.Arguments.unpack lim c.registry.endian ⟨f.objectId,0,[.uint,.fd,.uint]⟩ f =
        .ok [.uint format,.fd 0,.uint size] ∧
      b.size = size.toNat ∧ b.size ≤ lim.displayReply ∧ b.size ≤ 262144 ∧
      (if format = 1 then ∃ map, XkbKeymap.decode lim b = .ok map ∧ o.state.keymap = some map
       else o.state.keymap = none) ∧
      o.state.repeats.held = none ∧ o.deliveries = #[] ∧ o.requests = #[]
```

A valid fixture in the suite shows that `decode` accepts something. This theorem does not say that
the keys mean what the text says. The second reader in the fuzz target tests that.

**Caller statements.** (a) If `Backend.keymap s bytes` succeeds, then `s.descriptor` is
`some (.keymap bytes.size)` and `s.session.clear.receive` accepted the held frame with exactly these
bytes, in every phase. This is `Running.keymap` without its assumption. (b) A `take` that `plan` makes for a
keymap asks for exactly the announced size, at most 262,144. (c) If `Session.receive` delivers something for a seat frame,
the sender is live in the table and `Seat.State.receive` succeeded with the same payload. (d) An error in
(a) or (c) is the error of the turn, with no successor state and no output, up to `Loop.perform`. That the
C code returns the bytes of the file stays an assumption, covered by the C tests.

### Counterexamples to simpler wordings

* *"An event has the kind of its sender."* The window has the pointer with a button down, and the
  focus. `wl_keyboard.leave` delivers a synthetic release and a synthetic pointer leave, then the lost focus.
  `wl_seat.capabilities` without the keyboard bit delivers a real focus event.
* *"Every real event is in its frame."* After such a loss of focus the next `motion` delivers an enter,
  which nobody sent, and the motion.
* *"Coordinates are those of the frame."* A motion to x = 0x7fffffff arrives as the largest allowed side.
* *"Without a focus nothing changes."* A key without a focus still sets the serial used for a copy
  (`State.receive_serial`). Nothing is delivered.
* *"The modifiers are those of the state before."* If the focused window is gone while another one
  has the pointer, `beginStep` clears them first. One window cannot show it, but the statement is about any `Client.State`.
* *"Every accepted keymap was decoded."* For format 0, and for a destroyed keyboard, the bytes are read
  and dropped. `[1,2,3]` with format 0 is accepted in `Tests/Wayland/Session.lean`.
* *"What the seat accepts is delivered."* `Session.install` can still exceed `eventQueue`. And a good
  `motion` followed by a malformed one before `wl_pointer.frame` is lost with the run. So the caller
  statement goes from delivery back to acceptance, not the other way.
* *"A pointer event proves the capability."* For any `Seat.State` it only proves a live pointer object.
  The capability needs the statement about capabilities above, along a run.

## Work

**Proved since this was written:** `wayland_keymap_work` and `seat_event_work` in
`Spec/Stability/WaylandInputReaders.lean`, and beside them `wayland_arguments_work` and
`wayland_tables_work`. `seat_event_work` has no assumption about the client any more:

* `Arguments.unpackW` counts `Arguments.unpack`: 3 units for each byte of the body, 10 for each argument, 19 more.
* The table of objects has at most `nodes` entries and the client at most `eventQueue` windows. Both bounds are
  proof fields of the private structures, so they hold for each value and cost nothing at run time.
* One operation on the table of objects visits at most three paths of the tree (`Core/TreeWork.lean`).
  `Client.State.presentable` also passes once over the windows. The sum is `Client.State.price`.
* The caller's `lookup` is a call of one unit. In a session it is a constant function. A caller with a search in it
  has to add that search. Opening and closing a window are not counted.

The text below is the state before that.

Quantities, not proved: a frame has at most 65,532 bytes. `enter` inserts at most
min(16,378, `eventQueue`) keys into a tree. One accepted frame should deliver at most three events more than the
buttons held in the stream. The decoder looks at each byte once and at each token once for every level of the grammar, of
which there is a fixed number. Names and codes are looked up in trees of at most 65,536 entries, and
the tables of keysym names are constant. So the expected bound is linear in the bytes, with a
logarithmic factor for the trees and a constant for the tables. A counted twin must charge the
tokenizer, `split`, reversals, tree comparisons and failed prefixes. Row 7c.rec.display inventories the
same two modules and can cite the result.

## Malformed variants

The rows .test (2026-12-29) added the cases that this table calls missing, with bytes written by hand. The table is the state before that.

"Fuzz" means that the generator or the model of `fuzz wayland` has the case. It is not a fixed test.

| Variant of §8 | Keymap: present | Keymap: missing | Seat: present | Seat: missing |
|---|---|---|---|---|
| Valid fixture | `compiled`, `dispatch`, `properties` | — | `pointer`, `keyboard`, `held`, both byte orders | — |
| Truncation at every boundary | No terminator (`malformed`); fuzz | Every proper prefix of a small keymap, with and without a zero | One short key (`serials` in `wayland.session`), an empty motion (`stale`) | Every event cut at every word; every byte cut of the stream through `Backend.step` leaves the state waiting |
| Oversized lengths | `displayReply` (`malformed`), nine levels, announced 262,145 (`keyboard`); fuzz | Exactly 262,144 and 262,145 bytes in `decode`; words of 256 and 257; 65,536 tokens and one more; 16 and 17 brackets | 13 keys with a limit of 12 (`keyboard`); fuzz | Exact limit of keys, and one more press at the limit; an array length beyond the body |
| Announced against available | One byte more (`keyboard`), none at all (`Conformance`); short file (`WaylandTransport.c`); early end (`ShimPaths.c`) | One byte less; size 0 with format 1; a longer file through the loop; no descriptor within 10 s (`fdUntil`) | — | A descriptor with a pointer or seat event |
| Unknown tags | Unknown declaration (`sections`); fuzz | Unknown section and header in a fixed test; format 2 | Keyboard opcode 99, unknown button | Pointer opcode 9, seat opcode 2, states 2, axis 2, touch bit alone |
| Units and encoding | Codes, `3_8`, escapes, invalid UTF-8 | An overlong or cut character in a label | Negative repeat (`held`), rounding and clamping (`pointer`), misaligned keys | Seat name that is not UTF-8; surface 0; scroll of ±1/256 |
| Trailing bytes | `junk`, two keymaps, two zeros (`malformed`) | — | Fuzz only | One extra word on every event |
| Duplicates | Keys, codes, groups; fuzz for sections | Each section twice in a fixed test | Repeated press | Duplicate key in `enter`, second pointer `enter` |
| Stale targets | Keymap for a destroyed keyboard (`sends` in `wayland.session`) | A malformed one for it | Closed window (`stale`), late button (`pointer`) | Leave for another surface; frame of a foreign object straight to `State.receive` |
| No partial state | — | After a refused keymap the old state still gives its keys | — | The same for each refusal above |

Kept fuzz cases for these readers include `wayland-digit-separator`, `wayland-code-limit`,
`wayland-name-length`, `wayland-nine-levels`, `wayland-deep-keymap`, `wayland-key-twice`,
`wayland-leave-held`, `wayland-blur-modifiers`, `wayland-negative-position` and `wayland-button-three`.
Keep new ones per the [fuzzing conventions](fuzzing.md) and run `lake exe fuzz wayland 20000`.

## Division of the work

This is a judgement from reading, not a measurement. Three workers can do the eight rows in two rounds.

| Worker | Rows | Why together |
|---|---|---|
| A, round 1 | 8b.XkbKeymap, 8b.XkbKeymap.caller, 8b.Seat, 8b.Seat.caller | They share one group file, which two tasks may not. The keymap theorem is an inversion of the first lines of `decode` and of one case of `keyboardEvent`. The seat theorem splits the same cases as `receive_followed` and `receive_held`. Half of the caller chain exists. |
| B, round 1 | 8b.XkbKeymap.test, 8b.Seat.test | Test files only, disjoint from A. The ledger makes them wait for the caller rows, but they test present behavior and use no theorem. |
| C, round 2 | 8b.XkbKeymap.work, 8b.Seat.work | A counted twin of the whole decoder is the largest piece and unlike the rest. The seat part is small. It edits the same modules and group file as A, so it comes after A. |

If A must shrink, move the statement for `Loop.State.plan` to C. Do not separate the seat from its
caller: the choice of `Means` and `begun` decides what the caller can use. If the group file may be split,
for example into a second one for work, C can also run in round 1.
