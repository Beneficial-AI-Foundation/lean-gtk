# X11 reader contracts for RandR and XSETTINGS

This is the specification and caller audit for [8a](../review/PLAN.md#8-protocol-readers)
at b873802, covering B-1, B-6 and B-7 where applicable. The implementation now includes [randr_reply_consumed](../LeanGtk/Spec/Stability/X11SettingsReaders.lean). The XSETTINGS property decoder now has a matching proof. RandR packet correlation is checked through the multi-window receiver. The caller of the settings reader is covered by `xsettings_session_answer` and `xsettings_published`. The work of the settings reader is bounded by `xsettings_work`.
Use the X.Org RandR 1.5 protocol (randrproto.txt §§5.6, 6, 7 and Appendix A)
and [XSETTINGS §4](https://specifications.freedesktop.org/xsettings/latest/) for field
order. The limits, admission rules and fallback behavior below describe the toolkit profile.
Offsets start at zero. Length arithmetic uses natural numbers before any narrowing.
Unused bytes must be present but need not be zero.

## Common envelope and production path

| Boundary | Required behavior |
|---|---|
| [Driver](../LeanGtk/Driver/Run.lean) and [Socket.read](../LeanGtk/Driver/Posix.lean) | The host supplies a positive byte budget. The native receive length is at most 65,536 before conversion to UInt32. Assume the native call respects that bound. A retry supplies no bytes and EOF supplies an empty array. |
| [Host.readDisplay](../LeanGtk/Backend/X11/Host.lean) and [Multi.step](../LeanGtk/Backend/X11/Multi.lean) | Buffer fragmented input. After setup, State.read uses receivePointed and receive. The paced and ordinary paths both reach [MultiSession.State.receiveBatches](../LeanGtk/Backend/X11/Windows.lean). |
| [Client.State.receiveKeyed](../LeanGtk/Backend/X11/Client.lean) | The peer and shared-resource wrappers reach receiveSettings and receive. Packet.inspect distinguishes partial input, events and responses. A parse error gives no successor from that call. A matched server error has its own recovery policy. |
| [Sequence.State.read](../LeanGtk/Backend/X11/Sequence.lean) | Match the reply sequence to a pending request on this connection. Its reply kind selects the decoder. A matching low 16 bits alone does not establish the intended owner or operation. Carry the absolute request serial through dispatch. |
| [Wire.Reply.read](../LeanGtk/Backend/X11/Wire/Reply.lean) | Parse within one packet window. Require its body cursor at the end and the reconstructed reply size equal to the framed size. Leave any later packet untouched. |

For a reply require tag 1, one detail byte, a little-endian 16-bit sequence and a
little-endian 32-bit count W of **additional four-byte words**. With R bytes available,
reject a displayReply limit below 32. For R below 8, request 8 − R more bytes to inspect
the header. Then reject N = 32 + 4W above displayReply before buffering the declared body.
For R below N request N − R more bytes. Neither need-more case advances the cursor.
A complete accepted packet advances exactly N bytes. A complete-buffer decoder must
also exclude a second packet. A malformed body cannot consume a following packet to
repair its count. A stream may contain multiple well-framed packets.

## RandR

The extension query must belong to this connection. Accept an available extension only
with major opcode at least 128 and first event code 64 through 126. QueryVersion precedes
selection and GetMonitors. Target the setup root and request active monitors. SelectInput
has no reply. An absent extension or unsupported version permits fallback.

| Expected reply | Fields after the eight-byte envelope, little-endian | Acceptance |
|---|---|---|
| QueryVersion | Two UInt32 values for major and minor, then 16 unused bytes | W = 0. Only major 1 and minor at least 5 enable the monitor path. |
| GetMonitors | UInt32 timestamp, monitor count M and aggregate output count O, then 12 unused bytes and M variable records | 4W = 24M + 4O and M + O ≤ children before collecting records. |

Each monitor has a nonzero UInt32 name atom, two one-byte flags (primary, automatic,
each 0 or 1), UInt16 output count K, signed Int16 x and y in root pixels, positive
UInt16 width and height in pixels, UInt32 width and height in millimeters and K
nonzero UInt32 output IDs. Missing physical size may trigger scale fallback. Names must
be distinct and at most one monitor may be primary. Before each output loop require K
at most the outstanding output count. Subtract exactly K and require zero after M records.
Do not infer output ID uniqueness from name uniqueness.

[RandR.read](../LeanGtk/Backend/X11/RandR.lean) checks a supplied sequence and
RandR.decode adds whole-buffer consumption. Production instead calls
[RandR.replyBody](../LeanGtk/Backend/X11/Wire/RandRReply.lean) from Wire.Reply.read.
`randr_wire_agreement` relates the two decoders. `randr_stream_framing`
covers incomplete replies. `randr_session_reply` uses the absolute serial of
the first pending reply to check the wire sequence and consumed cursor.
`randr_backend_reply` carries these results through `receivePointed`.
A matched X11 error has a separate recovery path. The sequence table
supplies the kind because the reply does not echo the operation. For example a version
frame containing major 1, minor 0 and zero unused bytes can also describe an empty
monitor list with timestamp 1. No decoder can distinguish these interpretations from
the bytes alone.

The theorem `randr_reply_consumed` tracks the supplied sequence and kind, body
cursor, packet size, padding and array counts. The shared decoder proves
`replyBody_fields`. The theorem `randr_monitor_fields` relates each decoded monitor to consecutive
wire fields, including flags, pixel sizes, name uniqueness and nonzero output IDs.
The `randr_negotiation` proof checks the actual negotiated operation and root.
`randr_monitor_ticket` ties the ticket to the full submitted serial, excluding
a synchronization barrier. `randr_monitor_installation` follows the matched
reply through the session and cursor recovery. Closing keeps the previous
snapshot and discards the incoming one. A superseded read triggers refresh.
The permanent session tests cover a reused 16-bit sequence, stale settings
watch, close and a barrier. `randr_monitor_invalidation` derives the packet
length, clear synthetic flag, event code, supported subtype and subscribed root
from the actual receiver. It matches the low 16 bits to an absolute serial in
the acknowledgement interval at or after the positive subscription serial.
This qualifies an event against the current client fields. The server can
still fabricate packets. A notification can request a refresh but cannot set
a physical scale or install a snapshot. `randr_monitor_initial` checks initialization
and includes a successful first atom request. `randr_ticket_consistency`
links monitor tickets to pending requests in both directions under the
session invariant. `randr_poll_consistency` proves preservation by the
session poll, including the synchronization slot and deferred job.
`randr_read_consistency` does it for the receiver, and `randr_monitor_reachable` and
`scoped_randr_monitor_reachable` for every live session that a start and its turns reach. Disconnect drops its outstanding tickets.

## XSETTINGS

The opt-in [SettingsWatch](../LeanGtk/Backend/X11/SettingsWatch.lean) discovers the
screen selection owner and watches a valid foreign window. GetProperty requests
the settings atom as property and type, offset zero and a maximum of
min(⌊(displayReply − 32)/4⌋, 2³² − 1) words, with saturating subtraction.
Require a matched delivery, format 8, expected type atom, zero bytes remaining on
the server and value size within that word budget. The outer property count is in
format units. Bound count × (format / 8) and its four-byte padding within the packet
before extracting the value. Pass only the value bytes to [XSettings.decode](../LeanGtk/Backend/X11/XSettings.lean).

* Require at most displayReply bytes. The first byte selects little (0) or big (1)
  endian independently of X11. Skip three bytes. Read UInt32 serial and UInt32 entry
  count C. Require C ≤ eventQueue and 16C ≤ bytes remaining. Even a one-byte name
  needs four aligned bytes and the shortest value takes four bytes.
* Each entry starts with a tag byte, one unused byte, a UInt16 name length in bytes,
  the name and padding to a multiple of four, then UInt32 last-change serial.
  Require unique case-sensitive names matching
  `[A-Za-z_][A-Za-z_0-9]*(/[A-Za-z_][A-Za-z_0-9]*)*`. Reject invalid UTF-8.
* Tag 0 carries a signed Int32. Tag 1 carries a UInt32 byte length, opaque bytes and
  padding to four. Tag 2 carries four UInt16 components in RGBA order. Reject other
  tags. Bound each name and string by paragraphBytes and available bytes before copying.
  For length L require exactly (4 − L mod 4) mod 4 padding bytes. After C entries
  require exact exhaustion. Serial numbers may wrap.
* Keep unknown names with known types. Validate interpreted values separately in
  Snapshot.preferences. Require a NUL-free UTF-8 theme string and integer animation
  flag 0 or 1 when present. Prefer Gdk/UnscaledDPI over Xft/DPI. A missing DPI or −1
  supplies no scale. Otherwise require positive DPI in 1024ths and a positive window
  factor when used. Divide by 96 × 1024 and by that factor only for Xft/DPI.

The theorem `xsettings_property_consumed` accounts for all records and padding. The map contains
exactly those entries. At the caller, distinguish a malformed X11 envelope from an
invalid property inside a valid envelope. The latter yields no sample. A property
delivery stages the sample until a subsequent owner query. Require the same watched
owner, matching absolute serial for that query and no dirty or announced replacement.
A missing sample at this clean verification clears preferences to defaults. A stale
sample cannot be published.

These properties are proved for every state of the watch that a connection can reach, including mask
errors, pressure fences, BadWindow and retry:

* `xsettings_published`: a live session shows the defaults or a published value. For a published value
  one request read the whole property and the reader accepted it. A later owner query named the
  same window. No news came from the write of the read until that answer. News means that the server
  reported a change or deletion of the property, the end of the window, or a new manager. This holds after
  any host turns, with and without a clipboard scope. A concrete connection publishes serial 5.
* `xsettings_session_answer`: a frame that the sequence reader refuses leaves no successor. The answer to a
  request of the watch gives the application no event. An answer to the read never shows a new value.
  After a refused read a clean confirmation clears the older value.
* The framing (partial header, partial body, announced size above the limit) is that of every X11 packet,
  `randr_stream_framing`.

The request numbers are absolute positions in the request stream, counted from the setup. That no other
request of the connection owns such a number is a separate invariant (`PacketReachable.aux`). What is
outside: a server that conceals a change, or that names a wrong owner. The error of a watch request
other than BadWindow for the settings window ends the connection by the ordinary rule for errors.

### Work

`XSettingsWork.decodeW` is the reader with a count in it; it gives the same result, also the same error
(`xsettings_work`). With n = min(`eventQueue`, size/16) entries and L(n) = 3·(log2 n + 1) levels:

| Step | Units |
|---|---|
| Property above `displayReply` | 1, before any byte is read |
| Whole property, accepted or refused at any place | at most size·(2·L(n) + 4) + 18 |
| Preferences of an accepted snapshot | at most 120·L(n) + 3·`paragraphBytes` + 130 |

A unit is one byte looked at or copied, one field or one check. The name of a record is copied, decoded, checked
for its form, searched and inserted. The bound of the levels is proved for the balanced trees of the
standard library in [TreeWork](../LeanGtk/Core/TreeWork.lean), for searching, inserting and erasing. No step is quadratic in the
size of the property. The number of reads is not in this bound: the watch reads again when the owner
announces a change, so a run costs this bound for each announcement.

## Reproduction and remaining controls

The column **Extend** was the order for the tests of 8a. All of it is done:
[x11.randr-reader](../Tests/X11/RandRReader.lean) and [RandRSession](../Tests/X11/RandRSession.lean) for RandR,
[XSettingsReader](../Tests/X11/XSettingsReader.lean) and [XSettingsCaller](../Tests/X11/XSettingsCaller.lean) for
XSETTINGS.

| Fixture | Preserve | Extend (done) |
|---|---|---|
| [x11.randr](../Tests/X11/RandR.lean) | 92-byte two-monitor reply, all its proper prefixes, malformed counts and synthetic events | Split version and monitor frames at every byte through the stream caller. Test wrong pending kind, stale serial, maximum word count, unused outputs, appended packet, supersession and closure. |
| [x11.xsettings](../Tests/X11/XSettings.lean) | Both orders, nonzero unused bytes, opaque strings, malformed names and invalid preferences | Truncate small records at every byte in both orders. Mutate tag, lengths, padding extent, suffix, format, type, bytes-after, watch owner and verify serial. Check default clearing and absence of partial publication. |

For both, test exact limits and one byte or item either side. Count work on success
and rejection including tree comparisons, string scans, copying and failed prefixes.
A packet size bound alone omits repeated attempts. State the number of host retries
or a progress assumption when lifting a per-call bound to a run. Compare to the
independent readers in [X11Ext](../Tests/Fuzz/X11Ext.lean) with
`lake exe fuzz x11ext 20000`. Retain seeds and minimized cases per
[fuzzing conventions](fuzzing.md). Run `lake exe tests` and `scripts/gate.sh` on
the integrated checkout. These tests cannot substitute for caller proofs.
