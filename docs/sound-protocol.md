# The sound-server protocol, as lean-gtk speaks it

This is the written source for the Linux sound client of phase 20 (`docs/sound-plan.md`
section 7; Plan.md §4.15, M-6, M-7, M-9). The Lean codec under `LeanGtk/Backend/Pulse/` is
written from this document and from nothing else:

| Task | Writes | From sections |
|---|---|---|
| 20.10a | `Wire/Frame.lean`: the descriptor and the two kinds of frame | 3, 4 |
| 20.10b | `Wire/Value.lean`: tagged values | 5 |
| 20.11 | `Wire/Request.lean`, `Wire/Message.lean`: requests and server messages | 6, 7, appendices |
| 20.12 | `Address.lean`, `Client.lean`: address, cookie, handshake, tags | 3, 6.2 to 6.5, 8, 9 |
| 20.13 | `Stream.lean`: creation, credit, writes, control | 6.6 to 6.10, 7, 8, 9 |

The protocol is the *PulseAudio native protocol* at **protocol version 13**. PulseAudio and
PipeWire (through `pipewire-pulse`) accept it (observed); WSLg is expected to (plan
section 1; not checked). It has no standard: it is defined by its implementations.
Section 10 lists everything that is not yet confirmed.

Contents: 1 Provenance · 2 Notation · 3 Transport · 4 Framing · 5 Tagged values ·
6 Requests · 7 Server messages · 8 Sequences · 9 Differences between the servers ·
10 Unconfirmed and open points · Appendix A Command numbers · Appendix B Error codes ·
Appendix C Sample formats and channel positions

---

## 1. Provenance and licence

This document holds **facts only**: numbers, sizes, orders of fields and observed behaviour,
written in our own words. No code and no comment text is copied from PulseAudio (LGPL 2.1 or
later) or from PipeWire (MIT). Nothing in `LeanGtk/` is ported from either;
`docs/ported-code.md` has no entry for sound.

Every fact carries one or more of these marks:

| Mark | Meaning |
|---|---|
| **H** | Read from a public header or the protocol note of PulseAudio at tag `v17.0` (list below). |
| **O** | Observed with our probe client against PulseAudio 17.0 and pipewire-pulse 1.4.2 in the sandbox on 2026-12-22: `docs/sound-plan.md` section 3 and the runs of task 20.15. The probe is `scripts/pulse-probe.py` (it was `docs/probes/sound/pulse_probe.py`). A request layout is **O** when the probe sends it and both servers answer with a reply; a reply or message field is **O** when the probe reads or checks that field. |
| **O1** | Observed on PulseAudio 17.0 only. |
| **P** | The shape our fake server `scripts/pulse-peer.py` sends. Task 20.15 wrote it from what the probe printed, but no check in the probe pins the field down. A fact marked **P** alone is listed again in section 10 and must not be relied on. |

A statement with none of these marks is either a rule of ours (it then says "we" or "our")
or it is in section 10.

**Sources for H.** Repository `pulseaudio/pulseaudio` on GitHub (a mirror of the freedesktop
repository), tag `v17.0` (tag object `16be4f7accce287fd08519591c6356ffa61aaaf1`, commit
`1f020889c9aa44ea0f63d7222e8c2b62c3f45f68`). The files were fetched on 2026-12-22 into a
scratch directory, read as data, and neither executed nor committed.

| File | What was taken from it |
|---|---|
| `PROTOCOL` | which version added which field or message |
| `src/pulsecore/native-common.h` | order of the command enumeration (numbered by counting), cookie length, cookie file names, default port, socket name |
| `src/pulsecore/tagstruct.h` | the tag bytes; the placement rule for property lists |
| `src/pulsecore/pstream.c` | the descriptor: five words, their order, the flag masks, the frame size cap, which frames a receiver refuses |
| `src/pulse/def.h` | error codes, seek modes, the meaning of the buffer attributes, the "no index" value, names of the timing fields |
| `src/pulse/sample.h` | sample format codes and widths, channel and rate maxima |
| `src/pulse/channelmap.h` | channel position codes |
| `src/pulse/volume.h` | the unity, muted and invalid volume values |
| `src/pulse/proplist.h` | the property names `application.name` and `media.name` |
| `src/pulse/format.h` | encoding codes (not used at version 13) |
| `src/pulse/stream.h` | a null sink name lets the server choose; the notion of a synchronised stream |
| `src/pulse/internal.h` | the flag bits and the version mask of the version word |

SHA-256 of the files as fetched:

```
c84919fbecf455e50e6efc33a6c62c02f9d5ee880d29893796a62407adad0a22  PROTOCOL
17b6f9d79667bc47e13110b6bee20f3d8507a5e3f565c2b52a0e47246d587844  src/pulsecore/native-common.h
f6eeb000bc01f12f8d67cc010ef280b68dc328b985fec8ce4552b97e2afa318c  src/pulsecore/tagstruct.h
318e43f21968626cb7c9340da83a58f9fa27e282da41b26123f1e254ec9a5e7e  src/pulsecore/pstream.c
57241aeafcce72061367ba0b04fd96a254b64591ff191a5fa6cea11544b27481  src/pulse/def.h
ec2e621b68fd8bffd577033af2296d642de6c6d4425d1806507883c3bd1571a9  src/pulse/sample.h
74a1615e0e3a6e8577e2f668185a22d9f09b4b5ca5c615bfb47d991c76dc0f71  src/pulse/channelmap.h
8b7f02059f8b0f3a07f9a340861605a4ee2fd1b7f3145d4d7734bd2ed7661942  src/pulse/volume.h
55bbfbf16fd12ca7e3d3ba37f44c6e8bc4b519b48c3a9419d3e8f7b01efc8e7e  src/pulse/proplist.h
015214b2a3c2c5732ede1ff60e5b1b22a372b94037e1595d60197f54655ab755  src/pulse/format.h
3422eda7e0b3b3948c0cbec43f12be877ed992baa4c523a535d4c303a447a1a8  src/pulse/stream.h
9f81730ae0463303cd4cf9f9aa22663d016f64a725b644ca4c28e9a84bd1a3f0  src/pulse/internal.h
```

`pstream.c` and `internal.h` are not installed headers. Only constants and the receiver's
accept and refuse rules were taken from them; they are restated here as facts.

PipeWire's source was not read. Everything about pipewire-pulse here is **O**.

---

## 2. Notation

* All multi-byte integers on the wire are **big-endian** (H, O), except PCM samples, which
  have the byte order of their sample format (we send little-endian samples only).
* `u8`, `u32`, `u64`, `s64` are fixed-width integers. `0xFFFFFFFF` in a `u32` field often means
  "none" or "default"; the header calls it the invalid index (H).
* A **frame** in sections 3 and 4 is one descriptor plus its payload. (An *audio frame*, one
  sample per channel, is always called a *PCM frame* in this document.)
* "The reference receiver" is PulseAudio's own reader of frames, which the server and its
  client library share (H: `pstream.c`).

---

## 3. Transport

* A **Unix stream socket** (O). The server's socket file is called `native` (H); a
  per-user server keeps it at `$XDG_RUNTIME_DIR/pulse/native` (plan section 7; the directory
  part is in section 10). The address rules of plan section 7 are task 20.12's.
* One connection carries everything: control packets in both directions and audio packets
  from us to the server. There is no separate data connection.
* The byte stream is a sequence of frames (section 4) with nothing between them (O).
* The client speaks first: the first frame is the authentication request (O).
* **Never used by us:**
  * TCP. The protocol also runs over TCP, default port 4713 (H). We refuse TCP addresses.
  * Shared memory, in both forms (POSIX segments since version 10, memfd since version 31)
    (H). A side asks for it with flag bits in the version word (section 6.4). We never set
    them, so the server never sends a shared-memory frame, and our decoder refuses one
    (section 4.5).
  * Descriptor passing and any other ancillary data. PulseAudio reads the peer's credentials
    from the socket by itself; we send none (O: the probe sends none). Section 9 has the
    consequence for authentication without a cookie.

---

## 4. Framing

Implemented by `LeanGtk/Backend/Pulse/Wire/Frame.lean` (task 20.10a), proved in
`Spec/Stability/PulseFrame` (M-6).

### 4.1 The descriptor

Every frame starts with a descriptor of **20 bytes: five big-endian `u32` words** (H, O).

| Bytes | Word | Meaning |
|---|---|---|
| 0–3 | length | number of payload bytes that follow the descriptor (H, O) |
| 4–7 | channel | `0xFFFFFFFF`: control packet; anything else: audio for the stream with that channel (H, O) |
| 8–11 | offset, high word | audio packets: high half of a signed 64-bit offset (H) |
| 12–15 | offset, low word | audio packets: low half (H) |
| 16–19 | flags | control packets: 0; audio packets: the seek mode, and shared-memory bits (H) |

The payload follows at byte 20. The next descriptor follows the payload directly; there is
no padding and no alignment (O).

### 4.2 Control packets and audio packets

* **Control packet** (channel `0xFFFFFFFF`): the payload is a sequence of tagged values
  (section 5) that starts with a `u32` command and a `u32` tag (section 6.2) (O).
* **Audio packet** (any other channel): the payload is raw PCM for the playback stream whose
  creation reply returned that channel number (section 6.6) (O). We open no record stream
  (M-9), so we expect no audio packet from the server and need none. This is an
  expectation, not an observation: the probe skips such frames without a word (section 10).
  The framing layer decodes one like any other frame; the client layer drops it.

### 4.3 Offset and flags of an audio packet

* The **offset** is `high · 2³² + low`, read as a signed 64-bit count of bytes (H). With the
  seek mode it says where the bytes go in the stream's server-side buffer.
* The **low 8 bits of the flags** are the seek mode (H: mask `0x000000FF`):

  | Code | Mode | The offset is relative to |
  |---|---|---|
  | 0 | relative | the write index (H) |
  | 1 | absolute | the start of the buffer queue (H) |
  | 2 | relative on read | the read index (H) |
  | 3 | relative end | the end of the buffered data (H) |

  Offset 0 with mode 0 appends at the write index. That is the only form the probe sends,
  and both servers played it byte for byte (O).
* The **high 8 bits of the flags** (mask `0xFF000000`) belong to shared memory (H):
  `0x80000000` the payload is a reference to a shared block instead of the data (it is then
  exactly 16 bytes: four words, block, segment, index and length); `0x40000000` release and
  `0xC0000000` revoke, which are frames with no payload that carry a block number in the
  offset-high word; `0x20000000` the block lives in a memfd. Bit `0x00800000` marks a shared
  block as writable (H). Bits 8 to 22 have no meaning (H).

### 4.4 What the reference implementation sends and accepts (H)

Sender: a control packet has zero offset words and zero flags; an audio packet has its
channel, the offset split high then low, and the seek mode in the flags.

Receiver, once the 20 bytes are in:

1. if shared memory was not negotiated and any of the high 8 flag bits is set, the
   connection is dropped;
2. a release or revoke frame is handled without a payload (only with shared memory);
3. a length of 0, or above **16 MiB** (16 777 216 bytes), drops the connection;
4. a control packet with flags other than 0 drops the connection; its offset words are not
   examined;
5. an audio packet with a seek mode above 3 drops the connection; bits 8 to 23 are ignored
   when no shared-memory bit is set.

So a server never legitimately sends a zero-length frame, a frame above 16 MiB, or a control
packet with flags, to a client that did not ask for shared memory.

Not observed: the probe ignores the offset and flags words of what it receives, so the zeros
PulseAudio writes there are **H** only, and pipewire-pulse's are unknown (section 10).

### 4.5 What our decoder accepts

The server is an untrusted peer (plan section 4.5). `Frame.scan` reads the five words and
decides from them alone, in this order:

1. **Length above `Limits.audioReply`** (default 64 KiB): `Error.limitExceeded` with
   `LimitKind.audioReply`, the length and the limit. This test is first, so an oversized
   length is always reported this way, whatever the other words say.
2. **Length 0:** malformed ("empty frame"). This covers the payload-free shared-memory
   frames too.
3. **Length above 16 MiB:** malformed. It can only happen when the local limit was raised
   above the protocol's cap.
4. **Control packet with flags other than 0:** malformed. Its offset words are ignored, as
   the reference receiver ignores them.
5. **Audio packet whose flags word is not exactly 0, 1, 2 or 3:** malformed. This is
   stricter than the reference receiver (which ignores bits 8 to 23) and refuses every
   shared-memory bit, which we never negotiate.

Only after these tests does the scanner wait for, and then copy, the payload. A refused
frame costs no allocation. Every malformed frame is a protocol error for the session, which
falls back to silence (plan section 4.6).

### 4.6 What our encoder sends

* Control packet: length, `0xFFFFFFFF`, 0, 0, 0, then the payload.
* Audio packet: length, the stream's channel, the offset (always 0), the seek mode (always
  0), then the PCM bytes. The encoder can express the other three seek modes and any offset
  because the decoder must accept them; the client never uses them.
* The encoder refuses: an empty payload (the server would drop the connection); a payload
  above **64 KiB** (65 536 bytes; `Frame.maxSend`), our cap for both kinds of frame (plan
  section 7: audio packets of at most 64 KiB; the server would take up to 16 MiB); a
  payload above `Limits.audioReply`, so that everything we encode is something our own
  decoder accepts under the same limits (with the defaults the two caps are equal); and an
  audio packet addressed to channel `0xFFFFFFFF`.
* The length word of an encoded frame is the payload's size, exactly (proved).

### 4.7 Scanning a receive buffer

`Frame.scan lim bytes start` answers for the buffer from absolute offset `start`:

* **need `e`**: more input is needed, up to absolute offset `e`. With fewer than 20 bytes,
  `e = start + 20`. With an accepted descriptor and an incomplete payload,
  `e = start + 20 + length`. Always `bytes.size < e ≤ start + 20 + Limits.audioReply`.
* **done `frame next`**: one frame, and the absolute offset of the next descriptor.
* an **error** value, as in section 4.5; also when `start` is beyond the buffer.

With a buffer that only grows, a frame takes at most two "need" answers, one for the
descriptor and one for the payload, and the client never has to buffer more than 20 bytes
plus the limit for one frame. (The bound on "need" is proved. That a "need" is followed by
"done" once the bytes are there follows from the definition and is tested by cutting
streams at every offset; it is not stated as a theorem.) `Frame.decode` is the strict form:
exactly one frame, no bytes left over.

---

## 5. Tagged values

The payload of a control packet is a sequence of values. Each value starts with one tag
byte; there are no lengths other than the ones shown and no padding (O). The tag bytes are
**H** (`tagstruct.h`); an encoding is **O** when the probe writes or reads it.

| Tag | Byte | Value | Encoding after the tag | Marks | Used at v13 by us |
|---|---|---|---|---|---|
| `L` | `0x4C` | unsigned 32-bit | 4 bytes | H, O | yes |
| `B` | `0x42` | unsigned 8-bit | 1 byte (what the probe's reader assumes; no version-13 message of ours carries one) | H; encoding unconfirmed | no |
| `R` | `0x52` | unsigned 64-bit | 8 bytes | H; O for the size (the probe's reader parsed real replies); which fields carry it is P | latency reply |
| `r` | `0x72` | signed 64-bit | 8 bytes, two's complement | H, O | latency reply |
| `U` | `0x55` | microseconds | unsigned 64-bit, 8 bytes | H; O for the size; which fields carry it is P | replies only |
| `T` | `0x54` | time value | two `u32`: seconds, then microseconds (8 bytes) | H, O (size); the order of the halves is P | latency |
| `t` | `0x74` | string | the bytes, then one zero byte; no length; cannot contain a zero byte | H, O | yes |
| `N` | `0x4E` | null string | nothing | H, O | yes |
| `1` | `0x31` | boolean true | nothing | H, O | yes |
| `0` | `0x30` | boolean false | nothing | H, O | yes |
| `x` | `0x78` | arbitrary bytes | `u32` length, then that many bytes | H, O | yes |
| `a` | `0x61` | sample spec | `u8` format, `u8` channels, `u32` rate (6 bytes) | H, O | yes |
| `m` | `0x6D` | channel map | `u8` count *n*, then *n* bytes, one position each | H, O | yes |
| `v` | `0x76` | channel volumes | `u8` count *n*, then *n* `u32` volumes | H, O | yes |
| `V` | `0x56` | one volume | `u32` (the probe's reader assumes it; no message of ours carries one) | H; encoding unconfirmed | no |
| `P` | `0x50` | property list | entries, then `N`; see below | H, O | yes |
| `f` | `0x66` | format info | not needed at version 13; encoding unconfirmed | H | no |

Byte `0x00` is the invalid tag (H). Any tag byte not in this table, and any value that runs
past the end of the payload, is malformed.

**Property list.** After `P`, zero or more entries, then a null string `N` (O). One entry is
three values: a string `t` (the key), a `u32` `L` (the length of the value), and arbitrary
bytes `x` whose own length equals that `u32` (O). A text value is sent with a trailing zero
byte, and both lengths count it (O). The keys we send are `application.name` and
`media.name` (H, O).

**Placement rule (H).** A property list may only be the last value of a packet, or be
followed by a value that is not a string. Both of our uses end the packet.

**Sample spec.** Formats in appendix C; we send 0 (unsigned 8-bit) and 3 (signed 16-bit
little-endian). Channels 1 to 32 and rates up to 768 000 Hz are valid for the server (H);
our own limits are tighter (`Limits.audioRate`, mono or stereo).

**Channel map.** Positions in appendix C. Mono: one byte `0`. Stereo: `1, 2` (front left,
front right) (H, O).

**Volume.** Unity is `0x10000`, silence is 0, `0xFFFFFFFF` is invalid (H). We always send
unity, one value per channel (O); gain is applied in Lean (M-2).

**Decoder rules of ours** (task 20.10b): counts and lengths are checked against the bytes
that remain before anything is copied; a string is bounded by the end of the payload; a
value's size never exceeds the frame, which is itself at most `Limits.audioReply`.

---

## 6. Requests: the closed command set at version 13

### 6.1 Command numbers

A command is a `u32`. The numbers are the positions in one enumeration (H; appendix A has all
of them). The ones we send or interpret:

| No. | Command | Direction | Marks |
|---|---|---|---|
| 0 | error | server → client | H, O |
| 2 | reply | server → client | H, O |
| 3 | create playback stream | client → server | H, O |
| 4 | delete playback stream | client → server | H, O |
| 8 | auth | client → server | H, O |
| 9 | set client name | client → server | H, O |
| 12 | drain playback stream | client → server | H, O |
| 14 | get playback latency | client → server | H, O |
| 41 | cork playback stream | client → server | H, O |
| 42 | flush playback stream | client → server | H, O |
| 61 | request (credit) | server → client | H, O |
| 62 | overflow | server → client | H, O |
| 63 | underflow | server → client | H, O |
| 64 | playback stream killed | server → client | H, O1 |
| 76 | playback stream suspended | server → client | H, O1 |
| 78 | playback stream moved | server → client | H, O |
| 86 | started | server → client | H, O |

**The four numbers the plan had from memory are all confirmed.** 62, 64, 76 and 78 are the
positions of those messages in the enumeration of `native-common.h` at `v17.0` (counted by a
script, not by eye), and task 20.15 provoked all four on PulseAudio 17.0. pipewire-pulse
1.4.2 sent 62 and 78 but neither 76 nor 64 (section 9).

The eight client commands above are the whole set (plan section 7). The request type of
task 20.11 has no constructor for any other number (M-9). The probe also uses 20, 21, 44,
49, 67 and 70 to set up and provoke its tests; the toolkit never sends them.

### 6.2 The shape of a control packet

```
L command   L tag   fields…
```

* **Request** (client → server): the tag is chosen by the client. The probe counts up from 1
  (O). Tags of outstanding requests must be distinct (M-7a). We never use `0xFFFFFFFF`
  (see unsolicited messages below).
* **Reply** (command 2) and **error** (command 0): the tag is the tag of the request they
  answer (O). A reply's fields depend on the request. An error has one field, `L` error
  code (O; appendix B).
* **Unsolicited message** (any other command from the server): the tag carries nothing. Our
  fake server sends `0xFFFFFFFF` (P); the probe does not look at it. A decoder must not rely
  on its value.

Rule of ours for every reply and message: read the fields this document lists, in order,
with their tags; **ignore any values after them**. A server that negotiated a higher version
by mistake, or a later protocol revision, appends fields at the end (H: the protocol note
adds its fields "at the end"). A field that is missing or has the wrong tag is a protocol
error.

### 6.3 Versions

* The field lists below are for **protocol version 13** (H: PulseAudio 0.9.11 and later).
  Field lists depend on the version; the server uses `min(client's version, its own)`
  (O: the probe computes the same and both servers accept its version-13 layouts).
* Both servers report 35 (O). We ask for 13 and nothing else.
* Rule of ours: if the server's version is below 13, give up (protocol error, then
  silence). Below 13 the stream name is a string field instead of a property list and the
  set-client-name reply is empty (H); we do not implement that.
* Each field below says since which version it exists. "v8" means "always".

### 6.4 Auth (command 8)

Request (O):

| # | Field | Type | Since | Value we send |
|---|---|---|---|---|
| 1 | version word | `L` | v8 | `0x0000000D` (13, no flag bits) |
| 2 | cookie | `x` | v8 | exactly 256 bytes |

Reply (O):

| # | Field | Type | Since |
|---|---|---|---|
| 1 | server's version word | `L` | v8 |

**Version word.** The low 16 bits are the protocol version; the high 16 bits are flags
(H; O: the probe masks with `0xFFFF`). Bit 31 (`0x80000000`) asks for shared memory, bit 30
(`0x40000000`) says memfd is supported (H). We send no flag bits and ignore the flag bits of
the reply.

**Cookie.** The value must be exactly 256 bytes, even when it is all zeros (H: the length;
O: plan section 3). The cookie file holds exactly those 256 bytes. Its names are `cookie`
and, as a fallback, `.pulse-cookie` (H); the private PulseAudio wrote its own to
`$HOME/.config/pulse/cookie` (O1). Where to look, and which cookie to send, is plan
section 7's rule and task 20.12's.

**Outcome.** A reply means authenticated. An error means refused (O: the auth-race probe
counts command 0 as "denied"). The code for a refusal is expected to be 1, access denied
(H names the code; the probe did not record which code came). Treat any error reply to auth
as a refusal. Until auth has been answered, send nothing else.

### 6.5 Set client name (command 9)

Request (O):

| # | Field | Type | Since | Value we send |
|---|---|---|---|---|
| 1 | properties | `P` | v13 (a string name before) (H) | `application.name` = the session's name |

Reply (O):

| # | Field | Type | Since |
|---|---|---|---|
| 1 | client index | `L` | v13 (H) |

### 6.6 Create playback stream (command 3)

Request at version 13: **21 fields** (O for the order and the types: this is what the probe
sends and both servers accept).

| # | Field | Type | Since | Value we send | Marks for the meaning |
|---|---|---|---|---|---|
| 1 | sample spec | `a` | v8 | the stream's format, channels, rate | O |
| 2 | channel map | `m` | v8 | `[0]` or `[1, 2]` | O |
| 3 | sink index | `L` | v8 | `0xFFFFFFFF` (none) | H, O |
| 4 | sink name | `t` or `N` | v8 | `N`: the server chooses (H: `stream.h`); the probe sends a name, or `N` for `@default` | O for a name |
| 5 | maxlength | `L` | v8 | `0xFFFFFFFF` (server default) | H, O |
| 6 | corked | `0`/`1` | v8 | false; true starts the stream paused | O |
| 7 | tlength | `L` | v8 | target length in bytes, from `StreamConfig.latency` | H, O |
| 8 | prebuf | `L` | v8 | `0xFFFFFFFF` (server default: equal to tlength) | H, O |
| 9 | minreq | `L` | v8 | `0xFFFFFFFF` (server default) | H, O |
| 10 | sync id | `L` | v8 | 0 in the probe; see section 10, item 13, for several streams | O for 0; name P |
| 11 | volume | `v` | v8 | `0x10000` per channel | H, O |
| 12 | no remap channels | `0`/`1` | v12 | false | H, O |
| 13 | no remix channels | `0`/`1` | v12 | false | H, O |
| 14 | fix format | `0`/`1` | v12 | false | H, O |
| 15 | fix rate | `0`/`1` | v12 | false | H, O |
| 16 | fix channels | `0`/`1` | v12 | false | H, O |
| 17 | no move | `0`/`1` | v12 | false | H, O |
| 18 | variable rate | `0`/`1` | v12 | false | H, O |
| 19 | start muted | `0`/`1` | v13 | false | O for a boolean here; name H, P |
| 20 | adjust latency | `0`/`1` | v13 | false | O for a boolean here; name H, P |
| 21 | properties | `P` | v13 (before, a string name) | `media.name` | H, O |

Notes:

* The protocol note says "six" flags came with version 12 but lists these seven; both
  servers take seven (O).
* For version 13 the note names `peak_detect` and `adjust_latency` for both kinds of stream
  and `start_muted` for playback. A playback request carries exactly two booleans there (O).
  Our fake server reads them as "muted" and "adjust latency" (P). We send false for both, so
  the names do not matter to the codec.
* Versions 14 to 21 append more fields (H). A version-13 client never sends them.

**Buffer attributes** (H: `def.h`, in our words). All are byte counts.

| Attribute | Meaning | "Server default" |
|---|---|---|
| maxlength | hard cap of the stream's server-side buffer; writing beyond it overflows | `0xFFFFFFFF` |
| tlength | target fill. The server asks for more only while the buffer holds less than this. With "adjust latency" false it sizes the per-stream buffer only | `0xFFFFFFFF` (about two seconds) |
| prebuf | playback starts only when this much is buffered, and again after an underrun | `0xFFFFFFFF` (equal to tlength) |
| minreq | the server does not ask for fewer bytes than this at once | `0xFFFFFFFF` |

The value `0xFFFFFFFF` is "let the server choose" for each of them (H; O for maxlength,
prebuf and minreq). The protocol note adds that since version 13 a value of 0 can also stand
for a default, while the header gives prebuf = 0 its own meaning (no automatic start or
stop). We never send 0 in these four fields.

Reply at version 13 (O for fields 1 to 3; H for 4 to 12):

| # | Field | Type | Since | Marks |
|---|---|---|---|---|
| 1 | channel | `L` | v8 | O: the channel word of this stream's audio packets and the first field of its later requests and messages |
| 2 | stream index | `L` | v8 | O: the server's index of the stream (its "sink input") |
| 3 | missing | `L` | v8 | O: the first credit, in bytes |
| 4 | maxlength | `L` | v9 | H, P: the value in effect |
| 5 | tlength | `L` | v9 | H, P |
| 6 | prebuf | `L` | v9 | H, P |
| 7 | minreq | `L` | v9 | H, P |
| 8 | sample spec | `a` | v12 | H, P: what the server uses |
| 9 | channel map | `m` | v12 | H, P |
| 10 | sink index | `L` | v12 | H, P |
| 11 | sink name | `t` | v12 | H, P |
| 12 | suspended | `0`/`1` | v12 | H, P |
| 13 | sink latency | `U` | v13 | P only |

The client needs fields 1 to 3. It may read 4 to 7 to learn the buffer the server chose.
Everything after the last field it reads is ignored (section 6.2).

### 6.7 Delete playback stream (command 4)

Request (O): `L` channel. Reply: no fields (P; the probe ignores the body).
After the reply the channel is gone: any further request for it gets error 5 (O).

### 6.8 Cork (command 41) and flush (command 42)

* Cork request (O): `L` channel, then a boolean: true pauses, false resumes. Reply: no
  fields (P). While corked the read index does not move (O).
* Flush request (O): `L` channel. Reply: no fields (P). After a flush the write index
  equals the read index on both servers (O); the values themselves differ between the
  servers (section 9).

### 6.9 Drain (command 12)

Request (O): `L` channel. The reply comes only when everything written has been played
(O: the probe waits for it before it deletes the stream; the capture then holds the whole
pattern). Reply: no fields (P). A client must give the wait a deadline.

### 6.10 Get playback latency (command 14)

Request (O):

| # | Field | Type | Value we send |
|---|---|---|---|
| 1 | channel | `L` | the stream's channel |
| 2 | client time | `T` | zeros (the probe sends zeros) |

Reply at version 13, nine fields. The positions of fields 3, 6 and 7 are O (the probe reads
them by index); the rest is P.

| # | Field | Type | Since | Marks |
|---|---|---|---|---|
| 1 | sink latency | `U` | v8 | P |
| 2 | source latency | `U` | v8 | P (zero for playback) |
| 3 | playing | `0`/`1` | v8 | O |
| 4 | the request's time, echoed | `T` | v8 | P |
| 5 | the server's time | `T` | v8 | P |
| 6 | write index | `r` | v8 | O: bytes, signed |
| 7 | read index | `r` | v8 | O: bytes, signed |
| 8 | underrun for | `R` | v13 | O (pipewire-pulse gives 2⁶⁴−1 while playing); position P |
| 9 | playing for | `R` | v13 | P |

The client uses fields 3, 6 and 7 only. `write index − read index` is the number of bytes
buffered on the server (H). Compare differences, never the raw indices (section 9).

---

## 7. Server messages

Every control packet from the server is one of: a reply, an error, or an unsolicited
message. The first field of every stream message is the stream's **channel** (O for 61, 62,
64, 76, 78; P for 63 and 86).

| No. | Message | Fields we read | Marks | Handling (plan section 7) |
|---|---|---|---|---|
| 2 | reply | by request (section 6) | O | matched by tag (M-7a) |
| 0 | error | `L` code | O | matched by tag |
| 61 | request | `L` channel, `L` bytes | O (exactly two fields) | adds credit (M-7b) |
| 62 | overflow | `L` channel | O | counted |
| 63 | underflow | `L` channel | O for the message; field P | counted |
| 86 | started | `L` channel | O for the message; field P | noted |
| 64 | playback stream killed | `L` channel | O1 | the stream is gone; final |
| 76 | playback stream suspended | `L` channel, boolean (true: suspended, false: resumed) | O1 | stream state |
| 78 | playback stream moved | `L` channel, then more (below) | O | stream state |

* **Request** grants bytes. The probe adds the count to its credit and never writes more
  than its credit (O). The creation reply's "missing" field is the first grant.
* **Overflow** came when four times the buffer was written to a corked stream with a small
  maxlength, far beyond the credit (O). A client that respects the credit does not cause it.
* **Underflow** from version 23 on has a second field, a signed 64-bit index (H). At
  version 13 it has one.
* **Started** exists since version 13 (H). It was seen when a stream began to play (O); the
  exact conditions are not pinned down.
* **Moved**: after the channel the probe finds the new sink's name among the fields (O).
  Our fake server sends: `L` sink index, `t` sink name, boolean suspended, then for
  version 13 `L` maxlength, `L` tlength, `L` prebuf, `L` minreq, `U` sink latency (P). The
  client needs the channel only.
* **Killed** must not be relied on: pipewire-pulse did not send it when the stream was
  killed, although the stream was gone (section 9). The dependable sign is **error 5** on
  the next request for that channel.

**Errors.** Appendix B lists the codes (H). Observed: 5, no such entity, for every request on
a deleted or killed stream, on both servers (O). Used by our fake server and confirmed from
the header, but not seen from a real server: 1 access denied, 7 protocol error, 19 not
supported.

**Everything else is skipped.** A control packet whose command is not in the table above is
dropped whole, by the length of its frame; its fields are never interpreted (plan
section 7). That includes, among others (numbers H):

| No. | Message | Why a server might send it |
|---|---|---|
| 65, 77, 79, 93, 95 | record-stream messages | never: we open no record stream |
| 66 | subscribe event | only after a subscribe request, which we never send |
| 87 | extension | extension traffic |
| 91 | client event | since version 15 |
| 92 | playback stream event | since version 15 |
| 94 | playback buffer attributes changed | since version 15 |
| 101, 102 | enable, disable the shared ring-buffer channel | only with shared memory |
| 103 | register memfd segment | only with memfd |

A server that honours version 13 sends none of the version-15 messages. If one arrives it is
skipped like any unknown number. A reply or an error whose tag matches no outstanding
request is a protocol error (our choice; M-7a, M-7d): the client never forgets a request
before its answer, so such an answer means that the two sides disagree about the
connection.

The table of names in `scripts/pulse-probe.py` labels 89, 90 and 91 as "buffer attributes
changed", "client event" and "stream event". By the header those are 94, 91 and 92; 89 and
90 are card commands. None of them was observed, so nothing depends on the labels.

---

## 8. Sequences

All of this is what the probe does against both servers (O), unless marked.

**Handshake.**

1. Connect to the Unix socket.
2. Send auth (version 13, 256-byte cookie). Wait for its reply or error.
3. Send set client name. Wait for the reply (client index).

**Stream creation and credit.**

4. Send create playback stream. The reply gives the channel, the stream index and the first
   credit.
5. Each request message for that channel adds its byte count to the credit.

**Writing.**

6. While there is credit and data: send one audio packet on the stream's channel with
   `min(credit, queued)` bytes rounded down to a whole number of PCM frames, at most 64 KiB
   (the probe uses at most 4096 by default), offset 0, seek mode 0; subtract its size from
   the credit. Never pad: on an underrun the server plays silence itself (plan section 7).
7. Playback starts when prebuf bytes are buffered (H). The server sends started when a
   stream begins to play and underflow when its buffer runs dry (O: both were seen; a
   streaming client on PulseAudio's unclocked pipe sink underruns constantly).

**Control.** Each is one request and one reply, matched by tag:

* cork true or false: pause or resume;
* flush: drop what is buffered on the server;
* latency: read the indices;
* drain: the reply arrives when the buffer has played out;
* delete: close the stream.

Requests may be outstanding while audio packets are sent; replies and unsolicited messages
arrive interleaved in any order (O: the probe handles credit while it waits for replies).

**Close.** After delete's reply, close the socket. Rule of ours: while the connection is
good, a stream is always deleted before the socket is closed.

**Failure at any step** (no socket, refused, error reply, malformed frame, end of file):
the session falls back to the null device and records the reason (plan section 4.6).

---

## 9. Differences between the servers

| Topic | PulseAudio 17.0 | pipewire-pulse 1.4.2 |
|---|---|---|
| Version reported | 35 | 35, with server version string 15.0.0 |
| Cookie | needed, unless the kernel's peer credentials show the same user | ignored |
| Auth with a zero cookie | racy: 1 of 614 attempts was refused while the server was busy; 400 of 400 succeeded on an idle machine. The server reads credentials only once it has enabled them on the accepted socket, and a fast client can send first. Its log shows `uid=65534 … success=0` for such a connection, even for connections that the cookie then carried | always accepted |
| Killed (64) after a kill | sent | **not sent**; the stream is gone and later requests give error 5 |
| Suspended (76) | sent, with true and with false | not sent |
| Overflow (62), moved (78) | sent | sent |
| Latency reply, "underrun for" | a count | 2⁶⁴−1 while not underrunning |
| Indices after a flush | write = read | write = read, but both are reset differently: compare the difference |
| Read index after a second cork | can go backwards (11520, then 2000) | not reported |
| Pipe sink | not clocked: renders as fast as its reader reads | clocked |
| Null sink | takes a new stream's first bytes 1 to 2 s late | not reported |
| Resampling | to the sink's rate | to the graph rate (48 000 by default) |
| Byte-exact delivery | needs unity volume and the stream's rate equal to the sink's | needs unity volume and the graph rate |

Consequences for the client:

* Send the real cookie whenever it can be read; on an access error with a zero cookie,
  reconnect once after a short wait (plan section 7).
* Never wait for "killed" or "suspended". Treat error 5 on a stream's request as "the stream
  is gone".
* Never treat an index as monotonic, and never treat "underrun for" as a number of bytes.
* Protocol version 13 works unchanged on both (O).

---

## 10. Unconfirmed and open points

Nothing in this section is to be coded as a fact. Each item names the task that can settle
it with `scripts/with-pulse.sh` and `scripts/pulse-probe.py`, which print the fields of
every reply and message.

**Framing (20.10a; settle in 20.17).**

1. Offset and flags words of control packets from the server: zero by the header for
   PulseAudio; not observed on either server, since the probe ignores them. Our decoder
   therefore ignores the offset words and requires flags 0, which the reference client
   library also requires of every server. If both servers are seen to send zero offsets,
   the decoder could be made strict.
2. Whether pipewire-pulse enforces the 16 MiB cap and the non-zero length is unknown. We
   stay far inside both.
3. Whether a server ever sends an audio packet to a playback-only client was not observed:
   the probe skips such frames silently. The client drops them.

**Tagged values (20.10b).**

4. `T`: which half is seconds and which is microseconds is P only. We send zeros and ignore
   what we receive.
5. `V` and `f`: encodings unconfirmed. No request, reply or message of the version-13
   subset carries them. A decoder treats them as unknown tags.
6. Whether a server ever sends a string that is not valid UTF-8, or an empty property list
   entry, is unknown. Sink names are opaque bytes to us.

**Requests and replies (20.11, 20.13).**

7. Creation reply fields 4 to 13: the header gives 4 to 12; the final `U` is P only. Confirm
   by printing the probe's `rest`.
8. Latency reply: names and types of fields 1, 2, 4, 5, 8 and 9 are P only; only the
   positions of 3, 6 and 7 are pinned by the probe.
9. Replies of delete, cork, flush and drain are believed empty (P). The decoder accepts and
   ignores any body.
10. The error code of a refused auth (expected 1), and codes 7 and 19: in the header, not
   observed from a real server.
11. The tag of unsolicited messages (`0xFFFFFFFF` in our fake server) was not recorded from
    a real server.
12. Sink name `N` with sink index `0xFFFFFFFF` as "the default sink": the header says a null
    name lets the server choose, and the probe has `--sink @default` for it, but the plan's
    recorded runs name the sink. Confirm with one run.
13. **Sync id with several streams.** The tenth field of the creation request is believed to
    name a group of streams of one connection that start together. The probe opens one
    stream per connection with 0. A session may hold up to `Limits.audioStreams` streams on
    one connection: give each its own value (for example its stream id) unless a test shows
    that equal values do not couple them.
14. Fields of underflow (63) and started (86) beyond "a channel comes first" were not
    checked by the probe.
15. Moved (78): only the channel and the presence of the new sink's name are checked. After
    a move the buffer attributes may differ; whether the server then sends a new request
    for credit was not recorded.
16. Buffer attribute 0 as "default" since version 13 against prebuf = 0 as "no automatic
    start": the two sources disagree for prebuf. We send neither.
17. "Adjust latency" is sent as false, so tlength sizes the per-stream buffer and the sink's
    own latency comes on top. Task 20.23 (pacing) may want it true; that is a change of one
    boolean and needs a measurement.

**Transport (20.12).**

18. The default socket path `$XDG_RUNTIME_DIR/pulse/native`: the file name is in the header;
    the directory is from the plan and was not exercised, because every test names its
    socket.
19. Formats other than signed 16-bit little-endian were never played. The widths in
    appendix C are from the header's descriptions; unsigned 8-bit output needs one exact
    end-to-end run before it is relied on.

**Not checked at all:** PulseAudio versions other than 17.0, a real sound card, WSLg.

---

## Appendix A. Command numbers (H)

Positions in the command enumeration of `native-common.h` at `v17.0`, numbered from 0 by a
script. Names are ours. Commands marked ● are the closed set of section 6; ○ are the
messages of section 7.

| No. | Command | No. | Command |
|---|---|---|---|
| 0 ○ | error | 53–56 | obsolete autoload commands |
| 1 | timeout (never on the wire) | 57 | get record latency |
| 2 ○ | reply | 58 | cork record stream |
| 3 ● | create playback stream | 59 | flush record stream |
| 4 ● | delete playback stream | 60 | prebuf playback stream |
| 5 | create record stream | 61 ○ | request |
| 6 | delete record stream | 62 ○ | overflow |
| 7 | exit | 63 ○ | underflow |
| 8 ● | auth | 64 ○ | playback stream killed |
| 9 ● | set client name | 65 | record stream killed |
| 10 | look up sink | 66 | subscribe event |
| 11 | look up source | 67 | move sink input |
| 12 ● | drain playback stream | 68 | move source output |
| 13 | stat | 69 | set sink input mute |
| 14 ● | get playback latency | 70 | suspend sink |
| 15 | create upload stream | 71 | suspend source |
| 16 | delete upload stream | 72 | set playback stream buffer attributes |
| 17 | finish upload stream | 73 | set record stream buffer attributes |
| 18 | play sample | 74 | update playback stream sample rate |
| 19 | remove sample | 75 | update record stream sample rate |
| 20 | get server info | 76 ○ | playback stream suspended |
| 21 | get sink info | 77 | record stream suspended |
| 22 | get sink info list | 78 ○ | playback stream moved |
| 23 | get source info | 79 | record stream moved |
| 24 | get source info list | 80 | update record stream properties |
| 25 | get module info | 81 | update playback stream properties |
| 26 | get module info list | 82 | update client properties |
| 27 | get client info | 83 | remove record stream properties |
| 28 | get client info list | 84 | remove playback stream properties |
| 29 | get sink input info | 85 | remove client properties |
| 30 | get sink input info list | 86 ○ | started |
| 31 | get source output info | 87 | extension |
| 32 | get source output info list | 88 | get card info |
| 33 | get sample info | 89 | get card info list |
| 34 | get sample info list | 90 | set card profile |
| 35 | subscribe | 91 | client event |
| 36 | set sink volume | 92 | playback stream event |
| 37 | set sink input volume | 93 | record stream event |
| 38 | set source volume | 94 | playback buffer attributes changed |
| 39 | set sink mute | 95 | record buffer attributes changed |
| 40 | set source mute | 96 | set sink port |
| 41 ● | cork playback stream | 97 | set source port |
| 42 ● | flush playback stream | 98 | set source output volume |
| 43 | trigger playback stream | 99 | set source output mute |
| 44 | set default sink | 100 | set port latency offset |
| 45 | set default source | 101 | enable shared ring-buffer channel |
| 46 | set playback stream name | 102 | disable shared ring-buffer channel |
| 47 | set record stream name | 103 | register memfd segment |
| 48 | kill client | 104 | send object message |
| 49 | kill sink input | 105 | (end of the enumeration) |
| 50 | kill source output | | |
| 51 | load module | | |
| 52 | unload module | | |

## Appendix B. Error codes (H)

The `u32` of an error message. Only 5 was observed (O).

| Code | Meaning | Code | Meaning |
|---|---|---|---|
| 0 | no error | 14 | module initialisation failed |
| 1 | access denied | 15 | bad state |
| 2 | unknown command | 16 | no data |
| 3 | invalid argument | 17 | incompatible protocol version |
| 4 | entity exists | 18 | data too large |
| 5 | no such entity (O) | 19 | operation not supported |
| 6 | connection refused | 20 | unknown error code |
| 7 | protocol error | 21 | no such extension |
| 8 | timeout | 22 | obsolete functionality |
| 9 | no authentication key | 23 | not implemented |
| 10 | internal error | 24 | client forked |
| 11 | connection terminated | 25 | input or output error |
| 12 | entity killed | 26 | device or resource busy |
| 13 | invalid server | 27 and above | not an error code |

A code we do not know is kept as its number; it is never a reason to fail decoding.

## Appendix C. Sample formats and channel positions (H)

**Sample formats** (the first byte of a sample spec). Width is bytes per sample.

| Code | Format | Width | Code | Format | Width |
|---|---|---|---|---|---|
| 0 | unsigned 8-bit | 1 | 7 | signed 32-bit, little-endian | 4 |
| 1 | 8-bit A-law | 1 | 8 | signed 32-bit, big-endian | 4 |
| 2 | 8-bit mu-law | 1 | 9 | signed 24-bit packed, little-endian | 3 |
| 3 | signed 16-bit, little-endian (O) | 2 | 10 | signed 24-bit packed, big-endian | 3 |
| 4 | signed 16-bit, big-endian | 2 | 11 | signed 24-bit in 32, little-endian | 4 |
| 5 | 32-bit float, little-endian | 4 | 12 | signed 24-bit in 32, big-endian | 4 |
| 6 | 32-bit float, big-endian | 4 | 13 and above | invalid | |

We send 0 and 3 only (plan section 2). Only 3 was played end to end (O).

**Channel positions** (the bytes of a channel map). We send 0, 1 and 2 only.

| Code | Position | Code | Position |
|---|---|---|---|
| 0 | mono | 6 | rear right |
| 1 | front left | 7 | low-frequency effects |
| 2 | front right | 8 | front left of centre |
| 3 | front centre | 9 | front right of centre |
| 4 | rear centre | 10 | side left |
| 5 | rear left | 11 | side right |

Codes 12 and above are auxiliary and top positions that we never send. A server accepts at
most 32 channels and rates up to 768 000 Hz (H).
