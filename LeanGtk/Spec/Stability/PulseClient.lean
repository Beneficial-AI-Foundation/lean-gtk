import LeanGtk.Backend.Pulse.Address
import LeanGtk.Backend.Pulse.Client

/-!
# The sound-server client: address, handshake, replies (Plan.md §4.15 M-7 (a), (d), M-9)

`Pulse.Client.State lim κ` is the client of one connection; `κ` is the type of the caller's own
keys. Statements about "every state" hold of every value of that type, so of every state that
can be reached. Several statements speak of input that completes one control packet:
`Frame.encodeControl lim payload = .ok (s.buffer ++ input)` says that the bytes kept from before
and the new ones are together exactly one control packet with that payload. By
`pulse_client_split_independent` this describes every stream of packets, however it is cut.
-/

namespace LeanGtk.Spec
open Pulse Pulse.Wire Pulse.Client

/-! ## The machine -/

/-- PRIMARY SPEC
M-7 (a), the bounds: in every state of the sound client, during the handshake and after it, the
tags of the outstanding requests are distinct, none is 2³² − 1 (the tag of unsolicited
messages), and there are at most eight for each stream the limits allow (at least 1, at most
65535). The bytes kept between two reads are fewer than `Limits.audioReply` + 20: one packet
that is not complete. -/
def pulse_client_bounded : Prop :=
  ∀ (lim : Limits) (κ : Type) (s : State lim κ),
    s.phase.tags.Nodup ∧ 0xFFFFFFFF ∉ s.phase.tags ∧
    s.phase.tags.length ≤ max 1 (min (8 * lim.audioStreams) 65535) ∧
    s.buffer.size < lim.audioReply + 20

/-- PRIMARY SPEC
M-7: how the server's byte stream is cut into reads does not matter. From any state, receiving
two pieces one after the other gives the same final state, the same events in the same order
and the same bytes to send as receiving them at once; repeated, this covers any number of
pieces, down to single bytes. -/
def pulse_client_split_independent : Prop :=
  ∀ (lim : Limits) (κ : Type) (s : State lim κ) (a b : ByteArray),
    (s.receive (a ++ b)).state = ((s.receive a).state.receive b).state ∧
    (s.receive (a ++ b)).events = (s.receive a).events ++ ((s.receive a).state.receive b).events ∧
    (s.receive (a ++ b)).send = (s.receive a).send ++ ((s.receive a).state.receive b).send

/-- PRIMARY SPEC
M-7 (a): each answer goes to the request with its tag. Let the client be ready, and let the
input complete one control packet that is a reply or an error with some tag.
If a request `e` with that tag is outstanding: a reply is decoded with the shape that belongs
to the command of `e`; if that succeeds, the one event is the reply for `e` with the decoded
body, and if not, the connection fails with the decoder's error. An error gives the one event
that `e` was refused with that code. An answered request is no longer outstanding; all others
still are. If no outstanding request has the tag, the connection fails with a protocol error:
so an answer to an unknown tag, or a second answer, never reaches a request. -/
def pulse_client_reply_attributed : Prop :=
  ∀ (lim : Limits) (κ : Type) (s : State lim κ) (input payload : ByteArray),
    s.phase.isReady = true → Frame.encodeControl lim payload = .ok (s.buffer ++ input) →
    let after := (s.receive input).state.phase
    let events := (s.receive input).events
    (∀ e ∈ s.phase.pending, ServerMessage.decode lim payload = .ok (.reply e.tag) →
      (∀ body, decodeReply lim (shapeOf e.command) payload = .ok body →
        events = #[.reply e body] ∧ after.isReady = true ∧
          s.phase.pending.Perm (e :: after.pending)) ∧
      (∀ error, decodeReply lim (shapeOf e.command) payload = .error error →
        events = #[.failed (.peer error)] ∧ after = .failed (.peer error))) ∧
    (∀ e ∈ s.phase.pending, ∀ code, ServerMessage.decode lim payload = .ok (.error e.tag code) →
      events = #[.error e code] ∧ after.isReady = true ∧
        s.phase.pending.Perm (e :: after.pending)) ∧
    (∀ tag, (∀ e ∈ s.phase.pending, e.tag ≠ tag) →
      (ServerMessage.decode lim payload = .ok (.reply tag) ∨
        ∃ code, ServerMessage.decode lim payload = .ok (.error tag code)) →
      ∃ text, events = #[.failed (.peer (.protocol "sound server" text))] ∧
        after = .failed (.peer (.protocol "sound server" text)))

/-- SECONDARY SPEC
M-7 (a): the shape a reply is read with, for each of the eight commands. -/
def pulse_client_reply_shapes : Prop :=
  shapeOf .auth = .auth ∧ shapeOf .setClientName = .clientName ∧ shapeOf .create = .created ∧
  shapeOf .latency = .latency ∧ shapeOf .delete = .ack ∧ shapeOf .cork = .ack ∧
  shapeOf .flush = .ack ∧ shapeOf .drain = .ack

/-- PRIMARY SPEC
M-7 (a) over a whole connection: every request gets at most one answer, and nothing else is
answered. Start a client and let anything happen in any order: bytes arrive, requests are made,
the connection is lost. Then the requests that were sent are, each exactly once, those the
events have answered, those still outstanding, and those given up; and none is given up while
the connection lasts. -/
def pulse_client_answers_once : Prop :=
  ∀ (lim : Limits) (κ : Type) (name : String) (cookie : Request.Cookie) (s : State lim κ)
    (bytes : ByteArray), start lim name cookie = .ok (s, bytes) → ∀ ops : List (Op κ),
      let h := History.run { state := s } ops
      ∃ givenUp, h.asked.Perm (answered h.events ++ (h.state.phase.pending ++ givenUp)) ∧
        (h.state.phase.isFailed = false → givenUp = [])

/-- PRIMARY SPEC
M-7 (a), sending: exactly when the client is ready, the request is not one of the two of the
handshake, fewer requests than the bound are outstanding, and the request is valid and fits
the limit on packets, a request is sent. Its packet is the encoding of the request with a tag
that no outstanding request has and that is not 2³² − 1, also after the numbers have wrapped
around; the request becomes outstanding under that tag with its command and the caller's key,
and nothing else changes. In every other case nothing is sent and the state stays. -/
def pulse_client_request : Prop :=
  ∀ (lim : Limits) (κ : Type) (s : State lim κ) (key : κ) (r : Request),
    ((∃ sent, s.request key r = .ok sent) ↔
      s.phase.isReady = true ∧ (r.command ≠ .auth ∧ r.command ≠ .setClientName) ∧
        s.phase.pending.length < max 1 (min (8 * lim.audioStreams) 65535) ∧
        r.Valid lim ∧ r.payloadSize ≤ lim.audioReply) ∧
    ∀ sent, s.request key r = .ok sent →
      sent.entry.key = key ∧ sent.entry.command = r.command ∧
      sent.entry.tag ≠ 0xFFFFFFFF ∧ (∀ e ∈ s.phase.pending, e.tag ≠ sent.entry.tag) ∧
      r.encode lim sent.entry.tag = .ok sent.bytes ∧
      sent.state.phase.isReady = true ∧
      sent.state.phase.pending = sent.entry :: s.phase.pending ∧
      sent.state.buffer = s.buffer

/-- PRIMARY SPEC
M-7 (d): whatever the server sends, the client goes on or fails with a reason. For any bytes
received while the connection is not over, one of two things holds. Either it is still not
over, and no event says it is. Or it is over, the last event and no other says so, and the
reason is one of these: the authentication or the client's name was refused with an error
code, the bytes were malformed, the server broke the protocol, or a packet exceeded
`Limits.audioReply`. -/
def pulse_client_total : Prop :=
  ∀ (lim : Limits) (κ : Type) (s : State lim κ) (input : ByteArray),
    s.phase.isFailed = false →
    let r := s.receive input
    (r.state.phase.isFailed = false ∧ ∀ reason, .failed reason ∉ r.events) ∨
    ∃ (reason : Failure) (before : Array (Event κ)),
      r.state.phase = .failed reason ∧ r.events = before.push (.failed reason) ∧
      (∀ other, .failed other ∉ before) ∧
      ((∃ code zeroCookie, reason = .denied code zeroCookie) ∨ (∃ code, reason = .unnamed code) ∨
        (∃ offset text, reason = .peer (.malformed "sound server" offset text)) ∨
        (∃ text, reason = .peer (.protocol "sound server" text)) ∨
        ∃ size, reason = .peer (.limitExceeded .audioReply size lim.audioReply))

/-- PRIMARY SPEC
M-7 (d): a failure is final. Once the connection is over, received bytes change nothing, give no
event and nothing to send, and every request and every audio packet is refused. Losing a
connection that was not over ends it with the reason "closed" and sends nothing. -/
def pulse_client_failure_final : Prop :=
  ∀ (lim : Limits) (κ : Type) (s : State lim κ),
    (s.phase.isFailed = true →
      (∀ input, s.receive input = ⟨s, #[], .empty⟩) ∧ s.disconnect = ⟨s, #[], .empty⟩ ∧
      (∀ key r, ∃ e, s.request key r = .error e) ∧
      ∀ channel data, ∃ e, s.audio channel data = .error e) ∧
    (s.phase.isFailed = false →
      s.disconnect.state.phase = .failed .closed ∧ s.disconnect.events = #[.failed .closed] ∧
      s.disconnect.send = .empty)

/-- PRIMARY SPEC
M-7 (d): messages that answer nothing are passed on and change nothing in the client. While the
connection is not over, a control packet that decodes to a message other than a reply or an
error (credit, overflow, underflow, started, killed, suspended, moved, or a command the client
does not know) gives exactly one event with that message; a packet of audio gives none. The
phase and the outstanding requests stay, and nothing is sent. -/
def pulse_client_notices : Prop :=
  ∀ (lim : Limits) (κ : Type) (s : State lim κ) (input : ByteArray), s.phase.isFailed = false →
    (∀ payload message, Frame.encodeControl lim payload = .ok (s.buffer ++ input) →
      ServerMessage.decode lim payload = .ok message →
      (∀ tag, message ≠ .reply tag) → (∀ tag code, message ≠ .error tag code) →
      (s.receive input).state.phase = s.phase ∧ (s.receive input).events = #[.notice message] ∧
        (s.receive input).send = .empty) ∧
    (∀ channel data, Frame.encodeAudio lim channel data = .ok (s.buffer ++ input) →
      (s.receive input).state.phase = s.phase ∧ (s.receive input).events = #[] ∧
        (s.receive input).send = .empty)

/-- PRIMARY SPEC
M-7, the start of a connection. It succeeds exactly when the name has no NUL and at most 256
bytes and both packets of the handshake fit the limit. The first bytes sent are the
authentication request with the given cookie and tag 1. Until the client is ready, requests and
audio are refused, and what receiving sends is nothing or, after the authentication, the packet
that names the client, with tag 2. After the handshake receiving never sends anything. -/
def pulse_client_start : Prop :=
  (∀ (lim : Limits) (κ : Type) (name : String) (cookie : Request.Cookie),
    ((∃ r : State lim κ × ByteArray, start lim name cookie = .ok r) ↔
      Request.ValidName name ∧ 276 ≤ lim.audioReply ∧ 41 + name.toUTF8.size ≤ lim.audioReply) ∧
    ∀ (s : State lim κ) (bytes : ByteArray), start lim name cookie = .ok (s, bytes) →
      Request.encode lim 1 (.auth cookie) = .ok bytes ∧ s.buffer = .empty ∧
      ∃ hello, Request.encode lim 2 (.setClientName name) = .ok hello ∧
        s.phase = .authenticating (decide (cookie = .zero)) hello) ∧
  (∀ (lim : Limits) (κ : Type) (s : State lim κ), s.phase.isReady = false →
    (∀ key r, ∃ e, s.request key r = .error e) ∧
      ∀ channel data, ∃ e, s.audio channel data = .error e) ∧
  (∀ (lim : Limits) (κ : Type) (s : State lim κ) (input : ByteArray),
    (s.receive input).send = .empty ∨
      ∃ zeroCookie, s.phase = .authenticating zeroCookie (s.receive input).send)

/-- PRIMARY SPEC
M-7, the answers of the handshake. While the client authenticates, a reply with tag 1 that holds
a version of at least 13 makes it send the packet that names it; an error with tag 1 ends the
connection as denied, with the code. While it waits for its name, a reply with tag 2 that
holds the client's index makes it ready with no request outstanding; an error with tag 2 ends
the connection. Connecting once more is advised exactly when the code was 1, access denied, and
the cookie sent was the one of 256 zeros. -/
def pulse_client_handshake : Prop :=
  (∀ (lim : Limits) (κ : Type) (s : State lim κ) (input payload : ByteArray),
    Frame.encodeControl lim payload = .ok (s.buffer ++ input) →
    let r := s.receive input
    (∀ zeroCookie hello, s.phase = .authenticating zeroCookie hello →
      (∀ version, ServerMessage.decode lim payload = .ok (.reply 1) →
        decodeReply lim .auth payload = .ok (.auth version) →
        r.state.phase = .naming ∧ r.events = #[.authenticated version] ∧ r.send = hello) ∧
      (∀ code, ServerMessage.decode lim payload = .ok (.error 1 code) →
        r.state.phase = .failed (.denied code zeroCookie) ∧ r.send = .empty)) ∧
    (s.phase = .naming →
      (∀ index, ServerMessage.decode lim payload = .ok (.reply 2) →
        decodeReply lim .clientName payload = .ok (.clientName index) →
        r.state.phase.isReady = true ∧ r.state.phase.pending = [] ∧ r.events = #[.ready index]) ∧
      (∀ code, ServerMessage.decode lim payload = .ok (.error 2 code) →
        r.state.phase = .failed (.unnamed code)))) ∧
  (∀ reason : Failure, reason.reconnect = true ↔ reason = .denied 1 true)

/-! ## The address and the cookie -/

/-- PRIMARY SPEC
M-9: the sound client connects only to a local socket that the environment names. Whatever the
values are, a server that is found has a path of at most 107 bytes that starts with a slash and
has no NUL, and it passes the check every local socket name passes. When `PULSE_SERVER` is set
and not empty, the path is its value, or its value after `unix:`, and the value has no white
space and no brace, so a list of servers is refused. Otherwise `XDG_RUNTIME_DIR` is set and not
empty, and the path is that directory followed by `/pulse/native`. -/
def pulse_server_address : Prop :=
  ∀ (env : Env) (s : Address.Server), Address.server env = .ok s →
    (s.path.toUTF8.size ≤ 107 ∧ s.path.toUTF8[0]? = some 47 ∧ 0 ∉ s.path.toUTF8.data ∧
      Driver.Posix.socketName s.endpoint = some (s.path.toUTF8.push 0)) ∧
    ((∃ value, env.pulseServer = some value ∧ value ≠ "" ∧
        (value = s.path ∨ value = "unix:" ++ s.path) ∧
        ∀ c ∈ value.toList, c.isWhitespace = false ∧ c ≠ '{' ∧ c ≠ '}') ∨
      ((env.pulseServer = none ∨ env.pulseServer = some "") ∧
        ∃ dir, env.runtimeDir = some dir ∧ dir ≠ "" ∧ s.path = dir ++ "/pulse/native"))

/-- SECONDARY SPEC
M-9: the addresses that are accepted. For a path that passes the check of socket names: with no
`PULSE_SERVER`, a runtime directory gives its `pulse/native`; a `PULSE_SERVER` without white
space or braces gives the path after `unix:`, or itself when it starts with a slash. -/
def pulse_server_address_accepted : Prop :=
  (∀ (env : Env) (dir : String), env.pulseServer = none → env.runtimeDir = some dir → dir ≠ "" →
    Address.SocketPath (dir ++ "/pulse/native") →
    ∃ s, Address.server env = .ok s ∧ s.path = dir ++ "/pulse/native") ∧
  (∀ (env : Env) (path value : String), env.pulseServer = some value → value ≠ "" →
    (value = "unix:" ++ path ∨ (value = path ∧ path.toList.head? = some '/')) →
    (∀ c ∈ value.toList, c.isWhitespace = false ∧ c ≠ '{' ∧ c ≠ '}') → Address.SocketPath path →
    ∃ s, Address.server env = .ok s ∧ s.path = path)

/-- PRIMARY SPEC
M-9: the only files the sound client asks for are the cookie files that the environment names,
each by an absolute path without a NUL. They are tried in this order: `$PULSE_COOKIE`,
`$XDG_CONFIG_HOME/pulse/cookie`, `$HOME/.config/pulse/cookie`, `$HOME/.pulse-cookie`. A file is
left out exactly when its variable is not set or empty, or its path is relative or has a
NUL. -/
def pulse_cookie_paths : Prop :=
  ∀ (env : Env),
    (Address.cookiePaths env).Sublist
      [env.pulseCookie.getD "", env.configHome.getD "" ++ "/pulse/cookie",
        env.home.getD "" ++ "/.config/pulse/cookie", env.home.getD "" ++ "/.pulse-cookie"] ∧
    ∀ path, path ∈ Address.cookiePaths env ↔
      (path.toList.head? = some '/' ∧ ∀ c ∈ path.toList, c ≠ '\x00') ∧
      (env.pulseCookie = some path ∧ path ≠ "" ∨
        (∃ dir, env.configHome = some dir ∧ dir ≠ "" ∧ path = dir ++ "/pulse/cookie") ∨
        ∃ dir, env.home = some dir ∧ dir ≠ "" ∧
          (path = dir ++ "/.config/pulse/cookie" ∨ path = dir ++ "/.pulse-cookie"))

/-- PRIMARY SPEC
M-7, the cookie: of the files read in order, the first with exactly 256 bytes is sent unchanged,
and every file before it had another size or could not be read. When no file has 256 bytes, 256
zero bytes are sent. -/
def pulse_cookie_choice : Prop :=
  (∀ reads : List (Option ByteArray),
    (∃ before bytes after, reads = before ++ some bytes :: after ∧ bytes.size = 256 ∧
      (∀ b, some b ∈ before → b.size ≠ 256) ∧ (Address.chooseCookie reads).bytes = bytes) ∨
    ((∀ b, some b ∈ reads → b.size ≠ 256) ∧ Address.chooseCookie reads = Request.Cookie.zero)) ∧
  Request.Cookie.zero.bytes.data.toList = List.replicate 256 0

end LeanGtk.Spec
