import LeanGtk.Backend.Posix
import LeanGtk.Backend.Pulse.Wire.Request

/-!
# Where the sound server is, and which cookie to send (Plan.md §4.15 M-7, M-9; §3.4, §4.11 C-0)

Pure functions of five environment values, which the driver reads once at start-up and passes
in as `Env` (`docs/sound-plan.md`, section 7; `docs/sound-protocol.md`, sections 3 and 6.4).
Nothing here opens a file or a socket.

**The server** (`server`). An environment value that is set to the empty string counts as not
set.

1. `PULSE_SERVER`, when set, decides alone: `unix:` and an absolute path, or an absolute path.
   Everything else is refused with a reason: TCP and other schemes, host names, relative
   paths, a value with white space (a list of servers) or with a brace (a machine prefix). A
   refused value never falls back to another server.
2. Otherwise `$XDG_RUNTIME_DIR/pulse/native`. Without that variable there is no server.

Either way the path must pass the socket-name check of `Backend/Posix.lean`: absolute, no NUL,
at most 107 bytes.

**The cookie** (`cookiePaths`, `chooseCookie`). The candidates, in order: `$PULSE_COOKIE`,
`$XDG_CONFIG_HOME/pulse/cookie`, `$HOME/.config/pulse/cookie`, `$HOME/.pulse-cookie`. One whose
variable is not set, or whose path is relative or has a NUL, is left out. The driver reads
each with one read of at most `cookieReadLimit` bytes, one more than a cookie has, so that a
longer file is seen to be too long. The first that gives exactly 256 bytes is used; without
one, the cookie of 256 zeros is sent.
-/

namespace LeanGtk.Pulse
open Wire.Request (Cookie)

/-- The environment values that say where the sound server and its cookie are. -/
structure Env where
  /-- `PULSE_SERVER`. -/
  pulseServer : Option String := none
  /-- `XDG_RUNTIME_DIR`. -/
  runtimeDir : Option String := none
  /-- `PULSE_COOKIE`. -/
  pulseCookie : Option String := none
  /-- `XDG_CONFIG_HOME`. -/
  configHome : Option String := none
  /-- `HOME`. -/
  home : Option String := none
  deriving DecidableEq, Repr

namespace Address

/-- A value that is set and not empty. -/
def given (value : Option String) : Option String := value.filter (· ≠ "")

/-- A path a local socket can have: it passes the socket-name check. -/
def SocketPath (path : String) : Prop :=
  (Driver.Posix.socketName (.path path.toUTF8)).isSome

instance (path : String) : Decidable (SocketPath path) := by unfold SocketPath; infer_instance

/-- The socket of a sound server. -/
structure Server where
  /-- The absolute path of the socket. -/
  path : String
  /-- The path passes the socket-name check. -/
  valid : SocketPath path
  deriving DecidableEq

/-- The endpoint the driver connects to. -/
def Server.endpoint (s : Server) : DBus.Endpoint := .path s.path.toUTF8

/-- Checks a path. -/
def Server.ofPath (path : String) : Result Server :=
  if h : SocketPath path then .ok ⟨path, h⟩
  else .error (.invalidArgument
    "sound server address: not an absolute path of at most 107 bytes")

/-- A character that a server value may not contain: white space separates the servers of a
list, and a brace starts a machine prefix. -/
def listChar (c : Char) : Bool := c.isWhitespace || c == '{' || c == '}'

/-- The path a value of `PULSE_SERVER` names. -/
def explicitPath (value : String) : Result String :=
  if value.toList.any listChar then
    .error (.unsupported "sound server address: a list or a machine prefix")
  else match value.toList with
    | '/' :: _ => .ok value
    | 'u' :: 'n' :: 'i' :: 'x' :: ':' :: path => .ok (String.ofList path)
    | _ => .error (.unsupported "sound server address: only local sockets are used")

/-- The sound server the environment names, or the reason there is none. -/
def server (env : Env) : Result Server :=
  match given env.pulseServer with
  | some value =>
    match explicitPath value with
    | .ok path => Server.ofPath path
    | .error e => .error e
  | none =>
    match given env.runtimeDir with
    | some dir => Server.ofPath (dir ++ "/pulse/native")
    | none => .error (.notFound "sound server: neither PULSE_SERVER nor XDG_RUNTIME_DIR is set")

/-- A cookie path the driver may open: absolute and without a NUL. -/
def CookiePath (path : String) : Prop :=
  path.toList.head? = some '/' ∧ path.toList.all (· ≠ '\x00') = true

instance (path : String) : Decidable (CookiePath path) := by unfold CookiePath; infer_instance

/-- Where a cookie may be, most preferred first, before the check of each path. -/
def cookieCandidates (env : Env) : List String :=
  [given env.pulseCookie, (given env.configHome).map (· ++ "/pulse/cookie"),
    (given env.home).map (· ++ "/.config/pulse/cookie"),
    (given env.home).map (· ++ "/.pulse-cookie")].filterMap id

/-- The cookie files to try, in order. -/
def cookiePaths (env : Env) : List String :=
  (cookieCandidates env).filter fun path => decide (CookiePath path)

/-- The most bytes to read from a cookie file: one more than a cookie has. -/
def cookieReadLimit : Nat := 257

/-- The cookie to send, from what was read of each candidate in order (`none`: it could not
be read): the first of exactly 256 bytes, otherwise zeros. -/
def chooseCookie : List (Option ByteArray) → Cookie
  | [] => .zero
  | none :: rest => chooseCookie rest
  | some bytes :: rest => if h : bytes.size = 256 then ⟨bytes, h⟩ else chooseCookie rest

/-! ## Facts -/

private theorem socketName_path (b : ByteArray) : Driver.Posix.socketName (.path b) =
    if (decide (b.size > 0) && decide (b.size ≤ 107) && !b.data.contains 0) = true then
      if (b[0]? == some 47) = true then some (b.push 0) else none
    else none := by
  unfold Driver.Posix.socketName
  dsimp only
  generalize (decide (b.size > 0) && decide (b.size ≤ 107) && !b.data.contains 0) = x
  generalize (b[0]? == some 47) = y
  cases x <;> cases y <;> rfl

/-- What the socket-name check says about a path: at most 107 bytes, the first a slash, none
of them zero; the name handed to the system is the path and one zero byte. -/
theorem SocketPath.facts {path : String} (h : SocketPath path) :
    path.toUTF8.size ≤ 107 ∧ path.toUTF8[0]? = some 47 ∧ (0 : UInt8) ∉ path.toUTF8.data ∧
      Driver.Posix.socketName (.path path.toUTF8) = some (path.toUTF8.push 0) := by
  unfold SocketPath at h
  rw [socketName_path] at h ⊢
  split at h
  · split at h
    · rename_i h1 h2
      simp only [h1, h2, ↓reduceIte]
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
        Array.contains_eq_mem, decide_eq_false_iff_not] at h1
      exact ⟨h1.1.2, eq_of_beq h2, h1.2, trivial⟩
    · cases h
  · cases h

/-- The check of a path keeps it unchanged. -/
theorem Server.ofPath_ok {path : String} {s : Server} (h : ofPath path = .ok s) :
    s.path = path := by
  unfold ofPath at h
  split at h
  · cases h; rfl
  · cases h

/-- A path the check accepts. -/
theorem Server.ofPath_valid {path : String} (h : SocketPath path) :
    ofPath path = .ok ⟨path, h⟩ := by simp [ofPath, h]

/-- The chosen cookie is the first whole one, or zeros when there is none. -/
theorem chooseCookie_eq (reads : List (Option ByteArray)) :
    (∃ before bytes after, reads = before ++ some bytes :: after ∧ bytes.size = 256 ∧
      (∀ b, some b ∈ before → b.size ≠ 256) ∧ (chooseCookie reads).bytes = bytes) ∨
    ((∀ b, some b ∈ reads → b.size ≠ 256) ∧ chooseCookie reads = .zero) := by
  induction reads with
  | nil => exact .inr ⟨by simp, rfl⟩
  | cons r rest ih =>
    have skip (hr : ∀ b, r = some b → b.size ≠ 256)
        (e : chooseCookie (r :: rest) = chooseCookie rest) :
        (∃ before bytes after, r :: rest = before ++ some bytes :: after ∧ bytes.size = 256 ∧
          (∀ b, some b ∈ before → b.size ≠ 256) ∧ (chooseCookie (r :: rest)).bytes = bytes) ∨
        ((∀ b, some b ∈ r :: rest → b.size ≠ 256) ∧ chooseCookie (r :: rest) = .zero) := by
      rw [e]
      rcases ih with ⟨before, bytes, after, rfl, hs, hb, hc⟩ | ⟨hb, hc⟩
      · refine .inl ⟨r :: before, bytes, after, rfl, hs, fun b hm => ?_, hc⟩
        rcases List.mem_cons.mp hm with h | h
        · exact hr b h.symm
        · exact hb b h
      · refine .inr ⟨fun b hm => ?_, hc⟩
        rcases List.mem_cons.mp hm with h | h
        · exact hr b h.symm
        · exact hb b h
    cases r with
    | none => exact skip (fun _ h => by cases h) rfl
    | some b =>
      by_cases h : b.size = 256
      · exact .inl ⟨[], b, rest, rfl, h, by simp, by simp [chooseCookie, h]⟩
      · exact skip (fun _ e => by cases e; exact h) (by simp [chooseCookie, h])

end Address
end LeanGtk.Pulse
