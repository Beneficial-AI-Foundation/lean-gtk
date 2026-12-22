import LeanGtk.Backend.Pulse.Address
import Tests.Kit.Suite
import Tests.Kit.Prop

/-!
# Where the sound server and its cookie are (Plan.md §4.15 M-7, M-9)

Tables of environment values for the server's address and the cookie files, the choice of the
cookie, the length bound on both sides, and a property test on random values.
-/

namespace Tests.Pulse.Address
open LeanGtk LeanGtk.Pulse LeanGtk.Pulse.Address Tests.Kit

/-- The path of the server found with these two values, if any. -/
private def found (pulse runtime : Option String) : Option String :=
  (server { pulseServer := pulse, runtimeDir := runtime }).toOption.map (·.path)

private def run : Option String := some "/run/user/1000"

private def accepted : Bool :=
  [ (none, run, "/run/user/1000/pulse/native"),
    (some "", run, "/run/user/1000/pulse/native"),
    (none, some "/run/with space/{x}", "/run/with space/{x}/pulse/native"),
    (some "/tmp/s", run, "/tmp/s"), (some "/tmp/s", none, "/tmp/s"),
    (some "unix:/tmp/s", run, "/tmp/s"), (some "unix:/tmp/é", none, "/tmp/é"),
    (some "/tmp/unix:/x", none, "/tmp/unix:/x") ].all
    fun (pulse, runtime, path) => found pulse runtime == some path

private def unsupported (value : String) : Bool :=
  match server { pulseServer := some value, runtimeDir := run } with
  | .error (.unsupported _) => true
  | _ => false

private def invalid (env : Env) : Bool :=
  match server env with
  | .error (.invalidArgument _) => true
  | _ => false

/-- A value that is refused is never replaced by the default server. -/
private def refused : Bool :=
  ["tcp:localhost", "tcp:127.0.0.1:4713", "tcp4:host", "tcp6:[::1]", "localhost", "host:4713",
    "unix", "UNIX:/tmp/s", "{abc}unix:/tmp/s", "{abc}/tmp/s", "/tmp/a unix:/tmp/b",
    "unix:/tmp/a unix:/tmp/b", "/tmp/a\t/tmp/b", "/tmp/a\n", " /tmp/a", "/tmp/}", "tmp/s",
    "autospawn", " "].all unsupported &&
  ["unix:", "unix:tmp/s", "unix:unix:/tmp/s", "/tmp/\x00s"].all
    (fun v => invalid { pulseServer := some v, runtimeDir := run }) &&
  invalid { runtimeDir := some "run/user" } && invalid { runtimeDir := some "~/run" } &&
  (match server {} with | .error (.notFound _) => true | _ => false) &&
  (match server { runtimeDir := some "", home := some "/home/a" } with
    | .error (.notFound _) => true
    | _ => false)

/-- 107 bytes are accepted and 108 are not, counted in UTF-8. -/
private def lengths : Bool :=
  let path (n : Nat) := "/" ++ String.ofList (List.replicate (n - 1) 'a')
  let wide (n : Nat) := "/" ++ String.ofList (List.replicate n 'é')
  found (some (path 107)) none == some (path 107) && found (some (path 108)) run == none &&
    found (some ("unix:" ++ path 107)) none == some (path 107) &&
    found (some (wide 53)) none == some (wide 53) && found (some (wide 54)) none == none &&
    -- The runtime directory loses 13 bytes to the file's own name.
    (found none (some (path 94))).isSome && (found none (some (path 95))).isNone &&
    match server { pulseServer := some "/a" } with
    | .ok s => Driver.Posix.socketName s.endpoint == some ⟨#[47, 97, 0]⟩
    | .error _ => false

private def cookieFiles : Bool :=
  [ (({} : Env), []),
    ({ home := some "/home/a" }, ["/home/a/.config/pulse/cookie", "/home/a/.pulse-cookie"]),
    ({ pulseCookie := some "/c", configHome := some "/x", home := some "/h" },
      ["/c", "/x/pulse/cookie", "/h/.config/pulse/cookie", "/h/.pulse-cookie"]),
    ({ pulseCookie := some "c", configHome := some "x", home := some "/h" },
      ["/h/.config/pulse/cookie", "/h/.pulse-cookie"]),
    ({ pulseCookie := some "", configHome := some "", home := some "" }, []),
    ({ pulseCookie := some "/a\x00b", configHome := some "/x", home := some "~" },
      ["/x/pulse/cookie"]) ].all fun (env, paths) => cookiePaths env == paths

private def filled (n : Nat) (x : UInt8) : ByteArray := ⟨Array.replicate n x⟩

private def cookieChoice : Bool :=
  let zero := filled 256 0
  [ ([], zero), ([none, none], zero), ([some (filled 255 1), some (filled 257 2)], zero),
    ([some (filled 256 1), some (filled 256 2)], filled 256 1),
    ([none, some .empty, some (filled 257 1), some (filled 256 2)], filled 256 2) ].all
    fun (reads, bytes) => (chooseCookie reads).bytes == bytes

/-- A text made of these pieces; numbers shrink better than strings. -/
private def text (pieces : List Nat) : String :=
  String.join (pieces.map fun i =>
    ["/", "unix:", "tcp:", "a", " ", "{", "}", "é", "\x00", ".."].getD i "")

private def genPieces : Gen (List Nat) := Gen.listOf 5 (Gen.nat 9)

/-- Whatever the values, a path that comes out is absolute and has no NUL, and a server
passes the socket-name check. -/
private def safe (v : List Nat × List Nat) : Bool :=
  let first := text v.1
  let second := text v.2
  let env : Env := {
    pulseServer := some first, runtimeDir := some second, pulseCookie := some first
    configHome := some second, home := some first }
  let good (p : String) : Bool := p.startsWith "/" && !p.toList.contains '\x00'
  (cookiePaths env).all good && (cookiePaths env).length ≤ 4 &&
    match server env with
    | .ok s => good s.path && s.path.utf8ByteSize ≤ 107 &&
        (Driver.Posix.socketName s.endpoint).isSome &&
        (first == s.path || first == "unix:" ++ s.path ||
          (first == "" && second ++ "/pulse/native" == s.path))
    | .error _ => true

/-- Every check of the suite, with `trials` cases per property. -/
def checks (trials : Nat) : IO Nat := do
  let a ← expect "server addresses that are accepted" accepted
  let b ← expect "server addresses that are refused" refused
  let c ← expect "the longest socket path" lengths
  let d ← expect "cookie files in order" cookieFiles
  let e ← expect "the cookie that is sent" cookieChoice
  let f ← check "random values give only safe paths" (Gen.pair genPieces genPieces) safe trials
  return a + b + c + d + e + f

/-- Tables and one property of the sound server's address and cookie. -/
def suite : Suite where
  name := "pulse.address"
  run := checks 400

end Tests.Pulse.Address
