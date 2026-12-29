import LeanGtk.Backend.X11.Host

/-! # The first native resources of an X11 launch (Plan.md §4.1 S-1, §4.11 C-0, C-5, review/PLAN.md §9b)

These statements are about the decision and about the starts that use it (`Backend/X11/Host.lean`). They
do not cover the driver functions that carry out an operation, the C shim or the system: that a path
leads to an ordinary file, or that an X server listens on the socket, is not stated anywhere here. -/

namespace LeanGtk.Spec
open X11 X11.Native

namespace NativeRequests

/-- A display that the grant has. Written out again, not with the function that the decision uses. -/
def DisplayGranted (grant : Native.Grant) (number : Nat) : Prop :=
  grant.displays = .any ∨ grant.displays = .only number

/-- An authority file that the grant has. -/
def FileGranted (grant : Native.Grant) (path : String) : Prop :=
  grant.authority = .any ∨ grant.authority = .only path

/-- What a launch under this grant may do: read an authority file that the grant has, at most
`Limits.displayReply` bytes of it, and connect to a local display that the grant has. -/
def Permitted (grant : Native.Grant) : Operation → Prop
  | .readAuthority read => FileGranted grant read.path ∧ read.most = Limits.default.displayReply
  | .connectDisplay connect => DisplayGranted grant connect.number.toNat

/-- What the settings and the environment name: the display address and the content of the variables
about the authority file. A host is asked for one only when the settings leave it out. -/
structure Found {m : Type → Type} [Monad m] {φ μ ε ρ τ : Type} (ops : Driver.XHost.Ops m φ μ ε ρ τ)
    (cfg : Driver.Config) (address : String) (env : Environment) : Prop where
  display : cfg.display = some address ∨ cfg.display = none ∧ ops.defaultDisplay = pure address
  authority : cfg.authority.isSome ∧ env = {} ∨
    cfg.authority = none ∧ ops.authorityEnvironment = some (pure env)

end NativeRequests
open NativeRequests

/-- PRIMARY SPEC
C-0. Take any grant, display address, setting and environment. If the launch is accepted, its plan
connects to exactly one display and reads at most one file before that. Each of these operations is
permitted by the grant: the display has a number that the grant has, the file has a path that the grant
has, and the file is read up to the fixed limit. This is about the text of the path and the number of the
display, not about what the system finds there. -/
def native_plan_permitted : Prop :=
  ∀ (grant : Native.Grant) (address : String) (configured : Option String) (env : Environment)
    (r : Request grant), request grant address configured env = .ok r →
    (∀ op ∈ r.plan.operations, Permitted grant op) ∧
    ∃ read : Option AuthorityRead,
      r.plan.operations = (read.map Operation.readAuthority).toList ++ [.connectDisplay r.plan.connect]

/-- PRIMARY SPEC
C-0. Every start on X11 uses the two native operations only as its grant permits. Exchange what the host
does for operations outside the grant, in any way: no start can tell the difference, so none asks for
one. The first part is the ordinary start with every kind of second connection (none, a desktop bus, an
input method), whose grant has every local display and every file. The second part is the restricted
start, with a grant for each transfer (scoped) or only by class, and with any native grant. -/
def native_start_permitted : Prop :=
  ∀ (m : Type → Type) [Monad m] (φ σ μ ε ρ τ : Type) (cfg : Driver.Config)
    (read : AuthorityRead → m (ByteArray × ByteArray))
    (display : DisplayConnect → (φ → m Driver.Stats) → m Driver.Stats),
    (∀ (ops : Driver.XHost.Ops m φ μ ε ρ τ) (p : Program σ μ ε ρ) (mode : Runtime.Mode μ)
      (bus : Driver.XHost.Channel σ μ ε),
      (∀ r, Permitted .ordinary (.readAuthority r) → read r = ops.credentials r) →
      (∀ c, Permitted .ordinary (.connectDisplay c) → display c = ops.display c) →
      Driver.XHost.connect {ops with credentials := read,display := display} p cfg mode bus =
        Driver.XHost.connect ops p cfg mode bus) ∧
    ∀ (ops : Driver.XHost.Ops m φ μ Empty ρ τ) (profile : Windows.Restricted.Profile)
      (p : Program σ μ Empty ρ) (access : Windows.Restricted.Scoped.Access μ) (grant : Native.Grant),
      (∀ r, Permitted grant (.readAuthority r) → read r = ops.credentials r) →
      (∀ c, Permitted grant (.connectDisplay c) → display c = ops.display c) →
      Driver.XHost.connectRestricted {ops with credentials := read,display := display}
          profile p cfg access grant =
        Driver.XHost.connectRestricted ops profile p cfg access grant

/-- PRIMARY SPEC
C-0. A refused restricted start is one error and nothing else. It reads no authority file, loads no font,
connects to no display and does not start the program. The error is the one of the refusal, so a launch
outside its grant can be told from a failed connection. Only the names in the environment were looked up
before, and only those that the settings leave out. -/
def native_start_refused : Prop :=
  ∀ (m : Type → Type) [Monad m] [LawfulMonad m] (φ σ μ ρ τ : Type)
    (ops : Driver.XHost.Ops m φ μ Empty ρ τ) (profile : Windows.Restricted.Profile)
    (p : Program σ μ Empty ρ) (cfg : Driver.Config) (access : Windows.Restricted.Scoped.Access μ)
    (grant : Native.Grant) (address : String) (env : Environment) (why : Refusal),
    Driver.XHost.checkRestricted profile cfg = .ok () → Found ops cfg address env →
    request grant address cfg.authority env = .error why →
    Driver.XHost.connectRestricted ops profile p cfg access grant = ops.checked (.error why.error)

/-- PRIMARY SPEC
C-0. The decision refuses nothing else. A launch is accepted exactly if the address is that of a local
display, the grant has this display, and the grant has the selected authority file, if one is selected.
The plan then connects to this display, on this screen, and reads this file. So the grant of an ordinary
start accepts every local address with every file, as before there was a decision, and a grant that pins
one display and one file accepts a launch that names both. -/
def native_request_exact : Prop :=
  ∀ (grant : Native.Grant) (address : String) (configured : Option String) (env : Environment),
    ((∃ r, request grant address configured env = .ok r) ↔
      ∃ number screen, X11.Startup.display address = .ok (number,screen) ∧
        DisplayGranted grant number ∧
        ∀ s, source configured env = some s → FileGranted grant s.path) ∧
    ∀ r, request grant address configured env = .ok r →
      X11.Startup.display address = .ok (r.plan.connect.number.toNat,r.plan.screen) ∧
      r.plan.authority.map (fun a => (a.path,a.required,a.number)) =
        (source configured env).map fun s => (s.path,s.required,r.plan.connect.number.toNat)

/-- SECONDARY SPEC
C-0. Accepted launches exist. With the display `:0` and the file `/run/app/auth`, both the ordinary grant
and the grant for exactly these two give a plan that reads this file and connects to display 0. The empty
grant refuses the same launch because of the display. -/
def native_request_witness : Prop :=
  (∀ grant ∈ [Native.Grant.ordinary,⟨.only 0,.only "/run/app/auth"⟩],
    ∃ r : Request grant, request grant ":0" (some "/run/app/auth") {} = .ok r ∧
      r.plan.connect.number = 0 ∧ r.plan.authority.map (·.path) = some "/run/app/auth") ∧
  request {} ":0" (some "/run/app/auth") {} = .error .display

end LeanGtk.Spec
