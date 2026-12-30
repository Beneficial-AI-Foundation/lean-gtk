import LeanGtk.Backend.X11.Startup

/-! # What an X11 launch may open (Plan.md §4.1 S-1, §4.11 C-0, C-5, review/PLAN.md §9b)

The first native resources of a launch on X11 are the authority file, which is read, and the socket of
the display, which is connected. `request` decides about both, before either is opened. The driver
gives it the text it found (the settings and the environment) and the `Grant` of the launch. The answer
is a refusal or a `Request`, and `Request.plan` turns that into the operations for the driver.

The constructors of `Request`, `AuthorityRead`, `DisplayConnect` and `Plan` are private. The driver
opens a display only for a `DisplayConnect` and an authority file only for an `AuthorityRead`, so a
place that skips the decision has to make one of these values itself. The compiler refuses the usual ways
to write that. Lean 4.36 still accepts the tactic `constructor` and a structure that extends the type, and
`scripts/envscan.lean` refuses both in this project. A `Request` needs no such guard, because its proof
fields say that the grant has the display and the file. Code outside this project is not scanned.

The modes need no field. An `AuthorityRead` can only be read, up to `most` bytes, and a
`DisplayConnect` is a number: the C shim adds the fixed path, the kind of socket and its flags.

Not decided here: who listens on the socket, what the path of the file leads to (a link, a pipe, a
device), and everything that the driver opens later. See docs/native-calls.md. -/

namespace LeanGtk.X11.Native

/-- The displays of this machine that a launch may connect to. -/
inductive Displays where
  | none
  | only (number : Nat)
  | any
  deriving DecidableEq, Repr

/-- The authority files that a launch may read. A path is compared as text, not resolved. -/
inductive Authorities where
  | none
  | only (path : String)
  | any
  deriving DecidableEq, Repr

/-- Chosen by the host, outside the application. Whatever is left out is refused. -/
structure Grant where
  displays : Displays := .none
  authority : Authorities := .none
  deriving DecidableEq, Repr

/-- Any local display and any authority file that the settings or the environment name. -/
def Grant.ordinary : Grant := ⟨.any,.any⟩

/-- Whether the display with this number may be opened. -/
def Displays.permits : Displays → Nat → Bool
  | .none,_ => false
  | .only n,number => number == n
  | .any,_ => true

/-- Whether the file with this path may be read. -/
def Authorities.permits : Authorities → String → Bool
  | .none,_ => false
  | .only p,path => path == p
  | .any,_ => true

/-- What the driver found in `XAUTHORITY` and `HOME`. It looks for the second only without the first. -/
structure Environment where
  authority : Option String := none
  home : Option String := none
  deriving DecidableEq

/-- An authority file, and whether the launch fails without it. -/
structure Source where
  path : String
  required : Bool
  deriving DecidableEq

/-- The setting comes first, then `XAUTHORITY`, then the default file in `HOME`. Only the default file
may be missing. An empty setting, or no `HOME`, means no file. -/
def source (configured : Option String) (env : Environment) : Option Source :=
  match configured with
  | some p => if p == "" then none else some ⟨p,true⟩
  | none => match env.authority with
    | some p => some ⟨p,true⟩
    | none => env.home.map fun home => ⟨home ++ "/.Xauthority",false⟩

/-- Why nothing was opened. It names no path and no number. -/
inductive Refusal where
  | address (reason : Error)
  | display
  | authority
  deriving DecidableEq

/-- The error that the launch ends with. -/
def Refusal.error : Refusal → Error
  | .address reason => reason
  | .display => .unsupported "X11 display outside the grant of this launch"
  | .authority => .unsupported "X11 authority file outside the grant of this launch"

/-- A checked launch under this grant. The proofs are not kept at run time. -/
structure Request (grant : Grant) where
  private mk ::
  number : Nat
  screen : Nat
  source : Option Source
  inRange : number ≤ 0xffffffff
  display : grant.displays.permits number = true
  authority : ∀ s, source = some s → grant.authority.permits s.path = true

/-- Read this file, never more than `most` bytes, and take the password of display `number`. -/
structure AuthorityRead where
  private mk ::
  path : String
  /-- Without it, a file that does not exist gives an anonymous setup. -/
  required : Bool
  number : Nat
  most : Nat

/-- Connect to the socket of this local display. -/
structure DisplayConnect where
  private mk ::
  number : UInt32

/-- What the driver opens, in this order. -/
structure Plan where
  private mk ::
  authority : Option AuthorityRead
  connect : DisplayConnect
  screen : Nat

/-- One native acquisition. -/
inductive Operation where
  | readAuthority (read : AuthorityRead)
  | connectDisplay (connect : DisplayConnect)

/-- Every acquisition of the plan, in order. -/
def Plan.operations (p : Plan) : List Operation :=
  (p.authority.map Operation.readAuthority).toList ++ [.connectDisplay p.connect]

/-- Decide about a display that is already a number. -/
def select (grant : Grant) (number screen : Nat) (source : Option Source) :
    Except Refusal (Request grant) :=
  if inRange : number ≤ 0xffffffff then
    if display : grant.displays.permits number = true then
      match source with
      | none => .ok ⟨number,screen,none,inRange,display,nofun⟩
      | some s =>
        if file : grant.authority.permits s.path = true then
          .ok ⟨number,screen,some s,inRange,display,fun _ eq => Option.some.inj eq ▸ file⟩
        else .error .authority
    else .error .display
  else .error (.address (.invalidArgument "X11 display number"))

/-- Decide about a launch from the address of the display and the sources of the authority file. -/
def request (grant : Grant) (address : String) (configured : Option String) (env : Environment) :
    Except Refusal (Request grant) :=
  match Startup.display address with
  | .error e => .error (.address e)
  | .ok (number,screen) => select grant number screen (source configured env)

/-- The exact operations of a checked launch. -/
def Request.plan {grant : Grant} (r : Request grant) : Plan where
  authority := r.source.map fun s => ⟨s.path,s.required,r.number,Limits.default.displayReply⟩
  connect := ⟨r.number.toUInt32⟩
  screen := r.screen

/-! ## Exact behaviour -/

/-- The parser gives no larger number than the shim can take. -/
theorem display_bound {address : String} {number screen : Nat}
    (h : Startup.display address = .ok (number,screen)) : number ≤ 0xffffffff := by
  unfold Startup.display at h
  simp only [bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at h
  repeat' split at h
  all_goals try contradiction
  all_goals
    cases h
    exact (Decimal.nat?_sound ‹Decimal.nat? 0xffffffff _ = some _›).2.1

/-- A display number is accepted exactly if it fits and the grant has it and the file. -/
theorem select_ok {grant : Grant} {number screen : Nat} {src : Option Source} {r : Request grant} :
    select grant number screen src = .ok r ↔
      r.number = number ∧ r.screen = screen ∧ r.source = src := by
  constructor
  · intro h
    unfold select at h
    repeat' split at h
    all_goals first | contradiction | (cases h; exact ⟨rfl,rfl,rfl⟩)
  · obtain ⟨n,s,f,a,b,c⟩ := r
    rintro ⟨rfl,rfl,rfl⟩
    unfold select
    rw [dite_eq_left a,dite_eq_left b]
    cases f with
    | none => rfl
    | some f => simp only [dite_eq_left (c f rfl)]

/-- The accepted launches, without reference to how the decision runs. -/
theorem request_ok {grant : Grant} {address : String} {configured : Option String}
    {env : Environment} {r : Request grant} :
    request grant address configured env = .ok r ↔
      Startup.display address = .ok (r.number,r.screen) ∧ r.source = source configured env := by
  unfold request
  cases found : Startup.display address with
  | error e => simp
  | ok pair =>
    obtain ⟨number,screen⟩ := pair
    simp only [select_ok,Except.ok.injEq,Prod.mk.injEq]
    grind

/-- Some request is made exactly if the address is a local display that the grant has, and the grant
has the selected file, if there is one. -/
theorem request_isOk {grant : Grant} {address : String} {configured : Option String}
    {env : Environment} :
    (∃ r, request grant address configured env = .ok r) ↔
      ∃ number screen, Startup.display address = .ok (number,screen) ∧
        grant.displays.permits number = true ∧
        ∀ s, source configured env = some s → grant.authority.permits s.path = true := by
  constructor
  · rintro ⟨r,h⟩
    obtain ⟨a,b⟩ := request_ok.mp h
    exact ⟨_,_,a,r.display,b ▸ r.authority⟩
  · rintro ⟨number,screen,a,b,c⟩
    exact ⟨⟨number,screen,_,display_bound a,b,c⟩,request_ok.mpr ⟨a,rfl⟩⟩

/-- The shim gets the number that was checked, not a remainder of it. -/
theorem Request.plan_number {grant : Grant} (r : Request grant) :
    r.plan.connect.number.toNat = r.number := by
  have := r.inRange
  simp only [Request.plan,Nat.toUInt32_eq,UInt32.toNat_ofNat']
  omega

end LeanGtk.X11.Native
