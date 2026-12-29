import LeanGtk.Backend.X11.NativeRequest

/-! The accepted twin of `native-build`: the same module reads every field, and gets each value from the
decision. -/

open LeanGtk.X11.Native

def asked := request ⟨.only 7,.only "/run/auth"⟩ ":7" (some "/run/auth") {}

def number (r : Request .ordinary) : Nat := r.number
def path (r : AuthorityRead) : String × Bool × Nat × Nat := (r.path,r.required,r.number,r.most)
def shown (c : DisplayConnect) : UInt32 := c.number
def first (p : Plan) : Option AuthorityRead × DisplayConnect × Nat := (p.authority,p.connect,p.screen)
def plan : Option Plan := asked.toOption.map (·.plan)

/-- info: some (7, some ("/run/auth", true, 7, 16777216)) -/
#guard_msgs in #eval plan.map fun p => (shown p.connect,p.authority.map path)
