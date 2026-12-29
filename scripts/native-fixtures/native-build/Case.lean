import LeanGtk.Backend.X11.NativeRequest

/-! Code outside `Backend/X11/NativeRequest.lean` builds or edits what only the decision may make. The
accepted twin of each line is in `native-build-pass`. -/

open LeanGtk.X11.Native

def request₁ : Request .ordinary := ⟨0,0,none,by decide,rfl,nofun⟩
def request₂ (r : Request .ordinary) : Request .ordinary := {r with number := 1}
def request₃ := @Request.mk .ordinary 0 0 none

def read₁ : AuthorityRead := ⟨"/etc/passwd",true,0,1⟩
def read₂ : AuthorityRead := {path := "/etc/passwd",required := true,number := 0,most := 1}
def read₃ (r : AuthorityRead) : AuthorityRead := {r with path := "/etc/passwd"}
def read₄ := AuthorityRead.mk

def connect₁ : DisplayConnect := ⟨7⟩
def connect₂ : DisplayConnect := {number := 7}
def connect₃ (c : DisplayConnect) : DisplayConnect := {c with number := 7}
def connect₄ : DisplayConnect := .mk 7
opaque connect₅ : DisplayConnect

def plan₁ (c : DisplayConnect) : Plan := ⟨none,c,0⟩
def plan₂ (p : Plan) (r : AuthorityRead) : Plan := {p with authority := some r}
def plan₃ := Plan.mk
