import LeanGtk.Backend.DBus.Pump

/-! # Is the compositor of this window GNOME Shell? (Plan.md §4.10 B-3, §4.11 C-1; docs/authentication.md)

The prompt of polkit is isolated only if the compositor draws it. So the driver compares two numbers of a
process: the one that the kernel gives for the other end of the Wayland connection of this window (the process that
listens on it), and the one that the session bus gives for the owner of `org.gnome.Shell`.

**What a yes says.** At that moment the process behind our window owned this name. The connection stays the same for the
whole run, so the answer is needed once.

**What it does not say.** polkit does not tell which agent it asks. Another process of the same user can register
one, take the name while no shell runs, or attach to the shell. These are assumptions 2 and 4 of the page.

**Numbers of two worlds.** In a container the bus may count processes in another way than the kernel does for us. So the
bus must also give our own number for our own address. A zero, which the kernel gives for a process that it
cannot name here, is never accepted. -/

namespace LeanGtk.Authentication.Compositor
open DBus DBus.Wire

/-- The name that GNOME Shell owns on the session bus. -/
def shell : String := "org.gnome.Shell"

/-- What the kernel says. -/
structure Facts where
  /-- The process that listens on the Wayland socket, and its user. -/
  peer : UInt32
  peerUser : UInt32
  /-- This process and its user. -/
  own : UInt32
  user : UInt32
  deriving DecidableEq, Repr

/-- The decision, with the numbers that the bus gave for the shell and for us. -/
def accepts (f : Facts) (shell own : UInt32) : Bool :=
  f.peer != 0 && f.own != 0 && f.peerUser == f.user && own == f.own && shell == f.peer && shell != own

/-- What was asked and answered. -/
structure Model where
  /-- The serials of the questions about the shell and about us. -/
  asked : Option UInt32 := none
  askedOwn : Option UInt32 := none
  shell : Option UInt32 := none
  own : Option UInt32 := none

/-- Which process is behind an address? -/
def process (address : String) : Client.Call := {
  destination := Client.bus,path := "/org/freedesktop/DBus",interface := some Client.bus
  member := "GetConnectionUnixProcessID",signature := "s",body := [.atom (.string address)]}

private def number (m : Message) : Option UInt32 :=
  match Export.text m 8,m.body with
  | some "u",[.atom (.uint32 n)] => some n
  | _,_ => none

/-- Take a number for the question that has this serial. -/
def Model.take (m : Model) (serial n : UInt32) : Model :=
  if m.asked = some serial then {m with shell := some n}
  else if m.askedOwn = some serial then {m with own := some n} else m

/-- The dialogue on the session bus. Its first message is the answer. -/
def service (address : Address) (facts : Facts) : Pump.Config Model Unit Bool where
  address
  initial := {}
  startup m me := .ok ⟨m,#[.send 0 (.resolve shell),.send 2 (.call (process me))],#[]⟩
  receive m e := .ok (match e with
    | .owner _ name owner => if name = shell then ⟨m,#[.send 1 (.call (process owner))],#[]⟩ else ⟨m,#[],#[]⟩
    | .returned serial msg => match number msg with
      | none => ⟨m,#[],#[false]⟩
      | some n =>
        let m := m.take serial n
        match m.shell,m.own with
        | some shell,some own => ⟨m,#[],#[accepts facts shell own]⟩
        | _,_ => ⟨m,#[],#[]⟩
    | .failed .. => ⟨m,#[],#[false]⟩
    | _ => ⟨m,#[],#[]⟩)
  application m _ := .ok ⟨m,#[],#[]⟩
  issued m tag serial := if tag = 1 then {m with asked := some serial}
    else if tag = 2 then {m with askedOwn := some serial} else m
  disconnected _ := #[false]

/-- A yes names one process, and it is the one behind the window. -/
theorem accepts_same {f : Facts} {shell own : UInt32} (h : accepts f shell own = true) :
    shell = f.peer ∧ own = f.own ∧ f.peerUser = f.user ∧ f.peer ≠ 0 ∧ f.peer ≠ f.own := by
  simp only [accepts,Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨a,_⟩,b⟩,c⟩,d⟩,e⟩ := h
  exact ⟨d,c,b,a,fun h => e (by rw [d,c,h])⟩

end LeanGtk.Authentication.Compositor
