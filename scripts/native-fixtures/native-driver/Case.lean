import LeanGtk.Driver.Run

/-! A driver module asks the native operations with values of its own. The accepted twin of each line is in
`native-driver-pass`. -/

open LeanGtk LeanGtk.Driver

def foreign := Posix.openDisplay 7
def general := Posix.openFd "/tmp/.X11-unix/X7".toUTF8
def number := Posix.openPlanned 7
def path := readAuthority "/etc/passwd"
def within := Posix.withDisplay 7 fun _ => pure ()
def socket (closed : Std.Mutex Bool) : Posix.Socket := ⟨7,closed⟩
