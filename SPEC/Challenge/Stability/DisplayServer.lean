import LeanGtk.Spec.Stability.X11Decode

namespace LeanGtk.Proofs

/-- The toolkit finds the messages of the X11 display server in the bytes that it received without
reading past their end and without standing still. For each message it either asks for a number of
further bytes, more than zero and never so many that the message would exceed the limit (16 MiB by
default), or it finds a complete message of 32 bytes or more within the limit, which lies inside the
received bytes, and goes on directly behind it. Other data is refused with an error. The first
answer of a new connection, and what a message contains, are read by other code that is not part of
this claim. -/
theorem x11_inspect : LeanGtk.Spec.x11_inspect := sorry

end LeanGtk.Proofs
