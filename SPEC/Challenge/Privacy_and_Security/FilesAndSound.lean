import LeanGtk.Spec.Security.Grants
import LeanGtk.Spec.Privacy.AudioFootprint

namespace LeanGtk.Proofs

/-- The toolkit's own file chooser gives back only a path that belongs to the folder it shows, and
only after it got the list of that folder. When a folder is chosen, it is this folder. When a file
is opened, it is a file from the list. When a file is saved, it is this folder with a plain name
behind it that the list does not have as a folder. A plain name is not `.` or `..` and has no slash,
backslash or control character. Whether the list is true, and where links lead, is up to the program
that gives the list. The file dialogs of macOS, Windows and the Linux desktop are not covered. -/
theorem chooser_path : LeanGtk.Spec.chooser_path := sorry

/-- Every message that the toolkit's sound client for Linux encodes for the sound server is either
sound to be played or one of eight commands: create a playback stream, delete it, log in, tell the
name of the program, wait until all is played, ask for the delay, pause or resume, and drop what
waits. The statement gives the number that each has in the PulseAudio protocol. No other command can
be encoded, so none that records sound, changes the volume of a device or loads a module. That the
running program sends nothing but these messages is not part of this claim. -/
theorem pulse_closed_commands : LeanGtk.Spec.pulse_closed_commands := sorry

end LeanGtk.Proofs
