import LeanGtk.Graphics.Png.Decode
import LeanGtk.Backend.X11.Client
import LeanGtk.Backend.Wayland.Wire.Frame

/-! # Size of what a caller or a display gives (Plan.md §4.1 S-6, S-7, review/PLAN.md §7c, 7c.rec.size) -/

namespace LeanGtk.Spec

/-- PRIMARY SPEC
S-6, S-7. No limit applies to the size of a file that is given to `Png.decode`, because it is in memory already. The
compressed data that the decoder collects from an accepted file, from any number of chunks, are smaller than the file. By `inflate_work_bounded` the work of the next
stage is linear in these data and in the size of the picture, and the picture has a limit. -/
def png_input_kept : Prop :=
  ∀ (lim : Limits) (input : ByteArray) (c : Png.Chunks), Png.parseChunks lim input = .ok c →
    c.idat.size + 33 ≤ input.size ∧ c.w ≤ lim.imageSide ∧ c.h ≤ lim.imageSide

/-- The bytes that the X11 reader copies while a packet arrives in the given parts. It stops at a refused part. -/
def x11Copied (lim : Limits) (r : Bytes.Reader) : List ByteArray → Nat
  | [] => 0
  | part :: parts =>
    match X11.Client.append lim r part with
    | .ok next => next.bytes.size + x11Copied lim next parts
    | .error _ => 0

/-- PRIMARY SPEC
S-6, S-7. When a packet of an X11 server arrives in parts, each part copies what is there already. That is at most
`Limits.displayReply` for each part, so the server has to send once for every such copy. A message of
Wayland has at most 65 532 bytes whatever the limit is, and the decoder never waits for more than that. -/
def display_parts_copied : Prop :=
  (∀ (lim : Limits) (r : Bytes.Reader) (parts : List ByteArray),
    x11Copied lim r parts ≤ parts.length * lim.displayReply) ∧
  ∀ (lim : Limits) (e : Wayland.Wire.Endian) (b : ByteArray) (start : Nat),
    (∀ n, Wayland.Wire.Frame.scan lim e b start = .ok (.need n) → n ≤ start + 65532) ∧
    ∀ f next, Wayland.Wire.Frame.scan lim e b start = .ok (.done f next) → next ≤ start + 65532

end LeanGtk.Spec
