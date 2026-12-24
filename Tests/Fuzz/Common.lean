import LeanGtk.Core.Error
import Tests.Kit.Prop

/-!
# What the fuzz targets share (Plan.md §9)

Plain reads at offsets for the second readings (`judge`) of the targets that compare
with one, builders for damaged input, and the loop that generates, checks, reduces and reports
one case. Nothing here uses the library's `Reader` or `Writer`: a mistake in those must not hide
itself.
-/

namespace Tests.Fuzz.Common
open LeanGtk Tests.Kit

/-! ## Reading at offsets -/

/-- The byte at `i`, or 0 past the end. A caller checks the size first. -/
def byte (b : ByteArray) (i : Nat) : Nat := (b[i]?.getD 0).toNat

/-- A number of `n` bytes at `i`, in either byte order. -/
def number (big : Bool) (b : ByteArray) (i n : Nat) : Nat :=
  (List.range n).foldl (fun acc k => acc * 256 + byte b (i + if big then k else n - 1 - k)) 0

/-- What an accepted file or message contains, or the kind of its refusal. The kinds are coarser
than `Error`: a target says which errors it takes for which kind. -/
inductive Refusal where
  /-- Malformed. -/
  | bad
  /-- Well formed so far, but out of scope. -/
  | unsupported
  /-- Over a limit. -/
  | limit (kind : LimitKind)
  deriving BEq, Repr

/-- The kind of a library error. -/
def refusal : Error → Refusal
  | .limitExceeded kind .. => .limit kind
  | .unsupported _ => .unsupported
  | _ => .bad

/-- An error without its offset. Compacting a buffer moves the origin that offsets count from. -/
def unplaced : Error → Error
  | .malformed source _ message => .malformed source 0 message
  | e => e

/-- A limit error must name a value above the bound, and an offset must lie in the input. -/
def sound (size : Nat) : Error → Bool
  | .limitExceeded _ value bound => bound < value
  | .malformed _ offset _ => offset ≤ size
  | _ => true

/-! ## Building -/

/-- Bytes from numbers, modulo 256. -/
def bytesOf (xs : List Nat) : ByteArray := (xs.map UInt8.ofNat).toByteArray

/-- The number `x` in `n` bytes, modulo `256 ^ n`. -/
def put (big : Bool) (n x : Nat) : ByteArray :=
  let low := (List.range n).map fun i => x / 256 ^ i % 256
  bytesOf (if big then low.reverse else low)

/-- `n` equal bytes. -/
def fill (n x : Nat) : ByteArray := ⟨Array.replicate n (UInt8.ofNat x)⟩

/-- How many bytes are missing up to a multiple of `k`. -/
def gap (n k : Nat) : Nat := (k - n % k) % k

/-- Replaces single bytes, by position modulo the size and value. -/
def edit (b : ByteArray) (edits : List (Nat × Nat)) : ByteArray :=
  edits.foldl (fun b (i, x) =>
    let i := i % max 1 b.size
    if h : i < b.size then b.set i (UInt8.ofNat x) else b) b

/-- Cuts a stream into pieces of the given sizes, then the rest. -/
def pieces (b : ByteArray) (sizes : List Nat) : List ByteArray :=
  let (rev, start) := sizes.foldl (fun (rev, start) n =>
    if start < b.size then (b.extract start (start + n) :: rev, start + n) else (rev, start))
    ([], 0)
  (b.extract start b.size :: rev).reverse

/-! ## Generating -/

/-- One of the given values. -/
def pick {α : Type} (first : α) (more : List α) : Gen α := Gen.oneOf (pure first) (more.map pure)

/-- True once in `n` times. -/
def oneIn (n : Nat) : Gen Bool := return (← Gen.nat (n - 1)) == 0

/-- `n` random bytes. -/
def noise (n : Nat) : Gen ByteArray := do
  return ⟨((← Gen.vector n Gen.uint64).map UInt64.toUInt8).toArray⟩

/-- Edits of up to three bytes: random values, and values at which fields wrap. -/
def someEdits (size : Nat) : Gen (List (Nat × Nat)) := do
  let one := do return (← Gen.nat size, ← Gen.oneOf (Gen.nat 255) [pick 0 [1, 127, 128, 254, 255]])
  Gen.vector (← Gen.natRange 1 3) one

/-- Sizes for `pieces`: often single bytes. -/
def someCuts : Gen (List Nat) := do
  Gen.vector (← Gen.nat 6) (Gen.oneOf (pure 1) [Gen.natRange 1 9, Gen.natRange 1 200])

/-! ## Reducing and reporting -/

/-- Lower-case hex. -/
def hex (b : ByteArray) : String :=
  let digit (n : Nat) : Char := (Nat.toDigits 16 n).headD '0'
  String.ofList (b.toList.flatMap fun x => [digit (x.toNat / 16), digit (x.toNat % 16)])

/-- Shorter byte strings: without a chunk of halving size. -/
def shrinkBytes (b : ByteArray) : List ByteArray :=
  let sizes := (List.range 24).map (b.size / 2 ^ ·) |>.filter (0 < ·) |>.eraseDups
  sizes.flatMap fun k =>
    if b.size / k > 64 then [] else
      (List.range ((b.size + k - 1) / k)).map fun j =>
        b.extract 0 (j * k) ++ b.extract ((j + 1) * k) b.size

/-- The seed of one case, a function of the campaign seed and its number only. -/
def caseSeed (seed index : Nat) : Nat :=
  (mix64 (seed.toUInt64 + index.toUInt64 * goldenGamma)).toNat

/-- Checks one generated case. A failure is reduced with `shrink` and printed with its bytes. -/
def trial {α σ : Type} (gen : Gen α) (file : α → ByteArray) (shrink : α → List α)
    (check : α → σ → Except String σ) (empty : σ) (seed index : Nat) (stats : σ) :
    Except String σ :=
  let c := gen.sample (caseSeed seed index)
  match check c stats with
  | .ok stats => .ok stats
  | .error reason =>
    let (small, steps) := shrinkLoop shrink (fun c => (check c empty).toBool) 2000 c 0
    let what := match check small empty with
      | .error e => e
      | .ok _ => reason
    let bytes := file small
    .error s!"{what}\n  reduced in {steps} steps to {bytes.size} bytes: {hex bytes}\n "

end Tests.Fuzz.Common
