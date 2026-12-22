import LeanGtk.Text.Unicode.BidiExplicit
import Tests.Kit.Suite

/-! # Explicit Unicode 17 level and isolate vectors (Plan.md §4.4 T-8)

The level boundaries in the first three vectors follow
[UAX #9 revision 51, X10 examples](https://www.unicode.org/reports/tr9/tr9-51.html#X10).
They check the input to W1, before implicit resolution changes any level.
-/

namespace Tests.Unicode.BidiExplicit
open LeanGtk LeanGtk.Bidi

private def embedding : Bool :=
  let p := explicit #[.L,.RLE,.L,.LRE,.L,.PDF,.L,.PDF,.RLE,.L,.PDF,.L]
  p.retained == #[0,2,4,6,9,11] && p.sequences == #[
    ⟨#[0],#[0],0,.L,.R⟩, ⟨#[2],#[2],1,.R,.L⟩, ⟨#[4],#[4],2,.L,.L⟩,
    ⟨#[6,9],#[6],1,.L,.R⟩, ⟨#[11],#[11],0,.R,.L⟩]

private def nested : Bool :=
  let p := explicit #[.L,.RLI,.L,.LRI,.L,.PDI,.L,.PDI,.RLI,.L,.PDI,.L]
  p.items.map (·.mate) == #[none,some 7,none,some 5,none,some 3,none,some 1,some 10,
    none,some 8,none] && p.sequences == #[
    ⟨#[0,1,7,8,10,11],#[0,7,10],0,.L,.L⟩, ⟨#[2,3,5,6],#[2,5],1,.R,.R⟩,
    ⟨#[4],#[4],2,.L,.L⟩, ⟨#[9],#[9],1,.R,.R⟩]

private def terminating : Bool :=
  let p := explicit #[.L,.RLE,.L,.LRI,.L,.RLE,.L,.PDI,.L,.PDF,.L]
  p.sequences == #[⟨#[0],#[0],0,.L,.R⟩, ⟨#[2,3,7,8],#[2,7],1,.R,.R⟩,
    ⟨#[4],#[4],2,.L,.R⟩, ⟨#[6],#[6],3,.R,.R⟩, ⟨#[10],#[10],0,.R,.L⟩]

private def fsi : Bool :=
  let p := explicit #[.FSI,.LRI,.L,.PDI,.AL,.PDI,.L]
  let q := explicit #[.R,.FSI,.NSM,.PDI]
  let unmatched := explicit #[.L,.RLI,.AL]
  let empty := explicit #[.FSI,.BN,.PDI,.R]
  p.base == 0 && p.items.map (·.level.val) == #[0,1,2,1,1,0,0] &&
    q.base == 1 && q.items.map (·.level.val) == #[1,1,2,1] &&
    unmatched.sequences == #[⟨#[0,1],#[0],0,.L,.L⟩,⟨#[2],#[2],1,.R,.R⟩] &&
    empty.sequences == #[⟨#[0,2,3],#[0],1,.R,.R⟩] &&
    (explicit #[.LRI,.R]).base == 0 && (explicit #[.R] .ltr).base == 0 &&
    (explicit #[] .rtl).base == 1

private def overrideTypes : Bool :=
  let p := explicit #[.RLO,.LRI,.L,.PDI,.EN,.PDF,.B] .ltr
  let q := explicit #[.RLE,.PDI,.WS,.B] .ltr
  p.items.map (·.kind) == #[.RLO,.R,.L,.R,.R,.PDF,.B] &&
    p.retained == #[1,2,3,4,6] && p.sequences[0]?.map (·.indices) == some #[1,3,4] &&
    q.items.map (·.level.val) == #[0,1,1,0] &&
    (explicit #[.BN,.LRE,.RLO,.PDF]).sequences.isEmpty

private def overflow : Bool :=
  -- At 124 the next even level overflows. RLI would fit but must not
  -- enter while that embedding is pending. PDF inside the overflow
  -- isolate is ignored. The following valid PDI clears inner overflow.
  let p := explicit (Array.replicate 62 .LRE ++
    #[.LRE,.RLI,.PDF,.L,.PDI,.PDF,.RLI,.L,.RLE,.PDI,.PDF,.R]) .ltr
  let n := 2048
  let many := explicit (Array.replicate n .FSI ++ #[.L] ++ Array.replicate n .PDI ++ #[.AL])
  p.items.filterMap (fun i => if i.original.removed then none else some i.level.val) ==
    #[124,124,124,124,125,124,122] &&
    many.base == 1 && many.items[0]?.bind (·.mate) == some (2*n) &&
    many.items[n]?.map (·.level.val) == some 124 &&
    many.sequences.foldl (fun count seq => count + seq.indices.size) 0 == many.retained.size

private def paragraphs : Bool := Id.run do
  let lim := {Limits.default with paragraphBytes := 3}
  let .ok #[a,b,c] := Bidi.ofString lim "א\nA\nا" | return false
  let .error (.limitExceeded .paragraphBytes 4 3) := Bidi.ofString lim "אא" | return false
  return a.start == 0 && a.base == 1 && a.items.map (·.original) == #[.R,.B] &&
    b.start == 2 && b.base == 0 && c.start == 4 && c.base == 1 &&
    Class.ofChar '\u2068' == .FSI && Class.parse "PDI" == some .PDI &&
    (Class.parse "invalid").isNone

/-- Paragraph splitting, overrides, nested matching and the explicit maximum. -/
def suite : Suite where
  name := "unicode.bidiExplicit"
  run := do
    let a ← expect "X10 level boundaries and X9 removal" embedding
    let b ← expect "X10 nested and adjacent isolating runs" nested
    let c ← expect "PDI terminates inner embeddings" terminating
    let d ← expect "first strong, empty and unmatched isolates" fsi
    let e ← expect "override around isolate boundaries" overrideTypes
    let f ← expect "overflow accounting and deep FSI matching" overflow
    let g ← expect "P1, scalar offsets, Unicode classes and limits" paragraphs
    return a+b+c+d+e+f+g

end Tests.Unicode.BidiExplicit
