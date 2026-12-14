import LeanGtk.Text.Unicode.Bidi
import Tests.Kit.Suite

/-! # Unicode 17 bidi resolution and line tests (Plan.md §4.4 T-8)

Character cases include vectors from assets/unicode/BidiCharacterTest.txt.
See assets/unicode/LICENSE for Unicode License V3.
-/

namespace Tests.Unicode.Bidi
open LeanGtk LeanGtk.Bidi

private def values (l : LeanGtk.Bidi.Line) : Array (Option Nat) :=
  l.levels.map (·.map Fin.val)

private def weak : Bool :=
  let a := (resolveClasses #[.AL,.EN,.NSM,.CS,.EN,.ET,.EN] .ltr).line
  let b := (resolveClasses #[.L,.ET,.ET,.EN,.ES,.EN,.WS] .rtl).line
  values a == #[some 1,some 2,some 2,some 2,some 2,some 1,some 2] &&
    a.order == [6,5,1,2,3,4,0] && values b == (Array.replicate 6 (some 2)).push (some 1) &&
    b.order == [6,0,1,2,3,4,5]

private def vector (cs : Array Nat) (dir : Direction) (levels : Array (Option Nat))
    (visual : List Nat) : Bool :=
  let line := (resolveChars (cs.map Char.ofNat) dir).line
  values line == levels && line.order == visual

private def marks : Bool :=
  vector #[0x661,40,0x332,0x662,41,0x333] .ltr
    #[some 2,some 1,some 1,some 2,some 1,some 1] [5,4,3,2,1,0] &&
  vector #[0x5d0,40,0x5d1,41,0x200d,0x331] .ltr
    #[some 1,some 1,some 1,some 1,none,some 1] [5,3,2,1,0] &&
  vector #[0x202a,0x5d0,40,0x5d1,0x202c,0x202d,41] .auto
    #[none,some 3,some 3,some 3,none,none,some 2] [3,2,1,6]

private def canonical : Bool :=
  vector #[97,32,0x2329,98,46,49,0x3009] .rtl (Array.replicate 7 (some 2)) [0,1,2,3,4,5,6] &&
  vector #[0x5d0,32,0x3008,0x5d1,46,49,0x232a] .ltr
    #[some 1,some 1,some 1,some 1,some 1,some 2,some 1] [6,5,4,3,2,1,0]

private def brackets : Bool :=
  let run := fun n =>
    let cs := #['a'] ++ Array.replicate n '(' ++ #['b'] ++ Array.replicate n ')'
    (resolveChars cs .rtl).line
  let full := run 63
  let overflow := run 64
  full.order == List.range 128 && full.levelAt 127 == some 2 &&
    overflow.levelAt 129 == some 1 && overflow.order.head? == some 129

private def wrapped : Bool :=
  let r := resolveClasses #[.R,.WS,.BN,.S,.R,.WS,.R,.WS,.LRI,.PDI] .ltr
  let part := r.line 4 6
  values r.line == #[some 1,some 0,none,some 0,some 1,some 1,some 1,some 0,some 0,some 0] &&
    r.line.order == [0,1,3,6,5,4,7,8,9] && values part == #[some 1,some 0] &&
    part.levelAt 3 == none && part.levelAt 5 == some 0 && part.order == [4,5] &&
    (r.line 7 6).order == [] && (resolveClasses #[.LRE,.BN,.PDF]).line.order == []

private def depth : Bool :=
  let r := resolveClasses ((Array.replicate 63 .RLE).push .L)
  implicitLevel 124 .AN == 126 && r.line.levelAt 63 == some 126 && r.line.order == [63] &&
    reorder (fun i => if i == 1 || i == 2 then 4 else 1) [0,1,2,3] == [3,1,2,0]

private def document : Bool := Id.run do
  let .ok #[p,q] := resolveString .default "ab\nא(ב)" .ltr | return false
  let .error (.limitExceeded .paragraphBytes 4 3) :=
    resolveString {Limits.default with paragraphBytes := 3} "אא" | return false
  return p.line.order == [0,1,2] && q.source.start == 3 && q.line.order == [3,2,1,0]

/-- W1–L2 vectors, X9 indexing, clamped line slices and bracket stack overflow. -/
def suite : Suite where
  name := "unicode.bidi"
  run := do
    let a ← expect "weak numeric types, NSMs, separators and terminators" weak
    let b ← expect "N0 marks, removed controls and overrides" marks
    let c ← expect "canonical bracket equivalence in both directions" canonical
    let d ← expect "63-slot BD16 stack and overflow" brackets
    let e ← expect "L1 on segments and wrapped lines" wrapped
    let f ← expect "implicit maximum, L2 missing thresholds" depth
    let g ← expect "document paragraphs, budget and scalar offsets" document
    return a+b+c+d+e+f+g

end Tests.Unicode.Bidi
