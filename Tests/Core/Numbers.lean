import LeanGtk.Core.Len
import LeanGtk.Core.Scale
import Tests.Kit.Suite
import Tests.Kit.Gen
import Tests.Kit.Prop

/-!
# Numbers suite (task 1.2; Plan.md §3.5, G-3, G-4)

Property tests for `snap`, `Len` arithmetic and the device subpixel conversion, plus fixed
examples for literals, rounding and rendering. The properties are proved in
`LeanGtk/Proofs/Correctness/Numbers.lean`; these tests exercise the compiled code.
-/

namespace Tests.Core.Numbers

open LeanGtk Tests.Kit

/-- A rational from two integers: numerator `n`, denominator `|d| % 1000 + 1`. -/
def mkRat (n d : Int) : Rat := (n : Rat) / ((d.natAbs % 1000 + 1 : Nat) : Rat)

/-- Raw material for a rational: a numerator and a denominator seed. -/
def genRatRaw : Gen (Int × Int) := Gen.pair (Gen.int 100000) (Gen.int 1000)

/-- The device scales exercised by the tests. -/
def scales : List Rat := [1, 5 / 4, 3 / 2, 7 / 4, 2, 3, 1 / 2, 9 / 8, 1 / 3]

/-- The scale picked by an integer index. -/
def pickScale (i : Int) : Scale :=
  let q := scales.getD (i.natAbs % scales.length) 1
  (Scale.ofRat? q).getD Scale.one

/-- Property checks. -/
def props : IO Nat := do
  let mut fails := 0
  fails := fails + (← check "snap monotone" (Gen.pair genRatRaw genRatRaw)
    fun ((a, b), (c, d)) =>
      let x := mkRat a b; let y := mkRat c d
      decide (x ≤ y) → decide (snap x ≤ snap y))
  fails := fails + (← check "snap shift by whole pixels" (Gen.pair genRatRaw (Gen.int 10000))
    fun ((a, b), n) => snap (mkRat a b + n) == snap (mkRat a b) + n)
  fails := fails + (← check "snapped adjacent spans: no gap, no overlap"
    (Gen.pair (Gen.pair genRatRaw genRatRaw) (Gen.pair genRatRaw (Gen.int 2000)))
    fun (((a, b), (c, d)), ((e, f), p)) =>
      let l := [mkRat a b, mkRat c d, mkRat e f].mergeSort (fun u v => decide (u ≤ v))
      let x := l.getD 0 0; let y := l.getD 1 0; let z := l.getD 2 0
      let p := p
      let inL := decide (snap x ≤ p ∧ p < snap y)
      let inR := decide (snap y ≤ p ∧ p < snap z)
      (inL || inR) == decide (snap x ≤ p ∧ p < snap z) && !(inL && inR))
  fails := fails + (← check "Len add/sub/neg exact" (Gen.pair (Gen.int 1000000) (Gen.int 1000000))
    fun (a, b) =>
      let x : Len := ⟨a⟩; let y : Len := ⟨b⟩
      (x + y).toRat == x.toRat + y.toRat && (x - y).toRat == x.toRat - y.toRat &&
        (-x).toRat == -x.toRat)
  fails := fails + (← check "Len mul by Int exact" (Gen.pair (Gen.int 1000) (Gen.int 1000000))
    fun (k, a) => ((k * (⟨a⟩ : Len)).toRat == (k : Rat) * (⟨a⟩ : Len).toRat))
  fails := fails + (← check "Len order exact" (Gen.pair (Gen.int 1000) (Gen.int 1000))
    fun (a, b) => decide ((⟨a⟩ : Len) ≤ ⟨b⟩) == decide ((⟨a⟩ : Len).toRat ≤ (⟨b⟩ : Len).toRat))
  fails := fails + (← check "Len round trip" (Gen.int 10000000)
    fun a => Len.ofRat (⟨a⟩ : Len).toRat == ⟨a⟩)
  fails := fails + (← check "Len rounding error ≤ 1/128 px" genRatRaw
    fun (a, b) =>
      let q := mkRat a b
      let e := (Len.ofRat q).toRat - q
      decide (-(1 / 128 : Rat) ≤ e ∧ e ≤ 1 / 128))
  fails := fails + (← check "device conversion error ≤ 1/2 subpixel"
    (Gen.pair (Gen.int 10000000) (Gen.int 100))
    fun (a, i) =>
      let s := pickScale i
      let x : Len := ⟨a⟩
      let e := (s.toSubpx x : Rat) - x.toRat * s.factor * 256
      decide (-(1 / 2 : Rat) ≤ e ∧ e ≤ 1 / 2))
  fails := fails + (← check "device conversion monotone"
    (Gen.pair (Gen.pair (Gen.int 100000) (Gen.int 100000)) (Gen.int 100))
    fun ((a, b), i) =>
      let s := pickScale i
      decide ((⟨a⟩ : Len) ≤ ⟨b⟩) → decide (s.toSubpx ⟨a⟩ ≤ s.toSubpx ⟨b⟩))
  return fails

/-- Fixed examples: literals, rounding of halves, rendering. -/
def examples : IO Nat := do
  let mut fails := 0
  fails := fails + (← expect "literal 12" ((12 : Len).units == 768))
  fails := fails + (← expect "literal 12.5 exact" ((12.5 : Len).units == 800))
  fails := fails + (← expect "literal 0.015625 exact" ((0.015625 : Len).units == 1))
  fails := fails + (← expect "literal 0.1 rounds to 6/64" ((0.1 : Len).units == 6))
  fails := fails + (← expect "literal half unit rounds up" ((0.0078125 : Len).units == 1))
  fails := fails + (← expect "negative literal" ((-1.5 : Len).units == -96))
  fails := fails + (← expect "snap 1/2 = 1" (snap (1 / 2) == 1))
  fails := fails + (← expect "snap -1/2 = 0 (halves upwards)" (snap (-1 / 2) == 0))
  fails := fails + (← expect "snap 3/2 = 2" (snap (3 / 2) == 2))
  fails := fails + (← expect "snap -0.6 = -1" (snap (-6 / 10) == -1))
  let s54 := (Scale.ofRat? (5 / 4)).getD Scale.one
  fails := fails + (← expect "1 px at 5/4 = 320 subpixels" (s54.toSubpx 1 == 320))
  fails := fails + (← expect "1/64 px at 5/4 = 5 subpixels" (s54.toSubpx ⟨1⟩ == 5))
  fails := fails + (← expect "edge of 10.25 px at 5/4 = 13" (s54.edge 10.25 == 13))
  fails := fails + (← expect "scale 0 rejected" ((Scale.ofRat? 0).isNone))
  fails := fails + (← expect "scale -1 rejected" ((Scale.ofRat? (-1)).isNone))
  fails := fails + (← expect "toString 12.5px" (toString (12.5 : Len) == "12.5px"))
  fails := fails + (← expect "toString 1 unit" (toString (⟨1⟩ : Len) == "0.015625px"))
  fails := fails + (← expect "toString -1.5px" (toString (⟨-96⟩ : Len) == "-1.5px"))
  fails := fails + (← expect "toString 0px" (toString (0 : Len) == "0px"))
  fails := fails + (← expect "min/max" (min (3 : Len) 2 == 2 && max (3 : Len) 2 == 3))
  return fails

/-- The numbers suite. -/
def suite : Suite where
  name := "core.numbers"
  run := do
    return (← props) + (← examples)

end Tests.Core.Numbers
