import LeanGtk.Core.Decimal
import Tests.Kit.Suite

/-! # Decimal numbers in untrusted text (Plan.md §3.7, §4.10 B-6) -/

namespace Tests.Core.Decimal
open LeanGtk

private def accepts : Bool :=
  [("0",0),("7",7),("701",701),("0701",701),("00000000000000000009",9),("4095",4095)].all fun (s,n) =>
    Decimal.nat? 4095 s == some n && s.toNat? == some n && Decimal.digits s &&
      Decimal.int? 4095 ("-" ++ s) == some (-(n : Int)) && Decimal.int? 4095 s == some (n : Int)

private def refuses : Bool :=
  -- Lean's reader takes these with separators.
  ["7_01","1_0","0_1"].all (fun s => s.toNat?.isSome && (Decimal.nat? 4095 s).isNone &&
      (Decimal.int? 4095 ("-" ++ s)).isNone && !Decimal.digits s) &&
    ["","_","_1","1_","1__2"," 1","1 ","+1","1.0","0x10","1e2","١","１","1\x00","--1"].all fun s =>
      (Decimal.nat? 4095 s).isNone && (Decimal.int? 4095 s).isNone && !Decimal.digits s

private def bounds : Bool :=
  let long := String.ofList (List.replicate 1000000 '9')
  let zeros := String.ofList (List.replicate 1000000 '0')
  Decimal.nat? 255 "255" == some 255 && (Decimal.nat? 255 "256").isNone &&
    (Decimal.nat? 0 "1").isNone && (Decimal.nat? 4095 long).isNone &&
    Decimal.nat? 4095 (zeros ++ "12") == some 12 && (Decimal.nat? 255 "-1").isNone

/-- Digits only, the same values as before, and no big numbers. -/
def suite : Suite where
  name := "core.decimal"
  run := do
    let a ← expect "plain digits keep their value" accepts
    let b ← expect "separators, signs and other digits are refused" refuses
    let c ← expect "bounds and a million digits" bounds
    return a+b+c

end Tests.Core.Decimal
