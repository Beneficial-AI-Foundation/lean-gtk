import LeanGtk.Graphics.Fast.Inflate
import Tests.Kit.Suite

/-! # Table probe and rejection checks (Plan.md §4.12 P-1, §8.4) -/

namespace Tests.Graphics.FastInflate

open LeanGtk

private def agrees (input : ByteArray) (code : Inflate.Huffman) (pos : Nat) : Bool :=
  match LeanGtk.FastInflate.decodeSym input code pos, Inflate.decodeGo input code 15 1 0 0 0 pos with
  | .ok a, .ok b => a == b
  | .error a, .error b => decide (a = b)
  | _, _ => false

private def probes : Bool := Id.run do
  for shift in [:8] do
    for v in [:512] do
      let bits := v <<< shift
      let lo := bits.toUInt8
      let hi := (bits / 256).toUInt8
      let input : ByteArray := ⟨#[lo,hi]⟩
      if LeanGtk.FastInflate.index9 lo hi (2^80 + shift) != v ||
          !agrees input Inflate.fixedLit shift || !agrees input Inflate.fixedDist shift then
        return false
  return true

private def fallback : Bool := Id.run do
  let .ok long := Inflate.build .litOrDist #[1,2,3,4,5,6,7,8,9,10,10] | return false
  let .ok invalid := Inflate.build .litOrDist #[0] | return false
  let plain := Inflate.Huffman.ofTables false Inflate.fixedLit.counts Inflate.fixedLit.symbols
  let ones : ByteArray := ⟨#[255,255]⟩
  let .ok (10,10) := LeanGtk.FastInflate.decodeSym ones long 0 | return false
  let .error _ := LeanGtk.FastInflate.decodeSym ones invalid 0 | return false
  for code in [long, invalid, plain, Inflate.fixedLit] do
    for pos in [:18] do
      if !agrees ones code pos then return false
    if !agrees ByteArray.empty code 0 || !agrees ones code (2^80) then return false
  return true

/-- Exercise every aligned index, long codes, missing tables and short tails. -/
def suite : Suite where
  name := "graphics.fastInflate"
  run := do
    let n ← expect "all primary indices at all eight alignments" probes
    return n + (← expect "ten-bit codes, malformed codes and exact truncation errors" fallback)

end Tests.Graphics.FastInflate
