import LeanGtk.Graphics.Fast.Filters
import Tests.Kit.Suite

/-! # PNG filter rows and rejection checks (Plan.md §4.12 P-1, §8.4) -/

namespace Tests.Graphics.FastFilters
open LeanGtk

private def agrees (data prev : ByteArray) (offset len stride : Nat) : Bool :=
  match Png.FastFilters.unfilter data prev offset len stride,
      Png.Pixels.unfilter data prev offset len stride with
  | .ok a, .ok b => a == b
  | .error a, .error b => a == b
  | _, _ => false

private def known (data prev expected : ByteArray) (stride : Nat) : Bool :=
  let len := expected.size
  match Png.FastFilters.unfilter data prev 0 len stride with
  | .ok row => row == expected && agrees data prev 0 len stride
  | .error _ => false

private def vectors : Bool :=
  let prev : ByteArray := ⟨#[5,6,7,8]⟩
  known ⟨#[0,1,2,3,4]⟩ prev ⟨#[1,2,3,4]⟩ 2 &&
    known ⟨#[1,1,2,3,4]⟩ prev ⟨#[1,2,4,6]⟩ 2 &&
    known ⟨#[2,1,2,3,4]⟩ prev ⟨#[6,8,10,12]⟩ 2 &&
    known ⟨#[3,1,2,3,4]⟩ prev ⟨#[3,5,8,10]⟩ 2 &&
    known ⟨#[4,1,2,3,4]⟩ prev ⟨#[6,8,10,12]⟩ 2 &&
    known ⟨#[3,255,1]⟩ ⟨#[0,255]⟩ ⟨#[255,0]⟩ 1

private def paeth : Bool :=
  -- The second prediction ties left with upper-left, then above with
  -- upper-left, then strictly prefers upper-left.
  known ⟨#[4,254,0]⟩ ⟨#[5,6]⟩ ⟨#[3,3]⟩ 1 &&
    known ⟨#[4,1,0]⟩ ⟨#[5,3]⟩ ⟨#[6,3]⟩ 1 &&
    known ⟨#[4,255,0]⟩ ⟨#[5,6]⟩ ⟨#[4,5]⟩ 1 &&
    known ⟨#[4,255,0]⟩ ⟨#[0,255]⟩ ⟨#[255,255]⟩ 1 &&
    known ⟨#[4,1,0]⟩ ⟨#[255,0]⟩ ⟨#[0,0]⟩ 1

private def sweep : Bool := Id.run do
  let prev := Buf.build 257 fun i => (i*193+77).toUInt8
  for tag in [:256] do
    let data := Buf.build 260 fun i => if i == 2 then tag.toUInt8 else (i*47+203).toUInt8
    if tag > 4 then
      let .error (.malformed "png scanlines" 2 "unknown filter") :=
        Png.FastFilters.unfilter data prev 2 257 1 | return false
      unless agrees data prev 2 257 1 do return false
    else
      for stride in [0,1,2,3,4,6,8,300] do
        unless agrees data prev 2 257 stride && agrees data .empty 2 257 stride &&
            agrees data prev 2 0 stride && agrees (data.extract 0 5) prev 2 257 stride do
          return false
  return agrees .empty .empty 0 8 4 && agrees prev .empty 400 9 1

/-- Known outputs, distance-table extrema and all 256 filter tags. -/
def suite : Suite where
  name := "Graphics.FastFilters"
  run := do
    let mut n ← expect "filter vectors and byte wraparound" vectors
    n := n + (← expect "Paeth ties and distance endpoints" paeth)
    n := n + (← expect "tags, strides, empty and truncated rows" sweep)
    return n

end Tests.Graphics.FastFilters
