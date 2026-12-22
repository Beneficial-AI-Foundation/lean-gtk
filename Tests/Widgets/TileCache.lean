import LeanGtk.Widgets.TileCache
import Tests.Kit.Suite

/-! # Page tile completion races and eviction (Plan.md §1.4 R-PDF-2, §4.1 S-7) -/

namespace Tests.Widgets.TileCache
open LeanGtk LeanGtk.TileCache

private def a : Key := ⟨0,0,0⟩
private def b : Key := ⟨0,1,0⟩
private def c : Key := ⟨1,0,0⟩
private def small := Image.ofFn 1 1 fun _ _ => .transparent
private def wide := Image.ofFn 2 1 fun _ _ => .transparent

private def delivery : Bool := Id.run do
  let s := empty .default 12
  let .ok (s,some ra) := s.request a 1 1 | return false
  let .ok (s,none) := s.request a 1 1 | return false
  let .ok (s,some rb) := s.request b 2 1 | return false
  let .ok s := s.receive rb wide | return false
  let .ok s := s.receive ra small | return false
  if bytes s.entries != 12 || !s.pending.isEmpty then return false
  let .ok (s,none) := s.request b 2 1 | return false
  let .ok (s,some rc) := s.request c 2 1 | return false
  let .ok s := s.receive rc wide | return false
  let .ok s := s.receive rb wide | return false
  return bytes s.entries == 12 && (s.lookup a).isSome && (s.lookup b).isNone &&
    (s.lookup c).map (·.w) == some 2

private def races : Bool := Id.run do
  let .ok (s,some old) := (empty .default 8).request a 2 1 | return false
  let .ok (s,some canceled) := s.invalidate.request a 2 1 | return false
  let .ok (s,some live) := (s.cancel canceled).request a 2 1 | return false
  let .ok s := s.receive old wide | return false
  let .ok s := s.receive canceled wide | return false
  if !s.entries.isEmpty || s.pending != [live] then return false
  let .error _ := s.receive live small | return false
  let .ok s := s.receive live wide | return false
  return (s.lookup a).isSome && (s.invalidate.lookup a).isNone

private def bounds : Bool := Id.run do
  let s := empty {Limits.default with eventQueue := 1} (4 * 512 * 512)
  let .error _ := s.request a 513 1 | return false
  let .error _ := s.request a 1 0 | return false
  let .error _ := (empty .default 3).request a 1 1 | return false
  let .ok (s,some r) := s.request a 512 512 | return false
  let .error (.limitExceeded .eventQueue 2 1) := s.request b 1 1 | return false
  let .ok (s,some rb) := (s.cancel r).request b 1 1 | return false
  let .ok s := s.receive rb small | return false
  let .ok (s,some rc) := s.request c 1 1 | return false
  let .ok s := s.receive rc small | return false
  return (s.lookup b).isNone && (s.lookup c).isSome && bytes s.entries == 4

/-- Check asynchronous page tile requests and exact byte accounting. -/
def suite : Suite where
  name := "widgets.tileCache"
  run := do
    let x ← expect "out-of-order, duplicate and eviction" delivery
    let y ← expect "invalidate, cancel, retry and malformed image" races
    let z ← expect "tile dimensions, byte budget and metadata limits" bounds
    return x + y + z

end Tests.Widgets.TileCache
