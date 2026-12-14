import LeanGtk.Backend.X11.Xdnd
import Tests.Kit.Suite

/-! # Receive-only XDND file transfers (Plan.md §3.7, §4.11 C-4) -/

namespace Tests.X11.Xdnd
open LeanGtk LeanGtk.X11.Xdnd

private def lim := { Limits.default with clipboard := 128, children := 4 }
private abbrev Ctx := Grab.Context Nat lim
private abbrev Tree := LaidOut Nat lim

private def placed (r : Retained Nat) (x : Len) : Tree :=
  { source := r, env := {}, style := {}, origin := ⟨x,0⟩, box := {size := ⟨10,10⟩}
    paragraph := none, textOrigin := ⟨x,0⟩, clip := none, children := #[] }

private def window (prior : Lifecycle.Session Nat := Lifecycle.empty) : Ctx :=
  let src : Node Nat := { kind := .button, handlers.onTap := some 1 }
  let dst : Node Nat := { kind := .custom "drop" }
  let top : Node Nat := { kind := .custom "overlay" }
  let root := build (Node.group #[src,dst,top])
  let children := root.children.mapIdx fun i r =>
    placed r (if i == 0 then 0 else if i == 1 then 10 else 20)
  { session := (Lifecycle.step prior (some root)).1
    root := { placed root 0 with children, box.size := ⟨30,10⟩ } }

private def ctx : Context Nat lim :=
  { address := ⟨⟨.main,1⟩,⟨0x200000,.window,1⟩⟩
    tree := window, accepts := fun _ f => f == .files, now := 100, timeout := 50 }

private def files := "# paths\r\nfile:///a%20b+c\r\nFILE://LOCALHOST/%C3%A9%23\nfile:/%2520".toUTF8

private def invalid : Bool := Id.run do
  let bad := ["", "\r\n# no paths", "file://remote/home", "file://localhost:2/a", "file:relative",
    "file:///a%2Fb", "file:///a%5cb", "file:////host", "file:///x/..", "file:///%2e/child",
    "file:///foo%", "file:///foo%a", "file:///%FF", "file:///a%00", "file:///a%0D",
    "file:///a?b", "file:///a#b", "file:///a b", "file:///%E2%80%AE", "file:///a\r",
    "file:///a\rb", "file:///a\x00", "file:///a\nhttps://example.org/b", "file:///a\nfile:///b%"]
  for entry in bad do
    let .error _ := FileDrop.decode lim entry.toUTF8 | return false
  let .error _ := FileDrop.decode lim ⟨#[255]⟩ | return false
  let .error (.limitExceeded .clipboard _ _) :=
    FileDrop.decode {lim with clipboard := files.size - 1} files | return false
  let .error (.limitExceeded .children 3 2) :=
    FileDrop.decode {lim with children := 2} files | return false
  let .ok result := FileDrop.decode {lim with clipboard := files.size, children := 3} files
    | return false
  return result.files.map (·.path) == #["/a b+c","/é#","/%20"]

private def position : Input := .position 42 20 (some ⟨12,5⟩) true

private def transfer (s : State := {}) : Output lim :=
  let enter := step ctx s (.enter 42 5 .files)
  let hover := step ctx enter.state position
  step ctx hover.state (.drop 42 21)

private def complete : Bool := Id.run do
  let init := step ctx {} (.enter 42 5 .query)
  let .readTypes peer := init.reply | return false
  let hover := step ctx init.state position
  if hover.reply != .status peer false || hover.delivery.isSome then return false
  let ready := step ctx hover.state (.types peer true)
  let status := step ctx ready.state position
  if status.reply != .status peer true || status.delivery.isSome then return false
  let drop := step ctx status.state (.drop 42 21)
  let .convert r := drop.reply | return false
  if drop.delivery.isSome || r.time != 21 || r.peer != peer then return false
  let event := Input.selection r 42 files
  let done := step ctx drop.state event
  let some d := done.delivery | return false
  return done.reply == .finished peer true && d.target == r.position.target &&
    d.position == ⟨12,5⟩ && d.payload.files.map (·.path) == #["/a b+c","/é#","/%20"] &&
    (step ctx done.state event).delivery.isNone

private def staleCases : Bool := Id.run do
  let first := transfer
  let .convert r := first.reply | return false
  let removed := (Lifecycle.step ctx.tree.session none).1
  let cases := [{ctx with now := r.expires}, {ctx with address.owner.birth := 2},
    {ctx with address.window.birth := 2}, {ctx with tree := window removed},
    {ctx with accepts := fun _ _ => false}]
  let done := Input.selection r 42 files
  for c in cases do
    let stale := step c first.state done
    if stale.delivery.isSome || stale.state.phase != .tracking none then return false
    let repair := step c first.state .repair
    if (step ctx repair.state done).delivery.isSome then return false
  for e in [Input.reset, .cancel r.peer, .leave 42, .failed r, .selection r 43 files,
      .selection r 42 "file:///a\nfile://other/a".toUTF8] do
    let bad := step ctx first.state e
    if bad.delivery.isSome || bad.reply != .finished r.peer false then return false
    if (step ctx bad.state done).delivery.isSome then return false
  let next := transfer (step ctx first.state .reset).state
  let .convert fresh := next.reply | return false
  let late := step ctx next.state done
  return late.delivery.isNone && late.state == next.state && fresh != r &&
    (step ctx late.state (.selection fresh 42 files)).delivery.isSome

private def rejected : Bool := Id.run do
  for v in [2,6] do
    if (step ctx {} (.enter 42 v .files)).state.phase != .tracking none then return false
  let a := step ctx {} (.enter 42 3 .query)
  let b := step ctx a.state (.enter 42 4 .query)
  let .readTypes old := a.reply | return false
  let .readTypes peer := b.reply | return false
  let late := step ctx b.state (.types old true)
  if (step ctx late.state position).reply != .status peer false then return false
  let ready := step ctx b.state (.types peer true)
  if (step ctx ready.state (.drop 42 21)).reply != .finished peer false then return false
  let yes := step ctx ready.state position
  for e in [Input.position 42 22 none true,.position 42 22 (some ⟨12,5⟩) false,
      .position 42 22 (some ⟨42,5⟩) true,.position 42 0 (some ⟨12,5⟩) true] do
    let no := step ctx yes.state e
    if no.reply != .status peer false then return false
    if (step ctx no.state (.drop 42 23)).reply != .finished peer false then return false
  let deny := {ctx with accepts := fun _ _ => false}
  return (step deny yes.state (.drop 42 21)).reply == .finished peer false &&
    (step ctx yes.state (.drop 42 19)).reply == .finished peer false &&
    (step ctx yes.state (.drop 43 21)).reply == .none &&
    ordered 0xfffffffe 1 && !ordered 1 0xfffffffe && !ordered 1 0

/-- Actual hit testing through the presented tree, including node replacement. -/
def suite : Suite where
  name := "x11.xdnd"
  run := do
    let a ← expect "local URI decoding, terminators and budgets" invalid
    let b ← expect "explicit drop and one complete matching selection" complete
    let c ← expect "expiry, cancellation, stale ticket, XID and node reuse" staleCases
    let d ← expect "negotiation, wrong action, target refusal and timestamps" rejected
    return a+b+c+d

end Tests.X11.Xdnd
