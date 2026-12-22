import LeanGtk.Backend.X11.Resources
import Tests.Kit.Suite

/-! # X11 typed operand and generation tests (Plan.md §4.10 B-4/B-5) -/

namespace Tests.X11.Resources
open LeanGtk LeanGtk.X11 LeanGtk.X11.Ids LeanGtk.X11.Wire LeanGtk.X11.Resources

private def screen : Setup.Screen :=
  ⟨10,11,0xffffff,0,0,320,240,100,80,1,1,12,0,false,24,
    #[⟨24,#[⟨12,4,8,256,0xff0000,0xff00,0xff⟩]⟩]⟩

private def info : Setup.Info :=
  ⟨1,256,15,0,{},65535,false,false,32,32,8,255,#[⟨24,32,32⟩],#[screen]⟩

private def create (p : UInt32) : Sequence.Operation :=
  .window (.createWindow 24 0 p 0 0 20 20 0 1 12 (Values.ofList 0x6005 [1,0,11,0]))

private def send (s : Ids.State .default) (q : Sequence.State)
    (op : Sequence.Operation) (auth : List Handle := []) : Option (Submitted .default) :=
  (issue info s q (.ofSetup info) op auth).toOption.join

private def subtree : Bool := Id.run do
  let .ok start := Ids.init .default info | return false
  let some a := send start {} (create 10) | return false
  let some parent := a.created | return false
  let some b := send a.ids a.sent.state (create parent.id) [parent] | return false
  let some child := b.created | return false
  let some c := send b.ids b.sent.state (.window (.destroyWindow parent.id)) [parent]
    | return false
  let .ok (.createWindow _ id ..) := WindowRequest.decode .default (.ofSetup info) a.sent.bytes
    | return false
  return id == parent.id && parent.birth == 1 && child.birth == 2 &&
    !c.ids.live child && !c.ids.live parent && c.ids.rows.length == 2 &&
    (c.ids.acknowledge 2).rows.length == 2 && (c.ids.acknowledge 3).rows.isEmpty &&
    (send c.ids c.sent.state (.window (.mapWindow child.id)) [child]).isNone &&
    (send a.ids a.sent.state (create parent.id)).isNone &&
    (send start {} (create 1234)).isNone &&
    (send start {} (.window (.destroyWindow 10))).isNone

private def masks : Bool := Id.run do
  let .ok start := Ids.init .default info | return false
  let some a := send start {} (.graphics (.createPixmap 24 0 10 8 8)) | return false
  let some pix := a.created | return false
  let some b := send a.ids a.sent.state (.graphics (.openFont 0 "cursor".toUTF8)) | return false
  let some font := b.created | return false
  let mk := fun id => Sequence.Operation.graphics (.createGC 0 10
    (Values.ofList 0x84c04 [0x112233,pix.id,pix.id,id,0]))
  let some c := send b.ids b.sent.state (mk font.id) [font,pix] | return false
  let some gc := c.created | return false
  let image := fun dst => Sequence.Operation.graphics
    (.putImage 2 dst gc.id 1 1 0 0 0 24 ⟨#[1,2,3,255]⟩)
  let check := fun op auth => (send c.ids c.sent.state op auth).isSome
  let attrs := fun id => Sequence.Operation.window
    (.changeWindowAttributes 10 (Values.ofList 0x6007 [pix.id,0xffffff,id,11,0]))
  return !check (mk font.id) [pix] && !check (mk pix.id) [pix,font] &&
    check (attrs pix.id) [pix] && !check (attrs font.id) [pix,font] &&
    !check (.window (.configureWindow 10 0x21 (Fields.w32 2 ++ Fields.w32 pix.id))) [pix] &&
    check (image pix.id) [pix,gc] && !check (image pix.id) [gc] &&
    !check (image font.id) [font,gc] && !check (image pix.id) [gc,{pix with birth := 0}] &&
    check (.graphics (.createGlyphCursor 0 font.id 0 68 69 0 0 0 1 1 1)) [font] &&
    !check (.graphics (.changeGC gc.id (Values.ofList 0x80000 [font.id]))) [gc,font] &&
    !check (.graphics (.copyGC gc.id pix.id 0)) [gc,pix]

private def wm : Bool := Id.run do
  let .ok start := Ids.init .default info | return false
  let some a := send start {} (create 10) | return false
  let some w := a.created | return false
  let check := fun op => (send a.ids a.sent.state op [w]).isSome
  let msg := fun id => Sequence.Operation.window (.sendEvent false 10 0
    (Values.ofList 0 [0x2021,id,200,201,0,w.id,0,0]).words)
  return check (msg w.id) && !check (msg 2222) &&
    check (.window (.internAtom false "WM_PROTOCOLS".toUTF8)) &&
    check (.window (.changeProperty 0 w.id 200 4 32 (Fields.w32 201))) &&
    !check (.window (.changeProperty 0 w.id 200 33 32 (Fields.w32 2222))) &&
    check (.graphics (.getKeyboardMapping 8 248)) &&
    check (.graphics .getModifierMapping) &&
    !check (.window (.reparentWindow w.id 10 0 0)) &&
    !check (.window (.destroySubwindows w.id))

private def barrier : Bool := Id.run do
  let lim := {Limits.default with eventQueue := 2}
  let .ok start := Ids.init lim info | return false
  let caps := Request.Caps.ofSetup info
  let .ok (some a) := issue info start {} caps (.graphics .noOperation) | return false
  let .ok (some b) := issue info a.ids a.sent.state caps (create 10) | return false
  let .ok none := issue info b.ids b.sent.state caps (create 10) | return false
  let .ok (some retry) := issue info (b.ids.acknowledge 2) {acknowledged := 2} caps (create 10)
    | return false
  return b.sent.entry.sync && b.created.isNone && b.ids.rows.isEmpty &&
    b.sent.bytes[0]? == some 43 && retry.created.map Handle.birth == some 3

/-- Exercise real typed byte encoders with synthetic setup and queue states. -/
def suite : Suite where
  name := "x11.resources"
  run := do
    let a ← expect "parent, generation and quarantine" subtree
    let b ← expect "attribute masks and graphics operands" masks
    let c ← expect "ClientMessage, properties and keyboard" wm
    let d ← expect "sync does not publish allocation" barrier
    return a+b+c+d

end Tests.X11.Resources
