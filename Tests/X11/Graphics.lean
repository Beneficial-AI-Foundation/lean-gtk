import LeanGtk.Backend.X11.Wire.GraphicsRequest
import Tests.Kit.Suite

/-! # Synthetic X11 graphics and extension requests (Plan.md §4.10 B-2) -/

namespace Tests.X11.Graphics

open LeanGtk LeanGtk.X11.Wire

private def caps : Request.Caps := ⟨65535,none⟩
private def big : Request.Caps := ⟨7,some 9⟩
private def pixels : ByteArray := ⟨#[1,2,3,255,4,5,6,255]⟩
private def values := Values.ofList 0x10004 [0x123456,0]
private def dash : ByteArray := ⟨#[4,1,2]⟩
private def clip : ByteArray := ⟨#[255,255,2,0,4,0,8,0]⟩
private def upload : GraphicsRequest := .putImage 2 1 2 2 1 (-1) 3 0 24 pixels
private def copy : GraphicsRequest := .copyArea 1 2 3 (-1) 5 6 (-2) 256 240
private def query : GraphicsRequest := .queryExtension "BIG-REQUESTS".toUTF8

private def examples : List GraphicsRequest :=
  [.queryKeymap, .openFont 7 "cursor".toUTF8, .closeFont 7, .createPixmap 24 3 9 640 480,
    .freePixmap 3, .createGC 5 9 values, .changeGC 5 values, .copyGC 5 6 0x400000,
    .setDashes 5 0 dash, .setClipRectangles 0 5 (-3) 2 clip, .freeGC 5,
    .clearArea true 9 (-1) 2 3 4, copy, upload, .putImage 2 1 2 1 2 0 0 0 32 pixels,
    .getImage 2 1 0 0 256 240 0xffffffff, .createCursor 9 8 7 1 2 3 4 5 6 10 11,
    .createGlyphCursor 9 7 7 68 69 0 0 0 65535 65535 65535, .freeCursor 9,
    .recolorCursor 9 1 2 3 4 5 6, .queryBestSize 0 1 32 32, query, .getKeyboardMapping 8 248,
    .getModifierMapping, .noOperation, .bigRequestsEnable 128, .bigRequestsEnable 255]

private def roundtrip : Bool := examples.all fun op => Id.run do
  let .ok bytes := op.encode .default caps | return false
  let .ok result := GraphicsRequest.decode .default caps bytes | return false
  return result == op && bytes[0]? == some op.opcode

private def images : Bool := Id.run do
  let .ok a := upload.encode .default caps | return false
  let .ok b := upload.encode .default big | return false
  let .ok decoded := GraphicsRequest.decode .default big b | return false
  let .ok c := copy.encode .default caps | return false
  let body : ByteArray := ⟨#[1,0,0,0, 2,0,0,0, 2,0,1,0, 255,255,3,0, 0,24,0,0]⟩
  return a == ⟨#[72,2,8,0]⟩ ++ body ++ pixels &&
    b == ⟨#[72,2,0,0,9,0,0,0]⟩ ++ body ++ pixels && decoded == upload &&
    c == ⟨#[62,0,7,0, 1,0,0,0, 2,0,0,0, 3,0,0,0, 255,255,5,0, 6,0,254,255, 0,1,240,0]⟩ &&
    !(upload.encode .default ⟨7,some 8⟩).isOk &&
    !(upload.encode { Limits.default with displayReply := 35 } big).isOk &&
    !(GraphicsRequest.decode .default caps b).isOk

private def graphics : Bool := Id.run do
  let .ok gc := GraphicsRequest.encode .default caps (.createGC 5 9 values) | return false
  let .ok line := GraphicsRequest.encode .default caps (.setDashes 5 1 dash) | return false
  let .ok font := GraphicsRequest.encode .default caps (.openFont 7 "cursor".toUTF8) | return false
  let .ok cursor := GraphicsRequest.encode .default caps
    (.createGlyphCursor 9 7 7 68 69 1 2 3 4 5 6) | return false
  return gc == ⟨#[55,0,6,0, 5,0,0,0, 9,0,0,0, 4,0,1,0, 86,52,18,0, 0,0,0,0]⟩ &&
    line == ⟨#[58,0,4,0, 5,0,0,0, 1,0,3,0, 4,1,2,0]⟩ &&
    font == ⟨#[45,0,5,0, 7,0,0,0, 6,0,0,0, 99,117,114,115,111,114,0,0]⟩ &&
    cursor == ⟨#[94,0,8,0, 9,0,0,0, 7,0,0,0, 7,0,0,0, 68,0,69,0,
      1,0,2,0,3,0,4,0,5,0,6,0]⟩

private def negotiation : Bool := Id.run do
  let mapping := GraphicsRequest.getKeyboardMapping 8 248
  let enable := GraphicsRequest.bigRequestsEnable 132
  let .ok m := mapping.encode .default caps | return false
  let .ok q := query.encode .default caps | return false
  let .ok e := enable.encode .default caps | return false
  return m == ⟨#[101,0,2,0,8,248,0,0]⟩ && mapping.reply == some (.getKeyboardMapping 248) &&
    q == ⟨#[98,0,5,0,12,0,0,0]⟩ ++ "BIG-REQUESTS".toUTF8 &&
    e == ⟨#[132,0,1,0]⟩ && enable.reply == some .bigRequestsEnable &&
    query.reply == some .queryExtension && upload.reply.isNone

private def invalid : Bool :=
  let bad : List GraphicsRequest :=
    [.createGC 1 2 (.ofList 0x800000 [1]), .changeGC 1 (.ofList 3 [1]),
     .copyGC 1 2 0x800000, .createPixmap 0 1 2 8 9, .setDashes 1 0 ⟨#[1,0]⟩,
     .setClipRectangles 0 1 2 3 dash, .setClipRectangles 4 1 2 3 clip,
     .openFont 2 (Request.zeros 65536), .putImage 1 1 2 1 2 0 0 0 24 pixels,
     .putImage 2 1 2 2 1 0 0 1 24 pixels, .putImage 2 1 2 2 1 0 0 0 16 pixels,
     .putImage 2 1 2 2 1 0 0 0 24 (Request.zeros 6), .putImage 2 1 2 1 1 0 0 0 32 pixels,
     .putImage 2 1 2 65535 65535 0 0 0 24 pixels, .getKeyboardMapping 7 1,
     .getKeyboardMapping 8 249, .getKeyboardMapping 8 0, .bigRequestsEnable 127]
  bad.all (fun op => !(op.encode .default caps).isOk) &&
    !(GraphicsRequest.decode .default caps ⟨#[128,1,1,0]⟩).isOk &&
    !(GraphicsRequest.decode .default caps ⟨#[98,0,3,0,1,0,0,0,65,0,0,1]⟩).isOk &&
    !(GraphicsRequest.decode .default caps ⟨#[101,0,2,0,8,1,255,0]⟩).isOk

/-- Typed model inversions, literal wire bytes and invalid fields. -/
def suite : Suite where
  name := "x11.graphics"
  run := do
    let a ← expect "all typed graphics operations" roundtrip
    let b ← expect "PutImage lengths and CopyArea layout" images
    let c ← expect "graphics contexts, dashes and cursor fonts" graphics
    let d ← expect "keyboard mapping and BIG-REQUESTS negotiation" negotiation
    let e ← expect "reject invalid sizes, flags, masks and padding" invalid
    return a + b + c + d + e

end Tests.X11.Graphics
