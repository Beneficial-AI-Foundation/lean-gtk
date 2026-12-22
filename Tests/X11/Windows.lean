import LeanGtk.Backend.X11.Wire.WindowRequest
import Tests.Kit.Suite

/-! # Synthetic window request fixtures (Plan.md §4.10 B-2) -/

namespace Tests.X11.Windows

open LeanGtk LeanGtk.X11.Wire

private def caps : Request.Caps := ⟨65535,none⟩
private def attrs := Values.ofList 0x802 [0xff8800,0x20001]
private def bytes : ByteArray := ⟨#[97,98,0]⟩
private def event : ByteArray := ⟨#[33,32]⟩ ++ Request.zeros 30

private def examples : List WindowRequest :=
  [.createWindow 24 17 9 (-3) 4 640 480 0 1 0x42 attrs,
   .changeWindowAttributes 17 attrs,.getWindowAttributes 17,.destroyWindow 17,.destroySubwindows 17,
   .changeSaveSet 0 17,.reparentWindow 17 9 12 (-4),.mapWindow 17,.mapSubwindows 17,
   .unmapWindow 17,.unmapSubwindows 17,.configureWindow 17 12 (Values.ofList 12 [320,240]).words,
   .circulateWindow 0 17,.getGeometry 17,.queryTree 17,.internAtom true bytes,.getAtomName 31,
   .changeProperty 0 17 31 31 8 bytes,.changeProperty 1 17 31 19 16 ⟨#[1,2]⟩,
   .changeProperty 2 17 31 19 32 attrs.words,.deleteProperty 17 31,.getProperty true 17 31 0 0 256,
   .listProperties 17,.setSelectionOwner 17 1 0,.getSelectionOwner 1,.convertSelection 17 1 2 3 0,
   .sendEvent true 17 0 event,.grabPointer true 17 4 1 1 0 0 0,.ungrabPointer 0,
   .grabKeyboard false 17 0 0 1,.ungrabKeyboard 0,.queryPointer 17,
   .translateCoordinates 17 9 (-300) 40,.setInputFocus 2 17 0,.getInputFocus,
   .createColormap 0 24 17 42,.freeColormap 24]

private def roundtrip : Bool := examples.all fun op => Id.run do
  let .ok b := op.encode .default caps | return false
  let .ok decoded := WindowRequest.decode .default caps b | return false
  return decoded == op && b[0]? == some op.opcode

private def fixtures : Bool := Id.run do
  let .ok atom := WindowRequest.encode .default caps (.internAtom true bytes) | return false
  let .ok cfg := WindowRequest.encode .default caps (.configureWindow 9 12 attrs.words)
    | return false
  let .ok prop := WindowRequest.encode .default caps (.changeProperty 2 1 2 3 16 ⟨#[4,5]⟩)
    | return false
  let .ok sent := WindowRequest.encode .default caps (.sendEvent false 9 0 event) | return false
  return atom == ⟨#[16,1,3,0,3,0,0,0,97,98,0,0]⟩ &&
    cfg == ⟨#[12,0,5,0,9,0,0,0,12,0,0,0,0,136,255,0,1,0,2,0]⟩ &&
    prop == ⟨#[18,2,7,0,1,0,0,0,2,0,0,0,3,0,0,0,16,0,0,0,1,0,0,0,4,5,0,0]⟩ &&
    sent == ⟨#[25,0,11,0,9,0,0,0,0,0,0,0]⟩ ++ event

private def invalid : Bool :=
  let bad : List WindowRequest :=
    [.changeWindowAttributes 1 (.ofList 4 []),.configureWindow 1 128 (Request.zeros 4),
     .sendEvent false 1 0 bytes,.internAtom false (Request.zeros 65536),
     .changeProperty 0 1 2 3 16 bytes,.changeProperty 0 1 2 3 7 bytes,.setInputFocus 3 1 0]
  bad.all (fun op => !(op.encode .default caps).isOk) &&
    !(WindowRequest.decode .default caps ⟨#[16,1,3,0,2,0,0,0,97,98,1,0]⟩).isOk &&
    !(WindowRequest.decode .default caps ⟨#[43,0,2,0,0,0,0,0]⟩).isOk

/-- Check every supported window operation plus literal packets and malformed fields. -/
def suite : Suite where
  name := "x11.windows"
  run := do
    let a ← expect "all typed window operations" roundtrip
    let b ← expect "literal atom, configure, property and event layouts" fixtures
    let c ← expect "invalid masks, counts, flags and padding" invalid
    return a+b+c

end Tests.X11.Windows
