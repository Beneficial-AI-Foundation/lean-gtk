import LeanGtk.Driver.App
import Tests.Scenes.Notes

/-! # Field Notes on X11 (Plan.md §4.6 H-5/H-7, §4.10 B-7, §4.11 C-3/C-4)

The clipboard reader runs in its own process. Its only source of clipboard
data is the receiving driver's checked paste callback.
-/

open LeanGtk Tests.Scenes.Notes

private inductive ReaderMsg where
  | key (e : Event) (token : UserActivation)
  | received (text : String)

private def expected :=
  "The path turned east just beyond the old lighthouse.\nAt low tide the rocks were covered in tiny green anemones.\n\nNext time, bring a sketchbook and stay until sunset."

private def reader : Program String ReaderMsg Empty Unit where
  init := ("Ready",[])
  scene status := Window ("Notes reader - " ++ status) (Text status)
  subscriptions _ := [.activated ReaderMsg.key]
  update msg status := match msg with
    | .key ⟨.key k,false⟩ _ =>
      if k.logical == .function 3 then (status,[.clipboardRead .received])
      else if k.logical == .escape then (status,[.quit])
      else (status,[])
    | .received text => (if text.toUTF8 == expected.toUTF8 then "Exact" else "Failed",[])
    | _ => (status,[])

-- Keep the ordinary program and driver intact. During scripted runs the
-- observer replaces an acknowledgement if an operation had the wrong result.
private def matchesScript (m : Model) : Bool :=
  match m.status with
  | "Pasted" => m.note.body == expected
  | "Opened" => m.opened.map (·.path) == some "/Samples/Morning ferry.txt" &&
      m.note.title == "Morning ferry"
  | "Renamed" => m.note.title == "sunrise"
  | "Attached" => m.note.attachments.map (·.path) == #["/tmp/sea glass.txt","/tmp/cove.txt"]
  | _ => true

private def observed : Program Model Msg Empty Unit :=
  {program with scene := fun m =>
    let scene := program.scene m
    if matchesScript m then scene else {scene with title := "Field Notes - Failed"}}

/-- Launch both notebook windows or the separate readback client. -/
def main (args : List String) : IO UInt32 :=
  if args == ["--clipboard-reader"] then
    App.run reader {size := ⟨220,100⟩,applicationName := "Notes reader"}
  else
    App.run (if args == ["--scripted"] then observed else program)
      {size,applicationName := "Field Notes"}
