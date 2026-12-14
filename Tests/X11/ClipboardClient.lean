import LeanGtk.App.Program
import LeanGtk.View.Modifiers
import LeanGtk.View.Primitives

/-! # Native clipboard probe for two independent X11 clients (Plan.md §4.10 B-7)

F2 copies the next sample, F3 requests it and Escape quits. The title
advances only after exact text arrives through the application callback.
The writer checks its own confirmed ownership before signalling readiness.
-/

namespace Tests.X11.ClipboardClient
open LeanGtk

/-- Number of successful round trips and any detected corruption. -/
structure Model where
  count : Nat := 0
  failed : Bool := false

/-- A real key gesture or a checked paste. -/
inductive Msg where
  | gesture (event : Event) (act : UserActivation)
  | pasted (text : String)

/-- The second sample splits a four-byte scalar across the maximum core
ChangeProperty payload boundary (4 × (65535 − 6) bytes). -/
def sample (n : Nat) : String :=
  match n with
  | 0 => "Málaga · 東京\n🍃"
  | 1 => String.ofList (List.replicate 262115 'x') ++ "💡\n끝"
  | _ => s!"Clipboard {n} · Καλημέρα"

private def update : Msg → Model → Model × List (Cmd Msg Empty)
  | .gesture e act, s =>
    match e.raw with
    | .key k =>
      if k.logical == .function 2 then
        (s,[.clipboardWrite act (sample s.count),.clipboardRead Msg.pasted])
      else if k.logical == .function 3 then (s,[.clipboardRead Msg.pasted])
      else if k.logical == .escape then (s,[.quit])
      else (s,[])
    | _ => (s,[])
  | .pasted text, s =>
    if text == sample s.count then ({s with count := s.count + 1},[])
    else ({s with failed := true},[])

/-- Each process uses its own name to expose progress to the test controller. -/
def program (name : String) : Program Model Msg Empty Unit where
  init := ({},[])
  scene s := Window (name ++ "-" ++ if s.failed then "failed" else toString s.count)
    (Spacer |>.background (Rgba.ofRgb 27 85 112))
  update := update
  subscriptions _ := [.activated Msg.gesture]

end Tests.X11.ClipboardClient
