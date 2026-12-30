import LeanGtk.App.Host
import LeanGtk.Widgets.Alert

/-! # Examples of the guide to protected buttons (Plan.md §4.6 H-8, §9)

`docs/protected-buttons.md` prints the parts between the marks. Suite `docs.gallery` compares the two. -/

namespace Tests.Docs.Protected
open LeanGtk

/-- What the program of the guide can hear. -/
inductive Msg where
  | pay
  | cancel

-- doc: place
/-- A protected button in the middle of an ordinary view. -/
def order : View Msg := VStack (spacing := 12) do
  Text "One year, 50 €"
  HStack (spacing := 12) do
    Button "Cancel" .cancel
    ViewM.emit (Alert.primary {title := "Pay 50 €", message := .pay})
-- doc: end

-- doc: name
/-- The button that the view made with `Button "Pay 50 €" .pay |>.id "pay"`. -/
def isPay (id : NodeId) : Bool :=
  id.kind == .button && id.path.reversed.head? == some (.key (.string "pay"))

/-- The settings of the host with this button protected. -/
def host {lim : Limits} : Host.Config Msg lim := {routing.secure := isPay}
-- doc: end

/-- The identities of the buttons in a view that starts at the root of a window. -/
private partial def buttons (n : Node Msg) (parent : IdPath) (index : Nat) : List NodeId :=
  let path := parent.child index n.key
  let below := n.children.toList.zipIdx.flatMap fun (c,i) => buttons c path i
  if n.kind == .button then ⟨path,n.kind,n.stateTag⟩ :: below else below

#guard (buttons order.one .root 0).map (·.secureDefault) == [false,true]
#guard (buttons (Button "Pay 50 €" .pay |>.id "pay" : View Msg).one .root 0).map isPay == [true]
#guard (buttons order.one .root 0).map isPay == [false,false]

end Tests.Docs.Protected
