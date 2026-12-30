# Protecting a button

Some clicks must not happen by accident: a payment, a deletion, a permission. A **protected** button refuses a click that comes
too fast, and one that is made while something in the same window lies over the button. This page says how to protect a button,
what it then does, and why it can refuse a click. What is proved, and the exact rules, are in
[publications.md](publications.md#covers-and-long-presses).

## How to protect a button

**1. Use an alert.** The default button of `Alert` and `ConfirmationDialog` is always protected, on every system. There is
nothing to set. The [gallery](gallery/README.md#dialog) shows one.

**2. Put the same button into any view.** `Alert.primary` makes it:

<!-- code: Tests/Docs/Protected.lean#place -->
```lean
/-- A protected button in the middle of an ordinary view. -/
def order : View Msg := VStack (spacing := 12) do
  Text "One year, 50 €"
  HStack (spacing := 12) do
    Button "Cancel" .cancel
    ViewM.emit (Alert.primary {title := "Pay 50 €", message := .pay})
```

It works because its identity has a reserved mark (`NodeId.secureDefault`). The host cannot switch this off.

**3. Name the button in the settings of the host**, `routing.secure`. This is for a button with a look of its own. Give it an
identity with `.id "pay"`, and name that:

<!-- code: Tests/Docs/Protected.lean#name -->
```lean
/-- The button that the view made with `Button "Pay 50 €" .pay |>.id "pay"`. -/
def isPay (id : NodeId) : Bool :=
  id.kind == .button && id.path.reversed.head? == some (.key (.string "pay"))

/-- The settings of the host with this button protected. -/
def host {lim : Limits} : Host.Config Msg lim := {routing.secure := isPay}
```

These settings are the field `host` in the configuration of the backend, which `Driver.Wayland.run`, `Driver.Win.run` and
`Driver.Mac.run` take, and an [embedded session](embedding.md#protected-buttons).
**`App.run`, `Driver.run` and the restricted launches have no such field.** With them use 1 or 2. A name that fits no button
protects nothing, and nobody reports it, so test it. Do not name a view with buttons in it: they can then not be pressed at all.

## What it then does

* **The pointer has to rest on the button first**, for `Limits.secureDelay`, half a second by default. An earlier press does nothing,
  however long it is held. The user presses again.
* **The press has to be shorter than `Limits.secureHold`**, 10 seconds by default.
* **The click sends the message that the button had at the press**, also if the program has given it another one since.
* **The keyboard and a screen reader cannot press it.** Offer these users another way to do the same, for example a second step
  with ordinary buttons. A shortcut of your own with the same message goes around the protection.

## Why it refuses a click

| What happens | What to do |
|---|---|
| The pointer came to the button less than half a second ago, or the button did not exist or was covered until then | Nothing. The next press after the rest counts |
| The press lasts 10 seconds or longer | Nothing |
| **A text in the button changes** during the press, or its name for screen readers | Put a countdown or a clock beside the button, not inside it |
| **Something lies over a part of the button**: a badge, a tooltip, a sticky header, an invisible container that is painted later | Keep other views away from it, also those that show nothing |
| **The button or a view around it is translucent** (`.opacity` below 1) | Make it opaque. Otherwise it can never be pressed |
| **The button, or a view around or over it, is just entering or leaving** | Nothing. The full rest begins when the transition is over |
| **There is no room around it**: ink of a text beside it reaches into it | Leave 8 pixels, the usual spacing. Borders and focus rings of the stock widgets do no harm |
| **A part of the button is cut off**: it is half scrolled out, clipped, or the window is too small | Scroll it in or make the window larger. Then the full rest begins. A button that is larger than its window or its `ScrollView` can never be pressed |
| The scale of the window changes, or the button gets another identity | Nothing. The rest begins anew |

A refused click sends nothing, and the program is not told why.

## What it does not do

* **It does not see windows of other programs** that lie over yours.
* **It counts from the moment when the program hands over the picture.** No display says when the user sees it. On a slow display the
  user may have seen the button for less than half a second.
* **It does not check that the label fits into the button.** In a button that is too small, the text wraps and leaves it at the bottom,
  where the window or a clip can cut it. Such a button can be pressed although a part of its text cannot be read. Give it enough
  room, also for large text.
* **An `Alert` does not scroll.** In a window that is too low for it, its main button is cut off and cannot be pressed until the window is
  larger.
* **Pictures, colours and what a `Canvas` draws are not compared**, nor is a text beside the button. If one of these changes what the
  button means, give the button a new identity.
* **A gesture (`onGesture`) or a drag on the button** sends what the view says at the end, not at the press. Use the button's own
  action.
* **In an embedded session** the host has to bring the time. See [embedding.md](embedding.md#protected-buttons).
