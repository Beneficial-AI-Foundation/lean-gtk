import LeanGtk.Backend.DBus.Session

/-! # Desktop settings portal (Plan.md §4.9, §4.10)

[Settings](https://flatpak.github.io/xdg-desktop-portal/docs/doc-org.freedesktop.portal.Settings.html).
Resolve org.freedesktop.portal.Desktop and install the match before ReadAll.
Supply events from that authenticated session, which checks destination,
framing, budgets, types and dictionary uniqueness. Discard the snapshot
and subscribe again on reconnection or a change of owner.
-/

namespace LeanGtk.Portal.Settings
open DBus DBus.Wire

private def path := "/org/freedesktop/portal/desktop"
private def iface := "org.freedesktop.portal.Settings"
private def appearance := "org.freedesktop.appearance"
private def desktop := "org.gnome.desktop.interface"
private def accessibility := "org.gnome.desktop.a11y.interface"

private def checkOwner (owner : String) : Result Unit := do
  if !validUniqueName owner then throw (.invalidArgument "resolve the settings portal first")

/-- Request the standard appearance group and optional GNOME extensions. -/
def readAll (owner : String) : Result Client.Call := do
  checkOwner owner
  let names := [appearance,desktop,accessibility]
  return {destination := owner,path := path,interface := some iface,member := "ReadAll",
          signature := "as",body := [.array (names.map fun s => .atom (.string s))]}

/-- Pin the notification source to the resolved unique bus name. -/
def rule (owner : String) : Result Session.Rule := do
  checkOwner owner
  return ⟨owner,iface,"SettingChanged",some path,"ssv"⟩

/-- Missing and unknown preferences leave the application default in effect. -/
structure Preferences where
  dark : Option Bool := none
  highContrast : Option Bool := none
  reduceMotion : Option Bool := none
  textScale : Option Rat := none
  deriving DecidableEq, Repr

/-- Preserve fallback settings even when the standard keys override them. -/
structure Snapshot where
  private mk ::
  owner : String
  private standard : Preferences := {}
  private gnome : Preferences := {}

/-- Standard preferences take precedence independently of dictionary order. -/
def Snapshot.preferences (s : Snapshot) : Preferences :=
  {dark := s.standard.dark <|> s.gnome.dark
   highContrast := s.standard.highContrast <|> s.gnome.highContrast
   reduceMotion := s.standard.reduceMotion <|> s.gnome.reduceMotion
   textScale := s.gnome.textScale}

private def invalid : Error := .protocol "Settings" "unexpected setting type or value"

@[noinline] private def implicitBit : Nat := 2^52

-- GNOME's text-scaling-factor schema permits [0.5,3]. Check the positive
-- binary64 encoding before extracting its exact significand and exponent.
private def scale (bits : UInt64) : Result Rat := do
  if bits < 0x3fe0000000000000 || bits > 0x4008000000000000 then throw invalid
  let unit := implicitBit
  return ((unit + bits.toNat % unit : Nat) : Rat) / ((2^(1075 - bits.toNat / unit) : Nat) : Rat)

private def applySetting (s : Snapshot) (group key : String) (v : Value) : Result Snapshot := do
  if group == appearance && ["color-scheme","contrast","reduced-motion"].contains key then
    let .variant "u" (.atom (.uint32 n)) := v | throw invalid
    let pref := if n == 1 then some true else none
    let p := s.standard
    let standard := match key with
      | "color-scheme" => {p with dark := if n == 2 then some false else pref}
      | "contrast" => {p with highContrast := pref}
      | _ => {p with reduceMotion := pref}
    return {s with standard}
  let p := s.gnome
  if group == accessibility && key == "high-contrast" then
    let .variant "b" (.atom (.boolean b)) := v | throw invalid
    return {s with gnome := {p with highContrast := some b}}
  if group != desktop then return s
  match key with
  | "color-scheme" =>
    let .variant "s" (.atom (.string name)) := v | throw invalid
    let dark := match name with
      | "prefer-dark" => some true
      | "prefer-light" => some false
      | _ => none
    return {s with gnome := {p with dark}}
  | "enable-animations" =>
    let .variant "b" (.atom (.boolean b)) := v | throw invalid
    return {s with gnome := {p with reduceMotion := some (!b)}}
  | "text-scaling-factor" =>
    let .variant "d" (.atom (.double bits)) := v | throw invalid
    return {s with gnome := {p with textScale := some (← scale bits)}}
  | _ => return s

/-- Project a complete, matched ReadAll return atomically. -/
def ofReply (owner : String) (serial : UInt32) (event : Session.Event) : Result Snapshot := do
  checkOwner owner
  let .returned id m := event | throw invalid
  let some (.atom (.uint32 reply)) := Message.lookup m.fields 5 | throw invalid
  if serial == 0 || id != serial || reply != serial || m.kind != 2 ||
      Export.text m 7 != some owner || Export.text m 8 != some "a{sa{sv}}" then throw invalid
  let [.dict groups] := m.body | throw invalid
  let mut s : Snapshot := {owner}
  for (name,values) in groups do
    let .string group := name | throw invalid
    let .dict entries := values | throw invalid
    for (k,v) in entries do
      let .string key := k | throw invalid
      s ← applySetting s group key v
  return s

/-- Update one key from a checked signal. Unknown extensions are ignored. -/
def Snapshot.update (s : Snapshot) (event : Session.Event) : Result Snapshot := do
  let .signal sender m := event | throw invalid
  if !(← rule s.owner).accepts sender m then throw invalid
  let [.atom (.string group),.atom (.string key),v] := m.body | throw invalid
  applySetting s group key v

end LeanGtk.Portal.Settings
