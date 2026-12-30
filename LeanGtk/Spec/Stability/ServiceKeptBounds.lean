import LeanGtk.Backend.AtSpi.Bridge
import LeanGtk.Backend.DBus.PumpHistory
import LeanGtk.Backend.Portal.Appearance

/-! # What the connections to other programs keep (Plan.md §4.1 S-6, S-7, review/PLAN.md §7b)

A program has at most one connection each for accessibility, for the dialogs and notifications of the desktop portal,
for the settings of the portal, and for an input method. Each is one `DBus.Pump` with a service that says what to
send. The first statement is about the connection, for every service. The others are about the tables of a
service. -/

namespace LeanGtk.Spec
open DBus

/-- PRIMARY SPEC
S-6, S-7. What a connection to a message bus keeps, whatever arrives and whatever its service asks for, from the first
byte to the end. The buffer of received bytes, the batch that is being written and the bytes that were read during
that write have at most `displayReply` bytes each. At most `eventQueue` calls wait for an answer. At most `eventQueue`
requests to the bus itself are open. The rules for signals, active or requested, are at most `eventQueue`, with
`displayReply` bytes of paths together. The exported methods are one table with at most `nodes` methods and at most
`displayReply` bytes of paths, names and signatures. -/
def bus_connection_bounded : Prop :=
  ∀ {σ α μ : Type} {lim : Limits} (cfg : Pump.Config σ α μ) (uid : UInt32) (s : Pump.State σ α μ lim),
    Pump.History.Reachable cfg uid s →
    (∀ wire, s.SessionIs wire →
      wire.inputBytes ≤ lim.displayReply ∧ wire.outstanding ≤ lim.eventQueue ∧
      wire.counts.1 ≤ lim.eventQueue ∧ wire.counts.2.1 ≤ lim.eventQueue ∧ wire.counts.2.2 ≤ lim.displayReply ∧
      wire.exports.Small lim) ∧
    ∀ bytes offset staged ending, s.Storage bytes offset staged ending →
      bytes.size ≤ lim.displayReply ∧ staged.size ≤ lim.displayReply

/-- PRIMARY SPEC
S-6, S-7. The accessibility service keeps one table, that of the last presentation that it published. In every state
of every connection it has at most `nodes` objects, all windows and the application included, at most `nodes`
remembered identities, at most 2 · `nodes` links to children, and texts of at most `displayReply` bytes beside
the name of the application, which has at most `paragraphBytes`. -/
def accessibility_table_bounded : Prop :=
  ∀ {σ μ : Type} (cfg : AtSpi.Bridge.Config) (uid : UInt32)
    (s : Pump.State AtSpi.Bridge.State (Windows.State σ μ .default) (Driver.Notice μ) .default),
    Pump.History.Reachable (AtSpi.Bridge.pump cfg) uid s →
    ∀ table, s.model.snapshot = some table → table.Small .default

/-- PRIMARY SPEC
S-6, S-7. The connection to the settings of the portal keeps the changes that come before the answer to its first
question. In every state they are at most `eventQueue`, with `displayReply` bytes on the wire together. -/
def portal_settings_bounded : Prop :=
  ∀ {lim : Limits} (address : Address) (xsettings : X11.XSettings.Preferences) (defaults : LeanGtk.Appearance)
    (uid : UInt32) (s : Pump.State Portal.Appearance.State X11.XSettings.Preferences LeanGtk.Appearance lim),
    Pump.History.Reachable (Portal.Appearance.config lim address xsettings defaults) uid s →
    s.model.waiting.1 ≤ lim.eventQueue ∧ s.model.waiting.2 ≤ lim.displayReply

end LeanGtk.Spec
