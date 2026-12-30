import LeanGtk.Event.Grab

/-! # Two-phase routing and implicit pointer grabs (Plan.md §4.6 H-2, H-4) -/

namespace LeanGtk.Spec

open EventDispatch

/-- PRIMARY SPEC
Capture visits root to target, bubble visits target to root. The executed
prefix includes the first consumer and stops there. Each registered handler
runs at most once and there are at most twice the depth many calls. Repeated
registrations in a malformed path fail closed (H-2). -/
def dispatch_route : Prop :=
  ∀ (μ : Type) (lim : Limits) (t : HitTarget μ lim) (s : Signal) (h : Handler μ lim),
    let calls := EventDispatch.run t s h
    let slots := t.path.map (Slot.mk .capture) ++ t.path.reverse.map (Slot.mk .bubble)
    ((t.path.map LaidOut.id).Nodup → Runs (h t.id s) slots calls) ∧
    (¬soundPath t → calls = []) ∧
    ((calls.map Call.slot).map Slot.key).Nodup ∧ calls.length ≤ 2 * t.path.length

/-- PRIMARY SPEC
Across any sequence of pointer batches, including validator repairs, the grab
state carries exactly the outstanding lifetime and button. Shutdown discharges
that obligation. A synthetic matching release cancels without activation (H-4). -/
def dispatch_grab : Prop :=
  ∀ (μ : Type) (lim : Limits) (ctx : Grab.Context μ lim) (s : Grab.State μ lim)
    (now : Nat) (es : List Event),
    let b := Grab.run ctx s now es
    Grab.Paired (Grab.token s) b.deliveries (Grab.token b.state) ∧
    Grab.Paired (Grab.token s) b.close.deliveries none ∧ b.close.state = none ∧
    ∀ (held : Grab.Held μ lim) p mods stamp,
      let out := Grab.step ctx (some held) now ⟨.pointer ⟨.up held.button,p,mods,stamp⟩,true⟩
      out.state = none ∧ ∃ r, r.owner = held.recipient.owner ∧
        out.deliveries = [Grab.Delivery.mk r (.cancel held.button)]

/-- PRIMARY SPEC
For every down anywhere in a completed trace, all prior presses are settled.
Every observation until the terminal stays on the owner. Exactly one matching
up or cancel settles this press before a new down is possible (H-4). -/
def dispatch_pairing : Prop :=
  ∀ (μ : Type) (lim : Limits) (initial : Option Grab.Token)
    (pre rest : List (Grab.Delivery μ lim)) (r : Grab.Recipient μ lim) b p,
    Grab.Paired initial (pre ++ ⟨r,.down b p⟩ :: rest) none →
    Grab.Paired initial pre none ∧
    ∃ (during : List (Grab.Delivery μ lim)) (last : Grab.Delivery μ lim) (after : List (Grab.Delivery μ lim)), rest = during ++ last :: after ∧
      (∀ d ∈ during, Grab.observation d.signal ∧ d.recipient.owner = r.owner) ∧
      Grab.Terminal ⟨r.owner,b⟩ last ∧ Grab.Paired none after none

/-- PRIMARY SPEC
Removal, replacement at the same identity, hiding, disabling and total clipping
cancel the grab through its last valid route, even without new input (H-4). -/
def dispatch_repair : Prop :=
  ∀ (μ : Type) (lim : Limits) (ctx : Grab.Context μ lim) (held : Grab.Held μ lim),
    let r := held.recipient
    (Lifecycle.owner? ctx.session r.target.id ≠ some r.owner ∨
      ∀ n ∈ HitTarget.frontToBack ctx.root, n.id = r.target.id →
        ¬n.Eligible ctx.accept ⟨n.node.visibleFrame.x0,n.node.visibleFrame.y0⟩) →
    (Grab.repair ctx (some held)).state = none ∧
    (Grab.repair ctx (some held)).deliveries = [⟨r,.cancel held.button⟩]

/-- PRIMARY SPEC
A genuine down on an eligible live target opens the obligation. Motion follows
the refreshed owner anywhere, even outside the window. A matching physical
release reaches the same lifetime and clears the grab. If the stamps say that a protected view was held for
`Limits.secureHold` or longer, it reaches it as a cancellation (`Grab.Recipient.overheld`, H-4, H-8). -/
def dispatch_pointer : Prop :=
  ∀ (μ : Type) (lim : Limits) (ctx : Grab.Context μ lim) (now : Nat) (p : Point)
      (mods : Modifiers) (stamp : Option UInt32) (q : Grab.Recipient μ lim),
    (∀ b, Grab.pick ctx p = some q →
      let sample := PointerEvent.mk (.down b) p mods stamp
      let out := Grab.step ctx none now ⟨.pointer sample,false⟩
      Grab.token out.state = some ⟨q.owner,b⟩ ∧ out.deliveries = [⟨q,.down b sample⟩]) ∧
    ∀ h : Grab.Held μ lim, Grab.refresh ctx h.recipient = some q →
      let move := Event.mk (.pointer ⟨.move,p,mods,stamp⟩) false
      let moving := Grab.step ctx (some h) now move
      let sample := PointerEvent.mk (.up h.button) p mods stamp
      let released := Grab.step ctx (some h) now ⟨.pointer sample,false⟩
      q.owner = h.recipient.owner ∧ Grab.token moving.state = Grab.token (some h) ∧
      moving.deliveries = [⟨q,.input move⟩] ∧ released.state = none ∧
      if q.overheld sample then released.deliveries = [⟨q,.cancel h.button⟩]
      else ∃ tap, released.deliveries = [⟨q,.up h.button sample tap⟩]

/-- SECONDARY SPEC
When a press counts as a tap. A control is a node of the kind button: buttons,
switches, checkboxes, segments, steppers, links and the rows of lists and menus.
A genuine release of the primary button is a tap on a control exactly if the
frontmost target at the release is the lifetime that was pressed, however long the
press was and wherever the pointer went in between. Only a protected control has a longest time, here by the
stamps of the display (`Grab.Recipient.overheld`). On any other view a tap needs
the same, and also satisfies the configured movement and time limits.
Paired device timestamps measure elapsed milliseconds with wraparound.
Without paired readings, host time bounds the duration (H-6). -/
def dispatch_tap_bounds : Prop :=
  ∀ (μ : Type) (lim : Limits) (ctx : Grab.Context μ lim) (h : Grab.Held μ lim)
      (now : Nat) (p : Point) (mods : Modifiers) (stamp : Option UInt32)
      (q : Grab.Recipient μ lim),
    let sample := PointerEvent.mk (.up h.button) p mods stamp
    let out := (Grab.step ctx (some h) now ⟨.pointer sample,false⟩).deliveries
    let over := (Grab.pick ctx p).map Grab.Recipient.owner = some h.recipient.owner
    (Grab.refresh ctx h.recipient = some q → q.target.node.source.kind = .button →
      h.button = ctx.primary → q.overheld sample = false → ∃ tap, out = [⟨q,.up h.button sample tap⟩] ∧ (tap = true ↔ over)) ∧
    (out = [⟨q,.up h.button sample true⟩] → h.button = ctx.primary ∧ over ∧
      (q.target.node.source.kind ≠ .button → ∃ stroke first, h.gesture = .held stroke first ∧
        stroke.peak ≤ ctx.slop ^ 2 ∧ Gesture.Press.distSq stroke.start.pos p ≤ ctx.slop ^ 2 ∧
        match h.downTimeMs, stamp with
        | some start, some stop => (stop - start).toNat * 1000000 ≤ ctx.tapLimit
        | _, _ => now ≤ stroke.start.time + ctx.tapLimit))

end LeanGtk.Spec
