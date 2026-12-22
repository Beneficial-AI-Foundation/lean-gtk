import LeanGtk.Backend.X11.Ids

/-! # Client resource management (Plan.md §3.4, §4.10 B-4/B-5) -/

namespace LeanGtk.Spec

open LeanGtk.X11.Ids

/-- PRIMARY SPEC
New handles receive a fresh, in-range number and a new generation. All local
dependencies are live and remain reserved through this request (B-4, B-5). -/
def x11_ids_create : Prop :=
  ∀ (lim : Limits) (s t : State lim) (serial : Nat) (kind : Kind) (refs : List Handle)
      (parent : Option Handle) (h : Handle),
    s.create serial kind refs parent = .ok (t,h) →
    s.last < serial ∧ t.last = serial ∧ h.kind = kind ∧ h.birth = serial ∧
    s.grant.accepts h.id ∧ h.id ∉ s.rows.map Entry.id ∧ t.Live h ∧ t.Held h.id serial ∧
    ∀ x ∈ parent.toList ++ refs, s.Live x ∧ s.grant.accepts x.id ∧ t.Held x.id serial

/-- PRIMARY SPEC
IDs across all resource classes are distinct. The grant and queue limit
cover both live and quarantined rows. An accepted resource reference is
live, inside the grant and held through that request's serial (B-4, B-5). -/
def x11_ids_live : Prop :=
  ∀ (lim : Limits) (s : State lim),
    (s.rows.map Entry.id).Nodup ∧ s.rows.length ≤ lim.eventQueue ∧
    (∀ r ∈ s.rows, s.grant.accepts r.id) ∧
    ∀ (t : State lim) (serial : Nat) (refs : List Handle), s.use serial refs = .ok t →
      ∀ h ∈ refs, s.Live h ∧ s.grant.accepts h.id ∧ t.Held h.id serial

/-- PRIMARY SPEC
A destroy requires a live handle and immediately revokes it and live
descendants. Their numbers remain reserved through destruction (B-4, B-5). -/
def x11_ids_destroy : Prop :=
  ∀ (lim : Limits) (s t : State lim) (serial : Nat) (h : Handle),
    s.destroy serial h = .ok t →
    s.last < serial ∧ t.last = serial ∧ s.Live h ∧ s.grant.accepts h.id ∧
    t.Dead h ∧ t.Held h.id serial ∧
    ∀ r ∈ s.rows, r.retired = none → h ∈ r.ancestors →
      t.Dead r.handle ∧ t.Held r.id serial

/-- PRIMARY SPEC
After arbitrary intervening operations a number reserved through an
unacknowledged request is still unavailable to any resource class (B-4). -/
def x11_ids_held : Prop :=
  ∀ (lim : Limits) (s t u : State lim) (id : UInt32) (n serial : Nat) (kind : Kind)
      (refs : List Handle) (parent : Option Handle) (h : Handle),
    s.Held id n → s.Trace t → t.acknowledged < n →
    t.create serial kind refs parent = .ok (u,h) → h.id ≠ id

/-- PRIMARY SPEC
A destroyed generation fails every later use guard, even if its numeric
identifier has been allocated again (B-5). -/
def x11_ids_revoked : Prop :=
  ∀ (lim : Limits) (s t u : State lim) (serial : Nat) (h : Handle),
    s.destroy serial h = .ok t → t.Trace u →
    ¬u.Live h ∧ ∀ v n refs, h ∈ refs → u.use n refs ≠ .ok v

/-- PRIMARY SPEC
The inclusive watermark releases exactly the acknowledged destroys.
Window events match only live windows born by the event serial (B-4, B-5). -/
def x11_ids_ack : Prop :=
  ∀ (lim : Limits) (s : State lim) (serial : Nat),
    let t := s.acknowledge serial
    t.acknowledged = max serial s.acknowledged ∧
    (∀ r, r ∈ t.rows ↔ r ∈ s.rows ∧ ∀ d, r.retired = some d → t.acknowledged < d) ∧
    ∀ id h, s.window? id serial = some h →
      s.Live h ∧ h.id = id ∧ h.kind = .window ∧ h.birth ≤ serial

end LeanGtk.Spec
