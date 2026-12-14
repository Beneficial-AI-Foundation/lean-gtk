import LeanGtk.Backend.Wayland.Registry

/-! # Wayland ID and binding guarantees (Plan.md §4.10 B-4) -/

namespace LeanGtk.Spec
open Wayland.Registry Wayland.Wire

/-- PRIMARY SPEC
B-4. Client and server creation occupy fresh slots in disjoint ID ranges,
preserving every other slot. Live handles sharing a wire ID agree on the
interface and generation. -/
def wayland_registry_ids : Prop :=
  ∀ (lim : Limits) (s : State lim) (iface : String) (h : Handle iface),
    (∀ v origin t, s.allocate iface v origin = .ok (t,h) → Allocated s t h v) ∧
    (∀ id v t, s.server id iface v = .ok (t,h) →
      0xff000000 ≤ id ∧ h.id = id ∧ s.lookup id = none ∧
      (∃ x, t.resolve h = some x ∧ x.version = v) ∧
      ∀ other, other ≠ id → t.lookup other = s.lookup other) ∧
    (∀ (other : String) (k : Handle other) x y, s.resolve h = some x →
      s.resolve k = some y → h.id = k.id →
      x = y ∧ iface = other ∧ h.generation = k.generation)

/-- PRIMARY SPEC
B-4. Retiring a client handle makes it unusable while its slot stays
occupied. Acknowledgement releases only the specified retired client
slot. No live, unknown or server ID can be acknowledged. -/
def wayland_registry_retirement : Prop :=
  ∀ (lim : Limits) (s t : State lim),
    (∀ (iface : String) (h : Handle iface), h.id.toNat < 0xff000000 → s.retire h = .ok t →
      t.resolve h = none ∧ ∃ x, t.lookup h.id = some x ∧ x.retired = true) ∧
    (∀ id, s.deleteId id = .ok t →
      3 ≤ id.toNat ∧ id.toNat < 0xff000000 ∧ t.lookup id = none ∧
      (∃ x, s.lookup id = some x ∧ x.retired = true) ∧
      ∀ other, other ≠ id → t.lookup other = s.lookup other)

/-- PRIMARY SPEC
B-4. Every successful bind uses a current announcement and a fresh ID.
Its wire request specifies the matching interface and the highest shared
version above or equal to the required minimum. -/
def wayland_registry_bind : Prop :=
  ∀ (lim : Limits) (s t : State lim) (iface : String) (g : Global) lo hi (h : Handle iface) b,
    s.bindGlobal g iface lo hi = .ok (t,h,b) →
    s.global? g.name = some g ∧ g.iface = iface ∧ lo ≠ 0 ∧ lo ≤ min g.version hi ∧
    Allocated s t h (min g.version hi) ∧
    Arguments.decode lim s.endian ⟨registry.id,0,[.uint,.dynamicId]⟩ b =
      .ok [.uint g.name,.dynamicId iface (min g.version hi) h.id]

end LeanGtk.Spec
