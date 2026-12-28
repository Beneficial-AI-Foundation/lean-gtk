import LeanGtk.Proofs.Correctness.WaylandSelection
import LeanGtk.Spec.Correctness.WaylandDataDevice

/-! # Proofs of `LeanGtk.Spec.Correctness.WaylandDataDevice` (Plan.md §4.10 B-4, B-6)

`Session.run_course` in `Backend/Wayland/Session.lean` gives the history of the clipboard. `Held` says
which objects live after it.
-/

namespace LeanGtk.Proofs
open Wayland Wayland.DataDevice
open Wayland.Registry (Handle)
open Wayland.Registry.State (Spares)

variable {lim : Limits}

/-! ## The table of objects -/

private def Live {n : String} (r : Registry.State lim) (h : Handle n) : Prop := (r.resolve h).isSome

private theorem live_iff {n : String} {r : Registry.State lim} {h : Handle n} : Live r h ↔
    h.id ≠ 0 ∧ ∃ x, r.lookup h.id = some x ∧ x.iface = n ∧ x.generation = h.generation ∧
      x.retired = false := by
  unfold Live Registry.State.resolve
  split
  · simp_all
  · split <;> simp_all

-- The two handles name the same object.
private def Is {n m : String} (h : Handle n) (k : Handle m) : Prop :=
  n = m ∧ k.id = h.id ∧ k.generation = h.generation

private theorem is_iff {n : String} {h k : Handle n} : Is h k ↔ h = k := by
  constructor
  · rintro ⟨_,a,b⟩; cases h; cases k; simp_all
  · rintro rfl; exact ⟨rfl,rfl,rfl⟩

private theorem is_not {n m : String} {h : Handle n} {k : Handle m} (ne : n ≠ m) : ¬ Is h k :=
  fun x => ne x.1

-- A number that was free has a new object now.
private def Adds {n : String} (r t : Registry.State lim) (h : Handle n) : Prop :=
  ∀ (m : String) (k : Handle m), Live t k ↔ Is h k ∨ Live r k

private def Drops {n : String} (r t : Registry.State lim) (h : Handle n) : Prop :=
  ∀ (m : String) (k : Handle m), Live t k ↔ ¬ Is h k ∧ Live r k

private theorem adds {n : String} {r t : Registry.State lim} {h : Handle n} {v : UInt32}
    (free : r.lookup h.id = none) (new : ∃ x, t.resolve h = some x ∧ x.version = v)
    (rest : ∀ id, id ≠ h.id → t.lookup id = r.lookup id) : Adds r t h := by
  intro m k
  obtain ⟨x,found,_⟩ := new
  obtain ⟨lx,nz,name,g,up⟩ := Registry.State.resolved found
  rw [live_iff,live_iff]
  by_cases eq : k.id = h.id
  · rw [eq,lx,free]
    constructor
    · rintro ⟨_,_,⟨⟩,a,b,_⟩
      exact .inl ⟨name.symm.trans a,eq,b.symm.trans g⟩
    · rintro (⟨a,_,b⟩ | ⟨_,_,no,_⟩)
      · exact ⟨nz,x,rfl,name.trans a,g.trans b.symm,up⟩
      · cases no
  · rw [rest _ eq]
    simp [Is,eq]

private theorem allocate_adds {n : String} {r t : Registry.State lim} {h : Handle n} {v : UInt32}
    {o : Option Registry.Global} (ok : r.allocate n v o = .ok (t,h)) : Adds r t h := by
  obtain ⟨_,_,free,new,rest⟩ := Registry.State.allocated ok
  exact adds free new rest

private theorem child_adds {n p : String} {r t : Registry.State lim} {h : Handle n} {v : UInt32}
    {parent : Handle p} (ok : r.child parent n v = .ok (t,h)) : Adds r t h := by
  unfold Registry.State.child at ok
  split at ok <;> try contradiction
  exact allocate_adds ok

private theorem bind_adds {n : String} {r t : Registry.State lim} {h : Handle n} {lo hi : UInt32}
    {g : Registry.Global} {b : ByteArray} (ok : r.bindGlobal g n lo hi = .ok (t,h,b)) :
    Adds r t h := by
  obtain ⟨_,_,_,_,⟨_,_,free,new,rest⟩,_⟩ := Registry.State.bound_global ok
  exact adds free new rest

private theorem server_adds {n : String} {r t : Registry.State lim} {h : Handle n} {id v : UInt32}
    (ok : r.server id n v = .ok (t,h)) : Adds r t h := by
  obtain ⟨_,same,free,new,rest⟩ := Registry.State.server_allocated ok
  subst same
  exact adds free new rest

private theorem lookup_insert (table : Std.TreeMap UInt32 Registry.Entry) (a b : UInt32)
    (x : Registry.Entry) : (table.insert a x)[b]? = if b = a then some x else table[b]? := by
  rw [Std.TreeMap.getElem?_insert]
  simp only [Std.LawfulEqCmp.compare_eq_iff_eq]
  split <;> split <;> simp_all

private theorem lookup_erase (table : Std.TreeMap UInt32 Registry.Entry) (a b : UInt32) :
    (table.erase a)[b]? = if b = a then none else table[b]? := by
  rw [Std.TreeMap.getElem?_erase]
  simp only [Std.LawfulEqCmp.compare_eq_iff_eq]
  split <;> split <;> simp_all

private theorem retire_drops {n : String} {r t : Registry.State lim} {h : Handle n}
    (ok : r.retire h = .ok t) : Drops r t h := by
  unfold Registry.State.retire at ok
  split at ok <;> try contradiction
  rename_i x found
  obtain ⟨lx,_,ix,gx,_⟩ := Registry.State.resolved found
  have ⟨e,dead,all⟩ : ∃ e : Option Registry.Entry, (∀ y, e = some y → y.retired = true) ∧
      ∀ i, t.lookup i = if i = h.id then e else r.lookup i := by
    split at ok <;> try contradiction
    split at ok <;> cases ok
    · exact ⟨some {x with retired := true},by rintro _ ⟨⟩; rfl,fun i => lookup_insert _ _ _ _⟩
    · exact ⟨none,nofun,fun i => lookup_erase _ _ _⟩
  intro m k
  rw [live_iff,live_iff,all]
  by_cases eq : k.id = h.id
  · rw [eq,ite_eq_left rfl,lx]
    constructor
    · rintro ⟨_,y,hy,_,_,no⟩
      rw [dead y hy] at no
      cases no
    · rintro ⟨no,_,_,⟨⟩,a,b,_⟩
      exact absurd ⟨ix.symm.trans a,eq,b.symm.trans gx⟩ no
  · simp [Is,eq]

/-- Steps that spare an interface keep its living objects. -/
private theorem spares_live {names : List String} {r t : Registry.State lim} (ok : Spares names r t)
    {n : String} (mem : n ∈ names) (k : Handle n) : Live t k ↔ Live r k := by
  have away {m : String} (other : m ∉ names) (h : Handle m) : ¬ Is h k :=
    is_not fun eq => other (eq ▸ mem)
  induction ok with
  | refl => rfl
  | allocate _ made other ih =>
    refine Iff.trans ?_ ih
    rw [allocate_adds made _ k]
    simp [away other]
  | retire _ gone other ih =>
    refine Iff.trans ?_ ih
    rw [retire_drops gone _ k]
    simp [away other]
  | @delete t u id _ gone ih =>
    refine Iff.trans ?_ ih
    rw [live_iff,live_iff]
    obtain ⟨_,_,none_,x,lx,dead⟩ := Registry.State.deleted gone
    by_cases eq : k.id = id
    · rw [eq,none_,lx]; simp [dead]
    · rw [Registry.State.delete_other gone eq]
  | announce _ made ih =>
    refine Iff.trans ?_ ih
    simp only [Registry.State.announce,bind,Except.bind,pure,Except.pure] at made
    repeat (split at made <;> try contradiction)
    cases made; rfl
  | withdraw _ made ih =>
    refine Iff.trans ?_ ih
    simp only [Registry.State.withdraw,pure,Except.pure] at made
    split at made <;> try contradiction
    cases made; rfl

/-! ## Which objects live -/

-- Only offers come and go.
private def Quiet (r t : Registry.State lim) : Prop :=
  ∀ (n : String) (h : Handle n), n ≠ "wl_data_offer" → (Live t h ↔ Live r h)

private theorem Quiet.trans {r t u : Registry.State lim} (a : Quiet r t) (b : Quiet t u) : Quiet r u :=
  fun n h ne => (b n h ne).trans (a n h ne)

private theorem Quiet.refl (r : Registry.State lim) : Quiet r r := fun _ _ _ => Iff.rfl

-- None of the requests makes or releases a device.
private def Plain (qs : List Request) : Prop :=
  ∀ q ∈ qs, (∀ m d s, q ≠ .getDevice m d s) ∧ ∀ d, q ≠ .releaseDevice d

private theorem endOffer_quiet {r t : Registry.State lim} {o : Option Offer} {qs : List Request}
    (ok : endOffer r o = .ok (t,qs)) : Quiet r t ∧ Plain qs := by
  cases o with
  | none => cases ok; exact ⟨.refl _,by simp [Plain]⟩
  | some o =>
    simp only [endOffer,bind,Except.bind,pure,Except.pure] at ok
    split at ok <;> try contradiction
    rename_i gone
    cases ok
    refine ⟨fun n h ne => ?_,by simp [Plain]⟩
    rw [retire_drops gone _ h]
    simp [is_not ne.symm]

private theorem server_quiet {r t : Registry.State lim} {h : Handle "wl_data_offer"} {id v : UInt32}
    (ok : r.server id "wl_data_offer" v = .ok (t,h)) : Quiet r t := by
  intro n k ne
  rw [server_adds ok _ k]
  simp [is_not ne.symm]

private structure Held (c : DataDevice.State lim) (r : Registry.State lim)
    (seat : Option (Handle "wl_seat")) : Prop where
  device : ∀ h : Handle "wl_data_device", Live r h ↔ c.device.map (·.handle) = some h
  source : ∀ h : Handle "wl_data_source", Live r h ↔ c.source.map (·.handle) = some h
  manager : ∀ m, c.manager = some m → Live r m.handle
  seated : ∀ h, seat = some h → Live r h
  owner : ∀ x, c.device = some x → c.manager.isSome ∧ seat = some x.seat

private theorem Held.quiet {c d : DataDevice.State lim} {r t : Registry.State lim}
    {seat : Option (Handle "wl_seat")} (h : Held c r seat) (q : Quiet r t) (a : d.device = c.device)
    (b : d.source = c.source) (e : d.manager = c.manager) : Held d t seat := by
  refine ⟨fun x => ?_,fun x => ?_,fun m has => ?_,fun x has => ?_,fun x has => ?_⟩
  · rw [q _ x (by decide),a]; exact h.device x
  · rw [q _ x (by decide),b]; exact h.source x
  · exact (q _ _ (by decide)).mpr (h.manager m (e ▸ has))
  · exact (q _ _ (by decide)).mpr (h.seated x has)
  · rw [e]; exact h.owner x (a ▸ has)

private theorem name_same {s t : DataDevice.State lim} {id : UInt32} {o : Option Offer}
    (ok : s.name id = .ok (t,o)) :
    t.device = s.device ∧ t.source = s.source ∧ t.manager = s.manager := by
  unfold DataDevice.State.name at ok
  repeat' split at ok
  all_goals first | contradiction | (cases ok; exact ⟨rfl,rfl,rfl⟩)

-- What a step does to the objects, seen from the step before.
private structure Fair (c : DataDevice.State lim) (r : Registry.State lim)
    (seat : Option (Handle "wl_seat")) (o : Step lim) : Prop where
  held : Held o.state o.registry seat
  asks : ∀ m d s, .getDevice m d s ∈ o.requests → Live r m ∧ Live r s
  ends : ∀ d, .releaseDevice d ∈ o.requests → ∃ x, c.device = some x ∧ x.handle = d
  kept : ∀ x, o.state.device = some x →
    c.device = some x ∨ ∃ m, .getDevice m x.handle x.seat ∈ o.requests

private theorem Fair.plain {c : DataDevice.State lim} {r : Registry.State lim}
    {seat : Option (Handle "wl_seat")} {o : Step lim} (h : Held o.state o.registry seat)
    (p : Plain o.requests) (a : ∀ x, o.state.device = some x → c.device = some x) : Fair c r seat o :=
  ⟨h,fun m d s mem => absurd rfl ((p _ mem).1 m d s),fun d mem => absurd rfl ((p _ mem).2 d),
    fun x has => .inl (a x has)⟩

private theorem onDevice_fair {c : DataDevice.State lim} {r : Registry.State lim}
    {seat : Option (Handle "wl_seat")} (held : Held c r seat) {x : Registry.Entry} {f : Wire.Frame}
    {o : Step lim} (ok : c.onDevice r x f = .ok o) : Fair c r seat o := by
  suffices h : Quiet r o.registry ∧ Plain o.requests ∧ o.state.device = c.device ∧
      o.state.source = c.source ∧ o.state.manager = c.manager from
    .plain (held.quiet h.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2) h.2.1 fun _ => h.2.2.1 ▸ id
  have nothing : Plain [] := by simp [Plain]
  simp only [DataDevice.State.onDevice,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | (cases ok; exact ⟨.refl _,nothing,rfl,rfl,rfl⟩)
    | (cases ok
       have e := endOffer_quiet ‹endOffer _ _ = _›
       first
         | exact ⟨(server_quiet ‹_›).trans e.1,e.2,rfl,rfl,rfl⟩
         | exact ⟨e.1.trans (server_quiet ‹_›),e.2,rfl,rfl,rfl⟩
         | (have n := name_same ‹DataDevice.State.name _ _ = _›; exact ⟨e.1,e.2,n⟩)
         | exact ⟨e.1,e.2,rfl,rfl,rfl⟩)

private theorem endSource_ok {r t : Registry.State lim} {x : Option (Source lim)} {qs : List Request}
    (ok : endSource r x = .ok (t,qs)) : Plain qs ∧ ∀ {n : String} (k : Handle n),
      Live t k ↔ (∀ s, x = some s → ¬ Is s.handle k) ∧ Live r k := by
  cases x with
  | none => cases ok; exact ⟨by simp [Plain],by simp⟩
  | some x =>
    simp only [endSource,bind,Except.bind,pure,Except.pure] at ok
    split at ok <;> try contradiction
    rename_i gone
    cases ok
    refine ⟨by simp [Plain],fun k => ?_⟩
    rw [retire_drops gone _ k]
    simp

private theorem endDevice_ok {r t : Registry.State lim} {x : Option Device} {qs : List Request}
    (ok : endDevice r x = .ok (t,qs)) :
    (∀ q ∈ qs, ∃ d, x = some d ∧ q = .releaseDevice d.handle) ∧ ∀ {n : String} (k : Handle n),
      Live t k ↔ (∀ s, x = some s → ¬ Is s.handle k) ∧ Live r k := by
  cases x with
  | none => cases ok; exact ⟨by simp,by simp⟩
  | some x =>
    simp only [endDevice,bind,Except.bind,pure,Except.pure] at ok
    split at ok <;> try contradiction
    rename_i gone
    cases ok
    refine ⟨by split <;> simp,fun k => ?_⟩
    rw [retire_drops gone _ k]
    simp

private theorem onSource_fair {c : DataDevice.State lim} {r : Registry.State lim}
    {seat : Option (Handle "wl_seat")} (held : Held c r seat) {f : Wire.Frame} {o : Step lim}
    (ok : c.onSource r f = .ok o) : Fair c r seat o := by
  have same {q} : Fair c r seat {state := c,registry := r,order := q} :=
    .plain held (by simp [Plain]) fun _ => id
  simp only [DataDevice.State.onSource,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | (cases ok; exact same)
    | (cases ok
       rename_i x owner _ _ gone
       have has : c.source = some x := (Option.filter_eq_some_iff.mp owner).1
       have d := retire_drops gone
       refine .plain ⟨fun h => ?_,fun h => ?_,fun m k => ?_,fun h k => ?_,held.owner⟩
         (by simp [Plain]) fun _ => id
       · rw [d _ h,← held.device h]; simp [is_not]
       · rw [d _ h,held.source h,has,is_iff]; simp
       · exact (d _ _).mpr ⟨is_not (by decide),held.manager m k⟩
       · exact (d _ _).mpr ⟨is_not (by decide),held.seated h k⟩)

private theorem act_fair {c : DataDevice.State lim} {r : Registry.State lim}
    {seat : Option (Handle "wl_seat")} (held : Held c r seat) {x : DataDevice.Cause lim}
    {out : DataDevice.Output lim} (ok : c.act r x = .ok out)
    (there : ∀ h, x = .attach h → seat = some h) : Fair c r seat out.toStep := by
  have nothing : Plain [] := by simp [Plain]
  have same {q : Option (Order lim)} : Fair c r seat {state := c,registry := r,order := q} :=
    .plain held nothing fun _ => id
  cases x with
  | frame f =>
    simp only [DataDevice.State.act,DataDevice.State.receive,bind,Except.bind] at ok
    split at ok <;> try contradiction
    rename_i o got
    rw [(Step.write_ok ok).1]
    unfold DataDevice.State.follow at got
    repeat' split at got
    · cases got; exact same
    · contradiction
    · exact onDevice_fair held got
    · simp only [DataDevice.State.onOffer,bind,Except.bind,pure,Except.pure] at got
      repeat' split at got
      all_goals first
        | contradiction
        | (cases got; exact same)
        | (cases got
           exact .plain (held.quiet (.refl _) rfl rfl rfl) nothing fun _ => id)
    · exact onSource_fair held got
    · contradiction
  | bind =>
    simp only [DataDevice.State.act,DataDevice.State.bind,bind,Except.bind] at ok
    split at ok
    · rename_i none_ _
      split at ok <;> try contradiction
      rename_i v made
      rw [(Step.write_ok ok).1]
      have a := bind_adds made
      refine .plain ⟨fun h => ?_,fun h => ?_,fun m k => ?_,fun h k => ?_,fun x k => ?_⟩
        (by simp [Plain]) fun _ => id
      · rw [a _ h,← held.device h]; simp [is_not]
      · rw [a _ h,← held.source h]; simp [is_not]
      · cases k; exact (a _ _).mpr (.inl ⟨rfl,rfl,rfl⟩)
      · exact (a _ _).mpr (.inr (held.seated h k))
      · exact ⟨rfl,(held.owner x k).2⟩
    · rw [(Step.write_ok ok).1]; exact same
  | attach s =>
    have here := there s rfl
    simp only [DataDevice.State.act,DataDevice.State.attach,bind,Except.bind] at ok
    split at ok
    · rename_i m has none_
      split at ok <;> try contradiction
      rename_i v made
      rw [(Step.write_ok ok).1]
      have a := child_adds made
      refine ⟨⟨fun h => ?_,fun h => ?_,fun m k => ?_,fun h k => ?_,fun x k => ?_⟩,?_,?_,?_⟩
      · rw [a _ h,held.device h,none_,is_iff]; simp
      · rw [a _ h,← held.source h]; simp [is_not]
      · exact (a _ _).mpr (.inr (held.manager m k))
      · exact (a _ _).mpr (.inr (held.seated h k))
      · cases k; exact ⟨by simp [has],here⟩
      · intro m d s mem
        simp only [List.mem_singleton,Request.getDevice.injEq] at mem
        obtain ⟨rfl,_,rfl⟩ := mem
        exact ⟨held.manager _ has,held.seated _ here⟩
      · intro d mem; simp at mem
      · intro x k; cases k; exact .inr ⟨m.handle,by simp⟩
    · rw [(Step.write_ok ok).1]; exact same
  | copy p serial =>
    simp only [DataDevice.State.act,DataDevice.State.copy,bind,Except.bind] at ok
    split at ok <;> try contradiction
    rename_i m d hasM hasD
    split at ok
    · rename_i x holder
      rw [(Step.write_ok ok).1]
      have has : c.source = some x := (Option.filter_eq_some_iff.mp holder).1
      refine .plain ⟨held.device,fun h => ?_,held.manager,held.seated,held.owner⟩ nothing fun _ => id
      rw [held.source h,has]; rfl
    · split at ok <;> try contradiction
      rename_i v made
      split at ok <;> try contradiction
      rename_i w gone
      rw [(Step.write_ok ok).1]
      have a := child_adds made
      obtain ⟨plain,b⟩ := @endSource_ok lim _ _ _ _ gone
      have free : ∀ s, c.source = some s → s.handle ≠ v.2 := by
        intro s has eq
        have live : Live r v.2 := (held.source _).mpr (by simp [has,eq])
        obtain ⟨_,x,lx,_⟩ := live_iff.mp live
        unfold Registry.State.child at made
        split at made <;> try contradiction
        rw [(Registry.State.allocated made).2.2.1] at lx
        cases lx
      refine .plain ⟨fun h => ?_,fun h => ?_,fun m k => ?_,fun h k => ?_,held.owner⟩ ?_ fun _ => id
      · rw [b h,a _ h,← held.device h]; simp [is_not]
      · rw [b h,a _ h,held.source h]
        simp only [is_iff,Option.map_some,Option.some.injEq]
        constructor
        · rintro ⟨no,eq | eq⟩
          · exact eq
          · obtain ⟨s,has,eq⟩ := Option.map_eq_some_iff.mp eq
            exact absurd eq (no s has)
        · rintro rfl
          exact ⟨free,.inl rfl⟩
      · exact (b _).mpr ⟨fun _ _ => is_not (by decide),(a _ _).mpr (.inr (held.manager m k))⟩
      · exact (b _).mpr ⟨fun _ _ => is_not (by decide),(a _ _).mpr (.inr (held.seated h k))⟩
      · intro q mem
        simp only [List.cons_append,List.mem_cons,List.mem_append,List.mem_map] at mem
        rcases mem with rfl | ⟨_,_,rfl⟩ | rfl | mem
        · simp
        · simp
        · simp
        · exact plain q mem
  | read start =>
    simp only [DataDevice.State.act,DataDevice.State.read] at ok
    repeat' split at ok
    all_goals rw [(Step.write_ok ok).1]
    · exact same
    · exact same
    · exact .plain held (by simp [Plain]) fun _ => id
  | unfocus =>
    simp only [DataDevice.State.act,DataDevice.State.unfocus,bind,Except.bind] at ok
    split at ok <;> try contradiction
    rw [(Step.write_ok ok).1]
    have e := endOffer_quiet ‹_›
    exact .plain (held.quiet e.1 rfl rfl rfl) e.2 fun _ => id
  | release =>
    simp only [DataDevice.State.act,DataDevice.State.release,bind,Except.bind] at ok
    split at ok <;> try contradiction
    rename_i a h₁
    split at ok <;> try contradiction
    rename_i b h₂
    split at ok <;> try contradiction
    rename_i d h₃
    split at ok <;> try contradiction
    rename_i s h₄
    split at ok <;> try contradiction
    rename_i e h₅
    rw [(Step.write_ok ok).1]
    have q₁ := endOffer_quiet h₁
    have q₂ := endOffer_quiet h₂
    have q₃ := endOffer_quiet h₃
    have q := (q₁.1.trans q₂.1).trans q₃.1
    obtain ⟨p₄,l₄⟩ := @endSource_ok lim _ _ _ _ h₄
    obtain ⟨p₅,l₅⟩ := @endDevice_ok lim _ _ _ _ h₅
    have calm {n : String} (h : Handle n) (x : n ≠ "wl_data_offer") (y : n ≠ "wl_data_source")
        (z : n ≠ "wl_data_device") : Live r h → Live e.1 h := fun live =>
      (l₅ h).mpr ⟨fun _ _ => is_not z.symm,(l₄ h).mpr ⟨fun _ _ => is_not y.symm,(q _ h x).mpr live⟩⟩
    refine ⟨⟨fun h => ?_,fun h => ?_,fun m k => ?_,fun h k => ?_,nofun⟩,?_,?_,nofun⟩
    · rw [l₅ h,l₄ h,q _ h (by decide),held.device h]
      simp only [is_iff,Option.map_none,reduceCtorEq,iff_false]
      rintro ⟨no,_,eq⟩
      obtain ⟨x,has,eq⟩ := Option.map_eq_some_iff.mp eq
      exact no x has eq
    · rw [l₅ h,l₄ h,q _ h (by decide),held.source h]
      simp only [is_iff,Option.map_none,reduceCtorEq,iff_false]
      rintro ⟨_,no,eq⟩
      obtain ⟨x,has,eq⟩ := Option.map_eq_some_iff.mp eq
      exact no x has eq
    · exact calm _ (by decide) (by decide) (by decide) (held.manager m k)
    · exact calm _ (by decide) (by decide) (by decide) (held.seated h k)
    · intro m x y mem
      simp only [List.mem_append] at mem
      rcases mem with (((mem | mem) | mem) | mem) | mem
      · exact absurd rfl ((q₁.2 _ mem).1 m x y)
      · exact absurd rfl ((q₂.2 _ mem).1 m x y)
      · exact absurd rfl ((q₃.2 _ mem).1 m x y)
      · exact absurd rfl ((p₄ _ mem).1 m x y)
      · obtain ⟨_,_,no⟩ := p₅ _ mem; cases no
    · intro x mem
      simp only [List.mem_append] at mem
      rcases mem with (((mem | mem) | mem) | mem) | mem
      · exact absurd rfl ((q₁.2 _ mem).2 x)
      · exact absurd rfl ((q₂.2 _ mem).2 x)
      · exact absurd rfl ((q₃.2 _ mem).2 x)
      · exact absurd rfl ((p₄ _ mem).2 x)
      · obtain ⟨y,has,eq⟩ := p₅ _ mem
        cases eq
        exact ⟨y,has,rfl⟩

/-! ## Histories -/

private theorem run_spares {c d : DataDevice.State lim} {r t u : Registry.State lim}
    {xs : List (DataDevice.Turn lim)} (run : DataDevice.Run c r xs d t)
    (ok : Spares Session.guarded t u) : DataDevice.Run c r xs d u := by
  have other {n : String} (h : n ∉ Session.guarded) : n ≠ "wl_data_offer" := by
    rintro rfl; exact h (by decide)
  induction ok with
  | refl => exact run
  | allocate _ made o ih => exact ih.elsewhere (.allocate (other o) made)
  | retire _ made o ih => exact ih.elsewhere (.retire (other o) made)
  | delete _ made ih => exact ih.elsewhere (.delete made)
  | announce _ made ih => exact ih.elsewhere (.announce made)
  | withdraw _ made ih => exact ih.elsewhere (.withdraw made)

-- The order in which a device comes and goes.
private def Ordered (ys : List (DataDevice.Turn lim)) : Prop :=
  ∀ y ∈ ys,
    (∀ m d seat, .getDevice m d seat ∈ y.requests → Live y.table m ∧ Live y.table seat) ∧
    ∀ d, .releaseDevice d ∈ y.requests → ∃ z ∈ ys, ∃ m seat,
      .getDevice m d seat ∈ z.requests ∧ Live y.table seat

private structure Kept (r₀ : Registry.State lim) (ys : List (DataDevice.Turn lim)) (d : Session.Desk lim) :
    Prop where
  run : DataDevice.Run {} r₀ ys d.clipboard d.registry
  held : Held d.clipboard d.registry d.seat
  order : Ordered ys
  made : ∀ x, d.clipboard.device = some x →
    ∃ z ∈ ys, ∃ m, .getDevice m x.handle x.seat ∈ z.requests

private theorem course_kept {r₀ : Registry.State lim} {d e : Session.Desk lim}
    {zs ys : List (DataDevice.Turn lim)} (start : Kept r₀ zs d) (course : Session.Course d ys e) :
    Kept r₀ (zs ++ ys) e := by
  induction course with
  | refl => simpa using start
  | aside _ ok ih =>
    have h := ih.held
    refine ⟨run_spares ih.run ok,⟨fun k => ?_,fun k => ?_,fun m k => ?_,fun x k => ?_,h.owner⟩,
      ih.order,ih.made⟩
    · exact (spares_live ok (by decide) k).trans (h.device k)
    · exact (spares_live ok (by decide) k).trans (h.source k)
    · exact (spares_live ok (by decide) _).mpr (h.manager m k)
    · exact (spares_live ok (by decide) _).mpr (h.seated x k)
  | @act e xs _ c out ok there ih =>
    have f := act_fair ih.held ok there
    rw [← List.append_assoc]
    refine ⟨ih.run.act c ok,f.held,?_,?_⟩
    · intro y mem
      rcases List.mem_append.mp mem with mem | mem
      · obtain ⟨a,b⟩ := ih.order y mem
        refine ⟨a,fun d has => ?_⟩
        obtain ⟨z,at_,rest⟩ := b d has
        exact ⟨z,List.mem_append_left _ at_,rest⟩
      · cases List.mem_singleton.mp mem
        refine ⟨f.asks,fun d has => ?_⟩
        obtain ⟨x,dev,rfl⟩ := f.ends d has
        obtain ⟨z,at_,m,got⟩ := ih.made x dev
        exact ⟨z,List.mem_append_left _ at_,m,x.seat,got,ih.held.seated _ (ih.held.owner x dev).2⟩
    · intro x has
      rcases f.kept x has with old | ⟨m,new⟩
      · obtain ⟨z,at_,rest⟩ := ih.made x old
        exact ⟨z,List.mem_append_left _ at_,rest⟩
      · exact ⟨_,List.mem_append_right _ (List.mem_singleton.mpr rfl),m,new⟩
  | @sit e xs r g s b _ free ok ih =>
    have h := ih.held
    have a := bind_adds ok
    refine ⟨ih.run.elsewhere ?_,⟨fun k => ?_,fun k => ?_,fun m k => ?_,fun x k => ?_,fun x k => ?_⟩,
      ih.order,ih.made⟩
    · simp only [Registry.State.bindGlobal,bind,Except.bind,pure,Except.pure] at ok
      repeat (split at ok <;> try contradiction)
      rename_i made _ _ _
      cases ok
      exact .allocate (by decide) made
    · rw [a _ k,← h.device k]; simp [is_not]
    · rw [a _ k,← h.source k]; simp [is_not]
    · exact (a _ _).mpr (.inr (h.manager m k))
    · cases k; exact (a _ _).mpr (.inl ⟨rfl,rfl,rfl⟩)
    · have := (h.owner x k).2; rw [free] at this; cases this
  | rise _ has idle ok ih =>
    have h := ih.held
    have a := retire_drops ok
    refine ⟨ih.run.elsewhere (.retire (by decide) ok),
      ⟨fun k => ?_,fun k => ?_,fun m k => ?_,nofun,fun x k => ?_⟩,ih.order,ih.made⟩
    · rw [a _ k,← h.device k]; simp [is_not]
    · rw [a _ k,← h.source k]; simp [is_not]
    · exact (a _ _).mpr ⟨is_not (by decide),h.manager m k⟩
    · rw [idle] at k; cases k

private theorem start_kept {e : Wire.Endian} {w h : Nat} {s : Session lim}
    (ok : Session.start lim e w h = .ok s) :
    ∃ r₀ hello, Registry.start lim e = .ok (r₀,hello) ∧ Kept r₀ [] s.desk := by
  obtain ⟨seat,clip,packets,made⟩ := Session.start_desk ok
  obtain ⟨r₀,hello,began,quiet⟩ := Client.start_spares (names := Session.guarded) (by decide) made
  have dead {n : String} (a : n ≠ "wl_display") (b : n ≠ "wl_registry") (k : Handle n) : ¬ Live r₀ k := by
    simp only [Registry.start,bind,Except.bind,pure,Except.pure] at began
    repeat (split at began <;> try contradiction)
    cases began
    rw [live_iff]
    rintro ⟨_,x,lx,name,_⟩
    simp only [Registry.State.lookup,lookup_insert] at lx
    split at lx
    · cases lx; exact b name.symm
    · split at lx
      · cases lx; exact a name.symm
      · simp at lx
  refine ⟨r₀,hello,began,?_⟩
  unfold Session.desk
  rw [seat,clip]
  refine ⟨run_spares (.refl _ _) quiet,⟨fun k => ?_,fun k => ?_,nofun,nofun,nofun⟩,nofun,nofun⟩
  · rw [spares_live quiet (by decide) k]; simp [dead]
  · rw [spares_live quiet (by decide) k]; simp [dead]

private theorem run_kept {e : Wire.Endian} {w h : Nat} {s t : Session lim}
    {xs : List (Session.Turn lim)} (ok : Session.start lim e w h = .ok s) (run : Session.Run s xs t) :
    ∃ r₀ hello ys, Registry.start lim e = .ok (r₀,hello) ∧ Kept r₀ ys t.desk := by
  obtain ⟨r₀,hello,began,first⟩ := start_kept ok
  obtain ⟨ys,course⟩ := Session.run_course run
  exact ⟨r₀,hello,_,began,course_kept first course⟩

/-- The seat takes the serial from each frame, and a copy takes it from the seat. -/
theorem wayland_serial_last : Spec.wayland_serial_last := by
  intro lim e w h s t xs ok run
  have last := Session.run_serial run (Session.start_desk ok).1
  refine ⟨last,fun payload => ⟨fun u done => ?_,fun no => ?_⟩⟩
  · obtain ⟨seat,serial,out,has,this,made,rfl⟩ := Session.copy_done done
    exact ⟨serial,out,by rw [← last,has]; exact this,made,rfl,rfl,rfl⟩
  · unfold Session.copy
    rw [last]
    split
    · exact ⟨_,rfl⟩
    · exact ⟨_,rfl⟩
    · rcases no with no | no <;> simp_all

/-- The invariant `Kept` at the end of the history, and once more after the close. -/
theorem wayland_device_order : Spec.wayland_device_order := by
  intro lim e w h s t xs ok run
  obtain ⟨r₀,hello,ys,began,k⟩ := run_kept ok run
  refine ⟨⟨r₀,hello,ys,began,k.run,k.order⟩,fun d has => ?_,fun u closed => ?_⟩
  · obtain ⟨managed,sits⟩ := k.held.owner d has
    refine ⟨(k.held.device _).mpr (by rw [show t.desk.clipboard.device = _ from has]; rfl),?_,?_⟩
    · obtain ⟨m,has⟩ := Option.isSome_iff_exists.mp managed
      exact ⟨m,has,k.held.manager m has⟩
    · obtain ⟨seat,has,eq⟩ := Option.map_eq_some_iff.mp sits
      exact ⟨seat,has,eq,eq ▸ k.held.seated _ sits⟩
  · obtain ⟨⟨zs,course⟩,clip⟩ := Session.finish_course closed
    have k := course_kept k course
    have clip : u.desk.clipboard = _ := clip
    have gone {n : String} {h : Handle n} (no : ¬ Live u.desk.registry h) :
        u.client.registry.resolve h = none := by
      simpa [Live,Session.desk] using no
    refine ⟨clip,fun h => gone ?_,fun h => gone ?_,fun h => gone ?_⟩
    · rw [k.held.device h,clip]; simp
    · rw [k.held.source h,clip]; simp
    · have live := (wayland_offers_bounded lim e r₀ hello began _ _ _ k.run).2.2.1 h
      unfold Live
      rw [live,clip]
      simp [DataDevice.State.offers]

end LeanGtk.Proofs
