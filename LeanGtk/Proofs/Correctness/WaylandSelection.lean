import LeanGtk.Spec.Correctness.WaylandSelection

/-! # Proofs of `LeanGtk.Spec.Correctness.WaylandSelection` (Plan.md §4.10 B-4, B-7) -/

namespace LeanGtk.Proofs
open Wayland Wayland.DataDevice
open Wayland.Wire (Arguments.unpack)
open Wayland.Registry (Handle)

variable {lim : Limits}

/-! ## The table of objects -/

-- The next generation. The field is private, so it is read through the recursor.
private noncomputable def gen (r : Registry.State lim) : Nat :=
  Registry.State.rec (motive := fun _ => Nat) (fun _ _ _ _ _ g _ _ _ => g) r

private abbrev OfferId := Handle "wl_data_offer"

private def Live {n : String} (r : Registry.State lim) (h : Handle n) : Prop := (r.resolve h).isSome

private theorem live_iff {n : String} {r : Registry.State lim} {h : Handle n} : Live r h ↔
    h.id ≠ 0 ∧ ∃ x, r.lookup h.id = some x ∧ x.iface = n ∧ x.generation = h.generation ∧
      x.retired = false := by
  unfold Live Registry.State.resolve
  split
  · simp_all
  · split <;> simp_all

private theorem handle_ext {n : String} {h k : Handle n} (a : h.id = k.id)
    (b : h.generation = k.generation) : h = k := by
  cases h; cases k; simp_all

private theorem live_unique {n : String} {r : Registry.State lim} {h k : Handle n} (a : Live r h)
    (b : Live r k) (eq : h.id = k.id) : h = k := by
  obtain ⟨_,x,lx,_,gx,_⟩ := live_iff.mp a
  obtain ⟨_,y,ly,_,gy,_⟩ := live_iff.mp b
  rw [eq,ly] at lx
  cases lx
  exact handle_ext eq (gx.symm.trans gy)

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

-- A number that was free gets an object of the next generation.
private theorem made {n : String} {r t : Registry.State lim} {h : Handle n} {x : Registry.Entry}
    (free : r.lookup h.id = none) (nz : h.id ≠ 0) (name : x.iface = n) (g : x.generation = h.generation)
    (up : x.retired = false) (all : ∀ i, t.lookup i = if i = h.id then some x else r.lookup i)
    {m : String} (k : Handle m) :
    Live t k ↔ (n = m ∧ k.id = h.id ∧ k.generation = h.generation) ∨ Live r k := by
  rw [live_iff,live_iff,all]
  by_cases eq : k.id = h.id
  · rw [eq,ite_eq_left rfl,free]
    subst name
    constructor
    · rintro ⟨_,_,hx,a,b,_⟩
      cases hx
      exact .inl ⟨a,rfl,b.symm.trans g⟩
    · rintro (⟨a,_,b⟩ | ⟨_,_,no,_⟩)
      · exact ⟨nz,x,rfl,a,g.trans b.symm,up⟩
      · cases no
  · simp [eq]

private theorem server_ok {n : String} {r t : Registry.State lim} {h : Handle n} {id v : UInt32}
    (ok : r.server id n v = .ok (t,h)) : h.generation = gen r ∧ gen t = gen r + 1 ∧ ¬ Live r h ∧
      ∀ {m : String} (k : Handle m),
        Live t k ↔ (n = m ∧ k.id = h.id ∧ k.generation = h.generation) ∨ Live r k := by
  obtain ⟨_,same,free,⟨y,ry,_⟩,rest⟩ := Registry.State.server_allocated ok
  obtain ⟨ly,nz,name,g,up⟩ := Registry.State.resolved ry
  refine ⟨?_,?_,?_,fun k => made (same ▸ free) nz name g up ?_ k⟩
  · simp only [Registry.State.server,bind,Except.bind,pure,Except.pure] at ok
    repeat (split at ok <;> try contradiction)
    cases ok; rfl
  · simp only [Registry.State.server,bind,Except.bind,pure,Except.pure] at ok
    repeat (split at ok <;> try contradiction)
    cases ok; rfl
  · rw [live_iff,same,free]; simp
  · intro i
    split
    · next eq => rw [eq,ly]
    · next ne => exact rest i (same ▸ ne)

private theorem allocate_ok {n : String} {r t : Registry.State lim} {h : Handle n} {v : UInt32}
    {o : Option Registry.Global} (ok : r.allocate n v o = .ok (t,h)) :
    r.lookup h.id = none ∧ gen t = gen r + 1 ∧ ∀ {m : String} (k : Handle m),
        Live t k ↔ (n = m ∧ k.id = h.id ∧ k.generation = h.generation) ∨ Live r k := by
  obtain ⟨_,_,free,⟨y,ry,_⟩,rest⟩ := Registry.State.allocated ok
  obtain ⟨ly,nz,name,g,up⟩ := Registry.State.resolved ry
  refine ⟨free,?_,fun k => made free nz name g up ?_ k⟩
  · simp only [Registry.State.allocate,bind,Except.bind,pure,Except.pure] at ok
    repeat (split at ok <;> try contradiction)
    cases ok; rfl
  · intro i
    split
    · next eq => rw [eq,ly]
    · next ne => exact rest i ne

private theorem child_ok {n p : String} {r t : Registry.State lim} {h : Handle n} {v : UInt32}
    {parent : Handle p} (ok : r.child parent n v = .ok (t,h)) :
    r.lookup h.id = none ∧ gen t = gen r + 1 ∧ ∀ {m : String} (k : Handle m),
        Live t k ↔ (n = m ∧ k.id = h.id ∧ k.generation = h.generation) ∨ Live r k := by
  unfold Registry.State.child at ok
  split at ok <;> try contradiction
  exact allocate_ok ok

private theorem bindGlobal_ok {n : String} {r t : Registry.State lim} {h : Handle n} {lo hi : UInt32}
    {g : Registry.Global} {b : ByteArray} (ok : r.bindGlobal g n lo hi = .ok (t,h,b)) :
    r.lookup h.id = none ∧ gen t = gen r + 1 ∧ ∀ {m : String} (k : Handle m),
        Live t k ↔ (n = m ∧ k.id = h.id ∧ k.generation = h.generation) ∨ Live r k := by
  simp only [Registry.State.bindGlobal,bind,Except.bind,pure,Except.pure] at ok
  repeat (split at ok <;> try contradiction)
  rename_i got _ _ _
  cases ok
  exact allocate_ok got

private theorem retire_ok {n : String} {r t : Registry.State lim} {h : Handle n}
    (ok : r.retire h = .ok t) : Live r h ∧ gen t = gen r ∧ ∀ {m : String} (k : Handle m),
      Live t k ↔ ¬ (n = m ∧ k.id = h.id ∧ k.generation = h.generation) ∧ Live r k := by
  unfold Registry.State.retire at ok
  split at ok <;> try contradiction
  rename_i x found
  have live : Live r h := by simp [Live,found]
  obtain ⟨lx,_,ix,gx,_⟩ := Registry.State.resolved found
  have ⟨e,dead,tg,all⟩ : ∃ e : Option Registry.Entry, (∀ y, e = some y → y.retired = true) ∧
      gen t = gen r ∧ ∀ i, t.lookup i = if i = h.id then e else r.lookup i := by
    split at ok <;> try contradiction
    split at ok <;> cases ok
    · exact ⟨some {x with retired := true},by rintro _ ⟨⟩; rfl,rfl,fun i => lookup_insert _ _ _ _⟩
    · exact ⟨none,nofun,rfl,fun i => lookup_erase _ _ _⟩
  refine ⟨live,tg,fun k => ?_⟩
  rw [live_iff,live_iff,all]
  by_cases eq : k.id = h.id
  · rw [eq,ite_eq_left rfl,lx]
    subst ix
    constructor
    · rintro ⟨_,y,hy,_,_,no⟩
      rw [dead y hy] at no
      cases no
    · rintro ⟨no,_,_,⟨⟩,a,b,_⟩
      exact absurd ⟨a,rfl,b.symm.trans gx⟩ no
  · simp [eq]

-- A number of the client's range that is free after the end of the old source was free before it.
private theorem endSource_free {r t : Registry.State lim} {o : Option (Source lim)} {qs : List Request}
    (ok : endSource r o = .ok (t,qs)) {i : UInt32} (low : i.toNat < 0xff000000)
    (free : t.lookup i = none) : r.lookup i = none := by
  cases o with
  | none => cases ok; exact free
  | some o =>
    simp only [endSource,bind,Except.bind,pure,Except.pure] at ok
    split at ok <;> try contradiction
    rename_i got
    cases ok
    unfold Registry.State.retire at got
    split at got <;> try contradiction
    split at got <;> try contradiction
    split at got <;> cases got
    · have eq := (lookup_insert _ _ _ _).symm.trans free
      split at eq
      · cases eq
      · exact eq
    · have eq := (lookup_erase _ _ _).symm.trans free
      split at eq
      · rename_i high same
        rw [same] at low
        exact absurd low high
      · exact eq

private theorem child_low {n p : String} {r t : Registry.State lim} {h : Handle n} {v : UInt32}
    {parent : Handle p} (ok : r.child parent n v = .ok (t,h)) : h.id.toNat < 0xff000000 := by
  unfold Registry.State.child at ok
  split at ok <;> try contradiction
  exact (Registry.State.allocated ok).2.1

/-! ## Counting offers -/

private instance {n : String} (r : Registry.State lim) (h : Handle n) : Decidable (Live r h) :=
  inferInstanceAs (Decidable ((r.resolve h).isSome = true))

private def cnt (o : Option Offer) (h : OfferId) : Nat := (o.toList.map (·.handle)).count h

private def cnts (s : DataDevice.State lim) (h : OfferId) : Nat :=
  cnt s.introduced h + cnt s.selection h + cnt s.drag h

private theorem cnt_none (h : OfferId) : cnt none h = 0 := rfl

private theorem cnt_some (o : Offer) (h : OfferId) : cnt (some o) h = if o.handle = h then 1 else 0 := by
  simp [cnt,List.count_singleton]

private theorem cnts_offers (s : DataDevice.State lim) (h : OfferId) :
    cnts s h = (s.offers.map (·.handle)).count h := by
  simp [cnts,cnt,DataDevice.State.offers,List.count_append,Nat.add_assoc]

-- The counted offers are the living ones, once each, and all are of an earlier generation.
private def Good (c : OfferId → Nat) (r : Registry.State lim) : Prop :=
  (∀ h, c h = if Live r h then 1 else 0) ∧ ∀ h : OfferId, Live r h → h.generation < gen r

private abbrev ends (qs : List Request) (h : OfferId) : Nat := qs.count (.destroyOffer h)

-- What is destroyed or left was there before or was made on the way.
private def Goes (c : OfferId → Nat) (r : Registry.State lim) (d : OfferId → Nat)
    (t : Registry.State lim) (qs : List Request) : Prop :=
  Good c r → Good d t ∧ gen r ≤ gen t ∧ ∀ h, ∃ n, ends qs h + d h = c h + n ∧
    (n = 0 ∨ n = 1 ∧ gen r ≤ h.generation ∧ h.generation < gen t)

private theorem Goes.trans {c d e : OfferId → Nat} {r t u : Registry.State lim} {ps qs : List Request}
    (a : Goes c r d t ps) (b : Goes d t e u qs) : Goes c r e u (ps ++ qs) := by
  intro good
  obtain ⟨g₁,l₁,n₁⟩ := a good
  obtain ⟨g₂,l₂,n₂⟩ := b g₁
  refine ⟨g₂,by omega,fun h => ?_⟩
  obtain ⟨n,x,y⟩ := n₁ h
  obtain ⟨m,z,w⟩ := n₂ h
  refine ⟨n+m,?_,by omega⟩
  simp only [ends,List.count_append] at *
  omega

-- Nothing happens to offers.
private theorem Goes.quiet {c d : OfferId → Nat} {r t : Registry.State lim} {qs : List Request}
    (same : ∀ h, d h = c h) (none : ∀ h, ends qs h = 0) (up : gen r ≤ gen t)
    (live : ∀ h : OfferId, Live t h ↔ Live r h) : Goes c r d t qs := by
  rintro ⟨a,b⟩
  refine ⟨⟨fun h => ?_,fun h l => ?_⟩,up,fun h => ⟨0,by rw [none,same]; omega,.inl rfl⟩⟩
  · rw [same,a]; simp only [live]
  · exact Nat.lt_of_lt_of_le (b h ((live h).mp l)) up

private theorem endOffer_goes {c d : OfferId → Nat} {r t : Registry.State lim} {qs : List Request}
    {o : Option Offer} (ok : endOffer r o = .ok (t,qs)) (eq : ∀ h, c h = cnt o h + d h) :
    Goes c r d t qs := by
  cases o with
  | none =>
    cases ok
    exact .quiet (fun h => by simp [eq,cnt_none]) (fun _ => rfl) (Nat.le_refl _) fun _ => .rfl
  | some o =>
    simp only [endOffer,bind,Except.bind,pure,Except.pure] at ok
    split at ok <;> try contradiction
    rename_i got
    cases ok
    obtain ⟨live,g,all⟩ := retire_ok got
    rintro ⟨a,b⟩
    have here (k : OfferId) : Live t k ↔ k ≠ o.handle ∧ Live r k := by
      rw [all]
      refine and_congr_left fun _ => not_congr ⟨fun ⟨_,x,y⟩ => handle_ext x y,?_⟩
      rintro rfl
      exact ⟨rfl,rfl,rfl⟩
    refine ⟨⟨fun h => ?_,fun h l => g ▸ b h ((here h).mp l).2⟩,by omega,fun h => ⟨0,?_,.inl rfl⟩⟩
    · have one := eq h
      rw [cnt_some,a] at one
      simp only [here]
      by_cases e : o.handle = h
      · subst e
        simp only [live,ite_true] at one
        simp
        omega
      · have e' : h ≠ o.handle := Ne.symm e
        simp only [e,ite_false,Nat.zero_add] at one
        simp [e',← one]
    · rw [eq,cnt_some]
      by_cases e : o.handle = h <;> simp [ends,e]

private theorem server_goes {c d : OfferId → Nat} {r t : Registry.State lim} {h : OfferId}
    {id v : UInt32} (ok : r.server id "wl_data_offer" v = .ok (t,h))
    (eq : ∀ k, d k = cnt (some {handle := h}) k + c k) : Goes c r d t [] := by
  obtain ⟨g,up,free,all⟩ := server_ok ok
  rintro ⟨a,b⟩
  have all (k : OfferId) : Live t k ↔ k = h ∨ Live r k := by
    rw [all]
    refine or_congr_left ⟨fun ⟨_,x,y⟩ => handle_ext x y,?_⟩
    rintro rfl
    exact ⟨rfl,rfl,rfl⟩
  refine ⟨⟨fun k => ?_,fun k l => ?_⟩,by omega,fun k => ⟨if h = k then 1 else 0,?_,?_⟩⟩
  · rw [eq,cnt_some,a]
    by_cases e : h = k
    · subst e; simp [all,free]
    · have e' : k ≠ h := Ne.symm e
      simp [all,e,e']
  · rcases (all k).mp l with rfl | l
    · omega
    · have := b k l
      omega
  · rw [eq,cnt_some]
    simp only [ends,List.count_nil]
    omega
  · split
    · next e => subst e; exact .inr ⟨rfl,by omega,by omega⟩
    · exact .inl rfl

private theorem name_ok {s t : DataDevice.State lim} {id : UInt32} {o : Option Offer}
    (ok : s.name id = .ok (t,o)) : t.selection = s.selection ∧ t.drag = s.drag ∧
      ((o = none ∧ t.introduced = s.introduced) ∨ (o = s.introduced ∧ t.introduced = none)) := by
  unfold DataDevice.State.name at ok
  split at ok
  · cases ok; exact ⟨rfl,rfl,.inl ⟨rfl,rfl⟩⟩
  · split at ok <;> try contradiction
    rename_i has
    split at ok <;> try contradiction
    cases ok
    exact ⟨rfl,rfl,.inr ⟨has.symm,rfl⟩⟩

-- Objects of other interfaces do not count.
private theorem retire_quiet {n : String} {r t : Registry.State lim} {h : Handle n}
    (other : n ≠ "wl_data_offer") (ok : r.retire h = .ok t) :
    gen r ≤ gen t ∧ ∀ k : OfferId, Live t k ↔ Live r k := by
  obtain ⟨_,g,all⟩ := retire_ok ok
  exact ⟨by omega,fun k => by rw [all]; simp [other]⟩

private theorem Goes.refl {c d : OfferId → Nat} {r : Registry.State lim} (same : ∀ h, d h = c h) :
    Goes c r d r [] := .quiet same (fun _ => rfl) (Nat.le_refl _) fun _ => .rfl

private theorem onDevice_goes {s : DataDevice.State lim} {r : Registry.State lim} {x : Registry.Entry}
    {f : Wire.Frame} {o : Step lim} (ok : s.onDevice r x f = .ok o) :
    Goes (cnts s) r (cnts o.state) o.registry o.requests := by
  simp only [DataDevice.State.onDevice,bind,Except.bind,pure,Except.pure,throw,throwThe,
    MonadExceptOf.throw] at ok
  split at ok
  · split at ok <;> try contradiction
    split at ok <;> try contradiction
    split at ok
    · split at ok <;> try contradiction
      rename_i new
      split at ok <;> try contradiction
      rename_i gone
      cases ok
      exact (server_goes new (fun _ => rfl)).trans (endOffer_goes gone fun _ => rfl)
    · split at ok <;> try contradiction
      rename_i gone
      split at ok <;> try contradiction
      rename_i new
      cases ok
      rw [← List.append_nil (Prod.snd _)]
      exact (endOffer_goes (d := fun h => cnt s.selection h + cnt s.drag h) gone
        fun h => by simp only [cnts]; omega).trans (server_goes new fun h => by simp only [cnts]; omega)
  · split at ok <;> try contradiction
    split at ok <;> try contradiction
    split at ok
    · cases ok; exact .refl fun _ => rfl
    · split at ok <;> try contradiction
      rename_i named
      split at ok <;> try contradiction
      rename_i gone
      cases ok
      obtain ⟨a,b,c⟩ := name_ok named
      refine endOffer_goes gone fun h => ?_
      rcases c with ⟨c,d⟩ | ⟨c,d⟩ <;> simp only [cnts,a,b,c,d,cnt_none] <;> omega
  iterate 2
    · split at ok <;> try contradiction
      split at ok <;> try contradiction
      split at ok
      · cases ok; exact .refl fun _ => rfl
      · split at ok <;> try contradiction
        rename_i gone
        cases ok
        refine endOffer_goes gone fun h => ?_
        simp only [cnts,cnt_none]; omega
  · split at ok <;> try contradiction
    split at ok <;> try contradiction
    cases ok; exact .refl fun _ => rfl
  · split at ok <;> try contradiction
    split at ok <;> try contradiction
    split at ok
    · cases ok; exact .refl fun _ => rfl
    · split at ok <;> try contradiction
      rename_i named
      split at ok <;> try contradiction
      rename_i gone
      cases ok
      obtain ⟨a,b,c⟩ := name_ok named
      refine endOffer_goes gone fun h => ?_
      rcases c with ⟨c,d⟩ | ⟨c,d⟩ <;> simp only [cnts,a,b,c,d,cnt_none] <;> omega
  · cases ok; exact .refl fun _ => rfl

private theorem mark_handle (o : Offer) (type : String) : (o.mark type).handle = o.handle := rfl

private theorem mark_cnts (s : DataDevice.State lim) (id : UInt32) (type : String) (h : OfferId) :
    cnts (s.mark id type) h = cnts s h := by
  have one (o : Option Offer) :
      cnt (o.map fun o => if o.handle.id = id then o.mark type else o) h = cnt o h := by
    cases o with
    | none => rfl
    | some o => simp only [Option.map_some,cnt_some]; split <;> rfl
  simp only [cnts,DataDevice.State.mark,one]

private theorem onOffer_goes {s : DataDevice.State lim} {r : Registry.State lim} {f : Wire.Frame}
    {o : Step lim} (ok : s.onOffer r f = .ok o) :
    Goes (cnts s) r (cnts o.state) o.registry o.requests := by
  simp only [DataDevice.State.onOffer,bind,Except.bind,pure,Except.pure,throw,throwThe,
    MonadExceptOf.throw] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | (cases ok; exact .refl fun _ => rfl)
    | (cases ok; exact .refl (mark_cnts s _ _))

private theorem endSource_goes {c : OfferId → Nat} {r t : Registry.State lim} {qs : List Request}
    {o : Option (Source lim)} (ok : endSource r o = .ok (t,qs)) : Goes c r c t qs := by
  cases o with
  | none => cases ok; exact .refl fun _ => rfl
  | some o =>
    simp only [endSource,bind,Except.bind,pure,Except.pure] at ok
    split at ok <;> try contradiction
    rename_i got
    cases ok
    obtain ⟨g,all⟩ := retire_quiet (by decide) got
    exact .quiet (fun _ => rfl) (fun _ => by simp [ends]) g all

private theorem endDevice_goes {c : OfferId → Nat} {r t : Registry.State lim} {qs : List Request}
    {o : Option Device} (ok : endDevice r o = .ok (t,qs)) : Goes c r c t qs := by
  cases o with
  | none => cases ok; exact .refl fun _ => rfl
  | some o =>
    simp only [endDevice,bind,Except.bind,pure,Except.pure] at ok
    split at ok <;> try contradiction
    rename_i got
    cases ok
    obtain ⟨g,all⟩ := retire_quiet (by decide) got
    exact .quiet (fun _ => rfl) (fun _ => by split <;> simp [ends]) g all

private theorem onSource_goes {s : DataDevice.State lim} {r : Registry.State lim} {f : Wire.Frame}
    {o : Step lim} (ok : s.onSource r f = .ok o) :
    Goes (cnts s) r (cnts o.state) o.registry o.requests := by
  simp only [DataDevice.State.onSource,bind,Except.bind,pure,Except.pure,throw,throwThe,
    MonadExceptOf.throw] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | (cases ok; exact .refl fun _ => rfl)
    | (rename_i got
       cases ok
       obtain ⟨g,all⟩ := retire_quiet (by decide) got
       exact .quiet (fun _ => rfl) (fun _ => by simp [ends]) g all)

private theorem receive_ok {s : DataDevice.State lim} {r : Registry.State lim} {f : Wire.Frame}
    {out : DataDevice.Output lim} (ok : s.receive r f = .ok out) : s.follow r f = .ok out.toStep := by
  simp only [DataDevice.State.receive,bind,Except.bind] at ok
  split at ok <;> try contradiction
  rw [(Step.write_ok ok).1]
  assumption

private theorem follow_goes {s : DataDevice.State lim} {r : Registry.State lim} {f : Wire.Frame}
    {o : Step lim} (ok : s.follow r f = .ok o) :
    Goes (cnts s) r (cnts o.state) o.registry o.requests := by
  unfold DataDevice.State.follow at ok
  split at ok
  · split at ok <;> cases ok
    exact .refl fun _ => rfl
  · split at ok
    · exact onDevice_goes ok
    · split at ok
      · exact onOffer_goes ok
      · split at ok
        · exact onSource_goes ok
        · contradiction

private theorem fresh_quiet {n : String} {r t : Registry.State lim} {h : Handle n}
    (other : n ≠ "wl_data_offer") (g : gen t = gen r + 1)
    (all : ∀ {m : String} (k : Handle m),
      Live t k ↔ (n = m ∧ k.id = h.id ∧ k.generation = h.generation) ∨ Live r k) :
    gen r ≤ gen t ∧ ∀ k : OfferId, Live t k ↔ Live r k :=
  ⟨by omega,fun k => by rw [all]; simp [other]⟩

private theorem act_goes {s : DataDevice.State lim} {r : Registry.State lim} {c : Cause lim}
    {out : DataDevice.Output lim} (ok : s.act r c = .ok out) :
    Goes (cnts s) r (cnts out.state) out.registry out.requests := by
  cases c with
  | frame f => exact follow_goes (receive_ok ok)
  | bind =>
    simp only [DataDevice.State.act,DataDevice.State.bind,bind,Except.bind] at ok
    split at ok
    · split at ok <;> try contradiction
      rename_i got
      rw [(Step.write_ok ok).1]
      obtain ⟨_,g,all⟩ := bindGlobal_ok got
      obtain ⟨g,all⟩ := fresh_quiet (by decide) g all
      exact .quiet (fun _ => rfl) (fun _ => by simp [ends]) g all
    · rw [(Step.write_ok ok).1]; exact .refl fun _ => rfl
  | attach seat =>
    simp only [DataDevice.State.act,DataDevice.State.attach,bind,Except.bind] at ok
    split at ok
    · split at ok <;> try contradiction
      rename_i got
      rw [(Step.write_ok ok).1]
      obtain ⟨_,g,all⟩ := child_ok got
      obtain ⟨g,all⟩ := fresh_quiet (by decide) g all
      exact .quiet (fun _ => rfl) (fun _ => by simp [ends]) g all
    · rw [(Step.write_ok ok).1]; exact .refl fun _ => rfl
  | copy p serial =>
    simp only [DataDevice.State.act,DataDevice.State.copy,bind,Except.bind] at ok
    split at ok <;> try contradiction
    rename_i m d _ _
    split at ok
    · rw [(Step.write_ok ok).1]; exact .refl fun _ => rfl
    split at ok <;> try contradiction
    rename_i w gone
    split at ok <;> try contradiction
    rename_i v got
    rw [(Step.write_ok ok).1]
    obtain ⟨_,g,all⟩ := child_ok got
    obtain ⟨g,all⟩ := fresh_quiet (by decide) g all
    have next : Goes (cnts s) w.1 (cnts s) v.1
        (.createSource m.handle v.2 :: offeredTypes.map (.offer v.2) ++
          [.setSelection d.handle v.2 serial]) :=
      .quiet (fun _ => rfl) (fun _ => by simp [ends,offeredTypes]) g all
    have both := (endSource_goes (c := cnts s) gone).trans next
    show Goes (cnts s) r (cnts s) _ _
    -- The end of the old source stands last in the output. The order says nothing about offers.
    intro good
    obtain ⟨g₁,l₁,n₁⟩ := both good
    refine ⟨g₁,l₁,fun h => ?_⟩
    obtain ⟨n,x,y⟩ := n₁ h
    refine ⟨n,?_,y⟩
    rw [← x]
    simp only [ends,List.count_append,List.count_cons,List.count_nil]
    omega
  | read start =>
    simp only [DataDevice.State.act,DataDevice.State.read] at ok
    split at ok
    · rw [(Step.write_ok ok).1]; exact .refl fun _ => rfl
    · split at ok
      · rw [(Step.write_ok ok).1]; exact .refl fun _ => rfl
      · rw [(Step.write_ok ok).1]
        exact .quiet (fun _ => rfl) (fun _ => by simp [ends]) (Nat.le_refl _) fun _ => .rfl
  | unfocus =>
    simp only [DataDevice.State.act,DataDevice.State.unfocus,bind,Except.bind] at ok
    split at ok <;> try contradiction
    rename_i gone
    rw [(Step.write_ok ok).1]
    exact endOffer_goes gone fun h => by simp only [cnts,cnt_none]; omega
  | release =>
    simp only [DataDevice.State.act,DataDevice.State.release,bind,Except.bind] at ok
    split at ok <;> try contradiction
    rename_i a
    split at ok <;> try contradiction
    rename_i b
    split at ok <;> try contradiction
    rename_i c
    split at ok <;> try contradiction
    rename_i d
    split at ok <;> try contradiction
    rename_i e
    rw [(Step.write_ok ok).1]
    refine Goes.trans (Goes.trans (Goes.trans (Goes.trans
      (endOffer_goes (d := fun h => cnt s.selection h + cnt s.drag h) a
        fun h => by simp only [cnts]; omega)
      (endOffer_goes (d := fun h => cnt s.drag h) b fun h => rfl))
      (endOffer_goes (d := fun _ => 0) c fun h => rfl))
      (endSource_goes d)) (endDevice_goes e)

private theorem elsewhere_goes {c : OfferId → Nat} {r t : Registry.State lim} (m : Elsewhere r t) :
    Goes c r c t [] := by
  suffices h : gen r ≤ gen t ∧ ∀ k : OfferId, Live t k ↔ Live r k from
    .quiet (fun _ => rfl) (fun _ => rfl) h.1 h.2
  cases m with
  | allocate other ok => obtain ⟨_,g,all⟩ := allocate_ok ok; exact fresh_quiet other g all
  | server other ok => obtain ⟨_,g,_,all⟩ := server_ok ok; exact fresh_quiet other g all
  | retire other ok => exact retire_quiet other ok
  | @delete id ok =>
    obtain ⟨_,_,free,x,lx,dead⟩ := Registry.State.deleted ok
    refine ⟨?_,fun k => ?_⟩
    · unfold Registry.State.deleteId at ok
      repeat (split at ok <;> try contradiction)
      cases ok; exact Nat.le_refl _
    · rw [live_iff,live_iff]
      by_cases e : k.id = id
      · rw [e,free,lx]; simp [dead]
      · rw [Registry.State.delete_other ok e]
  | announce ok =>
    simp only [Registry.State.announce,bind,Except.bind,pure,Except.pure] at ok
    repeat (split at ok <;> try contradiction)
    cases ok
    exact ⟨Nat.le_succ _,fun _ => .rfl⟩
  | withdraw ok =>
    simp only [Registry.State.withdraw,pure,Except.pure] at ok
    repeat (split at ok <;> try contradiction)
    cases ok
    exact ⟨Nat.le_refl _,fun _ => .rfl⟩

private theorem sent_snoc (xs : List (Turn lim)) (x : Turn lim) : sent (xs ++ [x]) = sent xs ++ x.requests := by
  simp [sent]

private theorem run_goes {s t : DataDevice.State lim} {r u : Registry.State lim} {xs : List (Turn lim)}
    (run : Run s r xs t u) : Goes (cnts s) r (cnts t) u (sent xs) := by
  induction run with
  | refl => exact .refl fun _ => rfl
  | act _ c ok ih => rw [sent_snoc]; exact ih.trans (act_goes ok)
  | elsewhere _ m ih => rw [← List.append_nil (sent _)]; exact ih.trans (elsewhere_goes m)

-- A new connection has no offers.
private theorem start_good {e : Wire.Endian} {r : Registry.State lim} {b : ByteArray}
    (ok : Registry.start lim e = .ok (r,b)) : Good (cnts ({} : DataDevice.State lim)) r := by
  have none (h : OfferId) : ¬ Live r h := by
    simp only [Registry.start,bind,Except.bind,pure,Except.pure] at ok
    repeat (split at ok <;> try contradiction)
    cases ok
    rw [live_iff]
    rintro ⟨_,x,lx,name,_⟩
    simp only [Registry.State.lookup,lookup_insert] at lx
    split at lx
    · cases lx; exact absurd name (by decide)
    · split at lx
      · cases lx; exact absurd name (by decide)
      · simp at lx
  exact ⟨fun h => by simp [none h]; rfl,fun h l => absurd l (none h)⟩

private theorem mem_count {s : DataDevice.State lim} {r : Registry.State lim} (g : Good (cnts s) r)
    (h : OfferId) : Live r h ↔ h ∈ s.offers.map (·.handle) := by
  have := g.1 h
  rw [cnts_offers] at this
  rw [← List.count_pos_iff,this]
  split <;> simp_all

/-- Proof of `LeanGtk.Spec.wayland_offers_bounded`. -/
theorem wayland_offers_bounded : Spec.wayland_offers_bounded := by
  intro lim e r₀ hello began xs s r run
  obtain ⟨good,_,law⟩ := run_goes run (start_good began)
  refine ⟨?_,?_,mem_count good,?_,?_⟩
  · simp only [DataDevice.State.offers,List.length_map,List.length_append]
    have one (o : Option Offer) : o.toList.length ≤ 1 := by cases o <;> simp
    have := one s.introduced
    have := one s.selection
    have := one s.drag
    omega
  · rw [List.nodup_iff_count]
    intro h
    rw [← cnts_offers,good.1]
    split <;> omega
  · intro h
    obtain ⟨n,a,b⟩ := law h
    have : cnts ({} : DataDevice.State lim) h = 0 := rfl
    simp only [ends] at a
    omega
  · intro ys t u more h mem
    obtain ⟨good',_,law'⟩ := run_goes more good
    obtain ⟨n,a,b⟩ := law' h
    have live := (mem_count good h).mpr mem
    have old := good.2 h live
    have one := good.1 h
    have now := good'.1 h
    simp only [ends] at a
    simp only [live,ite_true] at one
    split
    · next m => simp only [(mem_count good' h).mpr m,ite_true] at now; omega
    · next m =>
      have m : ¬ Live u h := fun l => m ((mem_count good' h).mp l)
      simp only [m,ite_false] at now
      omega

/-! ## Copy and send -/

/-- Proof of `LeanGtk.Spec.wayland_copy_requests`. -/
theorem wayland_copy_requests : Spec.wayland_copy_requests := by
  intro lim s r p serial out ok same
  have held (a : Source lim) : s.holder r serial = some a ↔ same a := by
    simp only [DataDevice.State.holder,Option.filter_eq_some_iff,Bool.and_eq_true,beq_iff_eq,same]
    exact and_congr_right fun _ => and_comm
  simp only [DataDevice.State.copy,bind,Except.bind] at ok
  split at ok <;> try contradiction
  rename_i m d hm hd
  split at ok
  · rename_i a has
    refine ⟨fun no => absurd ⟨a,(held a).mp has⟩ no,fun b is => ?_⟩
    have eq := (held b).mpr is
    rw [has] at eq
    cases eq
    obtain ⟨_,_,n⟩ := is
    simp only [Step.write,Request.encodeAll,bind,Except.bind,pure,Except.pure] at ok
    cases ok
    exact ⟨rfl,rfl,rfl,by rw [← n]⟩
  · rename_i none
    refine ⟨fun _ => ?_,fun a is => absurd ((held a).mpr is) (none a)⟩
    split at ok <;> try contradiction
    rename_i gone
    split at ok <;> try contradiction
    rename_i got
    obtain ⟨same,written⟩ := Step.write_ok ok
    refine ⟨m,d,_,hm,hd,endSource_free gone (child_low got) (child_ok got).1,?_,by rw [same]; exact written,by rw [same]⟩
    rw [same]
    cases h : s.source with
    | none => rw [h] at gone; cases gone; rfl
    | some old =>
      rw [h] at gone
      simp only [endSource,bind,Except.bind,pure,Except.pure] at gone
      split at gone <;> try contradiction
      cases gone
      rfl

private theorem onSource_send {s : DataDevice.State lim} {r : Registry.State lim} {f : Wire.Frame}
    {type : String} {slot : Nat} (op : f.opcode = 1)
    (read : Arguments.unpack lim r.endian ⟨f.objectId,1,[.string false,.fd]⟩ f =
      .ok [.string (some type),.fd slot]) :
    s.onSource r f = .ok {state := s,registry := r,order := some (s.answer r f.objectId type)} := by
  simp only [DataDevice.State.onSource,op,read,bind,Except.bind,pure,Except.pure]

/-- Proof of `LeanGtk.Spec.wayland_send_answered`. -/
theorem wayland_send_answered : Spec.wayland_send_answered := by
  refine ⟨?_,?_⟩
  · intro lim s r f x type slot found name op read
    have step := onSource_send (s := s) op read
    refine ⟨s.answer r f.objectId type,?_,?_,?_,?_⟩
    · simp [DataDevice.State.receive,DataDevice.State.follow,found,name,step,bind,Except.bind,
        Step.write,Request.encodeAll,pure,Except.pure]
    · simp [DataDevice.State.descriptor,found,name,op,step,bind,Except.bind,pure,Except.pure]
    · intro p
      unfold DataDevice.State.answer DataDevice.State.owner
      cases s.source with
      | none => simp
      | some a =>
        by_cases c : a.handle.id = f.objectId ∧ (r.resolve a.handle).isSome
        · by_cases t : type ∈ offeredTypes <;> simp [Option.filter,c.1,c.2,t]
        · simp only [Option.filter,Bool.and_eq_true,beq_iff_eq,c,ite_false,reduceCtorEq,false_iff]
          rintro ⟨_,⟨⟩,x,y,_⟩
          exact c ⟨x,y⟩
    · unfold DataDevice.State.answer
      split
      · split
        · intro no; exact absurd rfl (no _)
        · intro _; rfl
      · intro _; rfl
  · intro lim s r f out ok some
    have ok := receive_ok ok
    unfold DataDevice.State.follow at ok
    split at ok
    · split at ok <;> try contradiction
      injection ok with ok
      rw [← ok] at some
      contradiction
    · rename_i x found
      split at ok
      · simp only [DataDevice.State.onDevice,bind,Except.bind,pure,Except.pure,throw,throwThe,
          MonadExceptOf.throw] at ok
        repeat' split at ok
        all_goals first | contradiction | (injection ok with ok; rw [← ok] at some; contradiction)
      · split at ok
        · simp only [DataDevice.State.onOffer,bind,Except.bind,pure,Except.pure,throw,throwThe,
            MonadExceptOf.throw] at ok
          repeat' split at ok
          all_goals first | contradiction | (injection ok with ok; rw [← ok] at some; contradiction)
        · split at ok <;> try contradiction
          rename_i name
          refine ⟨?_,x,found,name⟩
          simp only [DataDevice.State.onSource,bind,Except.bind,pure,Except.pure,throw,throwThe,
            MonadExceptOf.throw] at ok
          repeat' split at ok
          all_goals first
            | contradiction
            | assumption
            | (injection ok with ok; rw [← ok] at some; contradiction)

/-! ## What a read asks for -/

private theorem names_live {r : Registry.State lim} {f : Wire.Frame} {h : OfferId} {type : String}
    (n : Names r f h type) : f.opcode = 0 ∧
      ∃ x, r.lookup f.objectId = some x ∧ x.iface = "wl_data_offer" := by
  obtain ⟨live,same,read⟩ := n
  obtain ⟨_,x,lx,name,_⟩ := live_iff.mp live
  exact ⟨(Wire.Arguments.unpack_ok read).2.2.1,x,same ▸ lx,name⟩

-- An offer after a step: new and without types, or an old one.
private def Kept (s : DataDevice.State lim) (r : Registry.State lim) (o : Offer) : Prop :=
  o ∈ s.offers ∨ gen r ≤ o.handle.generation ∧ ∀ t, o.has t = false

private theorem mem_offers {s : DataDevice.State lim} {o : Offer} :
    o ∈ s.offers ↔ s.introduced = some o ∨ s.selection = some o ∨ s.drag = some o := by
  simp [DataDevice.State.offers]

private theorem endOffer_gen {r t : Registry.State lim} {o : Option Offer} {qs : List Request}
    (ok : endOffer r o = .ok (t,qs)) : gen t = gen r := by
  cases o with
  | none => cases ok; rfl
  | some o =>
    simp only [endOffer,bind,Except.bind,pure,Except.pure] at ok
    split at ok <;> try contradiction
    rename_i got
    cases ok
    exact (retire_ok got).2.1

private theorem onDevice_kept {s : DataDevice.State lim} {r : Registry.State lim} {x : Registry.Entry}
    {f : Wire.Frame} {o : Step lim} (ok : s.onDevice r x f = .ok o) :
    ∀ a ∈ o.state.offers, Kept s r a := by
  simp only [DataDevice.State.onDevice,bind,Except.bind,pure,Except.pure,throw,throwThe,
    MonadExceptOf.throw] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | (cases ok; exact fun a m => .inl m)
    | (cases ok
       intro z m
       refine .inl (mem_offers.mpr ?_)
       replace m := mem_offers.mp m
       simp only at m
       grind)
    | (rename_i named _ _ _
       cases ok
       obtain ⟨a,b,c⟩ := name_ok named
       intro z m
       refine .inl (mem_offers.mpr ?_)
       replace m := mem_offers.mp m
       rcases c with ⟨c,d⟩ | ⟨c,d⟩ <;> simp only [a,b,c,d] at m <;> grind)
    | (rename_i gone _ _ new
       cases ok
       intro z m
       rcases mem_offers.mp m with m | m
       · cases m
         refine .inr ⟨?_,fun t => by cases t <;> rfl⟩
         have := endOffer_gen gone
         have := (server_ok new).1
         simp only
         omega
       · exact .inl (mem_offers.mpr (.inr m)))

private theorem onSource_kept {s : DataDevice.State lim} {r : Registry.State lim}
    {f : Wire.Frame} {o : Step lim} (ok : s.onSource r f = .ok o) : o.state.offers = s.offers := by
  simp only [DataDevice.State.onSource,bind,Except.bind,pure,Except.pure,throw,throwThe,
    MonadExceptOf.throw] at ok
  repeat' split at ok
  all_goals first | contradiction | (cases ok; rfl)

private theorem command_kept {s : DataDevice.State lim} {r : Registry.State lim} {c : Cause lim}
    {out : DataDevice.Output lim} (ok : s.act r c = .ok out) (no : ∀ f, c ≠ .frame f) :
    ∀ a ∈ out.state.offers, a ∈ s.offers := by
  cases c with
  | frame f => exact absurd rfl (no f)
  | release =>
    intro a m
    rw [DataDevice.State.release_state ok] at m
    simp [DataDevice.State.offers] at m
  | unfocus =>
    simp only [DataDevice.State.act,DataDevice.State.unfocus,bind,Except.bind] at ok
    split at ok <;> try contradiction
    rw [(Step.write_ok ok).1]
    intro a m
    simp only [mem_offers] at *
    grind
  | read start =>
    simp only [DataDevice.State.act,DataDevice.State.read] at ok
    repeat' split at ok
    all_goals (rw [(Step.write_ok ok).1]; exact fun _ m => m)
  | bind =>
    simp only [DataDevice.State.act,DataDevice.State.bind,bind,Except.bind] at ok
    repeat' split at ok
    all_goals first | contradiction | (rw [(Step.write_ok ok).1]; exact fun _ m => m)
  | attach seat =>
    simp only [DataDevice.State.act,DataDevice.State.attach,bind,Except.bind] at ok
    repeat' split at ok
    all_goals first | contradiction | (rw [(Step.write_ok ok).1]; exact fun _ m => m)
  | copy p serial =>
    simp only [DataDevice.State.act,DataDevice.State.copy,bind,Except.bind] at ok
    repeat' split at ok
    all_goals first | contradiction | (rw [(Step.write_ok ok).1]; exact fun _ m => m)

private theorem has_mark (o : Offer) (type : String) (t : Readable) :
    (o.mark type).has t = true ↔ o.has t = true ∨ type = t.name := by
  cases t <;> simp [Offer.mark,Offer.has]

-- The marks of an offer after a step are the old ones and what the frame named.
private theorem act_marks {s : DataDevice.State lim} {r : Registry.State lim} {c : Cause lim}
    {out : DataDevice.Output lim} (good : Good (cnts s) r) (ok : s.act r c = .ok out) :
    ∀ a ∈ out.state.offers, (gen r ≤ a.handle.generation ∧ ∀ t, a.has t = false) ∨
      ∃ o ∈ s.offers, a.handle = o.handle ∧
        ∀ t, a.has t = true ↔ o.has t = true ∨ ∃ f, c = .frame f ∧ Names r f o.handle t.name := by
  have still (a : Offer) (m : a ∈ s.offers) (no : ∀ f h t, c = .frame f → ¬ Names r f h t) :
      ∃ o ∈ s.offers, a.handle = o.handle ∧
        ∀ t, a.has t = true ↔ o.has t = true ∨ ∃ f, c = .frame f ∧ Names r f o.handle t.name :=
    ⟨a,m,rfl,fun t => ⟨.inl,fun h => h.elim id fun ⟨f,e,n⟩ => absurd n (no f _ _ e)⟩⟩
  intro a m
  cases c with
  | frame f =>
    have ok := receive_ok ok
    unfold DataDevice.State.follow at ok
    split at ok
    · rename_i gone
      split at ok <;> try contradiction
      injection ok with ok
      rw [← ok] at m
      refine .inr (still a m ?_)
      rintro _ h t ⟨⟩ n
      obtain ⟨_,x,lx,_⟩ := names_live n
      rw [gone] at lx; cases lx
    · rename_i x found
      have not (name : x.iface ≠ "wl_data_offer") :
          ∀ g h t, (Cause.frame f : Cause lim) = .frame g → ¬ Names r g h t := by
        rintro _ h t ⟨⟩ n
        obtain ⟨_,y,ly,e⟩ := names_live n
        rw [found] at ly; cases ly
        exact name e
      split at ok
      · rename_i name
        exact (onDevice_kept ok a m).elim (fun k => .inr (still a k (not (by simp [name])))) .inl
      · split at ok
        · by_cases op : f.opcode = 0
          · simp only [DataDevice.State.onOffer,op,bind,Except.bind,pure,Except.pure,throw,throwThe,
              MonadExceptOf.throw] at ok
            split at ok <;> try contradiction
            rename_i read
            split at ok <;> try contradiction
            rename_i type
            injection ok with ok
            rw [← ok] at m
            have ⟨o,mo,eq⟩ : ∃ o ∈ s.offers,
                a = if o.handle.id = f.objectId then o.mark type else o := by
              simp only [DataDevice.State.mark,mem_offers,Option.map_eq_some_iff] at m ⊢
              grind
            have live : Live r o.handle :=
              (mem_count good _).mpr (List.mem_map.mpr ⟨o,mo,rfl⟩)
            refine .inr ⟨o,mo,by rw [eq]; split <;> rfl,fun t => ?_⟩
            rw [eq]
            split
            · next same =>
              rw [has_mark]
              refine or_congr_right ⟨fun e => ⟨f,rfl,live,same.symm,?_⟩,?_⟩
              · rw [same,← e]; exact read
              · rintro ⟨_,⟨⟩,_,_,got⟩
                rw [same,read] at got
                simpa using got
            · next ne =>
              refine ⟨.inl,fun h => h.elim id ?_⟩
              rintro ⟨_,⟨⟩,_,e,_⟩
              exact absurd e.symm ne
          · have keep : out.state.offers = s.offers := by
              simp only [DataDevice.State.onOffer,bind,Except.bind,pure,Except.pure,throw,throwThe,
                MonadExceptOf.throw] at ok
              repeat' split at ok
              all_goals first | contradiction | (injection ok with ok; rw [← ok])
            refine .inr (still a (keep ▸ m) ?_)
            rintro _ h t ⟨⟩ n
            exact op (names_live n).1
        · rename_i name
          split at ok <;> try contradiction
          exact .inr (still a (onSource_kept ok ▸ m) (not name))
  | _ => exact .inr (still a (command_kept ok nofun a m) nofun)

private theorem named_snoc {xs : List (Turn lim)} {x : Turn lim} {h : OfferId} {type : String} :
    Named (xs ++ [x]) h type ↔
      Named xs h type ∨ ∃ f, x.cause = .frame f ∧ Names x.table f h type := by
  simp [Named,or_and_right,exists_or]

-- The marks of every offer are what the compositor named, and it names only offers that were made.
private theorem run_marks {s t : DataDevice.State lim} {r u : Registry.State lim} {xs : List (Turn lim)}
    (run : Run s r xs t u) (good : Good (cnts s) r) (empty : s.offers = []) :
    (∀ o ∈ t.offers, ∀ k, o.has k = true ↔ Named xs o.handle k.name) ∧
      ∀ h type, Named xs h type → h.generation < gen u := by
  induction run with
  | refl => exact ⟨by simp [empty],by simp [Named]⟩
  | elsewhere run m ih =>
    obtain ⟨a,b⟩ := ih good
    have := (elsewhere_goes m (run_goes run good).1).2.1
    exact ⟨a,fun h t n => Nat.lt_of_lt_of_le (b h t n) this⟩
  | act run c ok ih =>
    obtain ⟨a,b⟩ := ih good
    have now := (run_goes run good).1
    have up := (act_goes ok now).2.1
    refine ⟨fun o m k => ?_,fun h t n => ?_⟩
    · rw [named_snoc]
      rcases act_marks now ok o m with ⟨new,none⟩ | ⟨p,mp,same,marks⟩
      · simp only [none,Bool.false_eq_true,false_iff,not_or]
        refine ⟨fun n => ?_,?_⟩
        · have := b _ _ n; omega
        · rintro ⟨f,_,live,_⟩
          have := now.2 _ live
          omega
      · rw [marks,a p mp,same]
    · rcases named_snoc.mp n with n | ⟨f,_,live,_⟩
      · exact Nat.lt_of_lt_of_le (b h t n) up
      · exact Nat.lt_of_lt_of_le (now.2 h live) up

/-- Proof of `LeanGtk.Spec.wayland_read_type`. -/
theorem wayland_read_type : Spec.wayland_read_type := by
  intro lim e r₀ hello began xs s r run start out ok
  obtain ⟨marks,_⟩ := run_marks run (start_good began) rfl
  simp only [DataDevice.State.read] at ok
  cases h : s.selection with
  | none =>
    rw [h] at ok
    obtain ⟨same,written⟩ := Step.write_ok ok
    exact ⟨by rw [same],by rw [same],by rw [same]; exact written,by rw [same],by rw [same]⟩
  | some o =>
    have m := marks o (mem_offers.mpr (.inr (.inl h)))
    simp only [h,Offer.best] at ok
    simp only [← m,Offer.has]
    cases a : o.utf8 <;> cases b : o.utf8String <;> cases c : o.plain
    all_goals
      simp only [a,b,c,Bool.false_eq_true,ite_true,ite_false] at ok
      obtain ⟨same,written⟩ := Step.write_ok ok
      refine ⟨by rw [same],by rw [same],by rw [same]; exact written,?_⟩
      rw [same]
      simp

end LeanGtk.Proofs
