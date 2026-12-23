import LeanGtk.Backend.X11.Wire.Setup

/-! # Client-owned X11 resources (Plan.md §3.4, §4.10 B-4/B-5)

Use absolute connection serials, starting at one. Advance the inclusive
acknowledgment only from the sequence tracker. The client commits a returned
table together with its request. A failed encode leaves both unchanged.
Server-owned roots and default colormaps are separate from the client's grant.
Keep generation-bearing handles in the client. Convert to bare XIDs only at
the wire boundary after checking every locally owned reference.
-/

namespace LeanGtk.X11.Ids

/-- Only unmasked bits are fixed. Zero is the protocol sentinel. -/
structure Grant where
  base : UInt32
  mask : UInt32
  deriving DecidableEq, Repr

/-- Every emitted ID has the server's fixed bits and avoids the zero sentinel. -/
def Grant.accepts (g : Grant) (id : UInt32) : Bool :=
  id != 0 && (id &&& (~~~g.mask)) == g.base

/-- Check setup fields before allocation. Accept shifted and sparse grants
without assuming the low bits are writable. -/
def grant (base mask : UInt32) : Result Grant :=
  if mask == 0 || (base &&& mask) != 0 || (base ||| mask) > 0x1fffffff then
    .error (.protocol "X11" "invalid resource base or mask")
  else .ok ⟨base,mask⟩

/-- Managed X11 resource classes share one identifier space. A `context` receives the events of
the Present extension. -/
inductive Kind where
  | window | pixmap | gc | font | cursor | colormap | segment | context
  deriving DecidableEq, Repr

/-- The creation serial distinguishes two lifetimes of one numeric XID. -/
structure Handle where
  id : UInt32
  kind : Kind
  birth : Nat
  deriving DecidableEq, Repr

/-- A window records its client-owned ancestors. DestroyWindow also retires
descendants. Other resource classes have independent lifetimes. -/
structure Entry where
  handle : Handle
  ancestors : List Handle := []
  retired : Option Nat := none
  deriving DecidableEq, Repr

/-- Numeric ID occupied by a live or quarantined entry. -/
def Entry.id (r : Entry) : UInt32 := r.handle.id

/-- One connection's live table and quarantined IDs share a bounded capacity. -/
structure State (lim : Limits) where
  grant : Grant
  cursor : UInt32 := 0
  last : Nat := 0
  acknowledged : Nat := 0
  rows : List Entry := []
  bounded : rows.length ≤ lim.eventQueue := by simp
  distinct : (rows.map Entry.id).Nodup := by simp
  granted : ∀ r ∈ rows, grant.accepts r.id := by simp
  past : ∀ r ∈ rows, r.handle.birth ≤ last := by simp

variable {lim : Limits}

/-- Start a connection with the grant decoded by the setup reader. -/
def init (lim : Limits) (info : Wire.Setup.Info) : Result (State lim) := do
  let g ← grant info.resourceBase info.resourceMask
  return {grant := g}

namespace State

/-- Authority to reference a particular resource generation. -/
def Live (s : State lim) (h : Handle) : Prop :=
  ∃ r ∈ s.rows, r.handle = h ∧ r.retired = none

/-- Executable liveness test requiring kind, number and generation. -/
def live (s : State lim) (h : Handle) : Bool :=
  s.rows.any fun r => r.handle == h && r.retired.isNone

/-- The executable guard checks the whole handle. -/
theorem live_iff (s : State lim) (h : Handle) : s.live h ↔ s.Live h := by
  simp [live,Live]

/-- Look up a server event's current window, ignoring events older than its birth. -/
def window? (s : State lim) (id : UInt32) (serial : Nat) : Option Handle :=
  (s.rows.find? fun r => r.id == id && r.handle.kind == .window &&
    r.handle.birth ≤ serial && r.retired.isNone).map Entry.handle

/-- A request may name only live resources and must follow every earlier serial. -/
def use (s : State lim) (serial : Nat) (refs : List Handle) : Result (State lim) :=
  if old : serial ≤ s.last then .error (.invalidArgument "X11 stale request serial")
  else if refs.all s.live then .ok {s with
    last := serial, past := fun r hr => Nat.le_trans (s.past r hr) (Nat.le_of_not_ge old)}
  else .error (.notFound "X11 resource generation")

private def ancestry (s : State lim) (kind : Kind) (parent : Option Handle) :
    Result (List Handle) := do
  let some p := parent | return []
  if kind != .window || p.kind != .window then throw (.invalidArgument "X11 window parent")
  let some r := s.rows.find? (fun r => r.handle == p && r.retired.isNone)
    | throw (.notFound "X11 parent window")
  return p :: r.ancestors

-- Carry across the writable bits, wrapping from mask to zero. At most one
-- slot per occupied ID plus the zero sentinel needs to be skipped.
private def candidate (s : State lim) : Option (UInt32 × UInt32) := Id.run do
  let mut offset := s.cursor
  for _ in [:s.rows.length + 2] do
    let id := s.grant.base ||| offset
    offset := (offset - s.grant.mask) &&& s.grant.mask
    if id != 0 && !s.rows.any (fun r => r.id == id) then return some (id,offset)
  return none

private def insert (s : State lim) (serial : Nat) (kind : Kind) (parents : List Handle) :
    Result (State lim × Handle) :=
  if cap : s.rows.length < lim.eventQueue then
    match s.candidate with
    | none => .error (.protocol "X11" "resource IDs exhausted")
    | some (id,next) =>
      if good : s.grant.accepts id ∧ id ∉ s.rows.map Entry.id then
        let h := Handle.mk id kind serial
        let r := Entry.mk h parents none
        .ok ({s with
          rows := r :: s.rows, cursor := next, last := max serial s.last
          past := by
            intro x hx
            rcases List.mem_cons.mp hx with rfl | old
            · exact Nat.le_max_left _ _
            · exact Nat.le_trans (s.past x old) (Nat.le_max_right _ _)
          bounded := Nat.succ_le_of_lt cap
          distinct := List.nodup_cons.mpr ⟨good.2,s.distinct⟩
          granted := by
            intro x hx
            rcases List.mem_cons.mp hx with rfl | old
            · exact good.1
            · exact s.granted x old},h)
      else .error (.protocol "X11" "invalid resource candidate")
  else .error (.limitExceeded .eventQueue (s.rows.length+1) lim.eventQueue)

/-- Allocate for one Create request. Pass all local dependencies in refs and
a client-owned window parent separately. A server root has no local handle. -/
def create (s : State lim) (serial : Nat) (kind : Kind)
    (refs : List Handle := []) (parent : Option Handle := none) : Result (State lim × Handle) := do
  let _ ← s.use serial (parent.toList ++ refs)
  let parents ← s.ancestry kind parent
  s.insert serial kind parents

private def retire (h : Handle) (serial : Nat) (r : Entry) : Entry :=
  {r with retired := if r.handle == h || r.ancestors.contains h
    then r.retired <|> some serial else r.retired}

private def retiring (s : State lim) (serial : Nat) (h : Handle) : State lim :=
  {s with
    last := max serial s.last
    past := by
      intro r hr
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hr
      exact Nat.le_trans (s.past x hx) (Nat.le_max_right _ _)
    rows := s.rows.map (retire h serial)
    bounded := by simpa using s.bounded
    distinct := by rw [List.map_map]; exact s.distinct
    granted := by
      intro r hr
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hr
      exact s.granted x hx}

/-- Retire a live handle and any descendant windows, keeping the numeric
IDs occupied until acknowledgment of the destroy request itself. -/
def destroy (s : State lim) (serial : Nat) (h : Handle) : Result (State lim) := do
  let _ ← s.use serial [h]
  return s.retiring serial h

private def keep (ack : Nat) (r : Entry) : Bool :=
  r.retired.all fun n => ack < n

/-- Release completed destroy requests at the inclusive absolute watermark.
Other requests on this connection may have skipped the resource table. -/
def acknowledge (s : State lim) (serial : Nat) : State lim :=
  let ack := max serial s.acknowledged
  { s with
    last := max serial s.last, acknowledged := ack
    rows := s.rows.filter (keep ack)
    bounded := Nat.le_trans (List.length_filter_le ..) s.bounded
    distinct := s.distinct.sublist ((List.filter_sublist ..).map _)
    granted := fun r hr => s.granted r (List.mem_filter.mp hr).1
    past := fun r hr => Nat.le_trans (s.past r (List.mem_filter.mp hr).1) (Nat.le_max_right _ _) }

/-- A generation that can no longer be used, even after numerical reuse. -/
def Dead (s : State lim) (h : Handle) : Prop :=
  h.birth ≤ s.last ∧ ¬s.Live h

/-- An ID is occupied at least through an outstanding request serial. -/
def Held (s : State lim) (id : UInt32) (serial : Nat) : Prop :=
  serial ≤ s.last ∧ ∃ r ∈ s.rows, r.id = id ∧ ∀ d, r.retired = some d → serial ≤ d

/-- Trace invariant shared by every table operation. -/
structure Follows (s t : State lim) : Prop where
  grant : t.grant = s.grant
  last : s.last ≤ t.last
  ack : s.acknowledged ≤ t.acknowledged
  dead : ∀ h, s.Dead h → t.Dead h
  held : ∀ id n, s.Held id n → t.acknowledged < n → t.Held id n

/-- Compose through arbitrarily many requests and responses. -/
theorem Follows.trans {s t u : State lim} (a : s.Follows t) (b : t.Follows u) : s.Follows u :=
  ⟨b.grant.trans a.grant,Nat.le_trans a.last b.last,Nat.le_trans a.ack b.ack,
    fun h d => b.dead h (a.dead h d),
    fun id n held h => b.held id n (a.held id n held (Nat.lt_of_le_of_lt b.ack h)) h⟩

/-- Every request reference is live, in range and reserved through its serial. -/
theorem use_ok (s t : State lim) (serial : Nat) (refs : List Handle)
    (ok : s.use serial refs = .ok t) :
    s.last < serial ∧ t.last = serial ∧ s.Follows t ∧
    ∀ h ∈ refs, s.Live h ∧ s.grant.accepts h.id ∧ t.Held h.id serial := by
  unfold use at ok
  split at ok
  · contradiction
  next newer =>
    split at ok
    · rename_i checked
      cases ok
      have le : s.last ≤ serial := by omega
      refine ⟨by omega,rfl,⟨rfl,le,Nat.le_refl _,?_,?_⟩,?_⟩
      · exact fun h d => ⟨Nat.le_trans d.1 le,d.2⟩
      · exact fun id n held _ => ⟨Nat.le_trans held.1 le,held.2⟩
      · intro h hx
        have l := (s.live_iff h).mp (List.all_eq_true.mp checked h hx)
        refine ⟨l,?_⟩
        obtain ⟨r,hr,rfl,alive⟩ := l
        exact ⟨s.granted r hr,Nat.le_refl _,r,hr,rfl,by simp [alive]⟩
    · contradiction

/-- An acknowledged destroy is collectible. Every later destroy stays quarantined. -/
theorem ack_ok (s : State lim) (serial : Nat) :
    let t := s.acknowledge serial
    s.Follows t ∧ ∀ r, r ∈ t.rows ↔ r ∈ s.rows ∧
      ∀ d, r.retired = some d → t.acknowledged < d := by
  let t := s.acknowledge serial
  have mem (r : Entry) : r ∈ t.rows ↔ r ∈ s.rows ∧
      ∀ d, r.retired = some d → t.acknowledged < d := by
    cases hr : r.retired <;> simp [t,acknowledge,keep,hr]
  have le : s.last ≤ t.last := Nat.le_max_right _ _
  refine ⟨⟨rfl,le,Nat.le_max_right _ _,?_,?_⟩,mem⟩
  · rintro h ⟨old,dead⟩
    refine ⟨Nat.le_trans old le,?_⟩
    rintro ⟨r,hr,live⟩
    exact dead ⟨r,((mem r).mp hr).1,live⟩
  · rintro id n ⟨old,r,hr,eq,held⟩ lt
    exact ⟨Nat.le_trans old le,r,(mem r).mpr
      ⟨hr,fun d hd => Nat.lt_of_lt_of_le lt (held d hd)⟩,eq,held⟩

private theorem insert_ok (s t : State lim) (serial : Nat) (kind : Kind)
    (parents : List Handle) (h : Handle) (lt : s.last < serial)
    (ok : s.insert serial kind parents = .ok (t,h)) :
    s.Follows t ∧ t.last = serial ∧ h.kind = kind ∧ h.birth = serial ∧
    s.grant.accepts h.id ∧ h.id ∉ s.rows.map Entry.id ∧ t.Live h ∧
    t.rows = Entry.mk h parents none :: s.rows := by
  unfold insert at ok
  split at ok
  · split at ok
    · contradiction
    · split at ok
      · rename_i good
        cases ok
        refine ⟨⟨rfl,Nat.le_max_right _ _,Nat.le_refl _,?_,?_⟩,
          Nat.max_eq_left (Nat.le_of_lt lt),rfl,rfl,good.1,good.2,
          ⟨_,List.mem_cons_self,rfl,rfl⟩,rfl⟩
        · rintro x ⟨old,dead⟩
          refine ⟨Nat.le_trans old (Nat.le_max_right _ _),?_⟩
          rintro ⟨r,hr,rfl,alive⟩
          rcases List.mem_cons.mp hr with rfl | mem
          · exact Nat.not_le_of_lt lt old
          · exact dead ⟨r,mem,rfl,alive⟩
        · rintro id n ⟨old,r,hr,held⟩ _
          exact ⟨Nat.le_trans old (Nat.le_max_right _ _),r,List.mem_cons_of_mem _ hr,held⟩
      · contradiction
  · contradiction

/-- Fresh IDs are inside the setup grant and outside the entire occupied table.
The request's existing dependencies also remain reserved through its serial. -/
theorem create_ok (s t : State lim) (serial : Nat) (kind : Kind) (refs : List Handle)
    (parent : Option Handle) (h : Handle)
    (ok : s.create serial kind refs parent = .ok (t,h)) :
    s.Follows t ∧ s.last < serial ∧ t.last = serial ∧ h.kind = kind ∧ h.birth = serial ∧
    s.grant.accepts h.id ∧ h.id ∉ s.rows.map Entry.id ∧ t.Live h ∧ t.Held h.id serial ∧
    ∀ x ∈ parent.toList ++ refs, s.Live x ∧ s.grant.accepts x.id ∧ t.Held x.id serial := by
  simp only [create,bind,Except.bind] at ok
  split at ok
  · contradiction
  next a used =>
    split at ok
    · contradiction
    next parents hp =>
      obtain ⟨lt,_,_,check⟩ := use_ok _ _ _ _ used
      obtain ⟨f,latest,k,b,g,fresh,live,rows⟩ := insert_ok _ _ _ _ _ _ lt ok
      have held : t.Held h.id serial :=
        ⟨Nat.le_of_eq latest.symm,_,by rw [rows]; exact List.mem_cons_self,rfl,by simp⟩
      refine ⟨f,lt,latest,k,b,g,fresh,live,held,?_⟩
      intro x hx
      obtain ⟨l,gr,_⟩ := check x hx
      refine ⟨l,gr,Nat.le_of_eq latest.symm,?_⟩
      obtain ⟨r,hr,rfl,alive⟩ := l
      exact ⟨r,by rw [rows]; exact List.mem_cons_of_mem _ hr,rfl,by simp [alive]⟩

private theorem retired_live (s : State lim) (serial : Nat) (h x : Handle)
    (alive : (s.retiring serial h).Live x) :
    ∃ r ∈ s.rows, r.handle = x ∧ r.retired = none ∧ r.handle ≠ h ∧ h ∉ r.ancestors := by
  obtain ⟨r,hr,eq,l⟩ := alive
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hr
  refine ⟨a,ha,eq,?_⟩
  simp [retire] at l
  split at l
  · contradiction
  · rename_i keep
    exact ⟨l,not_or.mp keep⟩

private theorem retiring_follows (s : State lim) (serial : Nat) (h : Handle)
    (lt : s.last < serial) : s.Follows (s.retiring serial h) := by
  refine ⟨rfl,Nat.le_max_right _ _,Nat.le_refl _,?_,?_⟩
  · rintro x ⟨old,dead⟩
    refine ⟨Nat.le_trans old (Nat.le_max_right _ _),fun live => ?_⟩
    obtain ⟨a,ha,e,l,_⟩ := retired_live _ _ _ _ live
    exact dead ⟨a,ha,e,l⟩
  · rintro id n ⟨old,r,hr,eq,held⟩ _
    refine ⟨Nat.le_trans old (Nat.le_max_right _ _),retire h serial r,
      List.mem_map_of_mem hr,eq,?_⟩
    intro d hd
    simp only [retire] at hd
    split at hd
    · cases e : r.retired with
      | none =>
        simp [e] at hd
        exact hd ▸ Nat.le_trans old (Nat.le_of_lt lt)
      | some k =>
        rw [e] at hd
        exact held d (by rw [e]; exact hd)
    · exact held d hd

private theorem unique (s : State lim) (a b : Entry) (ha : a ∈ s.rows)
    (hb : b ∈ s.rows) (eq : a.id = b.id) : a = b := by
  have nd := s.distinct
  generalize s.rows = rows at ha hb nd
  induction rows with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp ha with rfl | hx <;> rcases List.mem_cons.mp hb with rfl | hy
    · rfl
    · exact False.elim (fresh (eq.symm ▸ List.mem_map_of_mem hy))
    · exact False.elim (fresh (eq ▸ List.mem_map_of_mem hx))
    · exact ih hx hy tail

/-- Destroy checks the generation before sending. The destroyed resource and
all client descendants immediately lose authority but keep their IDs. -/
theorem destroy_ok (s t : State lim) (serial : Nat) (h : Handle)
    (ok : s.destroy serial h = .ok t) :
    s.Follows t ∧ s.last < serial ∧ t.last = serial ∧ s.Live h ∧ s.grant.accepts h.id ∧
    t.Dead h ∧ t.Held h.id serial ∧
    ∀ r ∈ s.rows, r.retired = none → h ∈ r.ancestors →
      t.Dead r.handle ∧ t.Held r.id serial := by
  simp only [destroy,bind,Except.bind,pure,Except.pure] at ok
  split at ok
  · contradiction
  next a used =>
    cases ok
    obtain ⟨lt,_,_,check⟩ := use_ok _ _ _ _ used
    obtain ⟨live,g,_⟩ := check h (by simp)
    let next := s.retiring serial h
    have retireOne (r : Entry) (mem : r ∈ s.rows) (l : r.retired = none)
        (gone : r.handle = h ∨ h ∈ r.ancestors) :
        next.Dead r.handle ∧ next.Held r.id serial := by
      refine ⟨⟨Nat.le_trans (s.past r mem) (Nat.le_max_right _ _),fun alive => ?_⟩,
        Nat.le_max_left _ _,retire h serial r,List.mem_map_of_mem mem,rfl,?_⟩
      · obtain ⟨x,hx,e,_,ne,absent⟩ := retired_live _ _ _ _ alive
        have u := unique s x r hx mem (congrArg Handle.id e)
        subst x
        exact gone.elim ne absent
      · simp [retire,gone,l]
    refine ⟨retiring_follows _ _ _ lt,lt,Nat.max_eq_left (Nat.le_of_lt lt),live,g,?_⟩
    obtain ⟨x,hx,rfl,alive⟩ := live
    have done := retireOne x hx alive (.inl rfl)
    exact ⟨done.1,done.2,fun r hr l h => retireOne r hr l (.inr h)⟩

/-- Event lookup checks the current generation, class and creation serial. -/
theorem window_ok (s : State lim) (id : UInt32) (serial : Nat) (h : Handle)
    (ok : s.window? id serial = some h) :
    s.Live h ∧ h.id = id ∧ h.kind = .window ∧ h.birth ≤ serial := by
  obtain ⟨r,found,rfl⟩ := Option.map_eq_some_iff.mp ok
  have checked := List.find?_some found
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,Option.isNone_iff_eq_none] at checked
  obtain ⟨⟨⟨eq,k⟩,b⟩,l⟩ := checked
  exact ⟨⟨r,List.mem_of_find?_eq_some found,rfl,l⟩,eq,k,b⟩

/-- Finite histories of actual table operations, with arbitrary intervening
request serials and sequence tracker notifications. -/
inductive Trace : State lim → State lim → Prop where
  | start (s : State lim) : Trace s s
  | use {s t u : State lim} {serial : Nat} {refs : List Handle}
      (before : Trace s t) (ok : t.use serial refs = .ok u) : Trace s u
  | create {s t u : State lim} {serial : Nat} {kind : Kind} {refs : List Handle}
      {parent : Option Handle} {h : Handle} (before : Trace s t)
      (ok : t.create serial kind refs parent = .ok (u,h)) : Trace s u
  | destroy {s t u : State lim} {serial : Nat} {h : Handle}
      (before : Trace s t) (ok : t.destroy serial h = .ok u) : Trace s u
  | acknowledge {s t : State lim} (serial : Nat) (before : Trace s t) :
      Trace s (t.acknowledge serial)

/-- Every sequence of successful operations preserves all outstanding
reservations and the invalidity of revoked handles. -/
theorem Trace.follows {s t : State lim} (trace : s.Trace t) : s.Follows t := by
  induction trace with
  | start => exact ⟨rfl,Nat.le_refl _,Nat.le_refl _,fun _ h => h,fun _ _ h _ => h⟩
  | use _ ok ih => exact ih.trans (use_ok _ _ _ _ ok).2.2.1
  | create _ ok ih => exact ih.trans (create_ok _ _ _ _ _ _ _ ok).1
  | destroy _ ok ih => exact ih.trans (destroy_ok _ _ _ _ ok).1
  | acknowledge n _ ih => exact ih.trans (ack_ok _ n).1

/-- No command that refers to an outstanding ID can be followed by an
allocation of that ID until acknowledgment, across arbitrary intervening steps. -/
theorem held_fresh (s t u : State lim) (id : UInt32) (n serial : Nat) (kind : Kind)
    (refs : List Handle) (parent : Option Handle) (h : Handle)
    (held : s.Held id n) (trace : s.Trace t) (waiting : t.acknowledged < n)
    (ok : t.create serial kind refs parent = .ok (u,h)) : h.id ≠ id := by
  obtain ⟨_,r,hr,eq,_⟩ := trace.follows.held id n held waiting
  have fresh := (create_ok _ _ _ _ _ _ _ ok).2.2.2.2.2.2.1
  intro same
  exact fresh (List.mem_map.mpr ⟨r,hr,eq.trans same.symm⟩)

/-- A destroyed generation can never pass a later request guard, including
after an acknowledgment and a fresh allocation of the same numerical ID. -/
theorem no_use (s t u : State lim) (serial : Nat) (h : Handle)
    (destroyed : s.destroy serial h = .ok t) (trace : t.Trace u) :
    ¬u.Live h ∧ ∀ v n refs, h ∈ refs → u.use n refs ≠ .ok v := by
  have d := (destroy_ok _ _ _ _ destroyed).2.2.2.2.2.1
  have dead := (trace.follows.dead h d).2
  exact ⟨dead,fun v n refs has ok => dead ((use_ok u v n refs ok).2.2.2 h has).1⟩

end State
end LeanGtk.X11.Ids
