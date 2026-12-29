import LeanGtk.Backend.Mac.Backend

/-! # Admission to the macOS single-window runtime (review/PLAN.md §3c)

The reconstructed actions depend on incoming records and the installed
menu, before the admitted runtime or its ledger is inspected. A menu
choice is distinct from a native event. The shim's account of the cause
and the driver's retention of the correct state remain external.
-/

namespace LeanGtk.Mac.Backend

open Activation (Happening Cause)

variable {σ μ ε ρ : Type} {lim : Limits} {s t : State σ μ ε ρ lim}
  {input e : HostInput μ ρ} {revision : UInt64} {tag : UInt32} {cause : Cause}

/-- A decoded selection record on the menu path. The row may subsequently
be refused. In particular no accessibility record follows this path. -/
def selection (s : State σ μ ε ρ lim) : HostInput μ ρ → Option (UInt64 × UInt32 × Cause)
  | .display b =>
    if Service.isAction b || s.services.menu.isNone then none else
      match Service.decode lim b with
      | .ok (.menu rev item (cause := why)) => some (rev,item,why)
      | _ => none
  | _ => none

theorem selection_iff :
    selection s input = some (revision,tag,cause) ↔
      ∃ b, input = .display b ∧ Service.isAction b = false ∧ s.services.menu.isSome = true ∧
        Service.decode lim b = .ok (.menu revision tag (cause := cause)) := by
  constructor
  · intro selected
    cases input <;> try contradiction
    rename_i b
    simp only [selection] at selected
    split at selected
    · contradiction
    rename_i enabled
    split at selected
    · rename_i read
      cases selected
      simp at enabled
      exact ⟨b,rfl,enabled.1,by cases m : s.services.menu <;> simp_all,read⟩
    · contradiction
  · rintro ⟨b,rfl,action,on,read⟩
    have has : s.services.menu.isNone = false := by cases m : s.services.menu <;> simp_all
    simp [selection,action,has,read]

/-- Every resolved target samples the runtime clock. Only a target with
an activated handler and a user cause additionally issues a token. -/
def menuActions (s : State σ μ ε ρ lim) (rev : UInt64) (item : UInt32) (why : Cause) :
    List Happening :=
  match s.installed.resolve rev item with
  | none => []
  | some current =>
    match s.installed.target s.installed.revision current with
    | none => []
    | some (_,handler) =>
      .clock s.runtime.host.clock.now :: if handler.isSome && why.byUser then [.choice why] else []

def admissionActions (s : State σ μ ε ρ lim) (input : HostInput μ ρ) : List Happening :=
  match selection s input with
  | some (rev,item,why) => menuActions s rev item why
  | none => []

private theorem late_actions (s : State σ μ ε ρ lim) (rev : UInt64) (item : UInt32) (why : Cause) :
    let a := s.runtime.host.route.activation
    let updated := (menuActions s rev item why).foldl (Activation.State.after lim) a
    match s.installed.late (a.tick lim s.runtime.host.clock.now) rev item why with
    | none => a = updated
    | some (ledger,_) => ledger = updated := by
  simp only [Menu.Snapshot.late,menuActions]
  cases s.installed.resolve rev item with
  | none => rfl
  | some key =>
    simp only [Menu.Snapshot.choose]
    cases s.installed.target s.installed.revision key with
    | none => rfl
    | some pair =>
      obtain ⟨_,handler⟩ := pair
      cases handler <;> cases why <;> rfl

/-- Exact contribution to a menu-aware activation history. This includes
staged geometry changes, pending events, focus, AX messages, About,
appearance, fullscreen, refusals, ordinary events and direct inputs. -/
theorem Admitted.delta (h : Admitted s input t e) :
    t.runtime.host.route.activation =
      (admissionActions s input).foldl (Activation.State.after lim) s.runtime.host.route.activation := by
  unfold admissionActions
  cases sel : selection s input with
  | none =>
    apply Classical.byContradiction
    intro changed
    obtain ⟨b,rev,item,why,_,eq,action,on,read,_⟩ := h.changed changed
    have some := (selection_iff (s := s) (revision := rev) (tag := item) (cause := why)).mpr
      ⟨b,eq,action,on,read⟩
    rw [sel] at some
    contradiction
  | some value =>
    obtain ⟨rev,item,why⟩ := value
    obtain ⟨b,rfl,action,on,read⟩ := selection_iff.mp sel
    have result := h.menu action on read
    have eq := late_actions s rev item why
    dsimp only at eq
    cases late : s.installed.late (s.runtime.host.route.activation.tick lim s.runtime.host.clock.now)
        rev item why with
    | none =>
      rw [late] at result eq
      obtain ⟨rfl,_⟩ := result
      exact eq
    | some pair =>
      obtain ⟨ledger,msg⟩ := pair
      rw [late] at result eq
      obtain ⟨_,rfl,_⟩ := result
      exact eq


/-- Extension of a prior replay. The following synchronization lemma can
be used to compose it with the real runtime step. -/
theorem Admitted.replay (h : Admitted s input t e) {prior : List Happening}
    (history : s.runtime.host.route.activation = Activation.State.history lim prior) :
    t.runtime.host.route.activation =
      Activation.State.history lim (prior ++ admissionActions s input) := by
  rw [h.delta,history]
  exact (List.foldl_append ..).symm

theorem Admitted.sync (h : Admitted s input t e)
    (sync : s.runtime.host.route.activation.now = s.runtime.host.clock.now) :
    t.runtime.host.route.activation.now = t.runtime.host.clock.now := by
  rw [h.delta,h.keeps.2.2.2.1]
  simp only [admissionActions,menuActions]
  repeat' split
  all_goals simp [Activation.State.after,Activation.State.choose,Activation.State.tick,sync]
  all_goals split <;> rfl

/-- The current handler and exact decoded cause are necessary and
sufficient for a choice action. The causal record cannot be generated by
an accessibility request. -/
theorem choice_iff :
    Happening.choice cause ∈ admissionActions s input ↔
    ∃ b rev item current msg handler, input = .display b ∧ Service.isAction b = false ∧
      s.services.menu.isSome = true ∧ Service.decode lim b = .ok (.menu rev item (cause := cause)) ∧
      s.installed.resolve rev item = some current ∧
      s.installed.target s.installed.revision current = some (msg,some handler) ∧
      cause.byUser = true := by
  constructor
  · intro mem
    simp only [admissionActions,menuActions] at mem
    split at mem
    · rename_i rev item why sel
      obtain ⟨b,eq,action,on,read⟩ := selection_iff.mp sel
      split at mem
      · contradiction
      rename_i current found
      split at mem
      · contradiction
      rename_i msg handler target
      split at mem
      · rename_i both
        simp at mem
        subst why
        obtain ⟨present,user⟩ := Bool.and_eq_true_iff.mp both
        obtain ⟨f,rfl⟩ := Option.isSome_iff_exists.mp present
        exact ⟨b,rev,item,current,msg,f,eq,action,on,read,found,target,user⟩
      · simp at mem
    · contradiction
  · rintro ⟨b,rev,item,current,msg,f,eq,action,on,read,found,target,user⟩
    have sel : selection s input = some (rev,item,cause) :=
      selection_iff.mpr ⟨b,eq,action,on,read⟩
    simp [admissionActions,sel,menuActions,found,target,user]


/-- A menu action in this admission comes from the unique record format,
uses the resolved handler and queues precisely its activated message
without a residual retry. Its token is live at the sampled runtime time.
The subsequent runtime budget receives a pump. -/
theorem Admitted.choice (h : Admitted s input t e)
    (mem : Happening.choice cause ∈ admissionActions s input) :
    let a := s.runtime.host.route.activation.tick lim s.runtime.host.clock.now
    ∃ rev item current msg handler token,
      input = .display (Service.menuRecord rev item cause) ∧ rev ≠ 0 ∧ item ≠ 0 ∧
      Service.decode lim (Service.menuRecord rev item cause) = .ok (.menu rev item (cause := cause)) ∧
      s.services.menu.isSome = true ∧ s.installed.resolve rev item = some current ∧
      s.installed.target s.installed.revision current = some (msg,some handler) ∧
      (cause = .mouse ∨ cause = .key) ∧ (a.choose cause).2 = some token ∧
      token.serial = s.runtime.host.route.activation.issued ∧
      admissionActions s input = [.clock s.runtime.host.clock.now,.choice cause] ∧
      s.installed.late a rev item cause = some ((a.choose cause).1,handler token) ∧
      t.runtime.host.route.activation = (a.choose cause).1 ∧
      t.runtime.host.route.activation.Recorded token a.now ∧
      t.runtime.host.route.activation.accepts lim token = true ∧
      e = .pump ∧
      let offered := Host.enqueue {s.runtime.host with route.activation := (a.choose cause).1}
        [handler token]
      offered.retry = [] ∧ t = (s.refusing []).hosted offered.state := by
  intro a
  obtain ⟨b,rev,item,current,msg,f,rfl,action,on,read,found,target,user⟩ := choice_iff.mp mem
  obtain ⟨rfl,nz,positive⟩ := Service.decode_menu read
  have sel : selection s (.display (Service.menuRecord rev item cause)) = some (rev,item,cause) :=
    selection_iff.mpr ⟨_,rfl,action,on,read⟩
  obtain ⟨_,token,issued,serial,recorded,live⟩ := a.choose_minted lim cause user
  have late : s.installed.late a rev item cause = some ((a.choose cause).1,f token) := by
    simp only [Menu.Snapshot.late,found,Menu.Snapshot.choose,target]
    generalize a.choose cause = result at issued ⊢
    obtain ⟨ledger,grant⟩ := result
    change grant = some token at issued
    rw [issued]
  have result := h.menu action on read
  dsimp only [a] at late
  rw [late] at result
  obtain ⟨retry,rfl,rfl⟩ := result
  exact ⟨rev,item,current,msg,f,token,rfl,nz,positive,read,on,found,target,by
    cases cause <;> simp_all [Cause.byUser],issued,serial,
    by simp [admissionActions,sel,menuActions,found,target,user],late,rfl,recorded,live,rfl,retry,rfl⟩

/-- For a late successful selection, an enabled remembered row and a
matching enabled row of now both exist. Messages come from the current
table. This is the implementation lemma behind menu_choice_late. -/
theorem late_rows {a ledger : Activation.State} {msg : μ}
    (oldRev : revision ≠ s.installed.revision)
    (late : s.installed.late a revision tag cause = some (ledger,msg)) :
    ∃ groups, s.installed.shown revision = some groups ∧ ∃ g ∈ groups, ∃ old ∈ g.items,
      old.tag = tag ∧ old.enabled = true ∧ ∃ now ∈ s.installed.groups, now.key = g.key ∧
        ∃ row ∈ now.items, row.enabled = true ∧ row.key = old.key ∧ row.title = old.title ∧
          row.hint = old.hint ∧ s.installed.choose a s.installed.revision row.tag cause =
            some (ledger,msg) := by
  obtain ⟨groups,known,g,hg,old,ho,addr,now,hn,key,row,hr,same,eq⟩ :=
    Menu.Snapshot.late_some oldRev late
  simp only [Menu.Item.same,Bool.and_eq_true,beq_iff_eq] at same
  obtain ⟨⟨⟨⟨was,is⟩,id⟩,title⟩,hint⟩ := same
  exact ⟨groups,known,g,hg,old,ho,addr,was,now,hn,key,row,hr,is,id,title,hint,eq⟩

/-- An unknown, expired or disabled row contributes no ledger action,
even if the record claims a mouse or keyboard cause. -/
theorem Admitted.missing {b : ByteArray} (h : Admitted s (.display b) t e)
    (action : Service.isAction b = false) (on : s.services.menu.isSome = true)
    (read : Service.decode lim b = .ok (.menu revision tag (cause := cause)))
    (missing : s.installed.late (s.runtime.host.route.activation.tick lim s.runtime.host.clock.now)
      revision tag cause = none) :
    t = s.refusing [.notFound "row of a menu choice"] ∧ e = .pump ∧
      admissionActions s (.display b) = [] ∧
      t.runtime.host.route.activation = s.runtime.host.route.activation := by
  have result := h.menu action on read
  rw [missing] at result
  obtain ⟨rfl,rfl⟩ := result
  refine ⟨rfl,rfl,?_,rfl⟩
  have sel : selection s (.display b) = some (revision,tag,cause) :=
    selection_iff.mpr ⟨b,rfl,action,on,read⟩
  simp only [admissionActions,sel,menuActions]
  simp only [Menu.Snapshot.late,Menu.Snapshot.choose] at missing
  repeat' split at missing
  all_goals first | contradiction | simp_all


/-- This includes unsolicited menu selections, AX (including focus),
About and fullscreen records, queued input, and geometry staging. The
selected input may later create actions at runtime validation. -/
theorem Admitted.no_selection (h : Admitted s input t e) (absent : selection s input = none) :
    admissionActions s input = [] ∧
      t.runtime.host.route.activation = s.runtime.host.route.activation := by
  rw [h.delta]
  simp [admissionActions,absent]

theorem Admitted.accessibility {b : ByteArray} (h : Admitted s (.display b) t e)
    (action : Service.isAction b = true) :
    admissionActions s (.display b) = [] ∧
      t.runtime.host.route.activation = s.runtime.host.route.activation :=
  h.no_selection (by simp [selection,action])

theorem Admitted.not_display (h : Admitted s input t e) (other : ∀ b, input ≠ .display b) :
    admissionActions s input = [] ∧
      t.runtime.host.route.activation = s.runtime.host.route.activation := by
  apply h.no_selection
  cases input <;> first | rfl | exact False.elim (other _ rfl)

end LeanGtk.Mac.Backend
