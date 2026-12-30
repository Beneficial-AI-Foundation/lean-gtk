import LeanGtk.Spec.Security.MenuActivationKeys

/-! # The token of a command chosen in the window (Plan.md §4.11 C-1, §4.6 H-7)

What the router does with one event is proved beside it (`Route.native_shortcut`, `Route.native_widget`,
`Route.native_tap`, `Route.batch_plain`). Here is the way from a table of commands to the router. -/

namespace LeanGtk.Proofs
open MenuCommands

variable {σ μ : Type}

private theorem ledger_token {lim : Limits} {α : Type} (s : Route.State μ lim α) (now : Instant) (e : Event)
    (out : Route.Output μ lim α) (user : Activation.genuine e = true)
    (kept : out.state.activation = ((s.activation.tick lim now).observe e).1) :
    ∃ token, ((s.activation.tick lim now).observe e).2 = some token ∧ Spec.TokenOf s now e out token := by
  have same := (s.activation.tick lim now).choose_observe e .key user rfl
  obtain ⟨_,token,issued,serial,recorded,accepted⟩ :=
    (s.activation.tick lim now).choose_minted lim .key rfl
  rw [same] at issued recorded accepted
  refine ⟨token,issued,?_,serial,?_,?_⟩
  · rw [kept,← issued]
  · rw [kept]; exact recorded
  · rw [kept]; exact accepted

private theorem key_user {k : KeyEvent} (down : k.down = true) (first : k.repeat = false) :
    Activation.genuine ⟨.key k,false⟩ = true := by simp [Activation.genuine,down,first]

private theorem sent (cmd : Command σ μ) (token : UserActivation) :
    Route.chosen (some token) cmd.activated cmd.message = Spec.sentBy cmd token := by
  unfold Route.chosen Spec.sentBy
  cases cmd.activated <;> rfl

private def functions (rows : List (Row μ)) : List (Option (UserActivation → μ)) :=
  rows.filterMap fun r => r.binding.map fun _ => r.activated

-- The same binding is found with and without the token, and it is that of a row.
private theorem find_told (token : UserActivation) (k : KeyEvent) (scope : Shortcut.Scope)
    (rows : List (Row μ)) :
    match (rows.filterMap Row.binding).find? (Shortcut.accepts k scope) with
    | none => (Route.tellKeys (some token) (rows.filterMap Row.binding) (functions rows)).find?
        (Shortcut.accepts k scope) = none
    | some b => ∃ r ∈ rows, r.binding = some b ∧
        (Route.tellKeys (some token) (rows.filterMap Row.binding) (functions rows)).find?
          (Shortcut.accepts k scope) =
            some {b with message := Route.chosen (some token) r.activated b.message} := by
  induction rows with
  | nil => rfl
  | cons r rows ih =>
    unfold functions at ih ⊢
    cases bound : r.binding with
    | none =>
      simp only [List.filterMap_cons,bound,Option.map_none]
      split at ih <;> rename_i eq <;> rw [eq]
      · exact ih
      · obtain ⟨x,mem,rest⟩ := ih
        exact ⟨x,List.mem_cons_of_mem _ mem,rest⟩
    | some b =>
      simp only [List.filterMap_cons,bound,Option.map_some,Route.tellKeys,List.find?_cons]
      have same : Shortcut.accepts k scope
          {b with message := Route.chosen (some token) r.activated b.message} =
          Shortcut.accepts k scope b := rfl
      rw [same]
      cases Shortcut.accepts k scope b with
      | true => exact ⟨r,List.mem_cons_self,bound,rfl⟩
      | false =>
        dsimp only
        split at ih <;> rename_i eq <;> rw [eq]
        · exact ih
        · obtain ⟨x,mem,rest⟩ := ih
          exact ⟨x,List.mem_cons_of_mem _ mem,rest⟩

private theorem resolve_told (model : σ) (cmds : List (Command σ μ)) (token : UserActivation)
    (k : KeyEvent) (scopes : List Shortcut.Scope) :
    let set := (MenuCommands.build model cmds).commands
    let told : Shortcut.Table μ :=
      {set.shortcuts with bindings := Route.tellKeys (some token) set.shortcuts.bindings set.activated.keys}
    match Shortcut.resolve set.shortcuts scopes k with
    | none => Shortcut.resolve told scopes k = none
    | some b => ∃ cmd ∈ cmds, (cmd.row model).binding = some b ∧ Shortcut.resolve told scopes k =
        some {b with message := Route.chosen (some token) cmd.activated b.message} := by
  intro set told
  unfold Shortcut.resolve
  induction scopes with
  | nil => rfl
  | cons scope scopes ih =>
    have here := find_told token k scope (cmds.map (·.row model))
    simp only [List.findSome?_cons]
    have plain : Shortcut.lookup set.shortcuts k scope =
      ((cmds.map (·.row model)).filterMap Row.binding).find? (Shortcut.accepts k scope) := rfl
    have other : Shortcut.lookup told k scope =
      (Route.tellKeys (some token) ((cmds.map (·.row model)).filterMap Row.binding)
        (functions (cmds.map (·.row model)))).find? (Shortcut.accepts k scope) := rfl
    rw [plain,other]
    split at here
    · rename_i no
      rw [no,here]
      exact ih
    · rename_i b yes
      obtain ⟨r,mem,bound,found⟩ := here
      obtain ⟨cmd,own,rfl⟩ := List.mem_map.mp mem
      rw [yes,found]
      exact ⟨cmd,own,bound,rfl⟩

private theorem during_shortcuts {α : Type} {lim : Limits} (cfg : Route.Config μ lim α)
    (token : UserActivation) (set : CommandSet μ) (installed : cfg.commands = set) :
    (cfg.during (some token)).shortcuts = {set.shortcuts with
      bindings := Route.tellKeys (some token) set.shortcuts.bindings set.activated.keys} := by
  subst installed
  rfl

private theorem winner_enabled {t : Shortcut.Table μ} {scopes : List Shortcut.Scope} {k : KeyEvent}
    {b : Shortcut.Binding μ} (won : Shortcut.resolve t scopes k = some b) : b.enabled = true := by
  obtain ⟨_,_,_,_,⟨ok,_⟩,_⟩ := (Shortcut.first ..).mp won
  simp only [Shortcut.accepts,Bool.and_eq_true] at ok
  exact ok.1.1.2

private theorem bound {r : Row μ} {b : Shortcut.Binding μ} (h : r.binding = some b) :
    b.message = r.item.message ∧ b.enabled = r.item.enabled := by
  obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨rfl,rfl⟩

/-- The resolved binding belongs to a command, and the router sends its message (C-1, H-7). -/
theorem menu_keys_shortcut : Spec.menu_keys_shortcut := by
  intro σ μ α lim cfg s now k model cmds b table e out installed still typed field down first plain won
  obtain ⟨token,issued,_⟩ := ledger_token s now e
    ({state := {s with activation := ((s.activation.tick lim now).observe e).1}} : Route.Output μ lim α)
    (key_user down first) rfl
  have told := resolve_told model cmds token k (Route.scopes (Route.focused s))
  dsimp only at told
  rw [show Shortcut.resolve (MenuCommands.build model cmds).commands.shortcuts _ k = some b from won] at told
  obtain ⟨cmd,mem,own,found⟩ := told
  have run := Route.native_shortcut cfg s now k still typed field down plain
    {b with message := Route.chosen (some token) cmd.activated b.message}
    (by
      rw [show ((s.activation.tick lim now).observe ⟨.key k,false⟩).2 = some token from issued,
        during_shortcuts cfg token _ installed]
      exact found)
  obtain ⟨token',issued',ok⟩ := ledger_token s now e out (key_user down first) run.2
  cases issued.symm.trans issued'
  refine ⟨cmd,mem,own,(bound own).2.symm.trans (winner_enabled won),token,ok,?_⟩
  refine run.1.trans ?_
  rw [show ((s.activation.tick lim now).observe ⟨.key k,false⟩).2 = some token from issued]
  dsimp only
  rw [(bound own).1]
  exact congrArg (· :: _) (sent cmd token)

-- A row of a table with its command, and what the router finds for it.
private theorem item_command (model : σ) (cmds : List (Command σ μ)) (shown : Row μ → Bool)
    (item : Menu.Item μ) (mem : item ∈ (MenuCommands.build model cmds).items shown) :
    ∃ cmd ∈ cmds, shown (cmd.row model) = true ∧
      item = {(cmd.row model).item with origin := item.origin} ∧
      item.node.props.command.bind (MenuCommands.build model cmds).commands.activated.find =
        cmd.activated := by
  obtain ⟨⟨r,i⟩,chosen,rfl⟩ := List.mem_map.mp mem
  obtain ⟨own,ok⟩ := List.mem_filter.mp chosen
  have at' : (MenuCommands.build model cmds).rows[i]? = some r := List.mem_zipIdx_iff_getElem?.mp own
  have row : r ∈ (MenuCommands.build model cmds).rows := List.mem_of_getElem? at'
  obtain ⟨cmd,listed,rfl⟩ := List.mem_map.mp row
  refine ⟨cmd,listed,ok,rfl,?_⟩
  have found : (MenuCommands.build model cmds).commands.activated.rows[i]? =
      some ((cmd.row model).ref i,(cmd.row model).activated) := by
    simp only [Table.commands,List.getElem?_map,List.getElem?_zipIdx,at',Option.map_some]
    simp
  change ChosenCommands.find _ ((cmd.row model).ref i) = _
  unfold ChosenCommands.find
  rw [show ((cmd.row model).ref i).index = i from rfl,found]
  simp [Command.row]

private theorem row_told {α : Type} {lim : Limits} (cfg : Route.Config μ lim α) (model : σ)
    (cmds : List (Command σ μ)) (shown : Row μ → Bool) (item : Menu.Item μ)
    (installed : cfg.commands = (MenuCommands.build model cmds).commands)
    (mem : item ∈ (MenuCommands.build model cmds).items shown) (on : item.enabled = true)
    (t : HitTarget μ lim) (props : t.node.source.props = item.node.props)
    (handlers : t.node.source.handlers = item.node.handlers) :
    t.handlers.onTap = some item.message ∧
    ∃ cmd ∈ cmds, item = {(cmd.row model).item with origin := item.origin} ∧
      ∀ token, cfg.told (some token) t item.message = Spec.sentBy cmd token := by
  refine ⟨?_,?_⟩
  · change t.node.source.handlers.onTap = _
    rw [handlers]
    simp [Menu.Item.node,on]
  · obtain ⟨cmd,mem,_,eq,found⟩ := item_command model cmds shown item mem
    refine ⟨cmd,mem,eq,fun token => ?_⟩
    unfold Route.Config.told
    rw [props,installed,found,← sent cmd token]
    exact congrArg (Route.chosen (some token) cmd.activated) (congrArg Menu.Item.message eq)

/-- The handler of the focused row answers with the function of its command (C-1, H-7). -/
theorem menu_keys_row_key : Spec.menu_keys_row_key := by
  intro σ μ α lim cfg s now k model cmds shown item t table e out installed default still typed field
    down first plain bare press mem on props handlers here ordinary lost
  obtain ⟨token,issued,_⟩ := ledger_token s now e
    ({state := {s with activation := ((s.activation.tick lim now).observe e).1}} : Route.Output μ lim α)
    (key_user down first) rfl
  obtain ⟨tap,cmd,mem,eq,told⟩ := row_told cfg model cmds shown item installed mem on t props handlers
  have none' := resolve_told model cmds token k (Route.scopes (some t))
  dsimp only at none'
  rw [show Shortcut.resolve (MenuCommands.build model cmds).commands.shortcuts _ k = none from lost] at none'
  have run := Route.native_widget cfg s now k still typed field down plain first bare press t here
    ordinary default item.message tap
    (by
      rw [show ((s.activation.tick lim now).observe ⟨.key k,false⟩).2 = some token from issued,
        during_shortcuts cfg token _ installed]
      exact none')
  obtain ⟨token',issued',ok⟩ := ledger_token s now e out (key_user down first) run.2
  cases issued.symm.trans issued'
  refine ⟨cmd,mem,eq,token,ok,run.1.trans ?_⟩
  rw [show ((s.activation.tick lim now).observe ⟨.key k,false⟩).2 = some token from issued,told]

/-- The same for the release that completes a click (C-1, H-7). -/
theorem menu_keys_row_button : Spec.menu_keys_row_button := by
  intro σ μ α lim cfg s now root p q r b model cmds shown item table e out installed default drawn still
    free unclaimed up held clamped mem on ok props handlers free' given
  obtain ⟨tap,cmd,mem,eq,told⟩ := row_told cfg model cmds shown item installed mem on r.target props handlers
  have run := Route.native_tap cfg s now root p q r b drawn still free unclaimed up held clamped ok
    default item.message tap free' given
  have user : Activation.genuine e = true := by
    have action : q.action = .up b := by
      simp only [RawEvent.clamp,RawEvent.pointer.injEq] at clamped
      rw [← clamped]
      exact up
    obtain ⟨_,_,_,_⟩ := q
    cases action
    rfl
  obtain ⟨token,issued,ok⟩ := ledger_token s now e out user run.2
  refine ⟨cmd,mem,eq,token,ok,?_⟩
  have sent := run.1
  rw [show ((s.activation.tick lim now).observe ⟨.pointer q,false⟩).2 = some token from issued,told] at sent
  exact sent

/-- Without a token, or without a function, the policies of the event are the same (C-1, V-10). -/
theorem menu_keys_plain : Spec.menu_keys_plain := by
  refine ⟨fun μ α lim cfg s now raw quiet => Route.batch_plain cfg s now raw (.inl quiet),?_⟩
  intro σ μ α lim cfg s now raw model cmds installed silent
  refine Route.batch_plain cfg s now raw (.inr ?_)
  rw [installed]
  have row (r) (h : r ∈ (MenuCommands.build model cmds).rows) : r.activated = none := by
    obtain ⟨cmd,mem,rfl⟩ := List.mem_map.mp h
    exact silent cmd mem
  refine ⟨fun f h => ?_,fun ref => ?_⟩
  · obtain ⟨r,mem,eq⟩ := List.mem_filterMap.mp h
    obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp eq
    exact row r mem
  · unfold ChosenCommands.find
    split
    · rename_i own f found
      obtain ⟨⟨r,i⟩,mem,eq⟩ := List.mem_map.mp (List.mem_of_getElem? found)
      cases eq
      rw [row r (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp mem))]
      split <;> rfl
    · rfl

/-- Rows are found by their index, and a table through its subscription or its installation (H-7). -/
theorem menu_keys_table : Spec.menu_keys_table := by
  intro σ μ α lim model cmds table
  refine ⟨fun shown item mem => ?_,fun scopes k b won => winner_enabled won,fun cfg subs => ⟨rfl,?_⟩⟩
  · obtain ⟨cmd,mem,ok,eq,found⟩ := item_command model cmds shown item mem
    refine ⟨cmd,mem,ok,eq,found,fun off token n handlers => ?_⟩
    have none' : n.source.handlers.onTap = none := by
      rw [handlers,eq]
      simp [Menu.Item.node,Command.row,off]
    unfold Route.tellRow
    split
    · exact none'
    · simp [none']
  · intro no
    have nothing : (table.install cfg).subscriptions.findSome?
        (fun | .commands set => some set | _ => none) = none := by
      refine List.findSome?_eq_none_iff.mpr fun sub mem => ?_
      cases sub <;> first | rfl | exact absurd mem (no _)
    unfold Route.Config.commands
    exact congrArg (Option.getD · _) nothing

end LeanGtk.Proofs
