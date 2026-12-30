import LeanGtk.App.LoginRun
import LeanGtk.App.LoginChange
import LeanGtk.App.LoginTurn.Machine

/-! # The end of a turn of the sign-in program in two runs (Plan.md §4.9 X-6, §4.11 C-5, review/PLAN.md §4b.turn)

`App/LoginTurn/Machine.lean` is for any program. Here it is used for two related machines of the sign-in program: the last steps
keep them related, the observer sees the same, and the check of the limits gives the same answer (`Related.closing`,
`Related.permit`). And there are no commands to carry out (`Bare.flush`).

No running code uses this module. -/

namespace LeanGtk.Login

open WindowRoster Windows Windows.History

variable {lim : Limits} {m n : Machine lim}

/-- Related machines are alike as machines of any program. -/
theorem Related.machine (same : Related m n) : m.Alike (Msg.Alike lim) n where
  windows o := by
    have at_ := same.windows o
    cases x : m.state.windows[o]? <;> cases y : n.state.windows[o]? <;> rw [x,y] at at_ <;> cases at_
    · exact .none
    · rename_i v w alike
      have rest := congrArg (fun u : WindowState Msg lim => ({u with host := v.host,tree := v.tree} : WindowState Msg lim)) alike.rest
      exact .some ⟨hostAlike_iff.mp alike.host,alike.tree,rest⟩
  size := same.size
  global := hostAlike_iff.mp same.global
  todo := by
    refine List.ext_getElem? fun i => ?_
    rw [List.getElem?_map,List.getElem?_map]
    have long := same.todo.1
    cases x : m.todo[i]? <;> cases y : n.todo[i]?
    · rfl
    · rw [List.getElem?_eq_none_iff,long,← List.getElem?_eq_none_iff,y] at x; cases x
    · rw [List.getElem?_eq_none_iff,← long,← List.getElem?_eq_none_iff,x] at y; cases y
    · rename_i a b
      obtain ⟨owner,input⟩ := same.todo.2 i a b x y
      obtain ⟨o,i⟩ := a
      obtain ⟨q,j⟩ := b
      cases (owner : o = q)
      refine congrArg (fun k => some (o,k)) ?_
      dsimp only at input ⊢
      cases input with
      | same => rfl
      | retry messages => exact messages.1
      | pasted => rfl
      | native => rfl
  rest declared := by
    have rest := congrArg (fun k : Machine lim => Windows.Machine.stripped declared k) (same.rest declared)
    exact rest

/-- Each window asks for the same shape of the pointer. -/
theorem Related.pointer (same : Related m n)
    (host : ∀ (o : Owner) v, m.state.windows[o]? = some v → Discreet lim v.cfg.host) (o : Owner) : m.pointer o = n.pointer o := by
  have at_ := same.windows o
  unfold Windows.Machine.pointer
  cases x : m.state.windows[o]? <;> cases y : n.state.windows[o]? <;> rw [x,y] at at_ <;> cases at_
  rename_i alike
  exact congrArg (fun p => (some p).getD .arrow) (alike.shown (host o _ x)).pointer

/-- What was done to both machines keeps them related. -/
theorem Related.closed (same : Related m n) {x y : Machine lim × Output Msg Empty} (closed : Closed (Msg.Alike lim) m n x y) :
    Related x.1 y.1 := by
  obtain ⟨pointed,clipboard,pastes,left,right⟩ := closed.machines
  rw [left,right]
  exact {same with
    settled := same.settled
    rest := fun d => congrArg (fun k : Machine lim => {k with pointed,clipboard,pastes}) (same.rest d)}

/-- Two alike reports, with related machines after them, look the same to the observer. -/
theorem Related.look_alike (same : Related m n)
    (host : ∀ (o : Owner) v, m.state.windows[o]? = some v → Discreet lim v.cfg.host) (call : LoginObserver.Call)
    {a b : Output Msg Empty} (out : a.Alike (Msg.Alike lim) b) :
    LoginObserver.look call a m = LoginObserver.look call b n := by
  rw [same.look host call a]
  have long : a.processed.length = b.processed.length := out.processed.1
  rw [out.rest]
  simp only [LoginObserver.look,long]

/-- **The last steps of a turn** of two related machines. -/
theorem Related.closing (same : Related m n)
    (host : ∀ (o : Owner) v, m.state.windows[o]? = some v → Discreet lim v.cfg.host)
    (profile : Option Restricted.Profile) (waits : Bool) {a b : Output Msg Empty} (out : a.Alike (Msg.Alike lim) b) :
    let x := Windows.closing profile (m,a) waits
    let y := Windows.closing profile (n,b) waits
    Related x.1 y.1 ∧ x.2.Alike (Msg.Alike lim) y.2 ∧ x.1.permit x.2 = y.1.permit y.2 ∧
      ∀ call, LoginObserver.look call x.2 x.1 = LoginObserver.look call y.2 y.1 := by
  have closed := closing_alike profile waits same.machine out fun _ => same.pointer host
  have after := same.closed closed
  refine ⟨after,closed.outputs,Windows.Machine.permit_alike after.machine closed.outputs,
    fun call => after.look_alike (fun o v here => ?_) call closed.outputs⟩
  obtain ⟨_,_,_,left,_⟩ := closed.machines
  rw [left] at here
  exact host o v here

/-! ## Commands -/

/-- **`Windows.flush`**: a machine without commands has none to carry out, so nothing at all is done. -/
theorem Bare.flush (bare : Bare m) (profile : Option Restricted.Profile) (out : Output Msg Empty) :
    flushCommands profile m out = (m,out) := by
  rw [flush_idle profile out bare.waiting]
  have none_ := bare.waiting
  obtain ⟨state,todo,pending,staged,weight⟩ := m
  obtain ⟨rfl,back⟩ := List.append_eq_nil_iff.mp none_
  cases List.reverse_eq_nil_iff.mp back
  congr 2
  exact Subsingleton.elim _ _

end LeanGtk.Login
