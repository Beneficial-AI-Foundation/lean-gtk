import LeanGtk.App.LoginTurn.Ends

/-! # Two related machines accept two inputs (Plan.md §4.9 X-6, §4.11 C-5, review/PLAN.md §4b.turn, row 1)

`Windows.accept` gives an input to its window, or to all. For two related machines and two inputs that may stand for each other
(`Input.Related`), both accept, with the same errors, and are related afterwards, or both refuse with the same error
(`accept_related`).

The actions of assistive technology need the most. The answer of a view to one does not depend on its private text, and the
password field has no action that sends an edit.

No running code uses this module. -/

namespace LeanGtk.Login

open WindowRoster Windows Windows.History

variable {lim : Limits} {m n : Machine lim}

/-! ## Assistive technology -/

-- What a window answers to an action of assistive technology.
private def offer (w : WindowState Msg lim) (a : Assist) : Option (Lifecycle.Owner × A11y.Reply Msg × Option Animation) :=
  if w.closing || w.closed then none else do
    let root ← w.host.route.root
    let token := Lifecycle.Owner.mk a.expected.id a.birth
    guard (Lifecycle.owner? w.host.route.session token.id == some token)
    let policy := w.accessibilityPolicy
    let node ← (A11y.nodes root).find? (·.id == token.id)
    guard (A11y.describe w.host.route.focus policy node == a.expected)
    let (reply,animation) ← (A11y.performTransaction root token.id a.request policy).toOption
    return (token,reply,animation)

private theorem offer_alike {v w : WindowState Msg lim} (same : WindowAlike v w) (host : Discreet lim v.cfg.host) (a : Assist) :
    offer v a = offer w a := by
  have rest {β : Type} (f : WindowState Msg lim → β) :
      f {v with host := {},tree := none} = f {w with host := {},tree := none} := congrArg f same.rest
  have policy : v.accessibilityPolicy = w.accessibilityPolicy := by
    simp only [Runtime.State.accessibilityPolicy,show v.cfg = w.cfg from rest (·.cfg),
      show v.subscriptions = w.subscriptions from rest (·.subscriptions)]
  have blind : v.accessibilityPolicy.Blind (veiled lim) := fun r => by
    rw [← Retained.veil_cover]
    exact host.focusable r
  have focus : v.host.route.focus = w.host.route.focus := congrArg (fun s => s.focus) same.host.route.rest
  have owner := same.host.route.session.owner
  have root := same.host.route.root
  unfold offer
  rw [show v.closing = w.closing from rest (·.closing),show v.closed = w.closed from rest (·.closed),← policy,focus]
  simp only [owner]
  cases x : v.host.route.root <;> cases y : w.host.route.root <;> rw [x,y] at root <;> try first | rfl | cases root
  rename_i p q
  have root : p.cover (veiled lim) = q.cover (veiled lim) := by
    rw [← LaidOut.veil_cover,← LaidOut.veil_cover]; exact Option.some.inj root
  have act := A11y.performTransaction_cover (veiled lim) p a.expected.id a.request _ blind
  rw [root,A11y.performTransaction_cover (veiled lim) q _ _ _ blind] at act
  have seen (r : LaidOut Msg lim) : ((A11y.nodes r).find? (·.id == a.expected.id)).map (A11y.describe w.host.route.focus v.accessibilityPolicy) =
      ((A11y.nodes (r.cover (veiled lim))).find? (·.id == a.expected.id)).map (A11y.describe w.host.route.focus v.accessibilityPolicy) := by
    rw [A11y.nodes_cover,List.find?_map,Option.map_map,show (fun t : LaidOut Msg lim => t.id == a.expected.id) ∘ LaidOut.cover (veiled lim) =
      fun t => t.id == a.expected.id from funext fun t => by simp only [Function.comp_apply,LaidOut.cover_id]]
    exact congrArg (Option.map · _) (funext fun t => (A11y.describe_cover _ _ _ blind t).symm)
  have view := (seen p).trans ((congrArg (fun r : LaidOut Msg lim => ((A11y.nodes r).find? (·.id == a.expected.id)).map
    (A11y.describe w.host.route.focus v.accessibilityPolicy)) root).trans (seen q).symm)
  dsimp only [bind,Option.bind_some]
  rw [act]
  cases l : (A11y.nodes p).find? (·.id == a.expected.id) <;> cases r : (A11y.nodes q).find? (·.id == a.expected.id) <;>
    rw [l,r] at view <;> try first | rfl | cases view
  have view := Option.some.inj view
  dsimp only [Option.bind_some]
  rw [view]

-- Copies of the private `assistReply` and `assist` of `App/Windows.lean`, equal to them by definition.
private def replied (m : Machine lim) (o : Owner) (a : Assist) :
    Option (WindowState Msg lim × Lifecycle.Owner × A11y.Reply Msg × Option Animation) :=
  let s := m.state
  if s.stopping || !s.roster.live o then none else
  match s.windows[o]? with
  | none => none
  | some w =>
    if w.closing || w.closed then none else do
    let root ← w.host.route.root
    let token := Lifecycle.Owner.mk a.expected.id a.birth
    guard (Lifecycle.owner? w.host.route.session token.id == some token)
    let policy := w.accessibilityPolicy
    let node ← (A11y.nodes root).find? (·.id == token.id)
    guard (A11y.describe w.host.route.focus policy node == a.expected)
    let (reply,animation) ← (A11y.performTransaction root token.id a.request policy).toOption
    return (w,token,reply,animation)

private def assisted (m : Machine lim) (o : Owner) (a : Assist) : Machine lim :=
  match replied m o a with
  | none => m
  | some (_,token,.message msg,animation) => {m with todo := [(o,.retry [⟨msg,some token,animation⟩])]}
  | some (w,_,.focus id,_) =>
    {m with state.windows := m.state.windows.insert o {w with focus := some id,dirty := true}}

private theorem accept_assisted (m : Machine lim) (o : Owner) (a : Assist) :
    accept m (.assist o a) = match m.state.roster.owners.head? with
      | some _ => .ok (assisted m o a,[])
      | none => .error (.notFound "application has exited") := by
  unfold Windows.accept
  dsimp only
  cases m.state.roster.owners.head? with
  | none => rfl
  | some first =>
    refine congrArg (fun t => (Except.ok (t,[]) : Result (Machine lim × List Error))) ?_
    unfold assisted
    with_unfolding_all rfl

private theorem replied_offer (m : Machine lim) (o : Owner) (a : Assist) :
    replied m o a = if m.state.stopping || !m.state.roster.live o then none else
      m.state.windows[o]?.bind fun w => (offer w a).map (w,·) := by
  unfold replied
  dsimp only
  split
  · rfl
  cases m.state.windows[o]? with
  | none => rfl
  | some w =>
    dsimp only [Option.bind_some]
    unfold offer
    split
    · rfl
    simp only [bind,pure,Option.map_bind,Function.comp_def,Option.map_some]

end LeanGtk.Login
