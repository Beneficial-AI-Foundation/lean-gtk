import LeanGtk.App.LoginRelation

/-! # Related machines show the same (Plan.md §4.9 X-6, §4.11 C-5, review/PLAN.md §4b.frame)

`Login.Related` compares two machines after `veil` has put bullets in the place of the private text of every
view. This file shows that nobody who looks at the windows can do better. What is drawn, placed and listed
depends on a view **only through its veiled form**:

* what a window shows now: picture, title, focus, accessibility tree and shape of the pointer (`WindowAlike.shown`);
* what it shows after the next publication, in its ordinary place or in full screen, with an error or without
  (`WindowAlike.publish`);
* and the views of the program itself are equal once veiled (`scene_alike`).

The lemmas are about any view and stand beside the functions that they speak of (`…_cover`, `…_alike`).

Two functions of the host's configuration get the whole view, with the private text: the one for the focus and
the one for the pointer. `Discreet` asks that they do not look at it.

No running code uses this module.
-/

namespace LeanGtk.Login

variable {lim : Limits}

/-- **What the host must leave out.** The functions of the configuration that decide which views take the focus
and which take the pointer do not look at a private text. They get the same view with bullets, and must answer the
same. -/
structure Discreet (lim : Limits) (cfg : Host.Config Msg lim) : Prop where
  focusable : ∀ r : Retained Msg, cfg.routing.focusable (r.veil lim) = cfg.routing.focusable r
  accept : ∀ r : Retained Msg, cfg.routing.accept (r.veil lim) = cfg.routing.accept r

/-- The ordinary configuration is discreet. -/
theorem Discreet.default : Discreet lim {} where
  focusable r := by
    rw [Retained.veil_cover]
    exact A11y.Policy.blind (veiled lim) r
  accept r := by
    rw [Retained.veil_cover]
    change HitTarget.defaultAccept _ = HitTarget.defaultAccept r
    simp only [HitTarget.defaultAccept,Retained.cover_kind,Retained.cover_handlers,Handlers.cover]

private theorem veil_eq_cover : (LaidOut.veil : LaidOut Msg lim → LaidOut Msg lim) = LaidOut.cover (veiled lim) :=
  funext LaidOut.veil_cover

/-- What a window shows now. -/
structure SameLook (v w : Windows.WindowState Msg lim) : Prop where
  title : v.title = w.title
  /-- The pixels, and all that is kept for the next picture. -/
  front : v.front = w.front
  focus : v.host.route.focus = w.host.route.focus
  /-- The accessibility tree with the policy that is configured. -/
  accessibility : v.accessibility = w.accessibility
  pointer : v.pointer = w.pointer
  /-- The tree with any other policy that does not look at a private text, such as the ordinary one. -/
  policies : ∀ policy : A11y.Policy Msg, policy.Blind (veiled lim) →
    v.host.route.root.map (fun root => A11y.derive root v.host.route.focus policy) =
      w.host.route.root.map fun root => A11y.derive root w.host.route.focus policy

private theorem derive_alike {a b : Option (LaidOut Msg lim)} (root : a.map LaidOut.veil = b.map LaidOut.veil)
    (focus : Option NodeId) (policy : A11y.Policy Msg) (blind : policy.Blind (veiled lim)) :
    a.map (fun root => A11y.derive root focus policy) = b.map fun root => A11y.derive root focus policy := by
  have one (x : Option (LaidOut Msg lim)) : x.map (fun root => A11y.derive root focus policy) =
      (x.map LaidOut.veil).map fun root => A11y.derive root focus policy := by
    cases x with
    | none => rfl
    | some r => simp only [Option.map_some,LaidOut.veil_cover,A11y.derive_cover _ r focus policy blind]
  rw [one,one b,root]

private theorem shape_alike {α : Type} {a b : Route.State Msg lim α} (same : a.Alike b)
    (input : Retained Msg → Bool) (blind : ∀ r, input (r.veil lim) = input r) : Route.shape input a = Route.shape input b := by
  have rest {β : Type} (f : Route.State Msg lim α → β) : f a.bare = f b.bare := congrArg f same.rest
  have pointer : a.pointer = b.pointer := rest (·.pointer)
  have stream : a.stream = b.stream := rest (·.stream)
  have grab := same.grab
  have root := same.root
  have blind (r : Retained Msg) : input (r.cover (veiled lim)) = input r := by rw [← Retained.veil_cover,blind]
  unfold Route.shape
  rw [pointer,stream]
  cases x : a.grab <;> cases y : b.grab <;> simp only [x,y,Option.map_some,Option.map_none,reduceCtorEq] at grab
  · dsimp only
    cases p : a.root <;> cases q : b.root <;> simp only [p,q,Option.map_some,Option.map_none,reduceCtorEq] at root
    · rfl
    · rename_i r s
      have root := Option.some.inj root
      cases b.pointer with
      | none => rfl
      | some at_ =>
        dsimp only
        rw [← Pointing.over_cover (veiled lim) input blind r,← LaidOut.veil_cover,root,LaidOut.veil_cover,
          Pointing.over_cover (veiled lim) input blind s]
  · rename_i h k
    have target : h.recipient.target.veil = k.recipient.target.veil :=
      congrArg (fun z => z.recipient.target) (Option.some.inj grab)
    dsimp only
    rw [← Pointing.held_cover (veiled lim) h.recipient.target,← HitTarget.veil_cover,target,HitTarget.veil_cover,
      Pointing.held_cover]

/-- **Two related windows look the same now.** -/
theorem WindowAlike.shown {v w : Windows.WindowState Msg lim} (same : WindowAlike v w)
    (host : Discreet lim v.cfg.host) : SameLook v w := by
  have rest {β : Type} (f : Windows.WindowState Msg lim → β) :
      f {v with host := {},tree := none} = f {w with host := {},tree := none} := congrArg f same.rest
  have cfg : v.cfg = w.cfg := rest (·.cfg)
  have subs : v.subscriptions = w.subscriptions := rest (·.subscriptions)
  have closed : v.closed = w.closed := rest (·.closed)
  have focus : v.host.route.focus = w.host.route.focus := congrArg (fun s => s.focus) same.host.route.rest
  have policy : v.accessibilityPolicy = w.accessibilityPolicy := by
    simp only [Runtime.State.accessibilityPolicy,cfg,subs]
  have blind : v.accessibilityPolicy.Blind (veiled lim) := fun r => by
    rw [← Retained.veil_cover]
    exact host.focusable r
  refine ⟨rest (·.title),rest (·.front),focus,?_,?_,fun policy blind => ?_⟩
  · unfold Runtime.State.accessibility
    rw [← policy,← focus]
    exact derive_alike same.host.route.root _ _ blind
  · unfold Runtime.State.pointer
    rw [closed,← cfg,shape_alike same.host.route _ host.accept]
  · rw [← focus]
    exact derive_alike same.host.route.root _ _ blind

/-- The windows of two related machines give one list of accessibility trees, which is what
`LoginObserver.trees` reports. -/
theorem Related.trees {m n : Machine lim} (same : Related m n)
    (host : ∀ (o : WindowRoster.Owner) v, m.state.windows[o]? = some v → Discreet lim v.cfg.host) :
    (m.state.roster.owners.map fun o => (o,m.state.windows[o]?.bind (·.accessibility))) =
      n.state.roster.owners.map fun o => (o,n.state.windows[o]?.bind (·.accessibility)) := by
  have roster : m.state.roster = n.state.roster := by
    have rest := congrArg (fun m : Machine lim => m.state.roster) (same.rest m.state.declared)
    exact rest
  rw [roster]
  refine List.map_congr_left fun o _ => congrArg (o,·) ?_
  have w := same.windows o
  cases x : m.state.windows[o]? <;> cases y : n.state.windows[o]? <;> rw [x,y] at w
  · cases w
  · cases w
  · cases w with | some h => exact (h.shown (host o _ x)).accessibility

/-- Two related windows have the same reasons to draw, and the same to draw it from. -/
theorem WindowAlike.ready {v w : Windows.WindowState Msg lim} (same : WindowAlike v w) : v.Ready (veiled lim) w := by
  have rest {β : Type} (f : Windows.WindowState Msg lim → β) :
      f {v with host := {},tree := none} = f {w with host := {},tree := none} := congrArg f same.rest
  have route := same.host.route
  have tree := same.tree
  have root := route.root
  rw [show Retained.veil (μ := Msg) lim = Retained.cover (veiled lim) from funext Retained.veil_cover] at tree
  rw [veil_eq_cover] at root
  have queue : v.host.queue.items.isEmpty = w.host.queue.items.isEmpty := by
    have long := same.host.queue.1
    simp only [Array.length_toList] at long
    simp only [Array.isEmpty,long]
  exact {
    cfg := rest (·.cfg), animation := rest (·.animation), transitions := rest (·.transitions)
    front := rest (·.front), tree, title := rest (·.title), scrollFix := rest (·.scrollFix), queue
    closed := rest (·.closed), closing := rest (·.closing), dirty := rest (·.dirty), renewal := rest (·.renewal)
    route := ⟨⟨route.ids,route.frame,route.births⟩,root,congrArg (fun s => s.scrollTo) route.rest,
      congrArg (fun s => s.barDrag) route.rest⟩ }

/-- **Two related windows with two related views show the same next**, whatever they subscribe to: the same
rectangles with the same pixels, the same title, and the same things kept for the picture after it. If one cannot
draw its view, the other cannot either. -/
theorem WindowAlike.publish {v w : Windows.WindowState Msg lim} (same : WindowAlike v w) {a b : WindowSpec Msg}
    (views : DeclaredAlike lim a b) (subs subs' : List (Sub Msg)) :
    (Runtime.publishWindow .ordinary v a subs).Alike (veiled lim) (Runtime.publishWindow .ordinary w b subs') := by
  have content := views.content
  rw [show Node.veil (μ := Msg) lim = Node.cover (veiled lim) from funext Node.veil_cover] at content
  exact Runtime.publishWindow_alike same.ready (congrArg (fun x => x.title) views.rest)
    (congrArg (fun x => x.options) views.rest) content subs subs'

/-- Two password fields that show the same number of bullets and have the same private text up to `g`. -/
theorem secure_alike {μ : Type} (g : String → String) (label : String) (x y : Binding String μ)
    (set : x.set = y.set) (text : A11y.masked x.get = A11y.masked y.get) (secret : g x.get = g y.get) :
    (SecureField label x).one.cover g = (SecureField label y).one.cover g := by
  have shape (t : Binding String μ) : (SecureField label t).one.cover g =
      {kind := .textField
       props := {label := if label.trimAscii.isEmpty then "Password" else label
                 text := A11y.masked t.get, accessibilityRole := some .secureField
                 pointer := some fun _ => some .text}
       handlers := {secretInput := some (fun _ => g t.get)
                    onChange := some (fun s => t.set (Field.singleLine s))}} := by
    rw [Node.cover_eq,show (SecureField label t).one.children = #[] from rfl,Array.map_empty]
    rfl
  rw [shape,shape,set,text,secret]

private theorem field_alike {a b : Secret} (same : a.Alike lim b) (label : String) (changed : Secret → Msg) :
    (a.field label changed).one.cover (veiled lim) = (b.field label changed).one.cover (veiled lim) := by
  unfold Secret.Alike Secret.shown at same
  rw [Node.veil_cover,Node.veil_cover] at same
  unfold Secret.field at same ⊢
  have unveil (n : Node Unit) : (n.cover (veiled lim)).handlers.secretInput.map (· ()) =
      (n.handlers.secretInput.map (· ())).map (veiled lim) := by
    rw [Node.cover_eq]
    cases h : n.handlers.secretInput <;> simp [Handlers.cover,h]
  have secret := congrArg (fun n => n.handlers.secretInput.map (· ())) same
  dsimp only at secret
  rw [unveil,unveil,SecureField.initial,SecureField.initial] at secret
  have text := congrArg (fun n => n.props.text) same
  dsimp only at text
  rw [Node.cover_eq,Node.cover_eq] at text
  exact secure_alike _ label _ _ rfl text (Option.some.inj secret)

-- The window with the password field, around the node of that field.
private def around (account : String) (failed : Bool) (number : Nat) (field : Node Msg) : Node Msg :=
  {kind := .padding, props := {padding := .uniform 16}, children := #[
    {kind := .vstack, props := {spacing := 10, alignment := {horizontal := .center}}, children := #[
      (Text s!"Account: {account}").one, field.keyed number,
      (Text (if failed then "Wrong password." else "Enter your password.")).one,
      (HStack (spacing := 8) do
        Button "Sign in" Msg.submit
        Button "Cancel" (Msg.act .cancel)).one]}]}

private theorem around_alike (account : String) (failed : Bool) (number : Nat) (g : String → String) {x y : Node Msg}
    (same : x.cover g = y.cover g) :
    (around account failed number x).cover g = (around account failed number y).cover g := by
  have key (n : Node Msg) : (n.keyed number).cover g = (n.cover g).keyed number := by
    rw [Node.cover_eq,Node.cover_eq]
    rfl
  have outer (n : Node Msg) : (around account failed number n).cover g =
      {around account failed number n with
        children := (around account failed number n).children.map (Node.cover g)} := by
    rw [Node.cover_eq]
    rfl
  have inner (k : NodeKind) (p : NodeProps) (c : Array (Node Msg)) :
      Node.cover g {kind := k, props := p, children := c} = {kind := k, props := p, children := c.map (Node.cover g)} := by
    rw [Node.cover_eq]
    rfl
  rw [outer,outer]
  simp only [around,List.map_toArray,List.map_cons,List.map_nil,inner,key,same]

private theorem main_alike (account : String) (s : Public) {a b : Secret} (secret : a.Alike lim b) :
    (main account ⟨s,a⟩).nodes.map (Node.veil lim) = (main account ⟨s,b⟩).nodes.map (Node.veil lim) := by
  have field := field_alike secret "Password" (Msg.typed s.field)
  rw [show Node.veil (μ := Msg) lim = Node.cover (veiled lim) from funext Node.veil_cover]
  obtain ⟨phase,failed,number⟩ := s
  cases phase with
  | signedIn =>
    have same : (main account ⟨⟨.signedIn,failed,number⟩,a⟩).nodes =
        (main account ⟨⟨.signedIn,failed,number⟩,b⟩).nodes := rfl
    rw [same]
  | signedOut =>
    have shape (x : Secret) : (main account ⟨⟨.signedOut,failed,number⟩,x⟩).nodes =
        #[around account failed number (x.field "Password" (Msg.typed number)).one] := rfl
    rw [shape,shape]
    simp only [List.map_toArray,List.map_cons,List.map_nil]
    rw [around_alike account failed number _ field]

private theorem windows_alike (title second : String) (key : WindowKey) {p q : View Msg} (r : View Msg)
    (same : p.nodes.map (Node.veil lim) = q.nodes.map (Node.veil lim)) :
    Pairs (DeclaredAlike lim) ((Window title p).addWindow key second r).windows
      ((Window title q).addWindow key second r).windows := by
  refine ⟨rfl,fun i v w x y => ?_⟩
  match i with
  | 0 =>
    obtain rfl := Option.some.inj x
    obtain rfl := Option.some.inj y
    exact ⟨same,rfl⟩
  | 1 =>
    obtain rfl := Option.some.inj x
    obtain rfl := Option.some.inj y
    exact ⟨rfl,rfl⟩
  | i+2 => cases x

/-- **All views of the program.** Two models that show the same, with secrets that look the same in the field, declare
windows that differ in the private text alone. -/
theorem scene_alike (account : String) (c d : String → Outcome) {a b : Model} (shown : a.shown = b.shown)
    (secret : a.secret.Alike lim b.secret) :
    Pairs (DeclaredAlike lim) ((program account c).scene a).windows ((program account d).scene b).windows := by
  obtain ⟨s,a⟩ := a
  obtain ⟨_,b⟩ := b
  obtain rfl : s = _ := shown
  exact windows_alike _ _ _ _ (main_alike account s secret)

end LeanGtk.Login
