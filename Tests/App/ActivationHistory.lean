import LeanGtk.App.HistoryReplay
import LeanGtk.View.Primitives
import Tests.Kit.Suite

/-! # Interleaved activation history (review/PLAN.md §3b, Plan.md §4.11 C-1)

Keep the actual initialized prefixes. A shared application deliberately submits a sibling's
token, a retired generation's token and an expired token while fresh gestures are available.
Check both the command and the receipt so dropping a command cannot count as refusal. -/

namespace Tests.App.ActivationHistory
open LeanGtk LeanGtk.Windows LeanGtk.Windows.History

private def lim := Limits.default
private abbrev Model := List UserActivation
private abbrev Cfg := Runtime.Config UserActivation lim
private abbrev Owner := WindowRoster.Owner
private def doc := WindowKey.named "document"
private def a : Owner := ⟨.main,1⟩
private def b : Owner := ⟨doc,1⟩

-- The first three presses alternate A, B, A. The fourth tries B's old token in its replacement.
-- The fifth copies there with fresh authority. Later presses retry A's original token.
private def app : Program Model UserActivation Empty Unit where
  init := ([],[])
  scene _ := (Window "Main" (Text "A")).addWindow doc "Document" (Text "B")
  subscriptions _ := [.activated fun _ t => t]
  update t ts :=
    let offered := match ts.length with
      | 0 | 2 | 4 => t
      | 3 => ts[1]?.getD t
      | _ => ts.head?.getD t
    (ts ++ [t],[.clipboardWrite offered "test"])

private structure Prefix (cfg : Cfg) where
  m : Machine Model UserActivation Empty Unit lim
  entries : List (Entry Model UserActivation Empty Unit lim)
  legal : Run none app cfg .ordinary false m entries

private def beginRun (cfg : Cfg) : Option (Prefix cfg) :=
  match ok : launch none app cfg .ordinary false with
  | .ok (m,out) => some ⟨m,[⟨none,.start out,m⟩],.start ok⟩
  | .error _ => none

variable {cfg : Cfg}

private def Prefix.settle (r : Prefix cfg) : Nat → Option (Prefix cfg)
  | 0 => none
  | n+1 =>
    if r.m.busy then
      match ok : proceed none app r.m .ordinary with
      | (m,out) =>
        let next : Prefix cfg := ⟨m, r.entries ++ [⟨some r.m,.resume out,m⟩],.resume r.legal ok⟩
        next.settle n
    else some r

private def Prefix.send (r : Prefix cfg) (i : Windows.Input UserActivation Unit) :
    Option (Prefix cfg) :=
  match ok : advance none app r.m i .ordinary with
  | .ok (m,out) =>
    let next : Prefix cfg := ⟨m,r.entries ++ [⟨some r.m,.step i out,m⟩],.step r.legal ok⟩
    next.settle 10
  | .error _ => none

private def press (o : Owner) (n : UInt32) : Windows.Input UserActivation Unit :=
  .native o (.key {physical := n, logical := .tab, down := true})

private def Prefix.rejectOld (r : Prefix cfg) : Option (Prefix cfg) :=
  match bad : advance none app r.m (press b 4) .ordinary with
  | .error err =>
    some ⟨r.m,r.entries ++ [⟨some r.m,.rejected (.input (press b 4) err),r.m⟩],
      .rejected r.legal (.input bad)⟩
  | .ok _ => none

private def Prefix.actions (r : Prefix cfg) (o : Owner) :=
  traceActions none .ordinary app cfg false r.entries o

private def Prefix.matchesReplay (r : Prefix cfg) (o : Owner) (now : Nat)
    (valid : List UserActivation) : Bool := Id.run do
  let some live := ledger? r.m o | return false
  let replay := Activation.Trace.replay lim (r.actions o)
  return live.now == now && replay.now == now && live.issued == replay.issued &&
    live.issued ≤ r.m.state.serial && r.m.state.model.all fun t =>
      live.accepts lim t == valid.contains t && replay.accepts lim t == valid.contains t

private def Prefix.gesture (r : Prefix cfg) (o : Owner) (n : UInt32)
    (serial : Nat) (allow : Bool) : Option (Prefix cfg) := do
  let next ← r.send (press o n)
  let reports := (next.entries.drop r.entries.length).filterMap Entry.report?
  let [(source,event)] := reports.flatMap (·.events) | none
  let [(target,fresh)] := reports.flatMap (·.processed) | none
  let [(owner,receipt)] := reports.flatMap (·.records.toList) | none
  let .clipboardWrite t "test" := receipt.command | none
  guard (source == o && target == o && owner == o && Activation.genuine event &&
    event.raw == .key {physical := n,logical := .tab,down := true} &&
    fresh.serial == r.m.state.serial && next.m.state.serial == fresh.serial + 1 &&
    next.m.state.model == r.m.state.model ++ [fresh] && t.serial == serial)
  match receipt.request with
  | .privileged actual (.clipboardWrite "test") => guard (allow && actual == t)
  | .denied e => guard (!allow && e == Cmd.denied)
  | _ => none
  return next

private def interleave (cfg : Cfg) : Option (Prefix cfg) := do
  let r ← beginRun cfg
  let r ← r.send (.clock 100)
  let r ← r.gesture a 1 0 true
  let r ← r.gesture b 2 0 false
  let r ← r.gesture a 3 2 true
  let [first,second,third] := r.m.state.model | none
  guard (r.matchesReplay a 100 [first,third] && r.matchesReplay b 100 [second])
  -- A actually skips B's serial. Look for the reservation before the second genuine key.
  let changes : List (Option Nat) := (r.actions a).filterMap fun
    | .reserve n => some (some n)
    | .input e => if Activation.genuine e then some none else none
    | .clock _ => none
  guard (changes.drop (changes.length - 4) == [some 0,none,some 2,none])
  return r

private def replace (r : Prefix cfg) : Option (Prefix cfg) := do
  let closed ← r.send (.native b (.window .closeRequested))
  guard (closed.m.state.roster.owners == [a])
  let opened ← closed.send (.reopen doc)
  let fresh ← opened.m.state.roster.owner? doc
  guard (fresh.birth > b.birth && opened.matchesReplay fresh 100 [])
  let r ← opened.rejectOld
  let r ← r.gesture fresh 4 1 false
  let r ← r.gesture fresh 5 4 true
  let [first,second,third,fourth,fifth] := r.m.state.model | none
  -- Retirement keeps the original issuance in replay. No gesture in the replacement
  -- can receive that issuance simply because its key matches.
  let retired := Activation.Trace.replay lim (r.actions b)
  guard (retired.accepts lim second && !retired.accepts lim fourth)
  guard (r.matchesReplay a 100 [first,third] && r.matchesReplay fresh 100 [fourth,fifth])
  return r

private def expiry (r : Prefix cfg) : Option (Prefix cfg) := do
  let [first,_,third,_,_] := r.m.state.model | none
  let deadline := 100 + lim.activationWindow
  let r ← r.send (.clock deadline)
  guard (r.matchesReplay a deadline [first,third])
  let r ← r.send (.clock 50)
  guard (r.matchesReplay a deadline [first,third])
  let r ← r.gesture a 6 0 true
  let sixth ← r.m.state.model.getLast?
  let r ← r.send (.clock (deadline + 1))
  guard (r.matchesReplay a (deadline + 1) [sixth])
  let r ← r.gesture a 7 0 false
  let seventh ← r.m.state.model.getLast?
  let r ← r.send (.clock 100)
  guard (r.matchesReplay a (deadline + 1) [sixth,seventh])
  r.gesture a 8 0 false

-- A ledger-only forgery with a matching serial counter and timestamp.
-- The target really accepts its sibling's token after the edit. No host
-- transition can make that edit, even one that interrupts the same owner.
example (r : Prefix cfg) (change : Change UserActivation lim)
    (next : Machine Model UserActivation Empty Unit lim) (token : UserActivation)
    (changed : (ledger? next a).any (·.accepts lim token) ≠
      (ledger? r.m a).any (·.accepts lim token)) : ¬ Between r.m change next := by
  intro legal
  exact changed (by rw [legal.keeps.2.2.2 a])

private def tampered (r : Prefix cfg) : Option Unit := do
  let [first,second,third] := r.m.state.model | none
  let actual ← r.m.state.windows[a]?
  let original := actual.host.route.activation
  let forged := (← ledger? r.m b).reserve original.issued
  let changed := {actual with host.route.activation := forged}
  let fake := {r.m with state.windows := r.m.state.windows.insert a changed}
  let injected ← ledger? fake a
  let replay := Activation.Trace.replay lim (r.actions a)
  guard (injected.now == replay.now && injected.issued == replay.issued &&
    fake.state.serial == r.m.state.serial && injected.accepts lim second &&
    !original.accepts lim second && !replay.accepts lim second)
  let cmd : Cmd UserActivation Empty := .clipboardWrite second "sibling"
  let .ok (.privileged token (.clipboardWrite "sibling")) := cmd.execute lim injected | none
  guard (token == second && !(cmd.execute lim replay).isOk)
  let next := {r.m with state.windows := r.m.state.windows.modify a Runtime.Latency.interrupt}
  let legal : Prefix cfg := ⟨next,r.entries ++ [⟨some r.m,.host (.interrupt a),next⟩],
    .host r.legal (.interrupt a)⟩
  guard (legal.matchesReplay a 100 [first,third] && legal.matchesReplay b 100 [second])

/-- Check the allocator gap, generation change and inclusive expiry on one initialized run. -/
def suite : Suite where
  name := "app.activationHistory"
  run := do
    let bytes ← IO.FS.readBinFile "assets/fonts/JetBrainsMono-Regular.ttf"
    let .ok face := Face.parse lim bytes | return ← expect "history font" false
    let context : Snapshot.Context lim := {fonts := .single face,constraints := .tight ⟨80,40⟩}
    let target : Presentation.Target := {w := 80,h := 40}
    let some r := interleave {context,target}
      | return ← expect "interleaved keys reserve a gap and reject sibling authority" false
    let some () := tampered r
      | return ← expect "ledger-only forgery diverges despite matching clock and serial" false
    let some r := replace r
      | return ← expect "same key, new generation rejects retired input and token" false
    expect "deadline survives rollback, next tick expires and rollback cannot revive" (expiry r).isSome

end Tests.App.ActivationHistory
