import LeanGtk.App.Authentication
import LeanGtk.View.Primitives
import Tests.Kit.Suite

/-! # The pure protocol of trusted authentication (Plan.md §4.11 C-1, C-5, review/PLAN.md §5, row 5c.test)

No service is asked here: these are tests of `App/Authentication` alone. Each refusal stands beside the same
run without the fault, which succeeds. -/

namespace Tests.App.Authentication
open LeanGtk LeanGtk.Authentication
open WindowRoster (Owner)

private abbrev lim : Limits := {Limits.default with commandBytes := 64}
private abbrev S := State lim

/-- Two windows, one of them closed and opened again, and three presses in the first window. -/
private structure World where
  cfg : Config
  both : Reading
  /-- The first window is closed. -/
  closed : Reading
  /-- The first window is open again, as another one. -/
  again : Reading
  first : Owner
  second : Owner
  presses : List UserActivation

private def pay : Purpose := ⟨"org.example.pay"⟩
private def service : Channel := ⟨"org.example.Auth",":1.7",":1.42"⟩

private def world (patience : Nat) : Option World := do
  let scene := (Window "Main" (Text "a") : Scene Nat).addWindow (.named "b") "Other" (Text "b")
  let ws ← (scene.checked lim).toOption
  let roster := WindowRoster.advance WindowRoster.empty ws
  let first ← roster.owner? .main
  let second ← roster.owner? (.named "b")
  let gone := WindowRoster.advance roster ws {close := [first]}
  let back := WindowRoster.advance gone ws {reopen := [.main]}
  let key : Event := ⟨.key {physical := 22,logical := .character 'a',down := true},false⟩
  let (ledger,one) := Activation.State.initial.observe key
  let (ledger,two) := ledger.observe key
  let (ledger,three) := ledger.observe key
  let both : Reading := {
    roster, ledger := fun o => if o == first then some ledger else some .initial
    now := 10, channel := some service}
  return {
    cfg := {patience,purposes := [pay,⟨"org.example.sign"⟩]}, both, first, second
    closed := {both with roster := gone}, again := {both with roster := back}
    presses := [← one,← two,← three]}

namespace World

/-- Ask with the press of this index. -/
private def ask (w : World) (i : Nat := 0) (owner : Owner := w.first) (purpose : Purpose := pay) : Input :=
  match w.presses[i]? with
  | some press => .effect owner (70+i) (.ask ⟨purpose,press⟩)
  | none => .poll

private def at_ (w : World) (now : Nat) : Reading := {w.both with now}

/-- Outcomes and decisions of all steps, and the state after them. -/
private def play (w : World) (steps : List (Reading × Input)) (s : S := .initial) :
    S × List Notice × List Decision × List Nat :=
  let (s,told,all,stop) := steps.foldl (fun (s,told,all,stop) (r,i) =>
    let (s,out) := step w.cfg r s i
    (s,told ++ out.told,all ++ [out.decision],stop ++ out.abort.toList)) (s,[],[],[])
  (s,told,all,stop)

private def notice (w : World) (n : Nat) (o : Outcome) (i : Nat := n) : Notice := ⟨n,w.first,70+i,o⟩

end World

/-- The fitting reply. -/
private def reply (n : Nat := 0) (answer : Answer := .approved) : Input := .reply ⟨service,pay,n,answer⟩

private def answered (s : S) (n : Nat) : Bool := s.phase matches .completed _ true && !s.phase.busy && s.next == n

/-- Every answer has its outcome, and a sent request holds exactly what was asked. -/
private def ordinary (w : World) : Bool :=
  let (_,out) := step (lim := lim) w.cfg w.both .initial w.ask
  let sent := match out.send with
    | some r => r.number == 0 && r.owner == w.first && r.effect == 70 && r.purpose == pay &&
        r.channel == service && r.deadline == 10 + w.cfg.patience
    | none => false
  sent && out.told.isEmpty && out.abort.isNone &&
  [(Answer.approved,Outcome.success),(.refused,.refused),(.dismissed,.cancelled),
    (.unavailable,.unavailable)].all fun (a,o) =>
      let (s,told,all,stop) := w.play [(w.both,w.ask),(w.both,.poll),(w.both,reply 0 a)]
      answered s 1 && told == [w.notice 0 o] && all == [.sent,.nothing,.accepted] && stop.isEmpty

/-- A closed window ends its request, at once or at the latest when the reply comes. -/
private def closing (w : World) : Bool :=
  let (s,told,all,stop) := w.play [(w.both,w.ask),(w.closed,.poll),(w.closed,reply),(w.again,reply)]
  let (_,late,also,_) := w.play [(w.both,w.ask),(w.closed,reply)]
  let (_,anew,other,_) := w.play [(w.both,w.ask),(w.again,reply)]
  let (_,good,_,_) := w.play [(w.both,w.ask),(w.both,.poll),(w.both,reply)]
  -- The other window can close without harm.
  let (_,never,no,_) := w.play [(w.closed,w.ask)]
  (s.phase matches .cancelled 0 true) && told == [w.notice 0 .cancelled] && stop == [0] &&
    all == [.sent,.nothing,.rejected .ownerGone,.rejected .ownerGone] &&
    late == [w.notice 0 .cancelled] && also == [.sent,.rejected .ownerGone] &&
    anew == late && other == also && good == [w.notice 0 .success] &&
    never == [w.notice 0 .unavailable] && no == [.refused .ownerGone]

/-- The deadline itself still counts, one nanosecond later does not. A clock that goes back does not help. -/
private def timing (w : World) : Bool :=
  let last := 10 + w.cfg.patience
  let (_,good,_,_) := w.play [(w.both,w.ask),(w.at_ last,.poll),(w.at_ last,reply)]
  let (s,told,all,stop) := w.play [(w.both,w.ask),(w.at_ (last+1),reply),(w.at_ last,reply)]
  let (_,back,_,_) := w.play [(w.at_ 20,.poll),(w.at_ 10,w.ask),(w.at_ (last+10),reply)]
  let (_,older,_,_) := w.play [(w.at_ 20,.poll),(w.at_ 10,w.ask),(w.at_ (last+11),.poll),(w.at_ 0,reply)]
  good == [w.notice 0 .success] && (s.phase matches .expired 0) && told == [w.notice 0 .expired] &&
    all == [.sent,.rejected .late,.rejected .late] && stop == [0] &&
    back == good && older == told

/-- A lost or replaced service ends the request, and a reply of the old one no longer counts. -/
private def losing (w : World) : Bool :=
  let none_ := {w.both with channel := none}
  let other := {w.both with channel := some {service with origin := ":1.8"}}
  let ours := {w.both with channel := some {service with application := ":1.43"}}
  let ended := [none_,other,ours].all fun r =>
    let (s,told,all,stop) := w.play [(w.both,w.ask),(r,.poll),(w.both,reply)]
    let (_,late,_,_) := w.play [(w.both,w.ask),(r,reply)]
    (s.phase matches .completed 0 false) && told == [w.notice 0 .unavailable] && stop == [0] &&
      all == [.sent,.nothing,.rejected .late] && late == told
  let (_,never,no,_) := w.play [(none_,w.ask)]
  let (_,next,_,_) := w.play [(w.both,w.ask),(none_,.poll),(w.both,w.ask 1),(w.both,reply 1)]
  ended && never == [w.notice 0 .unavailable] && no == [.refused .noService] &&
    next == [w.notice 0 .unavailable,w.notice 1 .success]

/-- Replies in another order, before any request, twice, and with a number that was not sent. -/
private def ordering (w : World) : Bool :=
  let (_,early,e,_) := w.play [(w.both,reply),(w.both,w.ask),(w.both,reply)]
  let (_,twice,t,_) := w.play [(w.both,w.ask),(w.both,reply),(w.both,reply),(w.both,reply 0 .refused)]
  let (s,old,o,_) := w.play [(w.both,w.ask),(w.both,.effect w.first 0 .withdraw),(w.both,w.ask 1),
    (w.both,reply 0),(w.both,reply 2),(w.both,reply 1),(w.both,reply 0),(w.both,reply 5)]
  early == [w.notice 0 .success] && e == [.rejected .unsolicited,.sent,.accepted] &&
    twice == early && t == [.sent,.accepted,.rejected .duplicate,.rejected .duplicate] &&
    old == [w.notice 0 .cancelled,w.notice 1 .success] && answered s 2 &&
    o == [.sent,.withdrawn,.sent,.rejected .replay,.rejected .unsolicited,.accepted,.rejected .replay,
      .rejected .unsolicited]

/-- One prompt at a time, and one for each press. -/
private def repeating (w : World) : Bool :=
  let (_,told,all,_) := w.play [(w.both,w.ask),(w.both,w.ask 1),(w.both,reply 0),
    (w.both,w.ask 0),(w.both,w.ask 1),(w.both,reply 3),(w.both,w.ask 0)]
  let window := lim.activationWindow
  let (_,_,fresh,_) := w.play [(w.at_ window,w.ask)]
  let (_,_,stale,_) := w.play [(w.at_ (window+1),w.ask)]
  let (_,_,elsewhere,_) := w.play [(w.both,w.ask 0 w.second)]
  told == [w.notice 1 .unavailable,w.notice 0 .success,w.notice 2 .unavailable 0,w.notice 3 .success 1,
      w.notice 4 .unavailable 0] &&
    all == [.sent,.refused .busy,.accepted,.refused .pressSpent,.sent,.accepted,.refused .pressSpent] &&
    fresh == [.sent] && stale == [.refused .noPress] && elsewhere == [.refused .noPress]

/-- A reply that differs in one field changes nothing, and the right one still counts after it. -/
private def scope (w : World) : Bool :=
  let wrong (r : Reply) (why : Rejection) :=
    let (_,told,all,stop) := w.play [(w.both,w.ask),(w.both,.reply r),(w.both,reply)]
    told == [w.notice 0 .success] && all == [.sent,.rejected why,.accepted] && stop.isEmpty
  let good : Reply := ⟨service,pay,0,.approved⟩
  wrong {good with channel.origin := ":1.8"} .origin &&
    wrong {good with channel.origin := ":1.8",answer := .malformed} .origin &&
    wrong {good with channel.service := "org.example.Other"} .service &&
    wrong {good with channel.application := ":1.43"} .application &&
    wrong {good with purpose := ⟨"org.example.sign"⟩} .purpose &&
    wrong {good with number := 1} .unsolicited

/-- The right reply in a form that cannot be read ends the request, and never as a success. -/
private def malformed (w : World) : Bool :=
  let (s,told,all,stop) := w.play [(w.both,w.ask),(w.both,reply 0 .malformed),(w.both,reply)]
  answered s 1 && told == [w.notice 0 .unavailable] && stop == [0] &&
    all == [.sent,.rejected .malformed,.rejected .duplicate]

/-- Only listed purposes are sent, and names only up to the limit. -/
private def listing (w : World) : Bool :=
  let (_,told,all,_) := w.play [(w.both,w.ask 0 w.first ⟨"org.example.other"⟩)]
  let (_,_,empty,_) := {w with cfg := {patience := 5}}.play [(w.both,w.ask)]
  let (_,_,second,_) := w.play [(w.both,w.ask 0 w.first ⟨"org.example.sign"⟩)]
  -- 15 + 4 + 5 bytes, and so 40 are left for the name of the service.
  let named (n : Nat) := {w.both with channel := some {service with service := "".pushn 'x' n}}
  let (_,_,fits,_) := w.play [(named 40,w.ask)]
  let (_,large,over,_) := w.play [(named 41,w.ask)]
  told == [w.notice 0 .unavailable] && all == [.refused .purpose] && empty == [.refused .purpose] &&
    second == [.sent] && fits == [.sent] && over == [.refused .tooLarge] && large == told

/-- Only the window that asked can take its request back. -/
private def withdrawing (w : World) : Bool :=
  let (_,good,all,_) := w.play [(w.both,w.ask),(w.both,.effect w.second 0 .withdraw),(w.both,reply)]
  let (s,told,mine,stop) := w.play [(w.both,w.ask),(w.both,.effect w.first 0 .withdraw),(w.both,reply)]
  good == [w.notice 0 .success] && all == [.sent,.nothing,.accepted] &&
    (s.phase matches .cancelled 0 false) && told == [w.notice 0 .cancelled] && stop == [0] &&
    mine == [.sent,.withdrawn,.rejected .late]

/-! ## A program that asks -/

private inductive Msg where
  | pressed (token : UserActivation)
  | told (outcome : Outcome)

/-- Every press asks, and the model keeps what the program is told. -/
private def program : Program (List Outcome) Msg Effect Outcome where
  init := ([],[])
  update
    | .pressed token,m => (m,[.app (.ask ⟨pay,token⟩)])
    | .told o,m => (m ++ [o],[])
  scene _ := Window "Main" (Text "a")
  subscriptions _ := [.activated fun _ token => .pressed token]
  onEffect _ o := some (.told o)

/-- The way through the real window runtime: a key, the effect, the prompt, the reply, the model. The runtime
gives the reply of an effect to the program once. -/
private def running (font : Face Limits.default) (cfg : Config) (answer : Answer) (expected : Outcome) : Bool :=
  Id.run do
    let config : Runtime.Config Msg Limits.default := {
      context := {fonts := .single font,constraints := .tight ⟨240,160⟩}, target := {w := 240,h := 160}}
    let .ok (m,_) := Windows.start program config | return false
    let some owner := m.state.roster.owner? .main | return false
    let key : RawEvent := .key {physical := 22,logical := .character 'a',down := true}
    let .ok (m,out) := Windows.step program m (.native owner key) | return false
    let [(o,id,.ask a)] := out.effects | return false
    let seen := Reading.windows m.state 1 (some service)
    let (s,sent) := step cfg seen (.initial : State Limits.default) (.effect o id (.ask a))
    let some r := sent.send | return false
    let (_,done) := step cfg seen s (.reply ⟨service,pay,r.number,answer⟩)
    let [n] := done.told | return false
    let .ok (m,_) := Windows.step program m (.effectDone n.owner n.effect n.outcome) | return false
    let .ok (again,_) := Windows.step program m (.effectDone n.owner n.effect n.outcome) | return false
    -- A press that the runtime did not see opens nothing.
    let (_,blank) := step cfg {seen with ledger := fun _ => none} (.initial : State Limits.default)
      (.effect o id (.ask a))
    return m.state.model == [expected] && again.state.model == [expected] &&
      blank.decision == .refused .noPress

/-- The suite of row 5c.test. -/
def suite : Suite where
  name := "app.authentication"
  run := do
    let some w := world 100 | return ← expect "two windows and three presses" false
    let a ← expect "every answer has its outcome" (ordinary w)
    let b ← expect "a closed window" (closing w)
    let c ← expect "the deadline from both sides, and a clock that goes back" (timing w)
    let d ← expect "a lost or replaced service" (losing w)
    let e ← expect "replies in another order" (ordering w)
    let f ← expect "repeated prompts" (repeating w)
    let g ← expect "each field of the scope" (scope w)
    let h ← expect "a malformed reply" (malformed w)
    let i ← expect "listed purposes and the limit of the names" (listing w)
    let j ← expect "taking a request back" (withdrawing w)
    let bytes ← IO.FS.readBinFile "assets/fonts/JetBrainsMono-Regular.ttf"
    let .ok font := Face.parse Limits.default bytes | return ← expect "font" false
    let k ← expect "a program in the window runtime"
      (running font w.cfg .approved .success && running font w.cfg .refused .refused)
    return a+b+c+d+e+f+g+h+i+j+k

end Tests.App.Authentication
