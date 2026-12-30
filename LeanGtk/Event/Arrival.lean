import LeanGtk.Event.SecureAction
import LeanGtk.Event.Input

/-! # When a press was made (Plan.md §4.6 H-8; docs/publications.md §4)

A program that is busy reads a press late. The rest on a protected target is counted from one reading of
our clock to another, so it would count the time in which the press had waited. The display says with a
stamp when an event was made. That clock has an unknown origin, wraps after 2³² ms, and need not run at
our speed. So a stamp never becomes a time of ours. It only says how much **later than another event** this
one was read: if a move was read 3 ms after its stamp and the press 603 ms after its own, then the press
has waited 600 ms longer than the move.

`Arrival` keeps the shortest wait of the last seconds, up to the unknown origin. `Arrival.lag` is how much
longer an event has waited than that. A press counts as made that much before it was read. The rule only
takes away. It is asked beside `SecureAction.permit`, which it never replaces. -/

namespace LeanGtk.SecureAction

variable {lim : Limits}

/-- An event that was read: when, in nanoseconds of the input clock, and its stamp, in milliseconds of the
display. -/
structure Reading where
  /-- The input clock when it was read. -/
  time : Nat
  /-- The stamp of the display. -/
  stamp : UInt32
  deriving DecidableEq, Repr, Inhabited

/-- Whole milliseconds of the input clock. -/
def Reading.ms (r : Reading) : Nat := r.time / 1000000

/-- What our clock is ahead of the stamp, modulo 2³². It is the unknown difference of the two origins and the
time that the event has waited. -/
def Reading.ahead (r : Reading) : UInt32 := .ofNat r.ms - r.stamp

/-- How far `x` is after `y` on a circle of 2³² ms. Zero if it is before. -/
def after (x y : UInt32) : Nat := if (x - y).toNat < 2147483648 then (x - y).toNat else 0

/-- The earlier one of two places on the circle. -/
def earlier (x y : UInt32) : UInt32 := if (y - x).toNat < 2147483648 then x else y

/-- What the events of the last seconds say about the clock of the display. -/
structure Arrival where
  /-- The stamp with which the present stretch began. -/
  base : UInt32
  /-- The last stamp. -/
  last : UInt32
  /-- How many events in a row had this stamp. -/
  same : Nat
  /-- The least `Reading.ahead` of this stretch. -/
  least : UInt32
  /-- That of the stretch before. -/
  before : UInt32
  deriving DecidableEq, Repr, Inhabited

namespace Arrival

/-- So many events in a row with one stamp mean that the clock of the display stands still. -/
def frozen : Nat := 64

/-- The length of a stretch in ms: 10 seconds more than the delay. What was read before the last two
stretches is forgotten. So a clock that was set, or that runs at another speed, does no harm for long. -/
def span (lim : Limits) : Nat := lim.secureDelay / 1000000 + 10001

/-- What the first event says. -/
def first (r : Reading) : Arrival := ⟨r.stamp,r.stamp,1,r.ahead,r.ahead⟩

-- The stamps of a display come back after so many ms. As a constant of the module it is made once.
@[noinline] private def circumference : Nat := 4294967296

/-- One more event. A clock that stands still says nothing, so then only the last event counts. A stamp
that is a little older than the start of the stretch does not begin a new one. -/
def hear (lim : Limits) (r : Reading) : Option Arrival → Arrival
  | none => first r
  | some a =>
    if r.stamp = a.last ∧ frozen ≤ a.same + 1 then {first r with same := a.same}
    else
      let same := if r.stamp = a.last then a.same + 1 else 1
      let gone := (r.stamp - a.base).toNat
      if span lim ≤ gone ∧ gone + span lim ≤ circumference then ⟨r.stamp,r.stamp,same,r.ahead,a.least⟩
      else {a with last := r.stamp,same,least := earlier a.least r.ahead}

/-- How much longer this event has waited than the quickest one, in ms. -/
def lag (a : Arrival) (r : Reading) : Nat := after r.ahead (earlier a.least a.before)

/-- The latest time of our clock at which the event was made, if the quickest one did not wait. -/
def made (a : Arrival) (r : Reading) : Nat := (r.ms - a.lag r) * 1000000

/-- The rest was long enough when the press was read, but not when it was made. -/
def late (lim : Limits) (a : Arrival) (gate : State) (r : Reading) : Bool :=
  match gate.dwell with
  | none => false
  | some (_,start) => decide (start + lim.secureDelay ≤ r.time ∧ ¬ start + lim.secureDelay ≤ a.made r)

/-- The monitor after these events, from the oldest on. -/
def replay (lim : Limits) (rs : List Reading) (a : Option Arrival := none) : Option Arrival :=
  rs.foldl (fun a r => some (hear lim r a)) a

theorem replay_append (rs more : List Reading) (a : Option Arrival) :
    replay lim (rs ++ more) a = replay lim more (replay lim rs a) := List.foldl_append

/-! ## What the lag proves

`Stamped` is the only assumption about the display. The second component is when the event was really made, in ms
of the display, without the wrap. The program cannot see it. -/

/-- These events were made at these times of one clock. The stamps are the times modulo 2³², the display
sends the events in their order, no event waited 24 days longer than another, and the clock ran: no 64 events
in a row had the same stamp. -/
structure Stamped (xs : List (Reading × Nat)) : Prop where
  stamps : ∀ x ∈ xs, x.1.stamp = .ofNat x.2
  order : xs.Pairwise fun x y => x.2 ≤ y.2
  waits : ∀ x ∈ xs, ∀ y ∈ xs, (x.1.ms : Int) - x.2 < y.1.ms - y.2 + 2147483648
  runs : ∀ pre run post, xs = pre ++ run ++ post → run.length = frozen →
    ∃ x ∈ run, ∃ y ∈ run, x.1.stamp ≠ y.1.stamp

private def off (x : Reading × Nat) : Int := x.1.ms - x.2

private theorem circle {x y : UInt32} {a b : Int} (hx : (x.toNat : Int) = a % 4294967296)
    (hy : (y.toNat : Int) = b % 4294967296) : ((x - y).toNat : Int) = (a - b) % 4294967296 := by
  rw [UInt32.toNat_sub]
  have := x.toNat_lt; have := y.toNat_lt
  omega

private def At (x : UInt32) (a : Int) : Prop := (x.toNat : Int) = a % 4294967296

private theorem ahead_at {x : Reading × Nat} (h : x.1.stamp = .ofNat x.2) : At x.1.ahead (off x) := by
  unfold At Reading.ahead off
  refine circle ?_ ?_
  · simp [UInt32.toNat_ofNat']
  · rw [h]; simp [UInt32.toNat_ofNat']

private theorem earlier_at {x y : UInt32} {a b : Int} (hx : At x a) (hy : At y b)
    (near : a < b + 2147483648) (near' : b < a + 2147483648) : At (earlier x y) (min a b) := by
  have d := circle hy hx
  unfold earlier
  split
  · rename_i h; rw [Int.min_eq_left (by omega)]; exact hx
  · rename_i h; rw [Int.min_eq_right (by omega)]; exact hy

private theorem after_at {x y : UInt32} {a b : Int} (hx : At x a) (hy : At y b) (le : b ≤ a)
    (near : a < b + 2147483648) : (after x y : Int) = a - b := by
  have d := circle hx hy
  unfold after
  split <;> omega

/-- The state against the real times. `c` and `o` are waits of real events. -/
private structure Fits (lim : Limits) (xs : List (Reading × Nat)) (a : Arrival) (tb : Nat) (c o : Int) : Prop where
  base : a.base = .ofNat tb
  since : ∃ x ∈ xs, x.2 = tb
  least : At a.least c
  before : At a.before o
  own : ∃ x ∈ xs, c = off x
  own' : ∃ x ∈ xs, o = off x
  keeps : ∀ x ∈ xs, c ≤ off x ∨ (x.2 ≤ tb ∧ (o ≤ off x ∨ x.2 + span lim ≤ tb))
  newest : ∀ x, xs.getLast? = some x → c ≤ off x ∧ x.1.stamp = a.last
  run : ∃ pre run, xs = pre ++ run ∧ run.length = a.same ∧ ∀ x ∈ run, x.1.stamp = a.last

private theorem Fits.next {xs : List (Reading × Nat)} {a : Arrival} {tb : Nat} {c o : Int} {n : Reading × Nat}
    (h : Fits lim xs a tb c o) (all : Stamped (xs ++ [n])) :
    ∃ tb' c' o', Fits lim (xs ++ [n]) (hear lim n.1 (some a)) tb' c' o' ∧
      ∀ x, xs.getLast? = some x → min c' o' ≤ off x := by
  have mem {x} (h : x ∈ xs) : x ∈ xs ++ [n] := List.mem_append_left _ h
  have self : n ∈ xs ++ [n] := List.mem_append_right _ List.mem_cons_self
  have stamp := all.stamps n self
  have up : ∀ x ∈ xs, x.2 ≤ n.2 := fun x m =>
    (List.pairwise_append.mp all.order).2.2 x m n List.mem_cons_self
  obtain ⟨pre,run,eq,len,equal⟩ := h.run
  have more : n.1.stamp = a.last → ∃ pre' run', xs ++ [n] = pre' ++ run' ∧ run'.length = a.same + 1 ∧
      ∀ x ∈ run', x.1.stamp = n.1.stamp := by
    intro same
    refine ⟨pre,run ++ [n],by rw [eq,List.append_assoc],by simp [len],fun x m => ?_⟩
    rcases List.mem_append.mp m with m | m
    · rw [equal x m,same]
    · cases List.mem_singleton.mp m; rfl
  have moving : ¬ (n.1.stamp = a.last ∧ frozen ≤ a.same + 1) := by
    intro ⟨same,long⟩
    obtain ⟨pre',run',eq',len',equal'⟩ := more same
    obtain ⟨x,mx,y,my,ne⟩ := all.runs (pre' ++ run'.take (run'.length - frozen)) (run'.drop (run'.length - frozen)) []
      (by rw [List.append_nil,List.append_assoc,List.take_append_drop,eq']) (by rw [List.length_drop]; omega)
    exact ne ((equal' x (List.mem_of_mem_drop mx)).trans (equal' y (List.mem_of_mem_drop my)).symm)
  have runs : ∃ pre' run', xs ++ [n] = pre' ++ run' ∧
      run'.length = (if n.1.stamp = a.last then a.same + 1 else 1) ∧ ∀ x ∈ run', x.1.stamp = n.1.stamp := by
    by_cases same : n.1.stamp = a.last
    · rw [ite_eq_left same]; exact more same
    · rw [ite_eq_right same]
      exact ⟨xs,[n],rfl,rfl,fun x m => by cases List.mem_singleton.mp m; rfl⟩
  have lastn : ∀ x, (xs ++ [n]).getLast? = some x → x = n := by
    intro x e; rw [List.getLast?_append] at e; simpa using e.symm
  obtain ⟨w,mw,cw⟩ := h.own
  obtain ⟨b,mb,tbb⟩ := h.since
  unfold hear
  dsimp only
  rw [ite_eq_right moving]
  split
  · rename_i go
    unfold circumference at go
    have gone : tb + span lim ≤ n.2 := by
      have := up b mb
      have d := circle (x := n.1.stamp) (y := a.base) (a := n.2) (b := tb)
        (by rw [stamp]; simp [UInt32.toNat_ofNat']) (by rw [h.base]; simp [UInt32.toNat_ofNat'])
      omega
    refine ⟨n.2,off n,c,⟨stamp,⟨n,self,rfl⟩,ahead_at stamp,h.least,⟨n,self,rfl⟩,⟨w,mem mw,cw⟩,?_,?_,runs⟩,?_⟩
    · intro x m
      rcases List.mem_append.mp m with m | m
      · refine .inr ⟨up x m,?_⟩
        rcases h.keeps x m with l | ⟨l,_⟩
        · exact .inl l
        · exact .inr (by omega)
      · cases List.mem_singleton.mp m; exact .inl (Int.le_refl _)
    · intro x e; cases lastn x e; exact ⟨Int.le_refl _,rfl⟩
    · intro x e
      have := (h.newest x e).1
      omega
  · have near := all.waits w (mem mw) n self
    have near' := all.waits n self w (mem mw)
    have w1 : off w < off n + 2147483648 := near
    have w2 : off n < off w + 2147483648 := near'
    refine ⟨tb,min c (off n),o,⟨h.base,⟨b,mem mb,tbb⟩,
      earlier_at h.least (ahead_at stamp) (by omega) (by omega),h.before,?_,?_,?_,?_,runs⟩,?_⟩
    · by_cases le : c ≤ off n
      · exact ⟨w,mem mw,by omega⟩
      · exact ⟨n,self,by omega⟩
    · obtain ⟨v,mv,ov⟩ := h.own'
      exact ⟨v,mem mv,ov⟩
    · intro x m
      rcases List.mem_append.mp m with m | m
      · rcases h.keeps x m with l | r
        · exact .inl (by omega)
        · exact .inr r
      · cases List.mem_singleton.mp m; exact .inl (by omega)
    · intro x e; cases lastn x e; exact ⟨by omega,rfl⟩
    · intro x e
      have := (h.newest x e).1
      omega

private theorem Stamped.front {xs ys : List (Reading × Nat)} (h : Stamped (xs ++ ys)) : Stamped xs :=
  ⟨fun x m => h.stamps x (List.mem_append_left _ m),(List.pairwise_append.mp h.order).1,
    fun x m y k => h.waits x (List.mem_append_left _ m) y (List.mem_append_left _ k),
    fun pre run post eq len => h.runs pre run (post ++ ys) (by rw [eq]; simp) len⟩

private theorem one (n : Reading × Nat) (all : Stamped [n]) :
    Fits lim [n] (first n.1) n.2 (off n) (off n) :=
  have m : n ∈ [n] := List.mem_cons_self
  have s := all.stamps n m
  ⟨s,⟨n,m,rfl⟩,ahead_at s,ahead_at s,⟨n,m,rfl⟩,⟨n,m,rfl⟩,
    fun x m => by cases List.mem_singleton.mp m; exact .inl (Int.le_refl _),
    fun x e => by cases e; exact ⟨Int.le_refl _,rfl⟩,
    ⟨[],[n],rfl,rfl,fun x m => by cases List.mem_singleton.mp m; rfl⟩⟩

private theorem fits (xs : List (Reading × Nat)) (n : Reading × Nat) (all : Stamped (xs ++ [n])) :
    ∃ a tb c o, replay lim ((xs ++ [n]).map Prod.fst) = some a ∧ Fits lim (xs ++ [n]) a tb c o ∧
      ∀ x, xs.getLast? = some x → min c o ≤ off x := by
  generalize size : xs.length = k
  induction k generalizing xs n with
  | zero =>
    cases List.eq_nil_of_length_eq_zero size
    exact ⟨_,_,_,_,rfl,one n all,fun _ e => nomatch e⟩
  | succ k ih =>
    obtain ⟨ys,m,rfl⟩ := (List.eq_nil_or_concat xs).resolve_left (by rintro rfl; cases size)
    rw [List.concat_eq_append] at *
    obtain ⟨a,tb,c,o,ran,held,_⟩ := ih ys m all.front (by simpa using size)
    obtain ⟨tb',c',o',next,last⟩ := held.next all
    refine ⟨_,tb',c',o',?_,next,last⟩
    rw [List.map_append,replay_append,ran]
    rfl

/-- What the reading of a press proves about the moment at which it was made. Take any earlier event `x`. Our clock
showed `x.time` when it was read, so at least `x` was made by then. The clock of the display ran `made - then`
from `x` to the press. So the press was made at the latest at the sum, and `Arrival.made` is not later. The
events of the last ten seconds count, and the one directly before the press always does. -/
theorem made_le {xs : List (Reading × Nat)} {n x : Reading × Nat} {a : Arrival} (all : Stamped (xs ++ [n]))
    (ran : replay lim ((xs ++ [n]).map Prod.fst) = some a) (m : x ∈ xs)
    (recent : n.2 < x.2 + span lim ∨ xs.getLast? = some x) :
    a.made n.1 ≤ x.1.time + (n.2 - x.2) * 1000000 := by
  obtain ⟨a',tb,c,o,ran',h,last⟩ := fits (lim := lim) xs n all
  cases Option.some.inj (ran.symm.trans ran')
  have self : n ∈ xs ++ [n] := List.mem_append_right _ List.mem_cons_self
  have up : x.2 ≤ n.2 := (List.pairwise_append.mp all.order).2.2 x m n List.mem_cons_self
  have least : min c o ≤ off x := by
    rcases recent with recent | recent
    · obtain ⟨b,mb,eb⟩ := h.since
      have : b.2 ≤ n.2 := by
        rcases List.mem_append.mp mb with mb | mb
        · exact (List.pairwise_append.mp all.order).2.2 b mb n List.mem_cons_self
        · cases List.mem_singleton.mp mb; exact Nat.le_refl _
      rcases h.keeps x (List.mem_append_left _ m) with l | ⟨_,l | l⟩ <;> omega
    · exact last x recent
  obtain ⟨u,mu,cu⟩ := h.own
  obtain ⟨v,mv,ov⟩ := h.own'
  have near (y z) (my : y ∈ xs ++ [n]) (mz : z ∈ xs ++ [n]) : off y < off z + 2147483648 := all.waits y my z mz
  have uv := near u v mu mv
  have vu := near v u mv mu
  have nu := near n u self mu
  have nv := near n v self mv
  have newest := (h.newest n (by rw [List.getLast?_append]; rfl)).1
  have lag := after_at (ahead_at (all.stamps n self)) (earlier_at h.least h.before (by omega) (by omega))
    (by omega) (by omega)
  have value : (a.lag n.1 : Int) = off n - min c o := lag
  have ms : x.1.ms * 1000000 ≤ x.1.time := Nat.div_mul_le_self _ _
  have bound : n.1.ms - a.lag n.1 ≤ x.1.ms + (n.2 - x.2) := by
    unfold off at *
    omega
  exact Nat.le_trans (Nat.mul_le_mul_right _ bound)
    (by rw [Nat.add_mul]; exact Nat.add_le_add_right ms _)

/-- The rest on the clock of the display. If the reading of one event is the beginning of a rest, and the press is not
late for this rest, then the display itself counted the delay between the two. -/
theorem rested {xs : List (Reading × Nat)} {n x : Reading × Nat} {a : Arrival} (all : Stamped (xs ++ [n]))
    (ran : replay lim ((xs ++ [n]).map Prod.fst) = some a) (m : x ∈ xs)
    (enough : x.1.time + lim.secureDelay ≤ a.made n.1) : lim.secureDelay ≤ (n.2 - x.2) * 1000000 := by
  by_cases recent : n.2 < x.2 + span lim
  · have := made_le all ran m (.inl recent)
    omega
  · unfold span at recent
    omega

/-- An event that waited no longer than any before it has no lag. -/
theorem lag_quick {xs : List (Reading × Nat)} {n : Reading × Nat} {a : Arrival} (all : Stamped (xs ++ [n]))
    (ran : replay lim ((xs ++ [n]).map Prod.fst) = some a)
    (quick : ∀ x ∈ xs, (n.1.ms : Int) - n.2 ≤ x.1.ms - x.2) : a.lag n.1 = 0 := by
  obtain ⟨a',tb,c,o,ran',h,_⟩ := fits (lim := lim) xs n all
  cases Option.some.inj (ran.symm.trans ran')
  have self : n ∈ xs ++ [n] := List.mem_append_right _ List.mem_cons_self
  have least : ∀ x ∈ xs ++ [n], off n ≤ off x := by
    intro x m
    rcases List.mem_append.mp m with m | m
    · exact quick x m
    · cases List.mem_singleton.mp m; exact Int.le_refl _
  obtain ⟨u,mu,cu⟩ := h.own
  obtain ⟨v,mv,ov⟩ := h.own'
  have near (y z) (my : y ∈ xs ++ [n]) (mz : z ∈ xs ++ [n]) : off y < off z + 2147483648 := all.waits y my z mz
  have uv := near u v mu mv
  have vu := near v u mv mu
  have nu := near n u self mu
  have nv := near n v self mv
  have lu := least u mu
  have lv := least v mv
  have newest := (h.newest n (by rw [List.getLast?_append]; rfl)).1
  have lag := after_at (ahead_at (all.stamps n self)) (earlier_at h.least h.before (by omega) (by omega))
    (by omega) (by omega)
  have value : (a.lag n.1 : Int) = off n - min c o := lag
  omega

/-- A press that waited no longer than the quickest event is never late, up to the last millisecond. -/
theorem prompt {a : Arrival} {gate : State} {r : Reading} (quick : a.lag r = 0)
    (whole : ∀ o start, gate.dwell = some (o,start) → start + lim.secureDelay ≤ r.ms * 1000000) :
    late lim a gate r = false := by
  unfold late
  split
  · rfl
  · rename_i o start held
    have := whole o start held
    simp only [made,quick,Nat.sub_zero,decide_eq_false_iff_not,not_and,Decidable.not_not]
    exact fun _ => this

/-- An empty monitor calls nothing late, because nothing can be pressed then anyway. -/
theorem late_empty (a : Arrival) (r : Reading) : late lim a {} r = false := rfl

private theorem no_wait (x : UInt32) : after x (earlier x x) = 0 := by
  have : earlier x x = x := by unfold earlier; split <;> rfl
  rw [this]
  unfold after
  rw [UInt32.sub_self]
  split <;> rfl

/-- After the stamp has stood still for 64 events, an event waits for nothing. So a display whose clock
does not run keeps the ordinary rule. -/
theorem lag_frozen {a : Arrival} {r : Reading} (same : r.stamp = a.last) (long : frozen ≤ a.same + 1) :
    (hear lim r (some a)).lag r = 0 := by
  unfold hear
  dsimp only
  rw [ite_eq_left ⟨same,long⟩]
  exact no_wait _

/-- The first event of a display waits for nothing either. -/
theorem lag_first (r : Reading) : (hear lim r none).lag r = 0 := no_wait _

end Arrival

/-! ## Batches of input

A driver hands its runtime one event or a group of events at one time. This is all that the rule needs of it. -/

/-- The reading of an event. Only an event of the pointer can have a stamp. -/
def reading (now : Nat) : RawEvent → Option Reading
  | .pointer p => p.gestureTimeMs.map (⟨now,·⟩)
  | _ => none

/-- The readings of events that were read at one time. -/
def readings (now : Nat) (raw : List RawEvent) : List Reading := raw.filterMap (reading now)

/-- Events with a stamp that a driver got beside them, for the monitor only. Win32 and macOS do so: a stamp in
the event itself would also measure how long a tap took (`Grab.step`). Without one the events stay as they are. -/
def dated (stamp : Option UInt32) (raw : List RawEvent) : List RawEvent :=
  match stamp with
  | none => raw
  | some t => raw.map fun
    | .pointer p => .pointer {p with gestureTimeMs := some t}
    | e => e

/-- Each event keeps its place. -/
theorem dated_split (stamp : Option UInt32) (xs ys : List RawEvent) (p : PointerEvent) :
    dated stamp (xs ++ .pointer p :: ys) =
      dated stamp xs ++ .pointer {p with gestureTimeMs := stamp.or p.gestureTimeMs} :: dated stamp ys := by
  cases stamp <;> simp [dated]

/-- A button went down. No other event is ever judged. -/
def isPress : RawEvent → Bool
  | .pointer p => (p.action matches .down _)
  | _ => false

/-- What the monitor knows after these events. -/
def hearAll (lim : Limits) (now : Nat) (raw : List RawEvent) (a : Option Arrival) : Option Arrival :=
  Arrival.replay lim (readings now raw) a

/-- One of these events is a press that was made before the rest was over. Each is compared with everything
before it. -/
def anyLate (lim : Limits) (gate : State) (now : Nat) : List RawEvent → Option Arrival → Bool
  | [],_ => false
  | e :: es,a => match reading now e with
    | none => anyLate lim gate now es a
    | some r =>
      let a := Arrival.hear lim r a
      (isPress e && a.late lim gate r) || anyLate lim gate now es (some a)

/-- Input that a runtime got at one time, with the gate that it had then. -/
structure Batch where
  /-- The gate before the first of these events. -/
  gate : State
  /-- The input clock. -/
  now : Nat
  /-- The events in the order of the display. -/
  raw : List RawEvent

/-- Everything that the display said about its clock. -/
def heard (bs : List Batch) : List Reading := bs.flatMap fun b => readings b.now b.raw

/-- No batch has a press that was made before the rest was over. -/
def Punctual (lim : Limits) (bs : List Batch) : Prop :=
  ∀ pre b post, bs = pre ++ b :: post →
    anyLate lim b.gate b.now b.raw (Arrival.replay lim (heard pre)) = false

/-- The press was made at least the delay after the start of its rest, by the clock of the display. `seen` are
the earlier events of the display and `r` is the press. Whatever the real times of all events were, if
`Arrival.Stamped` fits them:

* If the rest began when an event was read, the display counted the whole delay from that event to the press.
* For each event of the last seconds, and for the last one: the delay after the start is not later than the
  time at which that event was read plus the time of the display from it to the press. -/
def MadeAfter (lim : Limits) (seen : List Reading) (r : Reading) (start : Nat) : Prop :=
  ∀ (xs : List (Reading × Nat)) (n : Reading × Nat), xs.map Prod.fst = seen → n.1 = r →
    Arrival.Stamped (xs ++ [n]) → ∀ x ∈ xs,
      (x.1.time = start → lim.secureDelay ≤ (n.2 - x.2) * 1000000) ∧
      (n.2 < x.2 + Arrival.span lim ∨ xs.getLast? = some x →
        start + lim.secureDelay ≤ x.1.time + (n.2 - x.2) * 1000000)

theorem heard_append (xs ys : List Batch) : heard (xs ++ ys) = heard xs ++ heard ys := List.flatMap_append

/-- One more batch for the monitor. -/
theorem hearAll_heard (bs : List Batch) (b : Batch) :
    hearAll lim b.now b.raw (Arrival.replay lim (heard bs)) = Arrival.replay lim (heard (bs ++ [b])) := by
  rw [heard_append,Arrival.replay_append]
  simp only [hearAll,heard,List.flatMap_cons,List.flatMap_nil,List.append_nil]

/-- With an empty gate no press is late. The router refuses it anyway. -/
theorem anyLate_empty (now : Nat) (raw : List RawEvent) (a : Option Arrival) :
    anyLate lim {} now raw a = false := by
  induction raw generalizing a with
  | nil => rfl
  | cons e es ih =>
    unfold anyLate
    split
    · exact ih a
    · simp only [Arrival.late_empty,Bool.and_false,Bool.false_or]
      exact ih _

/-- Events without a press are never late. -/
theorem anyLate_quiet {gate : State} {now : Nat} {raw : List RawEvent} {a : Option Arrival}
    (quiet : ∀ e ∈ raw, isPress e = false) : anyLate lim gate now raw a = false := by
  induction raw generalizing a with
  | nil => rfl
  | cons e es ih =>
    have rest := fun a => ih (a := a) fun x m => quiet x (List.mem_cons_of_mem _ m)
    unfold anyLate
    split
    · exact rest a
    · simp only [quiet e List.mem_cons_self,Bool.false_and,Bool.false_or]
      exact rest _

theorem Punctual.nil : Punctual lim [] := by
  intro pre b post eq
  cases pre <;> cases eq

theorem Punctual.snoc {bs : List Batch} {b : Batch} (h : Punctual lim bs)
    (ok : anyLate lim b.gate b.now b.raw (Arrival.replay lim (heard bs)) = false) : Punctual lim (bs ++ [b]) := by
  intro pre c post eq
  rcases List.eq_nil_or_concat post with rfl | ⟨init,last,rfl⟩
  · obtain ⟨rfl,one⟩ := List.append_inj' eq rfl
    cases one
    exact ok
  · rw [List.concat_eq_append,← List.cons_append,← List.append_assoc] at eq
    exact h pre c init (List.append_inj' eq rfl).1

private theorem anyLate_at {gate : State} {now : Nat} {before after : List RawEvent} {e : RawEvent}
    {r : Reading} {a : Option Arrival} (ok : anyLate lim gate now (before ++ e :: after) a = false)
    (press : isPress e = true) (stamp : reading now e = some r) :
    (Arrival.hear lim r (hearAll lim now before a)).late lim gate r = false := by
  induction before generalizing a with
  | nil =>
    simp only [List.nil_append,anyLate,stamp,press,Bool.true_and,Bool.or_eq_false_iff] at ok
    exact ok.1
  | cons x xs ih =>
    rw [List.cons_append,anyLate] at ok
    unfold hearAll readings
    rw [List.filterMap_cons]
    split at ok
    · rename_i none_
      rw [none_]
      exact ih ok
    · rename_i s some_
      rw [some_]
      exact ih (Bool.or_eq_false_iff.mp ok).2

/-- Where no press is late, every press whose rest was long enough when it was read was also made after it. -/
theorem Punctual.made {pre post : List Batch} {gate : State} {now start : Nat}
    {before after : List RawEvent} {e : RawEvent} {r : Reading} {o : Lifecycle.Owner}
    (h : Punctual lim (pre ++ ⟨gate,now,before ++ e :: after⟩ :: post)) (press : isPress e = true)
    (stamp : reading now e = some r) (rest : gate.dwell = some (o,start))
    (long : start + lim.secureDelay ≤ now) : MadeAfter lim (heard pre ++ readings now before) r start := by
  have ok := anyLate_at (h _ _ _ rfl) press stamp
  have time : r.time = now := by
    unfold reading at stamp
    split at stamp
    · obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp stamp; rfl
    · cases stamp
  simp only [Arrival.late,rest,time,decide_eq_false_iff_not,not_and,Decidable.not_not] at ok
  replace ok := ok long
  intro xs n seen this all x m
  have ran : Arrival.replay lim ((xs ++ [n]).map Prod.fst) =
      some (Arrival.hear lim r (hearAll lim now before (Arrival.replay lim (heard pre)))) := by
    rw [List.map_append,seen,Arrival.replay_append,Arrival.replay_append,List.map_singleton,this]
    rfl
  subst this
  refine ⟨fun first => Arrival.rested all ran m (by rw [first]; exact ok),fun recent => ?_⟩
  exact Nat.le_trans ok (Arrival.made_le all ran m recent)

/-- One sample keeps the start of a rest, or starts one at its own time. -/
theorem observe_start {s : State} {μ : Type} {ctx : Grab.Context μ lim} {now start : Nat}
    {p : Option Point} {o : Lifecycle.Owner} (h : (observe s ctx now p).dwell = some (o,start)) :
    s.dwell = some (o,start) ∨ start = now := by
  unfold observe at h
  split at h
  · cases h
  split at h
  · rename_i held
    split at h
    · rename_i same
      cases h
      exact .inl (by rw [held,same.1])
    · cases h; exact .inr rfl
  · cases h; exact .inr rfl

end LeanGtk.SecureAction
