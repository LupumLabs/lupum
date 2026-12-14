import Minerva.Experiments.RunKoszul.AdditiveMarker
import Minerva.Experiments.RunKoszul.PrefixReachability
import Mathlib.Tactic.IntervalCases

/-!
# A marker-component collision for additive schedules

The cap-four sector carries three named precedences. All complete walks used
as marker witnesses are checked against the same additive automaton.
-/

namespace Minerva.Experiments.RunKoszul.AdditiveCounterexample

open AdditiveSchedule EndingCells

section Sector

variable {State Event : Type} {machine : Automaton State Event}

private def within (machine : Automaton State Event) (sector : State → Bool) (state : State) :
    List Event → Bool
  | [] => sector state
  | event :: tail =>
    sector state &&
      ((machine.step state event).map fun next => within machine sector next tail).getD false

private theorem within_starts {sector : State → Bool} {state : State} {word : List Event}
    (inside : within machine sector state word = true) : sector state = true := by
  cases word with
  | nil => exact inside
  | cons event tail => exact (Bool.and_eq_true_iff.mp inside).1

private theorem within_append (sector : State → Bool) (state : State) (head tail : List Event) :
    within machine sector state (head ++ tail) = true ↔
      ∃ base, machine.execute state head = some base ∧
        within machine sector state head = true ∧ within machine sector base tail = true := by
  induction head generalizing state with
  | nil =>
    simp [within, Automaton.execute]
    exact within_starts
  | cons event head ih =>
    cases step : machine.step state event with
    | none => simp [within, Automaton.execute, step]
    | some next =>
      simp only [List.cons_append, within, step, Option.map_some, Option.getD_some,
        Bool.and_eq_true, Automaton.execute, ih]
      constructor
      · rintro ⟨here, base, executed, earlier, later⟩
        exact ⟨base, executed, ⟨here, earlier⟩, later⟩
      · rintro ⟨base, executed, ⟨here, earlier⟩, later⟩
        exact ⟨here, base, executed, earlier, later⟩

/-- A predicate on progress can exclude whole routes by checking only the four
states of each declared square. Only the middle state of an exchange can change. -/
private theorem within_flips {source : State} {sector : State → Bool} {r s : Run machine source}
    (squareClosed : ∀ {base left right top : State} {a b : Event},
      machine.declared base a b →
      machine.step base a = some left → machine.step base b = some right →
      machine.step left b = some top → machine.step right a = some top →
      sector base = true → sector left = true → sector top = true → sector right = true)
    (inside : within machine sector source r.word = true)
    (path : Flips machine source r s) : within machine sector source s.word = true := by
  induction path with
  | refl => exact inside
  | tail _ flip ih =>
    cases flip with
    | swap head a b tail declared leftWord rightWord =>
      obtain ⟨top, firstPair, secondPair⟩ := machine.square declared
      obtain ⟨left, firstStep, afterFirst⟩ := Option.bind_eq_some_iff.mp firstPair
      obtain ⟨right, secondStep, afterSecond⟩ := Option.bind_eq_some_iff.mp secondPair
      rw [leftWord, within_append] at ih
      obtain ⟨base, ran, headInside, restInside⟩ := ih
      have same : base = head.target := Option.some.inj (ran.symm.trans head.executed)
      subst base
      simp only [within, firstStep, afterFirst, Option.map_some, Option.getD_some,
        Bool.and_eq_true] at restInside
      obtain ⟨atBase, atLeft, suffixInside⟩ := restInside
      have atRight := squareClosed declared firstStep secondStep afterFirst afterSecond atBase atLeft
        (within_starts suffixInside)
      rw [rightWord, within_append]
      refine ⟨head.target, head.executed, headInside, ?_⟩
      simp only [within, secondStep, afterSecond, Option.map_some, Option.getD_some, Bool.and_eq_true]
      exact ⟨atBase, atRight, suffixInside⟩

private theorem within_additive_flips (M : Model) {sector : Progress → Prop} [DecidablePred sector]
    {r s : Run M.automaton Progress.zero}
    (squareClosed : ∀ {p : Progress} {first second : Axis},
      M.automaton.declared p first second → sector p → sector (p.advance first) →
      sector ((p.advance first).advance second) → sector (p.advance second))
    (inside : within M.automaton (fun p => decide (sector p)) Progress.zero r.word = true)
    (path : Flips M.automaton Progress.zero r s) :
    within M.automaton (fun p => decide (sector p)) Progress.zero s.word = true := by
  apply within_flips ?_ inside path
  intro base leftCorner rightCorner top first second square goesLeft goesRight reachesTop _
  have left := (M.step_eq_some_iff.mp goesLeft).2.2
  have right := (M.step_eq_some_iff.mp goesRight).2.2
  have finish := (M.step_eq_some_iff.mp reachesTop).2.2
  subst leftCorner rightCorner top
  simpa only [decide_eq_true_eq] using squareClosed square

end Sector

/-- Chain A has effects `++--`. -/
def profileA : Profile := ⟨4, [0, 1, 2, 1, 0], by decide⟩

/-- Chain B has effects `+++--+--`. -/
def profileB : Profile := ⟨8, [0, 1, 2, 3, 2, 1, 2, 1, 0], by decide⟩

/-- Chain C has effects `++--+++---`. -/
def profileC : Profile := ⟨10, [0, 1, 2, 1, 0, 1, 2, 3, 2, 1, 0], by decide⟩

def model (cap : Nat) : Model := ⟨profileA, profileB, profileC, cap⟩

/-- `CBBBBBCCCCAAAACCCCCBBB`. An occurrence of an axis names its next event. -/
def u : List Axis :=
  [.c, .b, .b, .b, .b, .b, .c, .c, .c, .c, .a, .a, .a, .a, .c, .c, .c, .c, .c, .b, .b, .b]

/-- `CBBBBBAAAACCCCCCCCCBBB`. -/
def v : List Axis :=
  [.c, .b, .b, .b, .b, .b, .a, .a, .a, .a, .c, .c, .c, .c, .c, .c, .c, .c, .c, .b, .b, .b]

def uAtFour : (model 4).Complete := (model 4).completeOf u (by decide)

def vAtFour : (model 4).Complete := (model 4).completeOf v (by decide)

/-- On all prefixes these implications impose B3 before C2, C7 before B6,
and C2 before A2, respectively. -/
def capFourSector (p : Progress) : Prop :=
  (2 ≤ p.c → 3 ≤ p.b) ∧ (6 ≤ p.b → 7 ≤ p.c) ∧ (2 ≤ p.a → 2 ≤ p.c)

local instance (p : Progress) : Decidable (capFourSector p) := by
  unfold capFourSector
  infer_instance

private theorem critical_corner_unsafe {p : Progress} (safe : (model 4).safe p)
    (critical : (p.b = 3 ∧ p.c = 2) ∨ (p.b = 6 ∧ p.c = 7) ∨
      (p.a = 2 ∧ p.c = 2 ∧ 3 ≤ p.b ∧ p.b ≤ 5)) : False := by
  have load := safe.2
  change profileA.height p.a + profileB.height p.b + profileC.height p.c ≤ 4 at load
  rcases critical with ⟨b, c⟩ | ⟨b, c⟩ | ⟨a, c, bMin, bMax⟩
  · rw [b, c] at load
    change profileA.height p.a + 3 + 2 ≤ 4 at load
    omega
  · rw [b, c] at load
    change profileA.height p.a + 2 + 3 ≤ 4 at load
    omega
  · rw [a, c] at load
    change 2 + profileB.height p.b + 2 ≤ 4 at load
    have positive : 1 ≤ profileB.height p.b := by
      have counts : p.b = 3 ∨ p.b = 4 ∨ p.b = 5 := by omega
      rcases counts with b | b | b <;> rw [b] <;> decide
    omega

/-- The two global precedences bound B's progress during an A2/C2 exchange.
All three possible breaches of the sector would require an unsafe top corner. -/
theorem capFour_sector_square {p : Progress} {first second : Axis}
    (square : (model 4).automaton.declared p first second)
    (base : capFourSector p) (left : capFourSector (p.advance first))
    (top : capFourSector ((p.advance first).advance second)) :
    capFourSector (p.advance second) := by
  by_contra outside
  apply critical_corner_unsafe ((model 4).declared_iff.mp square).2.2.2.2
  cases first <;> cases second <;>
    simp only [capFourSector, Progress.advance] at base left top outside ⊢ <;> omega

/-- The word executes within the three precedences at every prefix. -/
def InCapFourSector (word : List Axis) : Prop :=
  within (model 4).automaton (fun p => decide (capFourSector p)) Progress.zero word = true

theorem cap_four_sector_closed {left right : Run (model 4).automaton Progress.zero}
    (inside : InCapFourSector left.word) (path : Flips (model 4).automaton Progress.zero left right) :
    InCapFourSector right.word :=
  within_additive_flips (model 4) capFour_sector_square inside path

theorem disconnected_at_four :
    ¬ Flips (model 4).automaton Progress.zero uAtFour.val vAtFour.val := by
  intro path
  have initial : InCapFourSector uAtFour.val.word := by unfold InCapFourSector; decide
  have excluded : ¬ InCapFourSector vAtFour.val.word := by unfold InCapFourSector; decide
  exact excluded (cap_four_sector_closed initial path)

section MarkerWitnesses

private def block (axis : Axis) (count : Nat) : List Axis := List.replicate count axis

private def highAWitness (context : Nat × Nat) : List Axis :=
  let (b, c) := context
  block .b b ++ block .c c ++ block .a 4 ++ block .b (8 - b) ++ block .c (10 - c)

private def lowAWitness (ordinal c : Nat) : List Axis :=
  block .b 5 ++
    if c ≠ 2 then block .c c ++ block .a 4 ++ block .c (10 - c) ++ block .b 3
    else if ordinal = 1 then [.c, .c, .a, .c, .a, .a, .a] ++ block .c 7 ++ block .b 3
    else [.c, .a, .a, .a, .c, .a] ++ block .c 8 ++ block .b 3

private def highCWitness (context : Nat × Nat) : List Axis :=
  let (a, b) := context
  block .b b ++ block .a a ++ block .c 4 ++ block .a (4 - a) ++ block .b (8 - b) ++ block .c 6

private def lowCWitness (a : Nat) : List Axis :=
  block .b 5 ++ block .c 3 ++ block .a a ++ block .c 2 ++ block .a (4 - a) ++
    block .c 5 ++ block .b 3

private def highAContexts : List (Nat × Nat) :=
  [(5, 5), (5, 4), (6, 4), (7, 4), (8, 4), (8, 3), (8, 2), (8, 1), (7, 1),
    (7, 0), (6, 0), (5, 0), (5, 1)]

private def highCContexts : List (Nat × Nat) :=
  [(0, 5), (0, 6), (0, 7), (0, 8), (1, 8), (2, 8), (3, 8), (4, 8), (4, 7),
    (4, 6), (4, 5)]

/-- Complete schedule witnesses for every vertex of the four context walks.
The fourteen unchanged markers use the single witness U. -/
private def witnesses (m : Marker) : List (List Axis) :=
  match m.axis, m.ordinal with
  | .a, 1 => [5, 4, 3, 2, 1].map (lowAWitness 1)
  | .a, 2 | .a, 3 => highAContexts.map highAWitness
  | .a, 4 => [5, 4, 3, 2, 1].map (lowAWitness 4)
  | .c, 2 | .c, 3 => highCContexts.map highCWitness
  | .c, 4 | .c, 5 => [0, 1, 2, 3, 4].map lowCWitness
  | _, _ => [u]

private theorem witnesses_checked (m : Marker) (valid : m.Valid (model 4)) :
    Marker.checkWalk (model 4) m u v (witnesses m) = true := by
  rcases m with ⟨axis, ordinal⟩
  cases axis with
  | a =>
    change 0 < ordinal ∧ ordinal ≤ 4 at valid
    obtain ⟨pos, bound⟩ := valid
    interval_cases ordinal <;> decide +kernel
  | b =>
    change 0 < ordinal ∧ ordinal ≤ 8 at valid
    obtain ⟨pos, bound⟩ := valid
    interval_cases ordinal <;> decide +kernel
  | c =>
    change 0 < ordinal ∧ ordinal ≤ 10 at valid
    obtain ⟨pos, bound⟩ := valid
    interval_cases ordinal <;> decide +kernel

theorem same_marker_components : (model 4).SameMarkerComponents uAtFour vAtFour := by
  intro m valid
  exact Marker.checkWalk_sound (model 4) m (witnesses_checked m valid)

end MarkerWitnesses

/-- The literal complete schedules have equal viable marker components at cap
four and are in distinct adjacent-exchange classes of the additive automaton. -/
theorem cap_four_counterexample :
    (model 4).SameMarkerComponents uAtFour vAtFour ∧
      ¬ Flips (model 4).automaton Progress.zero uAtFour.val vAtFour.val :=
  ⟨same_marker_components, disconnected_at_four⟩

def uAtFive : (model 5).Complete := (model 5).completeOf u (by decide)

def vAtFive : (model 5).Complete := (model 5).completeOf v (by decide)

/-- Zero-based left positions in the current word. -/
def capFiveRoute : List Nat := [9, 8, 7, 6, 10, 9, 8, 7, 11, 10, 9, 8, 12, 11, 10, 9]

theorem cap_five_replay :
    PrefixReachability.replay (model 5).automaton Progress.zero u capFiveRoute = some v := by
  decide

theorem connected_at_five :
    Flips (model 5).automaton Progress.zero uAtFive.val vAtFive.val := by
  obtain ⟨run, word, path⟩ := PrefixReachability.replay_sound (run := uAtFive.val) cap_five_replay
  exact Run.eq_of_word (s := vAtFive.val) word ▸ path

section Cap

private theorem safe_at_higher_cap {low high : Nat} {p : Progress} (increase : low ≤ high)
    (safe : (model low).safe p) : (model high).safe p :=
  ⟨safe.1, Nat.le_trans safe.2 increase⟩

private theorem step_at_higher_cap {low high : Nat} {p q : Progress} {axis : Axis}
    (increase : low ≤ high) (step : (model low).step p axis = some q) :
    (model high).step p axis = some q := by
  obtain ⟨base, next, result⟩ := (model low).step_eq_some_iff.mp step
  exact (model high).step_eq_some_iff.mpr
    ⟨safe_at_higher_cap increase base, safe_at_higher_cap increase next, result⟩

private theorem execute_at_higher_cap {low high : Nat} {p q : Progress} {word : List Axis}
    (increase : low ≤ high) (ran : (model low).automaton.execute p word = some q) :
    (model high).automaton.execute p word = some q := by
  induction word generalizing p with
  | nil => exact ran
  | cons axis tail ih =>
    obtain ⟨base, step, rest⟩ := Option.bind_eq_some_iff.mp ran
    exact Option.bind_eq_some_iff.mpr ⟨base, step_at_higher_cap increase step, ih rest⟩

private def liftRun {low high : Nat} (increase : low ≤ high)
    (r : Run (model low).automaton Progress.zero) :
    Run (model high).automaton Progress.zero :=
  ⟨r.word, r.target, execute_at_higher_cap increase r.executed⟩

private theorem flips_at_higher_cap {low high : Nat} (increase : low ≤ high)
    {left right : Run (model low).automaton Progress.zero}
    (path : Flips (model low).automaton Progress.zero left right) :
    Flips (model high).automaton Progress.zero (liftRun increase left) (liftRun increase right) := by
  induction path with
  | refl => exact .refl
  | tail _ step ih =>
    cases step with
    | swap head first second tail square leftWord rightWord =>
      obtain ⟨different, base, left, right, top⟩ := (model low).declared_iff.mp square
      have remains := (model high).declared_iff.mpr
        ⟨different, safe_at_higher_cap increase base, safe_at_higher_cap increase left,
          safe_at_higher_cap increase right, safe_at_higher_cap increase top⟩
      exact ih.tail (.swap (liftRun increase head) first second tail remains leftWord rightWord)

/-- The literal orders U and V belong to a single complete-run class at this cap. -/
def ConnectedAt (cap : Nat) : Prop :=
  ∃ left right : (model cap).Complete,
    left.val.word = u ∧ right.val.word = v ∧
      Flips (model cap).automaton Progress.zero left.val right.val

theorem connected_at_iff (cap : Nat) : ConnectedAt cap ↔ 5 ≤ cap := by
  constructor
  · rintro ⟨left, right, leftWord, rightWord, path⟩
    by_contra tooSmall
    have capLeFour : cap ≤ 4 := by omega
    have sameLeft : liftRun capLeFour left.val = uAtFour.val := Run.eq_of_word leftWord
    have sameRight : liftRun capLeFour right.val = vAtFour.val := Run.eq_of_word rightWord
    exact disconnected_at_four (sameLeft ▸ sameRight ▸ flips_at_higher_cap capLeFour path)
  · intro capLe
    exact ⟨⟨liftRun capLe uAtFive.val, uAtFive.property⟩,
      ⟨liftRun capLe vAtFive.val, vAtFive.property⟩, rfl, rfl,
      flips_at_higher_cap capLe connected_at_five⟩

end Cap

section RouteLength

/-- Count the ordered A/C pairs with the A event first. -/
private def aBeforeC : List Axis → Nat
  | [] => 0
  | .a :: tail => tail.count .c + aBeforeC tail
  | _ :: tail => aBeforeC tail

private theorem aBeforeC_swap (head : List Axis) (first second : Axis) (tail : List Axis) :
    aBeforeC (head ++ second :: first :: tail) ≤ aBeforeC (head ++ first :: second :: tail) + 1 := by
  induction head with
  | nil =>
    cases first <;> cases second <;> simp [aBeforeC] <;> omega
  | cons axis head ih =>
    cases axis with
    | a =>
      have counts := ((List.Perm.swap second first tail).append_left head).count_eq Axis.c
      simp only [List.cons_append, aBeforeC]
      omega
    | b => exact ih
    | c => exact ih

private theorem replay_rank {cap : Nat} {positions : List Nat} {word next : List Axis}
    (checked : PrefixReachability.replay (model cap).automaton Progress.zero word positions =
      some next) : aBeforeC next ≤ aBeforeC word + positions.length := by
  induction positions generalizing word with
  | nil =>
    have same : word = next := Option.some.inj checked
    simp [same]
  | cons position rest ih =>
    obtain ⟨middle, swap, later⟩ := Option.bind_eq_some_iff.mp checked
    obtain ⟨head, _, first, second, tail, _, _, _, before, after⟩ :=
      (PrefixReachability.swapAt_eq_some_iff (model cap).automaton).mp swap
    have swappedRank : aBeforeC middle ≤ aBeforeC word + 1 := by
      rw [before, after]
      exact aBeforeC_swap head first second tail
    have laterRank := ih later
    simp only [List.length_cons]
    omega

theorem cap_five_route_is_shortest {cap : Nat} {positions : List Nat}
    (checked :
      PrefixReachability.replay (model cap).automaton Progress.zero u positions = some v) :
    capFiveRoute.length ≤ positions.length := by
  have ranks := replay_rank checked
  have sourceRank : aBeforeC u = 20 := by decide
  have targetRank : aBeforeC v = 36 := by decide
  rw [sourceRank, targetRank] at ranks
  change 16 ≤ positions.length
  omega

end RouteLength

section PositiveValley

/-- The effects are `+-`, `++-+--`, and `+-` at cap two. -/
def positiveValleyModel : Model :=
  let hill : Profile := ⟨2, [0, 1, 0], by decide⟩
  ⟨hill, ⟨6, [0, 1, 2, 1, 2, 1, 0], by decide⟩, hill, 2⟩

/-- `BBBAACCBBB`. -/
def positiveValleySource : positiveValleyModel.Complete :=
  positiveValleyModel.completeOf [.b, .b, .b, .a, .a, .c, .c, .b, .b, .b] (by decide)

/-- `BBBCCAABBB`. -/
def positiveValleyTarget : positiveValleyModel.Complete :=
  positiveValleyModel.completeOf [.b, .b, .b, .c, .c, .a, .a, .b, .b, .b] (by decide)

/-- A1 and C1 follow B2 and precede B4. The remaining precedence is A1 before C1. -/
private def positiveValleySector (p : Progress) : Prop :=
  (1 ≤ p.a → 2 ≤ p.b) ∧ (1 ≤ p.c → 2 ≤ p.b) ∧
    (4 ≤ p.b → 1 ≤ p.a) ∧ (4 ≤ p.b → 1 ≤ p.c) ∧ (1 ≤ p.c → 1 ≤ p.a)

local instance (p : Progress) : Decidable (positiveValleySector p) := by
  unfold positiveValleySector
  infer_instance

private theorem positive_valley_unsafe_corner {p : Progress} (safe : positiveValleyModel.safe p)
    (critical : ((p.b = 2 ∨ p.b = 4) ∧ (p.a = 1 ∨ p.c = 1)) ∨
      (p.a = 1 ∧ p.c = 1 ∧ 2 ≤ p.b ∧ p.b ≤ 3)) : False := by
  have load := safe.2
  change positiveValleyModel.a.height p.a + positiveValleyModel.b.height p.b +
    positiveValleyModel.c.height p.c ≤ 2 at load
  rcases critical with ⟨peak, other⟩ | ⟨a, c, bMin, bMax⟩
  · have heightB : positiveValleyModel.b.height p.b = 2 := by
      rcases peak with b | b <;> rw [b] <;> rfl
    rw [heightB] at load
    rcases other with a | c
    · rw [a] at load
      change 1 + 2 + positiveValleyModel.c.height p.c ≤ 2 at load
      omega
    · rw [c] at load
      change positiveValleyModel.a.height p.a + 2 + 1 ≤ 2 at load
      omega
  · rw [a, c] at load
    change 1 + positiveValleyModel.b.height p.b + 1 ≤ 2 at load
    have positive : 1 ≤ positiveValleyModel.b.height p.b := by
      have count : p.b = 2 ∨ p.b = 3 := by omega
      rcases count with b | b <;> rw [b] <;> decide
    omega

private theorem positive_valley_sector_square {p : Progress} {first second : Axis}
    (square : positiveValleyModel.automaton.declared p first second)
    (base : positiveValleySector p) (left : positiveValleySector (p.advance first))
    (top : positiveValleySector ((p.advance first).advance second)) :
    positiveValleySector (p.advance second) := by
  by_contra outside
  apply positive_valley_unsafe_corner (positiveValleyModel.declared_iff.mp square).2.2.2.2
  cases first <;> cases second <;>
    simp only [positiveValleySector, Progress.advance] at base left top outside ⊢ <;> omega

/-- A and C's peaks sum to the cap. Along a route from the source, the locked
B2 and B4 orders would keep B at a positive load during any A1/C1 exchange. -/
theorem positive_valley_peak_fit_disconnected :
    positiveValleyModel.a.height 1 + positiveValleyModel.c.height 1 = positiveValleyModel.cap ∧
      ¬ Flips positiveValleyModel.automaton Progress.zero
        positiveValleySource.val positiveValleyTarget.val := by
  refine ⟨by decide, ?_⟩
  intro path
  have excluded : ¬ within positiveValleyModel.automaton (fun p => decide (positiveValleySector p))
      Progress.zero positiveValleyTarget.val.word = true := by decide
  exact excluded (within_additive_flips positiveValleyModel positive_valley_sector_square
    (by decide) path)

end PositiveValley

/--
info: 'Minerva.Experiments.RunKoszul.AdditiveCounterexample.positive_valley_peak_fit_disconnected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms positive_valley_peak_fit_disconnected

/--
info: 'Minerva.Experiments.RunKoszul.AdditiveCounterexample.cap_four_sector_closed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cap_four_sector_closed

/--
info: 'Minerva.Experiments.RunKoszul.AdditiveCounterexample.cap_four_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cap_four_counterexample

/--
info: 'Minerva.Experiments.RunKoszul.AdditiveCounterexample.cap_five_replay' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms cap_five_replay

/--
info: 'Minerva.Experiments.RunKoszul.AdditiveCounterexample.connected_at_five' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms connected_at_five

/--
info: 'Minerva.Experiments.RunKoszul.AdditiveCounterexample.connected_at_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms connected_at_iff

/--
info: 'Minerva.Experiments.RunKoszul.AdditiveCounterexample.cap_five_route_is_shortest' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cap_five_route_is_shortest

end Minerva.Experiments.RunKoszul.AdditiveCounterexample
