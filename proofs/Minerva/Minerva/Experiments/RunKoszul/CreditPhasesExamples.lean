import Minerva.Experiments.RunKoszul.CreditPhases
import Minerva.Experiments.RunKoszul.ResourceProfile

/-!
# Two reserve crossings require two helper phases

The eight base events are the ordinal sum of two pairs of jobs. Each job has
a named reserve and an exact return. Four further names form a helper chain.
At cap `(1, 1)`, the forty positions `vector_multiphase.json`
certificate connect the two serial endpoints. Every successful position
trace makes the first pair of reserves cross at helper index one and the
second pair at index three. Fixing any one prefix disconnects the admitted
base endpoints. An interface that consults several records of the helper
front poses a separate sufficiency question.

A second instance retains the same transition rules and requires a physical
lower bound of zero. Both of its fixed endpoints are physically executable.
A relative release finances an upper-only route between them. The lower
bound prevents their named reserve crossing.
-/

namespace Minerva.Experiments.RunKoszul.CreditPhases.Examples

open EndingCells EndingCells.PrefixReachability ResourceCredit

inductive Event where
  | aPlus | aMinus | bPlus | bMinus | cPlus | cMinus | dPlus | dMinus
  | h1 | h2 | h3 | h4
  deriving DecidableEq

open Event

/-- A job is pending (0), holding its footprint (1), or returned (2).
`helper` is the length of the executed named helper prefix. -/
structure State where
  a : Fin 3
  b : Fin 3
  c : Fin 3
  d : Fin 3
  helper : Fin 5
  deriving DecidableEq

def initial : State := ⟨0, 0, 0, 0, 0⟩

def helperEvent : Event → Bool
  | h1 | h2 | h3 | h4 => true
  | _ => false

structure Charges where
  firstStage : Load
  secondStage : Load
  helper : List Load
  floorAtZero : Bool

private def holding (phase : Fin 3) (charge : Load) : Load := if phase = 1 then charge else 0

/-- Only outstanding jobs contribute base load. The helper contributes its signed prefix sum. -/
def load (charges : Charges) (s : State) : Load :=
  holding s.a charges.firstStage + holding s.b charges.firstStage +
  holding s.c charges.secondStage + holding s.d charges.secondStage +
  prefixLoad charges.helper s.helper.val

private def fits (charges : Charges) (s : State) : Bool :=
  decide (load charges s ≤ (1, 1)) && (!charges.floorAtZero || decide (0 ≤ load charges s))

private def enabled (charges : Charges) (s : State) : Event → Bool
  | aPlus  => s.a == 0 && s.c == 0 && s.d == 0
  | aMinus => s.a == 1 && s.c == 0 && s.d == 0
  | bPlus  => s.b == 0 && s.c == 0 && s.d == 0
  | bMinus => s.b == 1 && s.c == 0 && s.d == 0
  | cPlus  => s.c == 0 && s.a == 2 && s.b == 2
  | cMinus => s.c == 1 && s.a == 2 && s.b == 2
  | dPlus  => s.d == 0 && s.a == 2 && s.b == 2
  | dMinus => s.d == 1 && s.a == 2 && s.b == 2
  | h1 => s.helper == 0 && decide (0 < charges.helper.length)
  | h2 => s.helper == 1 && decide (1 < charges.helper.length)
  | h3 => s.helper == 2 && decide (2 < charges.helper.length)
  | h4 => s.helper == 3 && decide (3 < charges.helper.length)

private def advance (s : State) : Event → State
  | aPlus => { s with a := 1 }
  | aMinus => { s with a := 2 }
  | bPlus => { s with b := 1 }
  | bMinus => { s with b := 2 }
  | cPlus => { s with c := 1 }
  | cMinus => { s with c := 2 }
  | dPlus => { s with d := 1 }
  | dMinus => { s with d := 2 }
  | h1 => { s with helper := 1 }
  | h2 => { s with helper := 2 }
  | h3 => { s with helper := 3 }
  | h4 => { s with helper := 4 }

private def step (charges : Charges) (s : State) (e : Event) : Option State :=
  if enabled charges s e && fits charges s && fits charges (advance s e) then some (advance s e)
  else none

private def pairStep (charges : Charges) (s : State) (x y : Event) : Option State :=
  step charges s x >>= fun next => step charges next y

/-- Declare every admitted square on distinct names. -/
def machine (charges : Charges) : Automaton State Event where
  step := step charges
  declared s x y := x ≠ y ∧ (pairStep charges s x y).isSome = true ∧
    pairStep charges s x y = pairStep charges s y x
  symmetric := by
    rintro _ _ _ ⟨ne, ok, same⟩
    exact ⟨ne.symm, same ▸ ok, same.symm⟩
  irreflexive _ _ square := square.1 rfl
  square := by
    rintro s x y ⟨_, ok, same⟩
    cases ran : pairStep charges s x y with
    | none => simp [ran] at ok
    | some t => exact ⟨t, ran, same.symm.trans ran⟩

instance (charges : Charges) (s : State) (x y : Event) : Decidable ((machine charges).declared s x y) :=
  inferInstanceAs (Decidable (x ≠ y ∧ (pairStep charges s x y).isSome = true ∧
    pairStep charges s x y = pairStep charges s y x))

private theorem step_helper {charges : Charges} {s t : State} {e : Event}
    (ran : (machine charges).step s e = some t) :
    t.helper.val = s.helper.val + (if helperEvent e then 1 else 0) := by
  change step charges s e = some t at ran
  unfold step at ran
  split at ran
  · rename_i ok
    cases ran
    cases e <;> simp_all [advance, helperEvent, enabled] <;> rfl
  · contradiction

/-- The field read at a crossing counts actual named helper occurrences in its word prefix. -/
theorem execute_helper_count {charges : Charges} {s t : State} {word : List Event}
    (ran : (machine charges).execute s word = some t) :
    t.helper.val = s.helper.val + (word.filter helperEvent).length := by
  induction word generalizing s with
  | nil => cases ran; simp
  | cons e rest ih =>
    cases hs : (machine charges).step s e with
    | none => simp [Automaton.execute, hs] at ran
    | some next =>
      have more := ih (s := next) (by simpa [Automaton.execute, hs] using ran)
      have one := step_helper hs
      cases h : helperEvent e <;> simp [h] at * <;> omega

def separated : Charges := ⟨(1, 0), (0, 1), [(-1, 0), (1, 0), (0, -1), (0, 1)], false⟩
def helperTail : List Event := [h1, h2, h3, h4]
def sourceBase : List Event := [aPlus, aMinus, bPlus, bMinus, cPlus, cMinus, dPlus, dMinus]
def targetBase : List Event := [bPlus, bMinus, aPlus, aMinus, dPlus, dMinus, cPlus, cMinus]
def sourceWord : List Event := sourceBase ++ helperTail
def targetWord : List Event := targetBase ++ helperTail

def sourceRun : Run (machine separated) initial := ⟨sourceWord, ⟨2, 2, 2, 2, 4⟩, by decide +kernel⟩
def targetRun : Run (machine separated) initial := ⟨targetWord, ⟨2, 2, 2, 2, 4⟩, by decide +kernel⟩

/-- Zero-based positions from `oracle/certificates/vector_multiphase.json`. -/
def certificate : List Nat :=
  [7, 6, 5, 4, 3, 2, 1, 0, 2, 1, 0, 3, 2, 1, 2, 3, 8, 7, 6, 5,
   9, 8, 7, 6, 8, 7, 6, 5, 4, 9, 8, 7, 6, 5, 8, 7, 6, 9, 8, 7]

set_option maxRecDepth 8192 in
theorem certificate_checked : certificate.length = 40 ∧
    replay (machine separated) initial sourceWord certificate = some targetWord := by decide +kernel

theorem separated_connected : Flips (machine separated) initial sourceRun targetRun :=
  flips_iff_exists_replay.mpr ⟨certificate, certificate_checked.2⟩

private theorem separated_squares : ∀ a b c d : Fin 3, ∀ j : Fin 5,
    ((machine separated).declared ⟨a, b, c, d, j⟩ aPlus bPlus → j = 1) ∧
    ((machine separated).declared ⟨a, b, c, d, j⟩ cPlus dPlus → j = 3) := by decide +kernel

/-- Both crossings occur on every connecting trace. Each witness includes the actual replay
prefix and certified square. Its predicate counts the preceding helper names in that word. -/
theorem every_trace_uses_two_phases {trace : List Nat}
    (checked : replay (machine separated) initial sourceWord trace = some targetWord) :
    CrossesAt (machine separated) initial sourceWord trace aPlus bPlus
      (fun head _ => (head.filter helperEvent).length = 1) ∧
    CrossesAt (machine separated) initial sourceWord trace cPlus dPlus
      (fun head _ => (head.filter helperEvent).length = 3) := by
  constructor
  · apply crossesAt_of_replay _ checked (by decide)
    intro head state reached declared
    have phase := (separated_squares state.a state.b state.c state.d state.helper).1 declared
    have counted : (head.filter helperEvent).length = state.helper.val := by
      simpa [initial] using (execute_helper_count reached).symm
    exact counted.trans (congrArg Fin.val phase)
  · apply crossesAt_of_replay _ checked (by decide)
    intro head state reached declared
    have phase := (separated_squares state.a state.b state.c state.d state.helper).2 declared
    have counted : (head.filter helperEvent).length = state.helper.val := by
      simpa [initial] using (execute_helper_count reached).symm
    exact counted.trans (congrArg Fin.val phase)

/-- No one of the five attained helper loads can pay for both named reserve pairs. -/
theorem no_fixed_prefix : ¬∃ j : Fin 5,
    (2, 0) + prefixLoad separated.helper j.val ≤ ((1, 1) : Load) ∧
    (0, 2) + prefixLoad separated.helper j.val ≤ ((1, 1) : Load) := by decide +kernel

/-- A helper prefix parked before any base event. -/
def parked (j : Fin 5) : State := { initial with helper := j }

/-- Each selected helper prefix and both serial base words from it are admitted. -/
theorem parked_admission : ∀ j : Fin 5,
    (machine separated).execute initial (helperTail.take j.val) = some (parked j) ∧
    (machine separated).execute (parked j) sourceBase = some ⟨2, 2, 2, 2, j⟩ ∧
    (machine separated).execute (parked j) targetBase = some ⟨2, 2, 2, 2, j⟩ := by decide +kernel

def parkedSource (j : Fin 5) : Run (machine separated) (parked j) :=
  ⟨sourceBase, ⟨2, 2, 2, 2, j⟩, (parked_admission j).2.1⟩
def parkedTarget (j : Fin 5) : Run (machine separated) (parked j) :=
  ⟨targetBase, ⟨2, 2, 2, 2, j⟩, (parked_admission j).2.2⟩

private theorem parked_prefix_count {j : Fin 5} {past : List Nat} {head suffix : List Event}
    (checked : replay (machine separated) (parked j) sourceBase past = some (head ++ suffix)) :
    (head.filter helperEvent).length = 0 := by
  obtain ⟨r, word, path⟩ := replay_sound (run := parkedSource j) checked
  have lengths := ((flips_perm path).filter helperEvent).length_eq
  change (sourceBase.filter helperEvent).length = (r.word.filter helperEvent).length at lengths
  rw [word, List.filter_append, List.length_append] at lengths
  have noHelper : (sourceBase.filter helperEvent).length = 0 := rfl
  omega

private theorem parked_crossing_eq {j i : Fin 5} {trace : List Nat} {x y : Event}
    (checked : replay (machine separated) (parked j) sourceBase trace = some targetBase)
    (changed : pairOrder x y sourceBase ≠ pairOrder x y targetBase)
    (forced : ∀ s, (machine separated).declared s x y → s.helper = i) : j = i := by
  have crossing := crossesAt_of_replay (machine separated) checked changed
    (atHead := fun _ s => s.helper = i) (fun _ s _ square => forced s square)
  obtain ⟨_, _, head, _, s, _, ran, phase, orient⟩ := crossing
  have empty : (head.filter helperEvent).length = 0 := by
    rcases orient with ⟨_, before⟩ | ⟨_, before⟩ <;> exact parked_prefix_count before
  have count := execute_helper_count ran
  rw [phase, empty, Nat.add_zero] at count
  exact Fin.ext count.symm

/-- Once any one actual helper prefix is parked, the two admitted base runs lie in
separate components. A base-only exchange route cannot move a helper name. -/
theorem parked_endpoints_disconnected (j : Fin 5) :
    ¬Flips (machine separated) (parked j) (parkedSource j) (parkedTarget j) := by
  intro path
  obtain ⟨trace, checked⟩ := flips_iff_exists_replay.mp path
  have one : j = 1 := parked_crossing_eq (x := aPlus) (y := bPlus) checked (by decide)
    (fun s => (separated_squares s.a s.b s.c s.d s.helper).1)
  have three : j = 3 := parked_crossing_eq (x := cPlus) (y := dPlus) checked (by decide)
    (fun s => (separated_squares s.a s.b s.c s.d s.helper).2)
  exact (by decide : (1 : Fin 5) ≠ 3) (one.symm.trans three)

/-- Two diagonal unit jobs. After both return, `cPlus` supplies the unit that backs
an appended `h1` at the endpoints. The helper releases one unit and then restores it. -/
def inventoryControl (floorAtZero : Bool) : Charges :=
  ⟨(1, 1), (1, 1), [(-1, -1), (1, 1)], floorAtZero⟩

def inventorySourceWord : List Event := [aPlus, aMinus, bPlus, bMinus, cPlus, h1, h2]
def inventoryTargetWord : List Event := [bPlus, bMinus, aPlus, aMinus, cPlus, h1, h2]
def inventoryFinal : State := ⟨2, 2, 1, 0, 2⟩

/-- All four endpoint admissions hold, including both with the physical lower bound. -/
theorem inventory_endpoints (floorAtZero : Bool) :
    (machine (inventoryControl floorAtZero)).execute initial inventorySourceWord = some inventoryFinal ∧
    (machine (inventoryControl floorAtZero)).execute initial inventoryTargetWord = some inventoryFinal := by
  cases floorAtZero <;> decide +kernel

def inventorySource (floorAtZero : Bool) : Run (machine (inventoryControl floorAtZero)) initial :=
  ⟨inventorySourceWord, inventoryFinal, (inventory_endpoints floorAtZero).1⟩

def inventoryTarget (floorAtZero : Bool) : Run (machine (inventoryControl floorAtZero)) initial :=
  ⟨inventoryTargetWord, inventoryFinal, (inventory_endpoints floorAtZero).2⟩

/-- Parking the first helper at the empty base prefix creates load `(-1,-1)`. -/
theorem parking_requires_inventory :
    prefixLoad (inventoryControl false).helper 1 = (-1, -1) ∧
    (machine (inventoryControl false)).execute initial [h1] = some { initial with helper := 1 } ∧
    (machine (inventoryControl true)).execute initial [h1] = none := by decide +kernel

private theorem physical_square_absent : ∀ a b c d : Fin 3, ∀ j : Fin 5,
    ¬(machine (inventoryControl true)).declared ⟨a, b, c, d, j⟩ aPlus bPlus := by decide +kernel

/-- The same admitted endpoints connect with relative signed loads and disconnect
when every intermediate load must also be nonnegative. -/
theorem lower_bound_changes_connectivity :
    Flips (machine (inventoryControl false)) initial (inventorySource false) (inventoryTarget false) ∧
    ¬Flips (machine (inventoryControl true)) initial (inventorySource true) (inventoryTarget true) := by
  constructor
  · apply flips_iff_exists_replay.mpr
    exact ⟨[4, 3, 2, 1, 0, 2, 1, 3, 2, 0, 1, 2, 3, 4], by decide +kernel⟩
  · intro path
    obtain ⟨trace, checked⟩ := flips_iff_exists_replay.mp path
    have crossing := crossesAt_of_replay (machine (inventoryControl true)) checked
      (x := aPlus) (y := bPlus) (atHead := fun _ _ => False) (by decide)
      (fun _ s _ => physical_square_absent s.a s.b s.c s.d s.helper)
    obtain ⟨_, _, _, _, _, _, _, impossible, _⟩ := crossing
    exact impossible

/-- info: 'Minerva.Experiments.RunKoszul.CreditPhases.Examples.execute_helper_count' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms execute_helper_count

/-- info: 'Minerva.Experiments.RunKoszul.CreditPhases.Examples.certificate_checked' depends on axioms: [propext] -/
#guard_msgs in
#print axioms certificate_checked

/-- info: 'Minerva.Experiments.RunKoszul.CreditPhases.Examples.separated_connected' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms separated_connected

/--
info: 'Minerva.Experiments.RunKoszul.CreditPhases.Examples.every_trace_uses_two_phases' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms every_trace_uses_two_phases

/-- info: 'Minerva.Experiments.RunKoszul.CreditPhases.Examples.no_fixed_prefix' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms no_fixed_prefix

/-- info: 'Minerva.Experiments.RunKoszul.CreditPhases.Examples.parked_admission' depends on axioms: [propext] -/
#guard_msgs in
#print axioms parked_admission

/--
info: 'Minerva.Experiments.RunKoszul.CreditPhases.Examples.parked_endpoints_disconnected' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms parked_endpoints_disconnected

/-- info: 'Minerva.Experiments.RunKoszul.CreditPhases.Examples.inventory_endpoints' depends on axioms: [propext] -/
#guard_msgs in
#print axioms inventory_endpoints

/-- info: 'Minerva.Experiments.RunKoszul.CreditPhases.Examples.parking_requires_inventory' depends on axioms: [propext] -/
#guard_msgs in
#print axioms parking_requires_inventory

/--
info: 'Minerva.Experiments.RunKoszul.CreditPhases.Examples.lower_bound_changes_connectivity' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms lower_bound_changes_connectivity

end Minerva.Experiments.RunKoszul.CreditPhases.Examples
