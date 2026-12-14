import Minerva.Experiments.RunKoszul.OrderedStageCredit

/-!
# Ordered-stage credit controls

The controls exercise the named graph. An unchanged later stage can block an
otherwise affordable stage operation, and the two coordinates of a single
stage's witness must come from one actual prefix. Different stages can use
different prefixes and still share one route.
-/

namespace Minerva.Experiments.RunKoszul.OrderedStageCredit.Examples

def original : Nat → Bool := fun _ => false
def flipFirst : Nat → Bool := fun i => i == 0
def flipBoth : Nat → Bool := fun _ => true

def early : Stage := ⟨(2, 0), (2, 0), by decide, by decide⟩
def heavy : Stage := ⟨(3, 0), (0, 0), by decide, by decide⟩
def exposedHelper : List Charge := [(1, 0), (-2, 0), (1, 0)]
def exposedCap : Charge := (3, 0)

private theorem noSuffixWitness : ¬ StageWitness exposedCap exposedHelper early [heavy] := by
  rintro ⟨j, hj, activation, overlap⟩
  have casesJ : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by
    change j ≤ 3 at hj
    omega
  rcases casesJ with rfl | rfl | rfl | rfl <;> revert activation overlap <;> decide

/-- Both complete endpoint words admit. The earlier stage is affordable by
itself at prefix two, and adding an unchanged stage rules out every route. -/
theorem unchanged_suffix_blocks :
    Connected [early] exposedHelper exposedCap
      (endpoint [early] exposedHelper original) (endpoint [early] exposedHelper flipFirst) ∧
    Legal [early, heavy] exposedHelper exposedCap (endpoint [early, heavy] exposedHelper original) ∧
    Legal [early, heavy] exposedHelper exposedCap (endpoint [early, heavy] exposedHelper flipFirst) ∧
    ¬ Connected [early, heavy] exposedHelper exposedCap
      (endpoint [early, heavy] exposedHelper original) (endpoint [early, heavy] exposedHelper flipFirst) := by
  refine ⟨?_, (endpoint_legal_iff ..).mpr (by decide), (endpoint_legal_iff ..).mpr (by decide), ?_⟩
  · apply connected_of_stageWitnesses (by decide) (by decide)
    intro pre s tail align _
    have len := congrArg List.length align
    simp only [List.length_append, List.length_cons, List.length_nil] at len
    have empty : pre = [] := List.length_eq_zero_iff.mp (by omega)
    subst pre
    simp only [List.nil_append, List.cons.injEq] at align
    obtain ⟨rfl, rfl⟩ := align
    exact ⟨2, by decide, by decide, by decide⟩
  · intro route
    exact noSuffixWitness (stageWitnesses_of_connected route [] early [heavy] rfl (by decide))

def diagonal : Stage := ⟨(1, 1), (1, 1), by decide, by decide⟩
def splitHelper : List Charge := [(-2, 0), (2, -2), (0, 2)]
def diagonalCap : Charge := (1, 1)

def coordinateFits (coord : Charge → Int) (j : Nat) : Prop :=
  j ≤ splitHelper.length ∧
  coord (prefixPeak (splitHelper.take j) + stagePeak [diagonal]) ≤ coord diagonalCap ∧
  coord ((splitHelper.take j).sum + (diagonal.a + diagonal.b)) ≤ coord diagonalCap

private theorem noJointWitness : ¬ StageWitness diagonalCap splitHelper diagonal [] := by
  rintro ⟨j, hj, activation, overlap⟩
  have casesJ : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by
    change j ≤ 3 at hj
    omega
  rcases casesJ with rfl | rfl | rfl | rfl <;> revert activation overlap <;> decide

/-- Prefix one supplies the first coordinate and prefix two supplies the
second. No single prefix supplies both, so the admitted words disconnect. -/
theorem independent_coordinates_do_not_connect :
    coordinateFits Prod.fst 1 ∧ coordinateFits Prod.snd 2 ∧
    Legal [diagonal] splitHelper diagonalCap (endpoint [diagonal] splitHelper original) ∧
    Legal [diagonal] splitHelper diagonalCap (endpoint [diagonal] splitHelper flipFirst) ∧
    ¬ Connected [diagonal] splitHelper diagonalCap
      (endpoint [diagonal] splitHelper original) (endpoint [diagonal] splitHelper flipFirst) := by
  refine ⟨by unfold coordinateFits; decide, by unfold coordinateFits; decide,
    (endpoint_legal_iff ..).mpr (by decide), (endpoint_legal_iff ..).mpr (by decide), ?_⟩
  intro route
  exact noJointWitness (stageWitnesses_of_connected route [] diagonal [] rfl (by decide))

def secondDirection : Stage := ⟨(0, 2), (0, 2), by decide, by decide⟩
def phasedHelper : List Charge := [(1, 1), (-1, -1), (-1, 0), (1, 0), (0, -1), (0, 1)]
def phasedCap : Charge := (3, 3)

/-- The positive excursion admits, and prefix three and prefix five support
the two stages. Joining their routes needs no helper prefix supporting both. -/
theorem separate_stage_indices_join :
    Connected [early, secondDirection] phasedHelper phasedCap
      (endpoint [early, secondDirection] phasedHelper original)
      (endpoint [early, secondDirection] phasedHelper flipBoth) ∧
    ¬ ∃ j, j ≤ phasedHelper.length ∧
      (phasedHelper.take j).sum + (early.a + early.b) ≤ phasedCap ∧
      (phasedHelper.take j).sum + (secondDirection.a + secondDirection.b) ≤ phasedCap := by
  constructor
  · apply connected_of_stageWitnesses (by decide) (by decide)
    intro pre s tail align _
    cases pre with
    | nil =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj align
      exact ⟨3, by decide, by decide, by decide⟩
    | cons p pre =>
      obtain ⟨_, left⟩ := List.cons.inj align
      cases pre with
      | nil =>
        obtain ⟨rfl, rfl⟩ := List.cons.inj left
        exact ⟨5, by decide, by decide, by decide⟩
      | cons q pre =>
        obtain ⟨_, impossible⟩ := List.cons.inj left
        have len := congrArg List.length impossible
        simp at len
  · rintro ⟨j, hj, first, second⟩
    have casesJ : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by
      change j ≤ 6 at hj
      omega
    rcases casesJ with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      revert first second <;> decide

end Minerva.Experiments.RunKoszul.OrderedStageCredit.Examples

/-- info: 'Minerva.Experiments.RunKoszul.OrderedStageCredit.Examples.unchanged_suffix_blocks' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.OrderedStageCredit.Examples.unchanged_suffix_blocks

/-- info: 'Minerva.Experiments.RunKoszul.OrderedStageCredit.Examples.independent_coordinates_do_not_connect' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.OrderedStageCredit.Examples.independent_coordinates_do_not_connect

/-- info: 'Minerva.Experiments.RunKoszul.OrderedStageCredit.Examples.separate_stage_indices_join' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.OrderedStageCredit.Examples.separate_stage_indices_join
