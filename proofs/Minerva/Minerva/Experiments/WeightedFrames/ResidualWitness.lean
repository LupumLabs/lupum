import Minerva.Experiments.WeightedFrames.ResidualObservation
import Minerva.Experiments.WeightedFrames.ResidualIndex
import Mathlib.Data.Set.Finite.Lattice

/-!
# The original unary observation in the full weighted execution

An exact empty-row cone and the observed nonempty index give a single ordinary
Rieger–Nishimura index on the full execution. It uses the original
future order and forcing substitution, including the original bottom.
-/

namespace Minerva.Experiments.WeightedFrames.ResidualWitness

open MinervaOrder.Intuitionistic
open Minerva.Intuit.WeightedObserver
open Minerva.Intuit.WeightedObserver.NeutralSpending (BudgetAccess)
open ResidualObservation (a b c theta pairCost observedModel instantiate)

section FullModel

variable {State : Type*} {Return : Type*}
variable (e : Execution (Fin 3) State Return) (w : Cost (Fin 3)) (menu : Menu)
variable (policy : e.GlobalMenu w menu) (uniform : e.Uniform w)
variable (H : Nat → Nat) (row : ResidualRow.Cone menu H (pairCost w)
  (w.weight c) (w.weight a + w.weight c))

/-- Combine the exact empty row with the exact index on nonempty masks. -/
def worldIndex (s : State) : Nat :=
  if e.present s = ∅ then H (e.credit s) else ResidualObservation.index e w s

include uniform row in
private theorem forces_theta_iff_worldIndex (s : State) (below : pairCost w < w.weight c) :
    (e.model w policy.covered).Forces ⟨s⟩ theta ↔ worldIndex e w H s = 1 := by
  by_cases empty : e.present s = ∅
  · rw [worldIndex, if_pos empty, row.one_iff]
    exact ResidualObservation.forces_empty_iff e w menu policy uniform s empty below
  · rw [worldIndex, if_neg empty]
    exact (ResidualObservation.forces_nonempty_iff e w menu policy s
      (Finset.nonempty_iff_ne_empty.mpr empty)).trans
      ((ResidualObservation.forces_not_c_iff e w menu policy uniform s).trans
        (ResidualObservation.index_eq_one_iff e w s).symm)

/-- Exact ordinary ladder on all worlds of the original execution. -/
def fullLadder (ab : w.weight a ≤ w.weight b) (below : pairCost w < w.weight c)
    {d : Nat} (listed : d ∈ menu.demands) (cheap : d ≤ w.weight c) :
    LadderIndex (observedModel (e.model w policy.covered) theta) ()
      (fun _ : e.World => True) where
  index x := worldIndex e w H x.state
  upward _ _ _ _ := trivial
  positive x _ := by
    by_cases empty : e.present x.state = ∅
    · simpa [worldIndex, empty] using row.positive (e.credit x.state)
    · let L := ResidualObservation.nonemptyLadder e w menu policy uniform listed cheap
      have pos := L.positive x (Finset.nonempty_iff_ne_empty.mpr empty)
      change 0 < ResidualObservation.index e w x.state at pos
      simpa [worldIndex, empty] using pos
  atom x _ := forces_theta_iff_worldIndex e w menu policy uniform H row x.state below
  forth x y _ reach := by
    have ac : w.weight a ≤ w.weight c := by unfold pairCost at below; omega
    by_cases empty : e.present x.state = ∅
    · by_cases early : e.credit x.state < pairCost w
      · have one : worldIndex e w H x.state = 1 := by
          simp [worldIndex, empty, (row.one_iff _).mpr early]
        have source := (forces_theta_iff_worldIndex e w menu policy uniform H row x.state
          below).mpr one
        have target := (e.model w policy.covered).forces_mono theta reach source
        have targetOne := (forces_theta_iff_worldIndex e w menu policy uniform H row y.state
          below).mp target
        exact Or.inl (one.trans targetOne.symm)
      · have tail : pairCost w ≤ e.credit x.state := Nat.le_of_not_gt early
        by_cases targetEmpty : e.present y.state = ∅
        · obtain ⟨le, spend⟩ := (ResidualObservation.empty_reaches_empty_credit_iff e w menu
            policy uniform x.state empty (e.credit y.state)).mp ⟨y, reach, targetEmpty, rfl⟩
          simpa [worldIndex, empty, targetEmpty] using row.drain tail le spend
        · have nonempty := Finset.nonempty_iff_ne_empty.mpr targetEmpty
          have activation := (ResidualObservation.empty_reaches_nonempty_index_iff e w menu
            policy uniform x.state empty ab ac listed cheap (ResidualObservation.index e w y.state)).mp
            ⟨y, reach, nonempty, rfl⟩
          have external : ResidualRow.External (w.weight c) (w.weight a + w.weight c)
              (e.credit x.state) (ResidualObservation.index e w y.state) := by
            rcases activation with one | two | four
            · exact Or.inl one.1
            · exact Or.inr (Or.inl two)
            · exact Or.inr (Or.inr four)
          let L := ResidualObservation.nonemptyLadder e w menu policy uniform listed cheap
          have pos := L.positive y nonempty
          change 0 < ResidualObservation.index e w y.state at pos
          have allowed := (row.access_iff (e.credit x.state) tail _ pos).mpr
            (Or.inr (Or.inl external))
          simpa [worldIndex, empty, targetEmpty] using allowed
    · let L := ResidualObservation.nonemptyLadder e w menu policy uniform listed cheap
      have source := Finset.nonempty_iff_ne_empty.mpr empty
      have target := L.upward x y source reach
      have access := L.forth x y source reach
      change BudgetAccess (ResidualObservation.index e w x.state)
        (ResidualObservation.index e w y.state) at access
      simpa [worldIndex, empty, Finset.nonempty_iff_ne_empty.mp target] using access
  back x i _ positive access := by
    have ac : w.weight a ≤ w.weight c := by unfold pairCost at below; omega
    change BudgetAccess (worldIndex e w H x.state) i at access
    by_cases empty : e.present x.state = ∅
    · rw [worldIndex, if_pos empty] at access
      by_cases early : e.credit x.state < pairCost w
      · have one := (row.one_iff _).mpr early
        rw [one] at access
        have same : 1 = i := by unfold BudgetAccess at access; omega
        exact ⟨x, le_rfl, by simpa [worldIndex, empty, one] using same⟩
      · have tail : pairCost w ≤ e.credit x.state := Nat.le_of_not_gt early
        rcases (row.access_iff (e.credit x.state) tail i positive).mp access with same | external | spent
        · exact ⟨x, le_rfl, by simpa [worldIndex, empty] using same.symm⟩
        · have activation : (i = 1 ∧ w.weight a ≤ e.credit x.state) ∨
              (i = 2 ∧ w.weight c ≤ e.credit x.state) ∨
              (i = 4 ∧ w.weight a + w.weight c ≤ e.credit x.state) := by
            rcases external with one | two | four
            · left
              exact ⟨one, by unfold pairCost at tail; omega⟩
            · exact Or.inr (Or.inl two)
            · exact Or.inr (Or.inr four)
          obtain ⟨y, reach, nonempty, value⟩ :=
            (ResidualObservation.empty_reaches_nonempty_index_iff e w menu policy uniform
              x.state empty ab ac listed cheap i).mpr activation
          exact ⟨y, reach, by simpa [worldIndex, Finset.nonempty_iff_ne_empty.mp nonempty] using value⟩
        · obtain ⟨v, strict, spend, value⟩ := spent
          obtain ⟨y, reach, targetEmpty, credit⟩ :=
            (ResidualObservation.empty_reaches_empty_credit_iff e w menu policy uniform
              x.state empty v).mpr ⟨strict.le, spend⟩
          exact ⟨y, reach, by simpa [worldIndex, targetEmpty, credit] using value⟩
    · rw [worldIndex, if_neg empty] at access
      let L := ResidualObservation.nonemptyLadder e w menu policy uniform listed cheap
      have nonempty := Finset.nonempty_iff_ne_empty.mpr empty
      obtain ⟨y, reach, value⟩ := L.back x i nonempty positive access
      have target := L.upward x y nonempty reach
      change ResidualObservation.index e w y.state = i at value
      exact ⟨y, reach, by simpa [worldIndex, Finset.nonempty_iff_ne_empty.mp target] using value⟩

end FullModel

section Canonical

variable (w : Cost (Fin 3)) (menu : Menu)

/-- The execution has a state at each mask and natural remaining credit. -/
abbrev canonicalExecution := GlobalMenuExamples.execution w menu

abbrev canonicalModel :=
  (canonicalExecution w menu).model w (GlobalMenuExamples.policy w menu).covered

/-- On an empty mask, the potential is the remaining credit. -/
def emptyWorld (q : Nat) : (canonicalExecution w menu).World := ⟨⟨∅, q⟩⟩

/-- The computed row index in the original potential units. -/
noncomputable def emptyIndex : Nat → Nat :=
  ResidualIndex.index menu (pairCost w) (w.weight c) (w.weight a + w.weight c)

private theorem emptyCone :
    ResidualRow.Cone menu (emptyIndex w menu) (pairCost w)
      (w.weight c) (w.weight a + w.weight c) :=
  ResidualIndex.cone menu (pairCost w) (by omega)

/-- The ordinary ladder on the canonical full mask-and-credit execution. -/
noncomputable def canonicalLadder (nonempty : menu.demands.Nonempty)
    (ab : w.weight a ≤ w.weight b) (minimum : menu.minimum nonempty ≤ w.weight a)
    (below : pairCost w < w.weight c) :
    LadderIndex (observedModel (canonicalModel w menu) theta) ()
      (fun _ : (canonicalExecution w menu).World => True) :=
  fullLadder (canonicalExecution w menu) w menu (GlobalMenuExamples.policy w menu)
    (GlobalMenuExamples.uniform w menu) (emptyIndex w menu) (emptyCone w menu) ab below
    (menu.minimum_mem nonempty) (by unfold pairCost at below; omega)

theorem canonicalLadder_index_empty (nonempty : menu.demands.Nonempty)
    (ab : w.weight a ≤ w.weight b) (minimum : menu.minimum nonempty ≤ w.weight a)
    (below : pairCost w < w.weight c) (q : Nat) :
    (canonicalLadder w menu nonempty ab minimum below).index (emptyWorld w menu q) =
      emptyIndex w menu q := by
  change (if (∅ : Finset (Fin 3)) = ∅ then emptyIndex w menu q
    else ResidualObservation.index (canonicalExecution w menu) w ⟨∅, q⟩) = _
  rw [if_pos rfl]

/-- Both ordinary ladder truth laws in the full original language at empty credit `q`. -/
theorem empty_ladder_truth (nonempty : menu.demands.Nonempty)
    (ab : w.weight a ≤ w.weight b) (minimum : menu.minimum nonempty ≤ w.weight a)
    (below : pairCost w < w.weight c) (q n : Nat) :
    ((canonicalModel w menu).Forces (emptyWorld w menu q) (instantiate theta (rnAt () (n + 1)).1) ↔
      emptyIndex w menu q ≤ n ∨ emptyIndex w menu q = n + 2) ∧
    ((canonicalModel w menu).Forces (emptyWorld w menu q) (instantiate theta (rnAt () (n + 1)).2) ↔
      emptyIndex w menu q ≤ n + 1) := by
  rw [← canonicalLadder_index_empty w menu nonempty ab minimum below q]
  let L := canonicalLadder w menu nonempty ab minimum below
  exact ⟨(ResidualObservation.forces_instantiate_iff _ _ _ _).symm.trans
    ((L.truth n).1 (emptyWorld w menu q) trivial),
    (ResidualObservation.forces_instantiate_iff _ _ _ _).symm.trans
    ((L.truth n).2 (emptyWorld w menu q) trivial)⟩

/-- The specified empty credit after `n` cycles of the selected demand. -/
def witnessCredit (nonempty : menu.demands.Nonempty) (d n : Nat) : Nat :=
  pairCost w + ResidualProgression.seedOffset (menu.minimum nonempty) d
    (w.weight c - pairCost w) + n * Nat.lcm (menu.minimum nonempty) d

/-- A fixed observation gives unbounded ordinary indices in one original menu
residue, with a failing original-language disjunction at each displayed credit. -/
theorem canonical_progression (nonempty : menu.demands.Nonempty)
    (ab : w.weight a ≤ w.weight b) (minimum : menu.minimum nonempty ≤ w.weight a)
    (below : pairCost w < w.weight c) (close : w.weight c < pairCost w + menu.minimum nonempty)
    {d : Nat} (listed : d ∈ menu.demands) (mixed : ¬ menu.minimum nonempty ∣ d) (n : Nat) :
    let q := witnessCredit w menu nonempty d n
    q % menu.demands.gcd id = witnessCredit w menu nonempty d 0 % menu.demands.gcd id ∧
      3 + 6 * n ≤ emptyIndex w menu q ∧
      ¬ (canonicalModel w menu).Forces (emptyWorld w menu q)
        (instantiate theta (rnAt () (2 + 6 * n)).2) := by
  obtain ⟨residue, lower⟩ := (emptyCone w menu).progression nonempty below close
    (by omega) listed mixed n
  change 3 + 6 * n ≤ emptyIndex w menu (witnessCredit w menu nonempty d n) at lower
  refine ⟨by simpa [witnessCredit] using residue, lower, ?_⟩
  intro holds
  have law := (empty_ladder_truth w menu nonempty ab minimum below
    (witnessCredit w menu nonempty d n) (1 + 6 * n)).2
  rw [show 1 + 6 * n + 1 = 2 + 6 * n by omega] at law
  have upper := law.mp holds
  omega

/-- Infinitely many original-language theories occur along the displayed single
residue progression. Equal theories have equal ordinary unary indices. -/
theorem infinite_theories_on_progression (nonempty : menu.demands.Nonempty)
    (ab : w.weight a ≤ w.weight b) (minimum : menu.minimum nonempty ≤ w.weight a)
    (below : pairCost w < w.weight c) (close : w.weight c < pairCost w + menu.minimum nonempty)
    {d : Nat} (listed : d ∈ menu.demands) (mixed : ¬ menu.minimum nonempty ∣ d) :
    (Set.range (fun n => Minerva.Intuit.theory (canonicalModel w menu)
      (emptyWorld w menu (witnessCredit w menu nonempty d n)))).Infinite := by
  classical
  intro finite
  let M := canonicalModel w menu
  let L := canonicalLadder w menu nonempty ab minimum below
  let selected (n : Nat) := emptyWorld w menu (witnessCredit w menu nonempty d n)
  let indexOfTheory (T : Set (Formula (Fin 3))) : Nat :=
    if present : T ∈ Set.range (Minerva.Intuit.theory M) then L.index (Classical.choose present)
    else 0
  have factor (x : (canonicalExecution w menu).World) :
      indexOfTheory (Minerva.Intuit.theory M x) = L.index x := by
    have present : Minerva.Intuit.theory M x ∈ Set.range (Minerva.Intuit.theory M) := ⟨x, rfl⟩
    unfold indexOfTheory
    rw [dif_pos present]
    apply L.index_eq_of_theory_eq trivial trivial
    ext ψ
    change (observedModel M theta).Forces (Classical.choose present) ψ ↔
      (observedModel M theta).Forces x ψ
    rw [ResidualObservation.forces_instantiate_iff, ResidualObservation.forces_instantiate_iff]
    change instantiate theta ψ ∈ Minerva.Intuit.theory M (Classical.choose present) ↔
      instantiate theta ψ ∈ Minerva.Intuit.theory M x
    rw [Classical.choose_spec present]
  have finiteIndices : (Set.range (fun n => L.index (selected n))).Finite := by
    apply (finite.image indexOfTheory).subset
    rintro _ ⟨n, rfl⟩
    exact ⟨Minerva.Intuit.theory M (selected n), ⟨n, rfl⟩, factor (selected n)⟩
  obtain ⟨bound, upper⟩ := finiteIndices.bddAbove
  have atMost := upper (show L.index (selected bound) ∈ Set.range (fun n => L.index (selected n))
    from ⟨bound, rfl⟩)
  have lower := (canonical_progression w menu nonempty ab minimum below close listed mixed bound).2.1
  change (canonicalLadder w menu nonempty ab minimum below).index
    (emptyWorld w menu (witnessCredit w menu nonempty d bound)) ≤ bound at atMost
  rw [canonicalLadder_index_empty] at atMost
  change 3 + 6 * bound ≤ emptyIndex w menu (witnessCredit w menu nonempty d bound) at lower
  omega

/-- The residual hypotheses and a nonprincipal menu yield infinitely many full
theories of the three-atom canonical execution. -/
theorem canonical_infinite_theories (nonempty : menu.demands.Nonempty)
    (ab : w.weight a ≤ w.weight b) (minimum : menu.minimum nonempty ≤ w.weight a)
    (below : pairCost w < w.weight c) (close : w.weight c < pairCost w + menu.minimum nonempty)
    (nonprincipal : ¬ menu.Principal nonempty) :
    (Set.range (Minerva.Intuit.theory (canonicalModel w menu))).Infinite := by
  have selected : ∃ d ∈ menu.demands, ¬ menu.minimum nonempty ∣ d := by
    by_contra absent
    exact nonprincipal fun d listed => Classical.byContradiction (fun mixed => absent ⟨d, listed, mixed⟩)
  obtain ⟨d, listed, mixed⟩ := selected
  apply (infinite_theories_on_progression w menu nonempty ab minimum below close listed mixed).mono
  rintro _ ⟨n, rfl⟩
  exact ⟨emptyWorld w menu (witnessCredit w menu nonempty d n), rfl⟩

end Canonical

/-- At weights `(2,2,5)` and demands `{2,3}`, the same formula grows at
the even potentials `4 + 6n`. -/
theorem example_progression (n : Nat) :
    3 + 6 * n ≤ emptyIndex ResidualObservation.exampleCost GlobalMenuExamples.spendTwoThree
      (4 + 6 * n) ∧
    ¬ (canonicalModel ResidualObservation.exampleCost GlobalMenuExamples.spendTwoThree).Forces
      (emptyWorld ResidualObservation.exampleCost GlobalMenuExamples.spendTwoThree (4 + 6 * n))
      (instantiate theta (rnAt () (2 + 6 * n)).2) := by
  let w := ResidualObservation.exampleCost
  let menu := GlobalMenuExamples.spendTwoThree
  let nonempty : menu.demands.Nonempty := ⟨2, by decide⟩
  have q : witnessCredit w menu nonempty 3 n = 4 + 6 * n := by
    have g : menu.minimum nonempty = 2 := by decide
    have M : pairCost w = 4 := by decide
    have z : w.weight c = 5 := by decide
    have seed : ResidualProgression.seedOffset 2 3 (5 - 4) = 0 := by decide
    have period : Nat.lcm 2 3 = 6 := by decide
    rw [witnessCredit, g, M, z, seed, period]
    omega
  obtain ⟨_, lower, failure⟩ := canonical_progression w menu nonempty (by decide) (by decide)
    (by decide) (by decide) (d := 3) (by decide) (by decide) n
  rw [q] at lower failure
  exact ⟨lower, failure⟩

end Minerva.Experiments.WeightedFrames.ResidualWitness

/-- info: 'Minerva.Experiments.WeightedFrames.ResidualWitness.fullLadder' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.WeightedFrames.ResidualWitness.fullLadder

/-- info: 'Minerva.Experiments.WeightedFrames.ResidualWitness.canonicalLadder' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.WeightedFrames.ResidualWitness.canonicalLadder

/-- info: 'Minerva.Experiments.WeightedFrames.ResidualWitness.canonicalLadder_index_empty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.WeightedFrames.ResidualWitness.canonicalLadder_index_empty

/-- info: 'Minerva.Experiments.WeightedFrames.ResidualWitness.empty_ladder_truth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.WeightedFrames.ResidualWitness.empty_ladder_truth

/-- info: 'Minerva.Experiments.WeightedFrames.ResidualWitness.canonical_progression' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.WeightedFrames.ResidualWitness.canonical_progression

/-- info: 'Minerva.Experiments.WeightedFrames.ResidualWitness.infinite_theories_on_progression' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.WeightedFrames.ResidualWitness.infinite_theories_on_progression

/-- info: 'Minerva.Experiments.WeightedFrames.ResidualWitness.canonical_infinite_theories' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.WeightedFrames.ResidualWitness.canonical_infinite_theories

/-- info: 'Minerva.Experiments.WeightedFrames.ResidualWitness.example_progression' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.WeightedFrames.ResidualWitness.example_progression
