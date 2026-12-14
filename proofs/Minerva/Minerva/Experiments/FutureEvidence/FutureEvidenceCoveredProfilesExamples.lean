import Minerva.Experiments.FutureEvidence.FutureEvidenceCoveredProfiles
import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Coherent nonunique lifts and receipt/identity-fibre rejection controls. -/

namespace Minerva.Experiments.FutureEvidence.CoveredProfiles.Controls

open CategoryTheory CategoryTheory.Limits
open MinervaOrder.FutureEvidence MinervaOrder.FutureEvidence.WorldLift
open WalkingParallelPair WalkingParallelPairHom

set_option backward.isDefEq.respectTransparency false

/- A varying length is retained with its vector. No payload marginal is used. -/
abbrev PublicReturn := Σ n : ℕ, Fin n → Bool
abbrev ReceiptReturn := Σ n : ℕ, (Fin n → Bool) × Bool

def short : PublicReturn := ⟨1, fun _ => true⟩
def long : PublicReturn := ⟨2, fun i => i.val == 0⟩
def receipt (bit : Bool) : ReceiptReturn := ⟨2, (fun i => i.val == 0, bit)⟩

theorem short_ne_long : short ≠ long := by
  intro same
  have lengths := congrArg Sigma.fst same
  norm_num [short, long] at lengths

def step : (0 : Fin 2) ⟶ 1 := homOfLE (by decide)
def collapse : WalkingParallelPair ⥤ Fin 2 := parallelPair step step
def publicValues : Fin 2 ⥤ Type := (Functor.const _).obj PublicReturn
def receiptValues : Fin 2 ⥤ Type := (Functor.const _).obj ReceiptReturn

theorem parallel_covered : CoveredFutureMap collapse := by
  intro d
  cases d with
  | zero =>
    rintro ⟨c, f⟩
    fin_cases c
    · refine ⟨⟨zero, .id zero⟩, ?_⟩
      apply Sigma.ext rfl
      exact heq_of_eq (Subsingleton.elim _ _)
    · refine ⟨⟨one, left⟩, ?_⟩
      apply Sigma.ext rfl
      exact heq_of_eq (Subsingleton.elim _ _)
  | one =>
    rintro ⟨c, f⟩
    fin_cases c
    · have impossible : (1 : Fin 2) ≤ 0 := leOfHom f
      exact False.elim ((by decide : ¬ (1 : Fin 2) ≤ 0) impossible)
    · refine ⟨⟨one, .id one⟩, ?_⟩
      apply Sigma.ext rfl
      exact heq_of_eq (Subsingleton.elim _ _)

theorem parallel_not_unique : ¬ UniqueFutureLift collapse := by
  intro lifts
  have same := (lifts zero).injective
    (show futureMap collapse zero ⟨one, left⟩ = futureMap collapse zero ⟨one, right⟩ from rfl)
  have arrows : left = right := eq_of_heq (Sigma.mk.inj same).2
  cases arrows

noncomputable def coherent : Behavior (collapse ⋙ publicValues) zero := by
  classical
  exact {
    app f := match f with
      | .left => {short, long}
      | .right => {short, long}
      | .id _ => ∅
    transport := by
      intro d e f g x member
      cases f <;> cases g
      all_goals first | exact member | exact False.elim (Finset.notMem_empty x member) }

theorem coherent_admitted : FibreConstant collapse coherent := by
  rintro ⟨e, f⟩ ⟨k, g⟩ same
  cases f <;> cases g
  all_goals first
    | rfl
    | have objects := congrArg Sigma.fst same
      norm_num [futureMap, collapse, parallelPair] at objects

noncomputable def coherentProfile : FibreConstantProfile collapse publicValues zero := ⟨coherent, coherent_admitted⟩

open scoped Classical in
theorem coherent_reconstruction_retains_pairs :
    (reconstruct collapse parallel_covered coherentProfile).app step = {short, long} :=
  reconstruct_app_map collapse parallel_covered coherentProfile left

theorem coherent_two_sided :
    (reconstruct collapse parallel_covered coherentProfile).precompose collapse = coherent ∧
      reconstruct collapse parallel_covered
        (restrictProfile collapse (reconstruct collapse parallel_covered coherentProfile)) =
          reconstruct collapse parallel_covered coherentProfile :=
  ⟨precompose_reconstruct collapse parallel_covered coherentProfile,
    reconstruct_precompose collapse parallel_covered _⟩

noncomputable def receiptSensitive : Behavior (collapse ⋙ receiptValues) zero := by
  classical
  exact {
    app f := match f with
      | .left => {receipt false}
      | .right => {receipt true}
      | .id _ => ∅
    transport := by
      intro d e f g x member
      cases f <;> cases g
      all_goals first | exact member | exact False.elim (Finset.notMem_empty x member) }

theorem receipt_rejected : ¬ FibreConstant collapse receiptSensitive := by
  intro constant
  have entries := constant ⟨one, left⟩ ⟨one, right⟩ rfl
  have sets : ({receipt false} : Finset ReceiptReturn) = {receipt true} :=
    eq_of_heq (Sigma.mk.inj entries).2
  have values : receipt false = receipt true := Finset.singleton_injective sets
  have bits := congrArg (fun p : ReceiptReturn => p.2.2) values
  cases bits

theorem receipt_does_not_descend :
    ¬ ∃ Q : Behavior receiptValues (collapse.obj zero), Q.precompose collapse = receiptSensitive :=
  fun descent => receipt_rejected ((fibreConstant_iff_descends collapse parallel_covered _).mpr descent)

/- Distinct concrete endpoints here map to the same abstract identity future. -/
def terminal : Discrete PUnit := ⟨PUnit.unit⟩
def hiddenWorld : Fin 2 ⥤ Discrete PUnit := (Functor.const _).obj terminal
def hiddenValues : Discrete PUnit ⥤ Type := (Functor.const _).obj ReceiptReturn

theorem hidden_covered : CoveredFutureMap hiddenWorld := by
  intro d
  rintro ⟨⟨c⟩, f⟩
  cases c
  refine ⟨⟨d, 𝟙 d⟩, ?_⟩
  apply Sigma.ext rfl
  exact heq_of_eq (Subsingleton.elim _ _)

noncomputable def identitySensitive : Behavior (hiddenWorld ⋙ hiddenValues) (0 : Fin 2) := by
  classical
  exact {
    app {d} _ := if d = 0 then {receipt false} else {receipt false, receipt true}
    transport := by
      intro d e f g x member
      fin_cases d <;> fin_cases e
      · exact member
      · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte] at member
        have same : x = receipt false := Finset.mem_singleton.mp member
        subst x
        exact Finset.mem_insert_self _ _
      · have impossible : (1 : Fin 2) ≤ 0 := leOfHom g
        exact False.elim ((by decide : ¬ (1 : Fin 2) ≤ 0) impossible)
      · exact member }

theorem identity_fibre_rejected : ¬ FibreConstant hiddenWorld identitySensitive := by
  classical
  intro constant
  have same : futureMap hiddenWorld (0 : Fin 2) ⟨0, 𝟙 0⟩ =
      futureMap hiddenWorld (0 : Fin 2) ⟨1, step⟩ := rfl
  have entries := constant _ _ same
  have sets := eq_of_heq (Sigma.mk.inj entries).2
  have member : receipt true ∈ identitySensitive.app step := by
    simp only [identitySensitive]
    exact @Finset.mem_insert_of_mem ReceiptReturn (fun a b => Classical.propDecidable (a = b))
      {receipt true} (receipt true) (receipt false) (Finset.mem_singleton_self _)
  rw [← sets] at member
  have values : receipt true = receipt false := by
    simp only [identitySensitive, ↓reduceIte] at member
    exact Finset.mem_singleton.mp member
  have bits := congrArg (fun p : ReceiptReturn => p.2.2) values
  cases bits

theorem identity_does_not_descend :
    ¬ ∃ Q : Behavior hiddenValues (hiddenWorld.obj (0 : Fin 2)),
      Q.precompose hiddenWorld = identitySensitive :=
  fun descent => identity_fibre_rejected
    ((fibreConstant_iff_descends hiddenWorld hidden_covered _).mpr descent)

end Minerva.Experiments.FutureEvidence.CoveredProfiles.Controls

/-- info: 'Minerva.Experiments.FutureEvidence.CoveredProfiles.Controls.PublicReturn' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CoveredProfiles.Controls.PublicReturn

/-- info: 'Minerva.Experiments.FutureEvidence.CoveredProfiles.Controls.ReceiptReturn' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CoveredProfiles.Controls.ReceiptReturn

/-- info: 'Minerva.Experiments.FutureEvidence.CoveredProfiles.Controls.short' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CoveredProfiles.Controls.short

/-- info: 'Minerva.Experiments.FutureEvidence.CoveredProfiles.Controls.long' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CoveredProfiles.Controls.long

/-- info: 'Minerva.Experiments.FutureEvidence.CoveredProfiles.Controls.receipt' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CoveredProfiles.Controls.receipt

/-- info: 'Minerva.Experiments.FutureEvidence.CoveredProfiles.Controls.short_ne_long' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CoveredProfiles.Controls.short_ne_long

/-- info: 'Minerva.Experiments.FutureEvidence.CoveredProfiles.Controls.step' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CoveredProfiles.Controls.step

/-- info: 'Minerva.Experiments.FutureEvidence.CoveredProfiles.Controls.collapse' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CoveredProfiles.Controls.collapse

/-- info: 'Minerva.Experiments.FutureEvidence.CoveredProfiles.Controls.publicValues' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CoveredProfiles.Controls.publicValues

/-- info: 'Minerva.Experiments.FutureEvidence.CoveredProfiles.Controls.receiptValues' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CoveredProfiles.Controls.receiptValues

/-- info: 'Minerva.Experiments.FutureEvidence.CoveredProfiles.Controls.parallel_covered' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CoveredProfiles.Controls.parallel_covered

/-- info: 'Minerva.Experiments.FutureEvidence.CoveredProfiles.Controls.parallel_not_unique' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CoveredProfiles.Controls.parallel_not_unique

/-- info: 'Minerva.Experiments.FutureEvidence.CoveredProfiles.Controls.coherent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CoveredProfiles.Controls.coherent

/-- info: 'Minerva.Experiments.FutureEvidence.CoveredProfiles.Controls.coherent_admitted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CoveredProfiles.Controls.coherent_admitted

/-- info: 'Minerva.Experiments.FutureEvidence.CoveredProfiles.Controls.coherentProfile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CoveredProfiles.Controls.coherentProfile

/-- info: 'Minerva.Experiments.FutureEvidence.CoveredProfiles.Controls.coherent_reconstruction_retains_pairs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CoveredProfiles.Controls.coherent_reconstruction_retains_pairs

/-- info: 'Minerva.Experiments.FutureEvidence.CoveredProfiles.Controls.coherent_two_sided' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CoveredProfiles.Controls.coherent_two_sided

/-- info: 'Minerva.Experiments.FutureEvidence.CoveredProfiles.Controls.receiptSensitive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CoveredProfiles.Controls.receiptSensitive

/-- info: 'Minerva.Experiments.FutureEvidence.CoveredProfiles.Controls.receipt_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CoveredProfiles.Controls.receipt_rejected

/-- info: 'Minerva.Experiments.FutureEvidence.CoveredProfiles.Controls.receipt_does_not_descend' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CoveredProfiles.Controls.receipt_does_not_descend

/-- info: 'Minerva.Experiments.FutureEvidence.CoveredProfiles.Controls.terminal' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CoveredProfiles.Controls.terminal

/-- info: 'Minerva.Experiments.FutureEvidence.CoveredProfiles.Controls.hiddenWorld' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CoveredProfiles.Controls.hiddenWorld

/-- info: 'Minerva.Experiments.FutureEvidence.CoveredProfiles.Controls.hiddenValues' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CoveredProfiles.Controls.hiddenValues

/-- info: 'Minerva.Experiments.FutureEvidence.CoveredProfiles.Controls.hidden_covered' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CoveredProfiles.Controls.hidden_covered

/-- info: 'Minerva.Experiments.FutureEvidence.CoveredProfiles.Controls.identitySensitive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CoveredProfiles.Controls.identitySensitive

/-- info: 'Minerva.Experiments.FutureEvidence.CoveredProfiles.Controls.identity_fibre_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CoveredProfiles.Controls.identity_fibre_rejected

/-- info: 'Minerva.Experiments.FutureEvidence.CoveredProfiles.Controls.identity_does_not_descend' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CoveredProfiles.Controls.identity_does_not_descend
