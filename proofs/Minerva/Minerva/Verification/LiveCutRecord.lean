import Minerva.Experiments.RunKoszul.LiveCutWorlds
import Vav.RecordContinuation
import Vav.RecordWorld
import Vav.RecordRead

/-!
# Vav records across safe live erasure

At every actual future of a cut, a supported witness determines a complete
labeled Vav record. Safe erasure reconstructs the admitted profile, and
indexed source substitution commutes with the comparison of those records.
-/

namespace Minerva.Verification.LiveCutRecord

open Aeneas.Std CategoryTheory MinervaOrder MinervaOrder.FutureEvidence FunctorToTypesSlice
open Minerva.Experiments.FutureEvidence
open Minerva.Experiments.RunKoszul.EndingCells
open Minerva.Experiments.RunKoszul.EndingCells.LiveHiding
open Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.CutWorlds
open Vav

universe u v

variable {parameters target : Nat}

section Record

variable {State : Type u} {Event : Type v} [DecidableEq Event]
variable {automaton : Automaton State Event} {source : State}
variable [declarationDecidable : ∀ state a b, Decidable (automaton.declared state a b)]
variable (inverse : InverseCube automaton source)
variable {total residual : RunClass automaton source} {hidden : Event}
variable (distinct : Distinct total) (ending : Snoc residual hidden total)
variable (safe : Safe total residual hidden)

local notation "J" => erasure inverse distinct ending

variable {A : Worlds residual ⥤ Type v} {X Y : Worlds total}

/-- Recover the residual input profile from its entries on actual futures. -/
noncomputable def residualProfile (R : CoveredProfiles.FibreConstantProfile J A X) :
    Behavior A ((J).obj X) :=
  CoveredProfiles.reconstruct J ((covered_iff_safe inverse distinct ending).mpr safe) R

theorem residualProfile_restrictProfile (Q : Behavior A ((J).obj X)) :
    residualProfile inverse distinct ending safe (CoveredProfiles.restrictProfile J Q) = Q :=
  CoveredProfiles.reconstruct_precompose J ((covered_iff_safe inverse distinct ending).mpr safe) Q

theorem residualProfile_precompose (R : CoveredProfiles.FibreConstantProfile J A X) (f : X ⟶ Y) :
    ((residualProfile inverse distinct ending safe R).restrict ((J).map f)).precompose J =
      R.val.restrict f := by
  let coverage := (covered_iff_safe inverse distinct ending).mpr safe
  rw [residualProfile, ← CoveredProfiles.reconstruct_restrict J coverage R f]
  exact CoveredProfiles.precompose_reconstruct J coverage (R.restrict J f)

/-- Use the same selected witness at the reconstructed residual future. -/
noncomputable def residualWitness (R : CoveredProfiles.FibreConstantProfile J A X) (f : X ⟶ Y)
    (witness : (Assignment.support (J ⋙ A)).obj ⟨Y, R.val.restrict f⟩) :
    (Assignment.support A).obj
      ⟨(J).obj Y, (residualProfile inverse distinct ending safe R).restrict ((J).map f)⟩ :=
  ⟨witness.val, by
    let Q := (residualProfile inverse distinct ending safe R).restrict ((J).map f)
    have member : witness.val ∈ (Q.precompose J).app (𝟙 Y) := by
      rw [residualProfile_precompose inverse distinct ending safe R f]
      exact witness.property
    change witness.val ∈ Q.app ((J).map (𝟙 Y)) at member
    rw [(J).map_id] at member
    exact member⟩

@[simp] theorem residualWitness_val (R : CoveredProfiles.FibreConstantProfile J A X) (f : X ⟶ Y)
    (witness : (Assignment.support (J ⋙ A)).obj ⟨Y, R.val.restrict f⟩) :
    (residualWitness inverse distinct ending safe R f witness).val = witness.val := rfl

private theorem labeled_eq_of_profile_eq {C : Type v} [Category.{v} C] {B : C ⥤ Type v}
    {c : C} {parameters : Nat} (code : Observation.RecordCode parameters)
    (readout : B ⟶ (Functor.const C).obj (ULift.{v} Bool))
    (values : Indexed.Env parameters) (label : Bool) {P Q : Behavior B c} (same : P = Q)
    (w : (Assignment.support B).obj ⟨c, P⟩) (w' : (Assignment.support B).obj ⟨c, Q⟩)
    (sameWitness : w.val = w'.val) :
    code.labeled readout values label P w = code.labeled readout values label Q w' := by
  subst Q
  rw [show w = w' from Subtype.ext sameWitness]

/-- The two paths agree in the full dependent display of labeled records.
The future `f` may erase to an identity. -/
theorem labeled_reindex (R : CoveredProfiles.FibreConstantProfile J A X) (f : X ⟶ Y)
    (code : Observation.RecordCode parameters) (σ : Indexed.Substitution parameters target)
    (readout : A ⟶ (Functor.const (Worlds residual)).obj (ULift.{v} Bool))
    (values : Indexed.Env target) (label : Bool)
    (witness : (Assignment.support (J ⋙ A)).obj ⟨Y, R.val.restrict f⟩) :
    (code.reindex σ).labeled (Functor.whiskerLeft J readout) values label (R.val.restrict f) witness =
      (RecordSigma.worldComparison J A).app Y
        (code.labeled readout (σ.inputs values) label
          ((residualProfile inverse distinct ending safe R).restrict ((J).map f))
          (residualWitness inverse distinct ending safe R f witness)) := by
  rw [Observation.RecordCode.labeled_reindex, RecordSigma.worldComparison_labeled]
  exact labeled_eq_of_profile_eq code _ _ _
    (residualProfile_precompose inverse distinct ending safe R f).symm _ _ rfl

/-- The exact singleton return is generated over the same full labeled record. -/
theorem returnWitness_reindex (R : CoveredProfiles.FibreConstantProfile J A X) (f : X ⟶ Y)
    (code : Observation.RecordCode parameters) (σ : Indexed.Substitution parameters target)
    (readout : A ⟶ (Functor.const (Worlds residual)).obj (ULift.{v} Bool))
    (values : Indexed.Env target) (label : Bool)
    (witness : (Assignment.support (J ⋙ A)).obj ⟨Y, R.val.restrict f⟩) :
    ((code.reindex σ).returnWitness (Functor.whiskerLeft J readout) values label
      (R.val.restrict f) witness).val =
      (ReturnAdmission.fullSection (totalFunctor (RecordSigma.entries (J ⋙ A)))).val.f.app Y
        (Behavior.pure ((RecordSigma.worldComparison J A).app Y
          (code.labeled readout (σ.inputs values) label
            ((residualProfile inverse distinct ending safe R).restrict ((J).map f))
            (residualWitness inverse distinct ending safe R f witness)))) := by
  rw [Observation.RecordCode.returnWitness_value,
    labeled_reindex inverse distinct ending safe R f code σ readout values label witness,
    ReturnAdmission.section_pure]

end Record

private theorem observe_worldComparison {C D : Type} [Category.{0} C] [Category.{0} D]
    (F : D ⥤ C) {B : C ⥤ Type} {d : D}
    (value : (totalFunctor (RecordSigma.entries B)).obj (F.obj d)) :
    RecordSigma.observeValue ((RecordSigma.worldComparison F B).app d value) =
      RecordSigma.observeValue value := by
  let compared := (RecordSigma.worldComparison F B).app d value
  have length := RecordSigma.worldComparison_length F B value
  apply RecordSigma.Observation.ext
  · exact RecordSigma.worldComparison_witness F B value
  · exact RecordSigma.worldComparison_label F B value
  · exact length
  · funext index
    change (if h : index.val < Assignment.lookup compared.1.1.2 compared.1.2
      then Result.ok (some (compared.2.2 ⟨index.val, h⟩).down) else Result.ok none) =
      (if h : index.val < Assignment.lookup value.1.1.2 value.1.2
      then Result.ok (some (value.2.2 ⟨index.val, h⟩).down) else Result.ok none)
    by_cases inside : index.val < Assignment.lookup compared.1.1.2 compared.1.2
    · have inside' : index.val < Assignment.lookup value.1.1.2 value.1.2 := length ▸ inside
      simp only [dif_pos inside, dif_pos inside']
      exact congrArg (fun bit : ULift Bool => Result.ok (some bit.down))
        (RecordSigma.worldComparison_entry F B value ⟨index.val, inside⟩)
    · have outside : ¬ index.val < Assignment.lookup value.1.1.2 value.1.2 :=
        fun h => inside (length.symm ▸ h)
      simp only [dif_neg inside, dif_neg outside]

section Observation

variable {State : Type u} {Event : Type} [DecidableEq Event]
variable {automaton : Automaton State Event} {source : State}
variable [∀ state a b, Decidable (automaton.declared state a b)]
variable (inverse : InverseCube automaton source)
variable {total residual : RunClass automaton source} {hidden : Event}
variable (distinct : Distinct total) (ending : Snoc residual hidden total)
variable (safe : Safe total residual hidden)

local notation "J" => erasure inverse distinct ending

variable {A : Worlds residual ⥤ Type} {X Y : Worlds total}

/-- The native read interface agrees on the witness, label, length and all reads. -/
theorem observe_reindex (R : CoveredProfiles.FibreConstantProfile J A X) (f : X ⟶ Y)
    (code : Observation.RecordCode parameters) (σ : Indexed.Substitution parameters target)
    (readout : A ⟶ (Functor.const (Worlds residual)).obj (ULift Bool))
    (values : Indexed.Env target) (label : Bool)
    (witness : (Assignment.support (J ⋙ A)).obj ⟨Y, R.val.restrict f⟩) :
    RecordSigma.observeValue
      ((code.reindex σ).labeled (Functor.whiskerLeft J readout) values label
        (R.val.restrict f) witness) =
      RecordSigma.observeValue (code.labeled readout (σ.inputs values) label
        ((residualProfile inverse distinct ending safe R).restrict ((J).map f))
        (residualWitness inverse distinct ending safe R f witness)) := by
  rw [labeled_reindex inverse distinct ending safe R f code σ readout values label witness]
  exact observe_worldComparison J _

/-- Reading the concrete substituted record gives the residual read at every index. -/
theorem read_reindex (R : CoveredProfiles.FibreConstantProfile J A X) (f : X ⟶ Y)
    (code : Observation.RecordCode parameters) (σ : Indexed.Substitution parameters target)
    (readout : A ⟶ (Functor.const (Worlds residual)).obj (ULift Bool))
    (values : Indexed.Env target) (label : Bool)
    (witness : (Assignment.support (J ⋙ A)).obj ⟨Y, R.val.restrict f⟩) (index : Usize) :
    (RecordSigma.read index).app Y
      ((code.reindex σ).labeled (Functor.whiskerLeft J readout) values label
        (R.val.restrict f) witness) =
      (RecordSigma.read index).app ((J).obj Y) (code.labeled readout (σ.inputs values) label
        ((residualProfile inverse distinct ending safe R).restrict ((J).map f))
        (residualWitness inverse distinct ending safe R f witness)) :=
  congrArg (fun observation => observation.get index)
    (observe_reindex inverse distinct ending safe R f code σ readout values label witness)

open Result vav_core

private theorem observe_labeled {C : Type} [Category.{0} C] {B : C ⥤ Type} {c : C}
    (code : Observation.RecordCode parameters)
    (readout : B ⟶ (Functor.const C).obj (ULift Bool))
    (values : Indexed.Env parameters) (label : Bool) (R : Behavior B c)
    (witness : (Assignment.support B).obj ⟨c, R⟩) :
    RecordSigma.observeValue (code.labeled readout values label R witness) =
      let expected := code.eval values (readout.app c witness.val).down
      ⟨witness.val, label, expected.1, fun index =>
        if h : index.val < expected.1 then ok (some (expected.2 ⟨index.val, h⟩)) else ok none⟩ := rfl

/-- A successful checked substitution binds at any supported concrete future.
The native record observes the entire residual record, and the checked
continuation runs on the same retained entries. -/
theorem substitute_observe_of_returned
    (owner : record.continuation.Continuation) (cases : RecordContinuation.Cases)
    (selector : RecordContinuation.Realizes owner cases)
    (program : record.Program) (original : assignment.Declaration)
    (view : declaration_quoted_assignment program.assignment = ok original)
    {expression : core.Expression} {scope : Fin 9}
    (realized : AssignmentRealization.Realizes expression scope original)
    (entry : Observation.Entry (original.«parameters».val + 1))
    (checked : RecordSource.Checked program.body entry)
    (arity : Usize) (σ : Indexed.Substitution original.«parameters».val arity.val)
    (replacements : Slice term.Term) (entries : SubstitutionExecution.Replacements σ replacements)
    (output : record.Program)
    (substituted : substitute_record program arity replacements = ok (.Ok output))
    (R : CoveredProfiles.FibreConstantProfile J A X) (f : X ⟶ Y)
    (readout : A ⟶ (Functor.const (Worlds residual)).obj (ULift Bool))
    (values : Indexed.Env arity.val)
    (witness : (Assignment.support (J ⋙ A)).obj ⟨Y, R.val.restrict f⟩)
    (captures : Slice Bool) (agree : Evaluation.Captures values captures) :
    let bit := ((Functor.whiskerLeft J readout).app Y witness.val).down
    let code := realized.checked.code.recordCode entry
    let label := Indexed.eval realized.checked.code.condition (bit, σ.inputs values)
    ∃ result, bind_record output witness.val bit captures = ok (.Ok result) ∧
      RecordSigma.observe result =
        RecordSigma.observeValue (code.labeled readout (σ.inputs values) label
          ((residualProfile inverse distinct ending safe R).restrict ((J).map f))
          (residualWitness inverse distinct ending safe R f witness)) ∧
      apply_record_continuation owner result = ok (cases.eval (code.eval (σ.inputs values) bit)) := by
  dsimp only
  let bit := ((Functor.whiskerLeft J readout).app Y witness.val).down
  let code := realized.checked.code.recordCode entry
  let label := Indexed.eval realized.checked.code.condition (bit, σ.inputs values)
  obtain ⟨result, bound, selected, sameLabel, sameWitness, sameLength, reads⟩ :=
    RecordContinuation.substitute_interprets_of_returned owner cases selector program original view
      realized entry checked arity σ replacements entries output substituted
      _ witness.val bit values captures agree
  refine ⟨result, bound, ?_, selected⟩
  refine Eq.trans ?_ (observe_reindex inverse distinct ending safe R f code σ readout values label witness)
  rw [observe_labeled, Observation.RecordCode.eval_reindex]
  exact RecordSigma.Observation.ext sameWitness sameLabel sameLength (funext reads)

end Observation

end Minerva.Verification.LiveCutRecord

/-- info: 'Minerva.Verification.LiveCutRecord.residualProfile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.LiveCutRecord.residualProfile

/-- info: 'Minerva.Verification.LiveCutRecord.residualProfile_restrictProfile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.LiveCutRecord.residualProfile_restrictProfile

/-- info: 'Minerva.Verification.LiveCutRecord.residualProfile_precompose' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.LiveCutRecord.residualProfile_precompose

/-- info: 'Minerva.Verification.LiveCutRecord.residualWitness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.LiveCutRecord.residualWitness

/-- info: 'Minerva.Verification.LiveCutRecord.residualWitness_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.LiveCutRecord.residualWitness_val

/-- info: 'Minerva.Verification.LiveCutRecord.labeled_reindex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.LiveCutRecord.labeled_reindex

/-- info: 'Minerva.Verification.LiveCutRecord.returnWitness_reindex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.LiveCutRecord.returnWitness_reindex

/-- info: 'Minerva.Verification.LiveCutRecord.observe_reindex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.LiveCutRecord.observe_reindex

/-- info: 'Minerva.Verification.LiveCutRecord.read_reindex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.LiveCutRecord.read_reindex

/-- info: 'Minerva.Verification.LiveCutRecord.substitute_observe_of_returned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.LiveCutRecord.substitute_observe_of_returned
