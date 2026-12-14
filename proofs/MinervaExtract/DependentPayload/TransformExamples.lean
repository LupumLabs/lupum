import DependentPayload.TransformProgram

namespace DependentPayload.Transform.Examples

open Aeneas Aeneas.Std Result dependent_payload CategoryTheory
open MinervaOrder FunctorToTypesSlice FutureEvidence
open FutureEvidence.Refinement (NegativeTail)
open MinervaOrder.FutureEvidence.Polynomial.Coefficients
open NativeCallable.Payload

private def a : Clause := ⟨⟨[0#usize], by scalar_tac⟩⟩
private def b : Clause := ⟨⟨[1#usize], by scalar_tac⟩⟩
private def top : Clause := ⟨⟨[], by simp⟩⟩
private def world : Slice Bool := ⟨[true, false], by scalar_tac⟩
private def index : Index := ⟨⟨⟨[b], by scalar_tac⟩⟩, ⟨⟨[a, a], by scalar_tac⟩⟩⟩
private def payload : Payload := ⟨⟨⟨[b, top], by scalar_tac⟩⟩, ⟨[true, false, true], by scalar_tac⟩⟩
private def source : Record := ⟨world, index, payload, .UpperInput⟩
private def ends : Slice Std.Usize := ⟨List.replicate 7 99#usize, by scalar_tac⟩
private def atoms : Slice Std.Usize := ⟨List.replicate 9 99#usize, by scalar_tac⟩
private def bits : Slice Bool := ⟨List.replicate 5 true, by scalar_tac⟩

theorem admitted : dependent_payload.pack world index payload 11#usize = ok (.Ok source, 0#usize) := by
  apply (pack_outcome_iff _ _ _ _ _).mpr
  simp [DependentPayload.observe, packModel, DependentPayload.chargeModel, regionModel, clauseModel,
    DependentPayload.next, finish, chooseSeal, world, index, payload, a, b, top, source]

theorem exact_work : transformCost source = 19 := rfl

theorem completed : ∃ value buffers rest,
    transform.transform source ends atoms bits 19#usize = ok (.Ok value, buffers, rest) ∧
      decodedClauses value = [[1#usize], [0#usize, 1#usize], [0#usize], [0#usize, 1#usize], [0#usize]] ∧
        value.bits.val.take value.written.bits.val = [false, true, false] ∧ rest.val = 0 := by
  obtain ⟨value, buffers, rest, returned⟩ := completes source ends atoms bits 19#usize
    (by decide) (by decide) (by decide) (by decide)
  refine ⟨value, buffers, rest, returned, returned_clauses returned, returned_bits returned, ?_⟩
  have h := (returned_success returned).2.2.2.2.2.2.2.work_eq
  change rest.val + 19 = 19 at h
  omega

theorem suffixes_retained {out : RawOutput}
    (returned : transform.transform source ends atoms bits 19#usize = ok out) :
    (observe out).2.ends.drop (observe out).2.clauses = (List.replicate 7 99).drop (observe out).2.clauses ∧
      (observe out).2.atoms.drop (observe out).2.usedAtoms = atoms.val.drop (observe out).2.usedAtoms ∧
      (observe out).2.bits.drop (observe out).2.usedBits = bits.val.drop (observe out).2.usedBits := by
  have frame := returned_frame returned
  exact ⟨frame.endsFrame, frame.atomsFrame, frame.bitsFrame⟩

theorem final_charge_refusal : ∃ out,
    transform.transform source ends atoms bits 18#usize = ok out ∧
      (observe out).1 = .Err .WorkBudget ∧ (observe out).2.remaining = 0 ∧
        (observe out).2.clauses = 5 ∧ (observe out).2.usedAtoms = 7 ∧ (observe out).2.usedBits = 3 := by
  obtain ⟨out, returned, model, _⟩ := Transform.transform source ends atoms bits 18#usize
  refine ⟨out, returned, ?_⟩
  rw [model]
  simp [fillModel, chargeModel, next, lowerModel, productModel, rowModel, rowLoopModel,
    emitModel, copyModel, flipModel, state, source, index, payload, a, b, top, ends, atoms, bits]

theorem unfinished_clause_refusal : ∃ out,
    transform.transform source ends ⟨[99#usize, 99#usize], by scalar_tac⟩ bits 19#usize = ok out ∧
      (observe out).1 = .Err .AtomCapacity ∧ (observe out).2.remaining = 12 ∧
        (observe out).2.clauses = 1 ∧ (observe out).2.usedAtoms = 2 ∧
          (observe out).2.atoms = [1#usize, 0#usize] := by
  obtain ⟨out, returned, model, _⟩ := Transform.transform source ends ⟨[99#usize, 99#usize], by scalar_tac⟩ bits 19#usize
  refine ⟨out, returned, ?_⟩
  rw [model]
  simp [fillModel, chargeModel, next, lowerModel, productModel, rowModel, rowLoopModel,
    emitModel, copyModel, state, source, index, payload, a, b, top, ends, bits]

private def layout : Layout Nat 2 0 ∅ where
  names := ⟨Sum.elim Fin.val Fin.elim0, by
    intro a b h
    cases a with
    | inl a =>
      cases b with
      | inl b => exact congrArg Sum.inl (Fin.eq_of_val_eq h)
      | inr b => exact Fin.elim0 b
    | inr a => exact Fin.elim0 a⟩
  outside _ := by simp

private def scope : (∅ : Finset Nat) ⟶ {0} := homOfLE (Finset.empty_subset _)
private theorem agrees : WorldAgrees world layout {0} := by
  intro i
  fin_cases i <;> rfl

theorem completed_future_native : ∃ value buffers rest,
    transform.transform source ends atoms bits 19#usize = ok (.Ok value, buffers, rest) ∧
      ∃ valid : ValidRegion 2 (decodedRegion value).clauses.val,
        ((regionFormula 2 (decodedRegion value).clauses.val valid).native layout).restrict scope =
          (returnedRecord admitted layout scope agrees).decode.transform.input ∧
            value.bits.val.take value.written.bits.val =
              (returnedRecord admitted layout scope agrees).decode.transform.bits := by
  obtain ⟨value, buffers, rest, returned, _⟩ := completed
  exact ⟨value, buffers, rest, returned, returnedValid (returnedNames admitted) returned,
    packed_transform admitted returned layout scope agrees⟩

private noncomputable def closureBase : (NativeCallable.diagram Nat).Elements :=
  ⟨∅, (indexFormula (returnedInputs admitted)).native layout⟩

private noncomputable def closureStep :
    closureBase ⟶ (CategoryOfElements.map (Closure.projection Nat)).obj
      (applicationContext admitted layout scope agrees) :=
  CategoryOfElements.homMk _ _ scope rfl

theorem argument_unavailable_at_root :
    ¬ ∃ original : NativeCallable.Payload closureBase.2,
      original.restrict scope = (returnedRecord admitted layout scope agrees).decode := by
  rintro ⟨original, same⟩
  have values := congrArg NativeCallable.Payload.bits same
  change original.bits = [true, false, true] at values
  have upperAbsent : PUnit.unit ∉
      ((indexFormula (returnedInputs admitted)).upper.native layout).app (𝟙 ∅) := by
    rw [show (𝟙 (∅ : Finset Nat)) = homOfLE (Finset.Subset.refl ∅) from Subsingleton.elim _ _,
      Formula.mem_native]
    simp [indexFormula, regionFormula, clauseFormula, index, a, b, Formula.eval,
      Polynomial.Expr.truth, constantBits, layout]
  rcases original.admitted with empty | member
  · rw [values] at empty
    contradiction
  · rcases (NativeCallable.mem_apply closureBase.2 original.input (𝟙 ∅)).mp member with lower | ⟨upper, _⟩
    · exact upperAbsent (closureBase.2.included _ _ lower)
    · exact upperAbsent upper

theorem completed_closure_application : ∃ value buffers rest,
    ∃ returned : transform.transform source ends atoms bits 19#usize = ok (.Ok value, buffers, rest),
      (Algebra.dependentFamilyEquiv (Closure.projection Nat) (Closure.resultAlgebra Nat).A closureBase
        ((Closure.value Nat).app closureBase PUnit.unit)).app closureStep =
          Behavior.pure (B := Closure.resultFamily Nat)
            (c := applicationContext admitted layout scope agrees)
            (decodedOutput admitted returned layout scope agrees) ∧
      (decodedOutput admitted returned layout scope agrees).value.bits = [false, true, false] ∧
      rest.val = 0 := by
  obtain ⟨value, buffers, rest, returned, application, _, accounting⟩ :=
    application_completes admitted layout scope agrees ends atoms bits 19#usize
      (by decide) (by decide) (by decide) (by decide) closureBase closureStep
  refine ⟨value, buffers, rest, returned, application, ?_, ?_⟩
  · rw [decodedOutput_bits, returned_bits returned]
    rfl
  · change rest.val + 19 = 19 at accounting
    omega

private abbrev A := NativeCallable.Payload.family Nat
private abbrev neutral := (Functor.const (NativeCallable.diagram Nat).Elements).obj PUnit
private abbrev theta := CategoryOfElements.π (FutureEvidence.diagram A) ⋙ neutral
private abbrev args := MembershipTransport.generators theta
private abbrev payloads := Program.payloads Nat

private noncomputable def argumentBody : Section (CallableResult.resultAlgebra args payloads).A where
  app d := ↾fun _ => Behavior.pure (B := payloads) (c := ⟨d.1, PUnit.unit⟩) d.2.2.val
  naturality x y f := by
    apply ConcreteCategory.hom_ext
    intro point
    rcases x with ⟨c, x⟩
    rcases y with ⟨d, y⟩
    rcases f with ⟨f, same⟩
    change c ⟶ d at f
    change (totalFunctor args).map f x = y at same
    subst y
    exact (unit payloads).naturality_apply (CallableResult.world.map f) x.2.val

private noncomputable def identityCall : Section (CallableResult.functionAlgebra args payloads).A :=
  (Algebra.valueDependentProductAdjunction (totalProjection args)).homEquiv _ _ argumentBody

private theorem identityCall_evaluation (d : (totalFunctor args).Elements) :
    (Algebra.dependentProductEvaluation (totalProjection args)
      (CallableResult.resultAlgebra args payloads).A).app d
      (identityCall.app ((CategoryOfElements.map (totalProjection args)).obj d) PUnit.unit) =
        Behavior.pure (B := payloads) (c := ⟨d.1, PUnit.unit⟩) d.2.2.val := by
  have beta := ((Algebra.valueDependentProductAdjunction (totalProjection args)).homEquiv
    ((Functor.const (totalFunctor theta).Elements).obj PUnit)
    (CallableResult.resultAlgebra args payloads).A).symm_apply_apply argumentBody
  rw [Adjunction.homEquiv_counit] at beta
  exact congrArg (fun body => body.app d PUnit.unit) beta

private noncomputable def programBase : (totalFunctor theta).Elements :=
  ⟨Program.inputContext admitted layout scope agrees,
    ⟨Behavior.pure (B := A) (returnedRecord admitted layout scope agrees).decode, PUnit.unit⟩⟩

private noncomputable def programEnvironment : (CallableResult.context args payloads).obj
    (Program.inputContext admitted layout scope agrees) :=
  ⟨programBase.2.1, ⟨PUnit.unit, identityCall.app programBase PUnit.unit⟩⟩

private noncomputable def programArgument : (CallableResult.arguments args payloads).obj
    ⟨Program.inputContext admitted layout scope agrees, programEnvironment⟩ :=
  ⟨(returnedRecord admitted layout scope agrees).decode, by
    change _ ∈ (Behavior.pure (B := A) (c := Program.inputContext admitted layout scope agrees)
      (returnedRecord admitted layout scope agrees).decode).app (𝟙 _)
    simp [Behavior.pure]⟩

private theorem programSelected : (returnedRecord admitted layout scope agrees).decode ∈
    (CallableResult.evaluate args payloads
      ⟨Program.inputContext admitted layout scope agrees, ⟨programEnvironment, programArgument⟩⟩).app (𝟙 _) := by
  have law := identityCall_evaluation
    ⟨Program.inputContext admitted layout scope agrees, ⟨programBase.2, programArgument⟩⟩
  change _ ∈ ((Algebra.dependentProductEvaluation (totalProjection args)
    (CallableResult.resultAlgebra args payloads).A).app
      ⟨Program.inputContext admitted layout scope agrees, ⟨programBase.2, programArgument⟩⟩
      (identityCall.app programBase PUnit.unit)).app (𝟙 _)
  erw [law]
  change _ ∈ {payloads.map (𝟙 ⟨Program.inputContext admitted layout scope agrees, PUnit.unit⟩)
    (returnedRecord admitted layout scope agrees).decode}
  rw [payloads.map_id_apply]
  exact Finset.mem_singleton_self _

private noncomputable def programObservation :
    Finset ((CallableResult.family args payloads (Program.outputs Nat)).obj
      ⟨Program.inputContext admitted layout scope agrees, programEnvironment⟩) :=
  ((Algebra.dependentFamilyEquiv (CallableResult.projection args payloads)
    (FutureEvidence.diagram (CallableResult.family args payloads (Program.outputs Nat))) programBase
    ((CallableResult.program theta payloads (Program.body Nat) (NegativeTail.constant neutral)).app
      programBase PUnit.unit)).app (𝟙 _)).app (𝟙 _)

theorem completed_program_selection : ∃ value buffers rest,
    ∃ returned : transform.transform source ends atoms bits 19#usize = ok (.Ok value, buffers, rest),
      Program.returnedResult admitted returned layout scope agrees programEnvironment programArgument
        programSelected ∈ programObservation ∧
      ((Program.returnedResult admitted returned layout scope agrees programEnvironment programArgument
        programSelected).1.val.bits,
       (Program.returnedResult admitted returned layout scope agrees programEnvironment programArgument
        programSelected).2.1.val.bits,
       (Program.returnedResult admitted returned layout scope agrees programEnvironment programArgument
        programSelected).2.2.value.bits) =
          ([true, false, true], [true, false, true], [false, true, false]) ∧ rest.val = 0 := by
  obtain ⟨value, buffers, rest, returned, member, _, accounting⟩ :=
    Program.selected_completes admitted layout scope agrees programEnvironment programArgument
      programSelected (NegativeTail.constant neutral) programBase (𝟙 _) (𝟙 _) ends atoms bits 19#usize
      (by decide) (by decide) (by decide) (by decide)
  refine ⟨value, buffers, rest, returned, member, ?_, ?_⟩
  · change (_, _, (decodedOutput admitted returned layout scope agrees).value.bits) = _
    rw [decodedOutput_bits, returned_bits returned]
    rfl
  · change rest.val + 19 = 19 at accounting
    omega

private noncomputable def unflippedOutput :
    Output (returnedRecord admitted layout scope agrees).decode where
  value := (returnedRecord admitted layout scope agrees).decode.transform.transform
  length_eq := by rw [transform_length, transform_length]
  input_eq := NativeCallable.apply_idempotent _ _

theorem unflipped_result_rejected :
    CallableResult.pack args payloads (Program.outputs Nat) programArgument
      (returnedRecord admitted layout scope agrees).decode programSelected unflippedOutput ∉
        programObservation := by
  obtain ⟨value, buffers, rest, returned, _⟩ := completed
  intro member
  have same := (Program.mem_program_iff
    (x := ⟨Program.inputContext admitted layout scope agrees, programEnvironment⟩)
    admitted returned layout scope agrees programEnvironment
    programArgument programSelected (NegativeTail.constant neutral) programBase (𝟙 _) (𝟙 _)
    unflippedOutput).mp member
  have values := congrArg (fun output => output.value.bits) same
  rw [decodedOutput_bits, returned_bits returned] at values
  change [true, false, true] = [false, true, false] at values
  contradiction

end DependentPayload.Transform.Examples

/-- info: 'DependentPayload.Transform.Examples.admitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Transform.Examples.admitted

/-- info: 'DependentPayload.Transform.Examples.exact_work' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Transform.Examples.exact_work

/-- info: 'DependentPayload.Transform.Examples.completed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Transform.Examples.completed

/-- info: 'DependentPayload.Transform.Examples.suffixes_retained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Transform.Examples.suffixes_retained

/-- info: 'DependentPayload.Transform.Examples.final_charge_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Transform.Examples.final_charge_refusal

/-- info: 'DependentPayload.Transform.Examples.unfinished_clause_refusal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Transform.Examples.unfinished_clause_refusal

/-- info: 'DependentPayload.Transform.Examples.completed_future_native' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Transform.Examples.completed_future_native

/-- info: 'DependentPayload.Transform.Examples.argument_unavailable_at_root' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Transform.Examples.argument_unavailable_at_root

/-- info: 'DependentPayload.Transform.Examples.completed_closure_application' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Transform.Examples.completed_closure_application

/-- info: 'DependentPayload.Transform.Examples.completed_program_selection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Transform.Examples.completed_program_selection
/-- info: 'DependentPayload.Transform.Examples.unflipped_result_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Transform.Examples.unflipped_result_rejected
