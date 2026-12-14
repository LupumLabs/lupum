import ScopedProbe.Substitution

namespace ScopedProbe

open Aeneas Aeneas.Std Result issy_scoped_probe Minerva.Issy

theorem introductionError_budget {domain conclusion : formula.Formula} {body : scoped.Tree}
    (domainValid : ResourceValid domain) (bodyValid : ResourceValid body.conclusion)
    (conclusionValid : ResourceValid conclusion)
    (meaning : decode conclusion = .imp (decode domain) (decode body.conclusion)) :
    introductionError domain body = budgetError (body.nodes.val + 1) (body.depth.val + 1) := by
  have nodeBound := conclusionValid.bounds.1
  have depthBound := conclusionValid.bounds.2
  rw [conclusionValid.measures.1, meaning, Issy.treeNodes,
    ← domainValid.measures.1, ← bodyValid.measures.1] at nodeBound
  rw [conclusionValid.measures.2, meaning, Issy.treeDepth,
    ← domainValid.measures.2, ← bodyValid.measures.2] at depthBound
  simp only [introductionError, budgetError, if_neg (by omega :
    ¬255 < 1 + domain.nodes.val + body.conclusion.nodes.val),
    if_neg (by omega : ¬32 < 1 + max domain.depth.val body.conclusion.depth.val)]

theorem eliminationError_budget {function argument : scoped.Tree} {conclusion : formula.Formula}
    (application : function.conclusion.apply argument.conclusion = ok (.Ok conclusion)) :
    eliminationError function argument =
      budgetError (function.nodes.val + argument.nodes.val + 1)
        (1 + max function.depth.val argument.depth.val) := by
  cases shape : function.conclusion with
  | mk node nodes depth => cases node with
    | Atom text => simp [shape, apply_atom] at application
    | Implication premise consequent =>
      rw [shape, apply_implication] at application
      split at application
      next same => simp [eliminationError, shape, same, budgetError]
      next => simp at application

theorem replace_variable_rep {Γ Δ Θ : List (Minerva.Issy.Formula String)} {p q}
    {argument : scoped.Tree} {argumentProof : Derivation Θ p}
    (argumentRep : TreeRep argument argumentProof) (ρ : Renaming Θ Δ)
    (binder index : Usize) {slot : Variable Γ q} {replacement : Derivation Δ q}
    (relation : ReplacementSlot argumentProof ρ binder.val slot replacement)
    (positions : ShiftPositions ρ 0 binder.val)
    (contextRoom : Δ.length + argument.depth.val ≤ Usize.max)
    (conclusion : formula.Formula) (valid : ResourceValid conclusion)
    (meaning : decode conclusion = q) (offset : index.val = position slot) :
    ∃ output, (scoped.Tree.mk (.Variable index) conclusion 1#usize 1#usize).replace binder argument =
        ok (.Ok output) ∧ TreeRep output replacement := by
  cases relation with
  | selected selectedOffset =>
    have same : index = binder := UScalar.eq_of_val_eq (offset.trans selectedOffset)
    obtain ⟨output, run, represented, _⟩ := shift_rep argumentRep ρ 0#usize binder positions
      (by change 0 + argument.depth.val ≤ Usize.max; omega) contextRoom
    refine ⟨output, ?_, represented⟩
    rw [scoped.Tree.replace]
    simp only [scoped.Tree.node, if_pos same, run]
  | @preserved q slot target different targetOffset =>
    have notSelected : index ≠ binder := by
      intro same
      exact different (offset.symm.trans (congrArg UScalar.val same))
    by_cases below : index.val < binder.val
    · have targetPosition : index.val = position target := by
        rw [← offset, if_pos below] at targetOffset
        exact targetOffset.symm
      refine ⟨.mk (.Variable index) conclusion 1#usize 1#usize, ?_,
        .hypothesis valid meaning targetPosition⟩
      simp [scoped.Tree.replace, scoped.Tree.node, scoped.Tree.conclusion,
        notSelected, below, formula.Formula.Insts.CoreCloneClone.clone, copy_tree_exact, scoped.Tree.variable]
    · have positive : 1 ≤ index.val := by rw [← offset] at different; omega
      obtain ⟨lowered, loweredRun, loweredValue⟩ := WP.spec_imp_exists
        (Usize.sub_spec (x := index) (y := 1#usize) (by scalar_tac))
      have targetPosition : lowered.val = position target := by
        rw [← offset, if_neg below] at targetOffset
        simpa only [UScalar.val] using loweredValue.1.trans targetOffset.symm
      refine ⟨.mk (.Variable lowered) conclusion 1#usize 1#usize, ?_,
        .hypothesis valid meaning targetPosition⟩
      simp [scoped.Tree.replace, scoped.Tree.node, scoped.Tree.conclusion,
        notSelected, below, loweredRun, formula.Formula.Insts.CoreCloneClone.clone,
        copy_tree_exact, scoped.Tree.variable]

theorem replace_rep {Γ Δ Θ : List (Minerva.Issy.Formula String)} {p q}
    {tree argument : scoped.Tree} {proof : Derivation Γ q} {argumentProof : Derivation Θ p}
    (represented : TreeRep tree proof) (argumentRep : TreeRep argument argumentProof)
    (σ : Substitution Γ Δ) (ρ : Renaming Θ Δ) (binder : Usize)
    (replacementPositions : ReplacementPositions σ argumentProof ρ binder.val)
    (shiftPositions : ShiftPositions ρ 0 binder.val)
    (binderRoom : binder.val + tree.depth.val ≤ Usize.max)
    (contextRoom : Δ.length + tree.depth.val + argument.depth.val ≤ Usize.max) :
    ∃ outcome, tree.replace binder argument = ok outcome ∧
      match outcome with
      | .Ok output => TreeRep output (proof.replace σ) ∧ replacementError proof σ = none
      | .Err error => replacementError proof σ = some error := by
  induction represented generalizing Δ binder with
  | @hypothesis Γ q slot index conclusion valid meaning offset =>
    obtain ⟨output, run, outputRep⟩ := replace_variable_rep argumentRep ρ binder index
      (replacementPositions slot) shiftPositions (by
        change Δ.length + 1 + argument.depth.val ≤ Usize.max at contextRoom
        omega) conclusion valid meaning offset
    exact ⟨.Ok output, run, outputRep, rfl⟩
  | @introduce Γ a b body bodyProof domain conclusion nodes depth bodyRep domainValid
      domainMeaning conclusionValid meaning nodeCount treeDepth nodeBound depthBound ih =>
    change binder.val + depth.val ≤ Usize.max at binderRoom
    change Δ.length + depth.val + argument.depth.val ≤ Usize.max at contextRoom
    obtain ⟨next, nextRun, nextValue⟩ := WP.spec_imp_exists
      (Usize.add_spec (x := binder) (y := 1#usize) (by scalar_tac))
    have nextNat : next.val = binder.val + 1 := by simpa using nextValue
    obtain ⟨bodyOutcome, bodyRun, bodyContract⟩ :=
      ih σ.lift (fun prior => .there (ρ prior)) next
        (by rw [nextNat]; exact replacementPositions.lift a)
        (by rw [nextNat]; exact shiftPositions.weaken a)
        (by omega) (by simp only [List.length_cons]; omega)
    cases bodyOutcome with
    | Err error =>
      refine ⟨.Err error, ?_, ?_⟩
      · rw [scoped.Tree.replace]
        simp only [scoped.Tree.node, nextRun, bodyRun, bind_tc_ok,
          core.result.Result.Insts.CoreOpsTry.branch]
        rfl
      · simp only [replacementError, bodyContract]
    | Ok newBody =>
      obtain ⟨newBodyRep, bodyNoError⟩ := bodyContract
      have formulaMeaning : decode conclusion = .imp (decode domain) (decode newBody.conclusion) := by
        rw [domainMeaning, newBodyRep.conclusion_meaning]
        exact meaning
      have classified : replacementError (.introduce bodyProof) σ = introductionError domain newBody := by
        rw [replacementError, bodyNoError,
          introductionError_budget domainValid newBodyRep.conclusion_valid conclusionValid formulaMeaning,
          newBodyRep.measures.1, newBodyRep.measures.2]
      obtain ⟨outcome, run, contract⟩ := tree_introduce_total domain newBody
        (bodyProof.replace σ.lift) newBodyRep domainValid domainMeaning
      refine ⟨outcome, ?_, ?_⟩
      · rw [scoped.Tree.replace]
        simp only [scoped.Tree.node, nextRun, bodyRun, bind_tc_ok,
          core.result.Result.Insts.CoreOpsTry.branch]
        exact run
      · cases outcome with
        | Err error => exact classified.trans contract
        | Ok output => exact ⟨contract.1, classified.trans contract.2⟩
  | @eliminate Γ a b function value functionProof valueProof conclusion nodes depth
      functionRep valueRep conclusionValid meaning nodeCount treeDepth nodeBound depthBound ihf iha =>
    change binder.val + depth.val ≤ Usize.max at binderRoom
    change Δ.length + depth.val + argument.depth.val ≤ Usize.max at contextRoom
    obtain ⟨functionOutcome, functionRun, functionContract⟩ :=
      ihf σ ρ binder replacementPositions shiftPositions (by omega) (by omega)
    cases functionOutcome with
    | Err error =>
      refine ⟨.Err error, ?_, ?_⟩
      · rw [scoped.Tree.replace]
        simp only [scoped.Tree.node, functionRun, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]
        rfl
      · simp only [replacementError, functionContract]
    | Ok newFunction =>
      obtain ⟨newFunctionRep, functionNoError⟩ := functionContract
      obtain ⟨valueOutcome, valueRun, valueContract⟩ :=
        iha σ ρ binder replacementPositions shiftPositions (by omega) (by omega)
      cases valueOutcome with
      | Err error =>
        refine ⟨.Err error, ?_, ?_⟩
        · rw [scoped.Tree.replace]
          simp only [scoped.Tree.node, functionRun, valueRun, bind_tc_ok,
            core.result.Result.Insts.CoreOpsTry.branch]
          rfl
        · simp only [replacementError, functionNoError, valueContract]
      | Ok newValue =>
        obtain ⟨newValueRep, valueNoError⟩ := valueContract
        have application : newFunction.conclusion.apply newValue.conclusion = ok (.Ok conclusion) :=
          ResourceValid.apply_returns newFunctionRep.conclusion_valid newValueRep.conclusion_valid
            conclusionValid (by rw [newFunctionRep.conclusion_meaning, newValueRep.conclusion_meaning, meaning])
        have classified : replacementError (.eliminate functionProof valueProof) σ =
            eliminationError newFunction newValue := by
          rw [replacementError, functionNoError, valueNoError, eliminationError_budget application,
            newFunctionRep.measures.1, newFunctionRep.measures.2,
            newValueRep.measures.1, newValueRep.measures.2]
        obtain ⟨outcome, run, contract⟩ := tree_eliminate_total newFunction newValue
          newFunctionRep.bounds newValueRep.bounds
        refine ⟨outcome, ?_, ?_⟩
        · rw [scoped.Tree.replace]
          simp only [scoped.Tree.node, functionRun, valueRun, bind_tc_ok,
            core.result.Result.Insts.CoreOpsTry.branch]
          exact run
        · cases outcome with
          | Err error => exact classified.trans contract
          | Ok output => exact ⟨contract.1.rep newFunctionRep newValueRep, classified.trans contract.2⟩

end ScopedProbe

/-- info: 'ScopedProbe.introductionError_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ScopedProbe.introductionError_budget

/-- info: 'ScopedProbe.eliminationError_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ScopedProbe.eliminationError_budget

/-- info: 'ScopedProbe.replace_variable_rep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ScopedProbe.replace_variable_rep

/-- info: 'ScopedProbe.replace_rep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ScopedProbe.replace_rep
