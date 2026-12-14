import ScopedProbe.Rebuild

namespace ScopedProbe

open Aeneas Aeneas.Std Result issy_scoped_probe Minerva.Issy

def ShiftPositions {Γ Δ : List (Minerva.Issy.Formula String)}
    (ρ : Renaming Γ Δ) (cutoff amount : Nat) : Prop :=
  ∀ {p} (slot : Variable Γ p), position (ρ slot) =
    if position slot < cutoff then position slot else position slot + amount

theorem ShiftPositions.lift {Γ Δ : List (Minerva.Issy.Formula String)}
    {ρ : Renaming Γ Δ} {cutoff amount : Nat}
    (positions : ShiftPositions ρ cutoff amount) (p : Minerva.Issy.Formula String) :
    ShiftPositions (ρ.lift (p := p)) (cutoff + 1) amount := by
  intro q slot
  cases slot with
  | here => simp [Renaming.lift, position]
  | there prior =>
    simp only [Renaming.lift, position, positions prior]
    split <;> split <;> omega

theorem shift_rep {Γ Δ : List (Minerva.Issy.Formula String)} {p}
    {tree : scoped.Tree} {derivation : Derivation Γ p} (represented : TreeRep tree derivation)
    (ρ : Renaming Γ Δ) (cutoff amount : Usize)
    (positions : ShiftPositions ρ cutoff.val amount.val)
    (cutoffRoom : cutoff.val + tree.depth.val ≤ Usize.max)
    (contextRoom : Δ.length + tree.depth.val ≤ Usize.max) :
    ∃ output, tree.shift cutoff amount = ok (.Ok output) ∧
      TreeRep output (derivation.rename ρ) ∧
      output.conclusion = tree.conclusion ∧ output.nodes = tree.nodes ∧ output.depth = tree.depth := by
  induction represented generalizing Δ cutoff with
  | @hypothesis Γ p slot index conclusion valid meaning offset =>
    have targetBound := position_bound (ρ slot)
    have targetPosition := positions slot
    by_cases below : index.val < cutoff.val
    · have fixed : index.val = position (ρ slot) := by
        rw [← offset, if_pos below] at targetPosition
        exact targetPosition.symm
      refine ⟨.mk (.Variable index) conclusion 1#usize 1#usize, ?_,
        .hypothesis valid meaning fixed, rfl, rfl, rfl⟩
      simp [scoped.Tree.shift, scoped.Tree.node, scoped.Tree.conclusion,
        below, formula.Formula.Insts.CoreCloneClone.clone, copy_tree_exact, scoped.Tree.variable]
    · obtain ⟨shifted, shiftedRun, shiftedValue⟩ := WP.spec_imp_exists
        (Usize.add_spec (x := index) (y := amount) (by
          rw [← offset, if_neg below] at targetPosition
          change Δ.length + 1 ≤ Usize.max at contextRoom
          scalar_tac))
      have shiftedPosition : shifted.val = position (ρ slot) := by
        rw [← offset, if_neg below] at targetPosition
        exact shiftedValue.trans targetPosition.symm
      refine ⟨.mk (.Variable shifted) conclusion 1#usize 1#usize, ?_,
        .hypothesis valid meaning shiftedPosition, rfl, rfl, rfl⟩
      simp [scoped.Tree.shift, scoped.Tree.node, scoped.Tree.conclusion,
        below, shiftedRun, formula.Formula.Insts.CoreCloneClone.clone,
        copy_tree_exact, scoped.Tree.variable]
  | @introduce Γ p q body proof domain conclusion nodes depth bodyRep domainValid
      domainMeaning conclusionValid meaning nodeCount treeDepth nodeBound depthBound ih =>
    change cutoff.val + depth.val ≤ Usize.max at cutoffRoom
    change Δ.length + depth.val ≤ Usize.max at contextRoom
    obtain ⟨next, nextRun, nextValue⟩ := WP.spec_imp_exists
      (Usize.add_spec (x := cutoff) (y := 1#usize) (by scalar_tac))
    have nextNat : next.val = cutoff.val + 1 := by simpa using nextValue
    obtain ⟨shifted, shiftedRun, shiftedRep, conclusionSame, nodesSame, depthSame⟩ :=
      ih ρ.lift next (by rw [nextNat]; exact positions.lift p)
        (by omega) (by simp only [List.length_cons]; omega)
    have outputRep : TreeRep (.mk (.Introduce domain shifted) conclusion nodes depth)
        ((Derivation.introduce proof).rename ρ) :=
      .introduce shiftedRep domainValid domainMeaning conclusionValid meaning
        (by simpa only [nodesSame] using nodeCount) (by simpa only [depthSame] using treeDepth)
        nodeBound depthBound
    refine ⟨.mk (.Introduce domain shifted) conclusion nodes depth, ?_, outputRep, rfl, rfl, rfl⟩
    rw [scoped.Tree.shift]
    simp only [scoped.Tree.node, nextRun, shiftedRun, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTry.branch]
    exact outputRep.introduce_run
  | @eliminate Γ p q function argument df da conclusion nodes depth functionRep argumentRep
      conclusionValid meaning nodeCount treeDepth nodeBound depthBound ihf iha =>
    change cutoff.val + depth.val ≤ Usize.max at cutoffRoom
    change Δ.length + depth.val ≤ Usize.max at contextRoom
    obtain ⟨f, functionRun, fRep, fConclusion, fNodes, fDepth⟩ :=
      ihf ρ cutoff positions (by omega) (by omega)
    obtain ⟨a, argumentRun, aRep, aConclusion, aNodes, aDepth⟩ :=
      iha ρ cutoff positions (by omega) (by omega)
    have outputRep : TreeRep (.mk (.Eliminate f a) conclusion nodes depth)
        ((Derivation.eliminate df da).rename ρ) :=
      .eliminate fRep aRep conclusionValid meaning
        (by simpa only [fNodes, aNodes] using nodeCount)
        (by simpa only [fDepth, aDepth] using treeDepth) nodeBound depthBound
    refine ⟨.mk (.Eliminate f a) conclusion nodes depth, ?_, outputRep, rfl, rfl, rfl⟩
    rw [scoped.Tree.shift]
    simp only [scoped.Tree.node, functionRun, argumentRun, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTry.branch]
    exact outputRep.eliminate_run

end ScopedProbe

/-- info: 'ScopedProbe.ShiftPositions' does not depend on any axioms -/
#guard_msgs in
#print axioms ScopedProbe.ShiftPositions

/-- info: 'ScopedProbe.ShiftPositions.lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ScopedProbe.ShiftPositions.lift

/-- info: 'ScopedProbe.shift_rep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ScopedProbe.shift_rep
