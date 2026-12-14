import Intuit.Countercompletion.Embedding

namespace Intuit.Countercompletion

open Aeneas Aeneas.Std Result ControlFlow WP intuit Validation

def AtomAt (C : completion.Completion) (world atom : ℕ) : Prop :=
  Intuit.Model.value (Presentation.rawModel C.candidate) (mapped C world) atom =
    Intuit.Model.value (Presentation.rawModel C.observation) world atom

def AtomsAt (C : completion.Completion) (world : ℕ) : Prop :=
  ∀ atom, atom < C.observation.atoms.val → AtomAt C world atom

private def atomTest (C : completion.Completion) (world atom : Std.Usize)
    (budget : error.Budget) : Result (core.result.Result error.Budget error.Error) := do
  let observed ← model.Model.value (Presentation.rawModel C.observation) world atom
  let image ← Slice.index_usize C.embedding world
  let proposed ← model.Model.value (Presentation.rawModel C.candidate) image atom
  if observed != proposed then ok (.Err (.Rejected (.AtomAgreement world atom)))
  else ok (.Ok budget)

private theorem atom_checked (C : completion.Completion) (shape : Shape C)
    (world atom : Std.Usize) (inside : world.val < C.embedding.val.length)
    (atomInside : atom.val < C.observation.atoms.val) (budget : error.Budget) :
    ∃ r, atomTest C world atom budget = ok r ∧
      Outcome (AtomAt C world.val atom.val) budget.remaining.val 0 id r := by
  rw [atomTest, atom_value _ _ _ shape.observation.model.2.1
    (shape.observed_world world inside) atomInside]
  simp only [bind_tc_ok]
  rw [slice_index C.embedding world 0#usize inside]
  simp only [bind_tc_ok]
  rw [atom_value _ _ _ shape.candidate.model.2.1 (shape.candidate_world world inside)
    (by simpa only [shape.vocabulary] using atomInside)]
  simp only [bind_tc_ok]
  have sameValues (before after : Bool) : (before != after) ≠ true ↔ after = before := by
    cases before <;> cases after <;> decide
  split
  · rename_i different
    exact ⟨_, rfl, Or.inr ⟨⟨_, rfl⟩, fun valid => (sameValues _ _).mpr valid different⟩⟩
  · rename_i equal
    exact ⟨_, rfl, budget, rfl, by simp, (sameValues _ _).mp equal⟩

theorem check_atoms (C : completion.Completion) (shape : Shape C)
    (world : Std.Usize) (inside : world.val < C.embedding.val.length) (budget : error.Budget) :
    ∃ r, completion.Completion.check_atoms C world budget = ok r ∧
      Outcome (AtomsAt C world.val) budget.remaining.val C.observation.atoms.val id r := by
  unfold completion.Completion.check_atoms completion.Completion.check_atoms_loop
  simpa only [Nat.mul_one, AtomsAt] using scan C.observation.atoms 1 (AtomAt C world.val)
    (fun atom => charge (atomTest C world atom)) id _
    (by
      intro remaining atom
      simp only [completion.Completion.check_atoms_loop.body, charge, atomTest, Presentation.rawModel,
        presentation.Presentation.model, reachability.Reachability.impl.frame,
        model.Model.impl.atoms, bind_tc_ok]
      split
      · cases spent : error.Budget.spend remaining with
        | fail _ => simp
        | div => simp
        | ok result =>
          cases result with
          | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
              error.Error.Insts.CoreConvertFromRefusal.from]
          | Ok rest =>
            simp only [bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch, bind_assoc]
            congr 1
            funext observed
            congr 1
            funext image
            congr 1
            funext proposed
            cases observed <;> cases proposed <;>
              simp [core.convert.IntoFrom.into, error.Error.Insts.CoreConvertFromRejection.from]
      · rfl)
    (fun atom atomInside remaining => charged _ 0 _
      (atom_checked C shape world atom inside atomInside) remaining) budget

end Intuit.Countercompletion

/-- info: 'Intuit.Countercompletion.AtomAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Countercompletion.AtomAt

/-- info: 'Intuit.Countercompletion.AtomsAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Countercompletion.AtomsAt

/-- info: 'Intuit.Countercompletion.check_atoms' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Countercompletion.check_atoms
