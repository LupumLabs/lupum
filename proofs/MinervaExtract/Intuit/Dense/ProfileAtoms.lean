import Intuit.Dense.ProfileBits

/-! Atomic encoding visits the complete vocabulary and spends one unit per coordinate. -/

namespace Intuit.Dense.Profile

open Aeneas Aeneas.Std Result ControlFlow WP intuit

def AtomOutcome (M : model.Model) (world : Std.Usize) (budget : error.Budget)
    (result : core.result.Result (Std.Usize × error.Budget) error.Refusal) : Prop :=
  match result with
  | .Err refusal => refusal = .Budget .Work ∧ budget.remaining.val < M.atoms.val
  | .Ok pair => pair.1.val < 2 ^ M.atoms.val ∧
      (∀ atom, atom < M.atoms.val → pair.1.val.testBit atom = Intuit.Model.value M world.val atom) ∧
      pair.2.remaining.val + M.atoms.val = budget.remaining.val

theorem atoms (M : model.Model) (world : Std.Usize) (budget : error.Budget)
    (storage : M.values.val.length = M.frame.worlds.val * M.atoms.val)
    (inside : world.val < M.frame.worlds.val) (width : M.atoms.val < Usize.numBits) :
    ∃ result, dense.profile.atoms M world budget = ok result ∧ AtomOutcome M world budget result := by
  let inv := fun state : error.Budget × Std.Usize × Std.Usize =>
    state.2.2.val ≤ M.atoms.val ∧ state.2.1.val < 2 ^ state.2.2.val ∧
      (∀ atom, atom < state.2.2.val → state.2.1.val.testBit atom = Intuit.Model.value M world.val atom) ∧
      state.1.remaining.val + state.2.2.val = budget.remaining.val
  simp only [dense.profile.atoms, dense.profile.atoms_loop]
  apply spec_imp_exists
  apply loop.spec_decr_nat (inv := inv) (measure := fun state => M.atoms.val - state.2.2.val)
  · rintro ⟨remaining, word, atom⟩ ⟨bounded, wordBound, earlier, exactWork⟩
    dsimp at bounded wordBound earlier exactWork ⊢
    simp only [dense.profile.atoms_loop.body, model.Model.impl.atoms, bind_tc_ok]
    by_cases more : atom.val < M.atoms.val
    · have rawMore : atom < M.atoms := more
      simp only [rawMore, ite_true]
      obtain ⟨spent, spendRun, spendOutcome⟩ := spend remaining
      rw [spendRun]
      simp only [bind_tc_ok]
      cases spent with
      | Err refusal =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          core.convert.FromSame.from, bind_tc_ok, spec_ok]
        exact ⟨spendOutcome.1, by omega⟩
      | Ok rest =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
          atom_value M world atom storage inside more]
        obtain ⟨encoded, encodeRun, encodeValue⟩ :=
          set_bit word atom (Intuit.Model.value M world.val atom.val) (more.trans width)
        rw [encodeRun]
        simp only [bind_tc_ok]
        obtain ⟨next, nextRun, nextValue⟩ := spec_imp_exists
          (Std.Usize.add_spec (x := atom) (y := 1#usize) (by have := M.atoms.hBounds; scalar_tac))
        have nextPosition : next.val = atom.val + 1 := by simpa using nextValue
        rw [nextRun]
        simp only [bind_tc_ok, spec_ok]
        change (next.val ≤ M.atoms.val ∧ encoded.val < 2 ^ next.val ∧
          (∀ queried, queried < next.val → encoded.val.testBit queried = Intuit.Model.value M world.val queried) ∧
          rest.remaining.val + next.val = budget.remaining.val) ∧ M.atoms.val - next.val < M.atoms.val - atom.val
        refine ⟨⟨by omega, ?_, ?_, by omega⟩, by omega⟩
        · rw [nextPosition, encodeValue]
          exact writeBit_bound _ _ _ wordBound
        · intro queried processed
          rw [encodeValue]
          by_cases before : queried < atom.val
          · rw [writeBit_before _ _ _ _ before]
            exact earlier queried before
          · have same : queried = atom.val := by omega
            subst queried
            exact writeBit_at _ _ _ wordBound
    · have rawMore : ¬atom < M.atoms := more
      have last : atom.val = M.atoms.val := by omega
      simp only [rawMore, ite_false, spec_ok]
      exact ⟨last ▸ wordBound, last ▸ earlier, last ▸ exactWork⟩
  · simp [inv]

end Intuit.Dense.Profile

/-- info: 'Intuit.Dense.Profile.AtomOutcome' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Intuit.Dense.Profile.AtomOutcome

/-- info: 'Intuit.Dense.Profile.atoms' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Profile.atoms
