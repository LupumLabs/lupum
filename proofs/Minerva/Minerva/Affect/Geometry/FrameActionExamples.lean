import Minerva.Affect.Geometry.FrameAction
import Minerva.Affect.Geometry.DuplicationDescent

/-! The two-copy example has a common token and distinct labelled roots. -/

namespace Minerva.Affect.Geometry.Cube.FrameActionExamples

open VertexDescent DuplicationDescent

private def parityFrame (parity : Bool) : (Bool × Bool) ≃ Pair where
  toFun x := encode parity x.1 x.2
  invFun value := (value.1 ^^ parity, value.2.token)
  left_inv := by
    rintro ⟨seed, token⟩
    cases seed <;> cases parity <;> rfl
  right_inv := by
    rintro ⟨base, token, word, rfl⟩
    cases base <;> cases parity <;> rfl

private def frames {n : ℕ} (g : Chamber n → Bool) : Frames (system g) (Bool × Bool) where
  encode p := parityFrame (g p)
  crossing _ x := recode_encode _ _ x.1 x.2

/-- A swap can change the labelled root and its indexed word even when both
checked outputs represent the same token. The rebase preserves the pair. -/
theorem duplicate_exchange_rebase (token : Bool) :
    (chain.map duplicate).map swapCopies = chain.map duplicate ∧
      order012 ≠ order102 ∧
      (middleRoot false token).value.1 ≠ (DuplicationDescent.root parity3 order102 false token).value.1 ∧
      (exchangeStep (duplicateStep (input false token)).target).witness.rootMap
          (middleRoot false token).value =
        (frames parity3).rebase order012 order102 (middleRoot false token).value ∧
      (frames parity3).rebase order012 order102 (middleRoot false token).value =
        (DuplicationDescent.root parity3 order102 false token).value := by
  obtain ⟨image, _, moved, _, returned⟩ := swap_moves_root token
  refine ⟨image, moved, ?_, returned, rfl⟩
  change false ≠ true
  decide

theorem duplicate_has_no_literal_equivariant_root :
    ¬ ∃ chooseRoot : Map 2 3 → Chamber 3,
      chooseRoot (duplicate.comp swapCopies) = (chooseRoot duplicate).trans order102 := by
  have moved : order102 ≠ Equiv.refl (Fin 3) := by decide +kernel
  have renames : (fun i : Fin 3 => Coordinate.axis (order102.symm i)) = swapCopies := by decide +kernel
  simpa only [renames] using
    (no_literal_root_at_stabilized_table duplicate order102 moved (renames ▸ swap_geometry.1))

end Minerva.Affect.Geometry.Cube.FrameActionExamples

/-- info: 'Minerva.Affect.Geometry.Cube.FrameActionExamples.duplicate_exchange_rebase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.FrameActionExamples.duplicate_exchange_rebase

/-- info: 'Minerva.Affect.Geometry.Cube.FrameActionExamples.duplicate_has_no_literal_equivariant_root' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.FrameActionExamples.duplicate_has_no_literal_equivariant_root
