import Potentia.Funs
import ResultModel.Dependent

/-! Attach image-length evidence to the actual generated constructor result. -/
namespace Minerva.Verification.Potentia

open Aeneas Aeneas.Std Result ControlFlow WP potentia
open MinervaExtract.ResultModel.Dependent

/-- Each stored image uses only an in-bounds prefix of its fixed array. -/
def ImagesValid {A IMAGE : Std.Usize} (substitution : word_substitution.WordSubstitution A IMAGE) : Prop :=
  ∀ (i : Nat) (bound : i < A.val), (substitution.lengths.val[i]'(by simpa using bound)).val ≤ IMAGE.val

private theorem new_loop_success_iff {A IMAGE : Std.Usize}
    (words : Array (Array Std.Usize IMAGE) A) (lengths : Array Std.Usize A)
    (index : Std.Usize) (output : word_substitution.WordSubstitution A IMAGE) :
    word_substitution.WordSubstitution.new_loop words lengths index = ok (.Ok output) ↔
      output = ⟨words, lengths⟩ ∧
        ∀ (i : Nat) (bound : i < A.val), index.val ≤ i → (lengths.val[i]'(by simpa using bound)).val ≤ IMAGE.val := by
  rw [word_substitution.WordSubstitution.new_loop, loop.eq_1]
  simp only [word_substitution.WordSubstitution.new_loop.body]
  by_cases within : index < A
  · have bound : index.val < lengths.val.length := by simpa using within
    obtain ⟨value, indexed, valueEq⟩ := spec_imp_exists (Array.index_usize_spec lengths index bound)
    subst value
    simp only [if_pos within, indexed, bind_tc_ok]
    by_cases bad : lengths.val[index.val] > IMAGE
    · simp only [if_pos bad, Result.ok.injEq, reduceCtorEq, false_iff, not_and]
      intro _ valid
      have := valid index.val (by simpa using within) (le_refl _)
      scalar_tac
    · obtain ⟨next, increment, nextValue⟩ := spec_imp_exists
        (Std.Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
      have nextVal : next.val = index.val + 1 := by simpa using nextValue
      simp only [if_neg bad, increment, bind_tc_ok]
      have recursive := new_loop_success_iff words lengths next output
      change word_substitution.WordSubstitution.new_loop words lengths next = ok (.Ok output) ↔ _
      rw [recursive]
      constructor
      · rintro ⟨same, tail⟩
        refine ⟨same, ?_⟩
        intro i hi after
        by_cases current : i = index.val
        · subst i; simpa using bad
        · exact tail i hi (by omega)
      · rintro ⟨same, valid⟩
        exact ⟨same, fun i hi after => valid i hi (by omega)⟩
  · simp only [if_neg within, Result.ok.injEq, core.result.Result.Ok.injEq]
    constructor
    · intro same
      refine ⟨same.symm, ?_⟩
      intro i hi after
      have : A.val ≤ index.val := by simpa using within
      omega
    · exact fun h => h.1.symm
termination_by A.val - index.val
decreasing_by scalar_tac

/-- Constructor success retains the exact owned arrays and certifies every
image length. Conversely, every such valid input actually returns. -/
theorem new_success_iff {A IMAGE : Std.Usize}
    (words : Array (Array Std.Usize IMAGE) A) (lengths : Array Std.Usize A)
    (output : word_substitution.WordSubstitution A IMAGE) :
    word_substitution.WordSubstitution.new words lengths = ok (.Ok output) ↔
      output = ⟨words, lengths⟩ ∧ ImagesValid output := by
  rw [word_substitution.WordSubstitution.new, new_loop_success_iff]
  constructor
  · rintro ⟨rfl, valid⟩
    exact ⟨rfl, fun i hi => valid i hi (Nat.zero_le _)⟩
  · rintro ⟨rfl, valid⟩
    exact ⟨rfl, fun i hi _ => valid i hi⟩

/-- A successful generated return refined by its proved image bounds. -/
def certifyImages {A IMAGE : Std.Usize}
    (words : Array (Array Std.Usize IMAGE) A) (lengths : Array Std.Usize A) :
    Computation {s : word_substitution.WordSubstitution A IMAGE // ImagesValid s} word_substitution.ImageError :=
  certify ImagesValid (word_substitution.WordSubstitution.new words lengths)
    (fun output returned => ((new_success_iff words lengths output).mp returned).2)

/-- Erasure preserves the exact Rust refusal, outer failure, or divergence,
as well as the entire successful generated value. -/
theorem certifyImages_erases {A IMAGE : Std.Usize}
    (words : Array (Array Std.Usize IMAGE) A) (lengths : Array Std.Usize A) :
    chain (certifyImages words lengths) (fun output => ok (.Ok output.val)) =
      word_substitution.WordSubstitution.new words lengths := by
  exact certify_erases _ _ _

/-- A certified return corresponds to the same actual generated value. -/
theorem certifyImages_success {A IMAGE : Std.Usize}
    (words : Array (Array Std.Usize IMAGE) A) (lengths : Array Std.Usize A)
    (output : {s : word_substitution.WordSubstitution A IMAGE // ImagesValid s}) :
    certifyImages words lengths = ok (.Ok output) ↔
      word_substitution.WordSubstitution.new words lengths = ok (.Ok output.val) := by
  exact certify_success _ _ _ _

/-- The actual stored length can index a dependent consumer after admission. -/
def imageLength {A IMAGE : Std.Usize}
    (s : {raw : word_substitution.WordSubstitution A IMAGE // ImagesValid raw})
    (arrow : Fin A.val) : Fin (IMAGE.val + 1) :=
  ⟨(s.val.lengths.val[arrow.val]'(by simp)).val,
    Nat.lt_succ_of_le (s.property arrow.val arrow.isLt)⟩

end Minerva.Verification.Potentia

/-- info: 'Minerva.Verification.Potentia.ImagesValid' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.ImagesValid
/-- info: 'Minerva.Verification.Potentia.new_success_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.new_success_iff
/-- info: 'Minerva.Verification.Potentia.certifyImages' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.certifyImages
/-- info: 'Minerva.Verification.Potentia.certifyImages_erases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.certifyImages_erases
/-- info: 'Minerva.Verification.Potentia.certifyImages_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.certifyImages_success
/-- info: 'Minerva.Verification.Potentia.imageLength' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.imageLength
/-- info: 'potentia.word_substitution.WordSubstitution.new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms potentia.word_substitution.WordSubstitution.new
/-- info: 'potentia.word_substitution.WordSubstitution.expand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms potentia.word_substitution.WordSubstitution.expand
/-- info: 'potentia.path_mapping.PathMap.new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms potentia.path_mapping.PathMap.new
/-- info: 'potentia.path_mapping.PathMap.map_word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms potentia.path_mapping.PathMap.map_word
