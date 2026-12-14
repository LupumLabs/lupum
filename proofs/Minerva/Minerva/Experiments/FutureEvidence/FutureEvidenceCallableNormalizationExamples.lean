import Minerva.Experiments.FutureEvidence.FutureEvidenceCallableCommonLayout

/-!
# Normalization retains static and private delays

A nonempty root, two differently named delayed coefficients, and a repeated
root seed exercise the common-layout and exact-word interfaces.
-/

namespace MinervaOrder.FutureEvidence.Polynomial.Coefficients.ProgramEncoding.Examples

open CategoryTheory Seeds Unrestricted.Callable
open scoped Classical

def layout : Layout Nat 1 1 {0} where
  names := ⟨Sum.elim (fun _ => 1) (fun _ => 2), by
    intro i j same
    cases i <;> cases j <;> simp_all
    all_goals exact Subsingleton.elim _ _⟩
  outside := by intro i; cases i <;> simp

def staticWord : List (Seed (unitDisplay Nat) {0}) :=
  [unitSeed {0, 1} (by simp)]

def privateWord : List (Seed (unitDisplay Nat) {0}) :=
  [unitSeed {0, 2} (by simp)]

def source : Program (unitDisplay Nat) 1 {0} :=
  .union (.const staticWord) (.inter (.const privateWord) (.var 0))

theorem source_covered : Covered layout source := by
  apply covered_of_support
  intro a member
  have cases : a = 0 ∨ a = 1 ∨ a = 2 := by
    simpa [source, support, staticWord, privateWord, WordEncoding.support, unitSeed, or_assoc] using member
  rcases cases with rfl | rfl | rfl
  · exact Or.inl (by simp)
  · exact Or.inr ⟨.inl 0, rfl⟩
  · exact Or.inr ⟨.inr 0, rfl⟩

theorem lower_retains_static :
    (normalize layout source).lower.Equivalent (.const (some 0)) := by
  intro fixed input
  simp [normalize, source, staticWord, privateWord, WordEncoding.word, WordEncoding.seed,
    WordEncoding.conjunction, WordEncoding.indices, WordEncoding.literal, layout, unitSeed,
    CallablePair.join, CallablePair.meet, CallablePair.constant, CallablePair.identity,
    Formula.eval, Expr.truth, constantBits, List.finRange_succ]

theorem upper_retains_private :
    (normalize layout source).upper.Equivalent (.union (.const (some 0)) (.var 0)) := by
  intro fixed input
  simp [normalize, source, staticWord, privateWord, WordEncoding.word, WordEncoding.seed,
    WordEncoding.conjunction, WordEncoding.indices, WordEncoding.literal, layout, unitSeed,
    CallablePair.join, CallablePair.meet, CallablePair.constant, CallablePair.identity,
    Formula.eval, Expr.truth, constantBits, List.finRange_succ]

theorem actual_program_preserved :
    Program.decode ((normalize layout source).program layout) = source.decode :=
  normalize_program layout source source_covered

def repeatedRoot : List (Seed (unitDisplay Nat) {0}) :=
  [unitSeed {0} (Finset.Subset.refl _), unitSeed {0} (Finset.Subset.refl _)]

theorem repeated_root_length : ((WordEncoding.word layout repeatedRoot).word layout).length = 2 := by
  rw [WordEncoding.word_length]
  rfl

theorem repeated_root_meaning :
    denote ((WordEncoding.word layout repeatedRoot).word layout) = denote repeatedRoot := by
  apply WordEncoding.word_realizes
  intro s member a atBirth
  have seed : s = unitSeed {0} (Finset.Subset.refl _) := by simpa [repeatedRoot] using member
  subst s
  exact Or.inl atBirth

theorem common_semantic_family :
    ∃ next, ∃ other : Layout Nat 1 next {0}, ∃ pairs : Fin 2 → CallablePair 1 next,
      (∀ i, other.names (.inl i) = layout.names (.inl i)) ∧
      ∀ j, (pairs j).value other =
        Fin.cases source.decode (fun _ : Fin 1 => Program.decode (.var 0)) j :=
  Unit.exists_common_pairs layout (Fin.cases source.decode (fun _ : Fin 1 => Program.decode (.var 0)))

end MinervaOrder.FutureEvidence.Polynomial.Coefficients.ProgramEncoding.Examples

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.ProgramEncoding.Examples.layout' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.ProgramEncoding.Examples.layout

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.ProgramEncoding.Examples.staticWord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.ProgramEncoding.Examples.staticWord

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.ProgramEncoding.Examples.privateWord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.ProgramEncoding.Examples.privateWord

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.ProgramEncoding.Examples.source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.ProgramEncoding.Examples.source

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.ProgramEncoding.Examples.source_covered' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.ProgramEncoding.Examples.source_covered

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.ProgramEncoding.Examples.lower_retains_static' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.ProgramEncoding.Examples.lower_retains_static

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.ProgramEncoding.Examples.upper_retains_private' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.ProgramEncoding.Examples.upper_retains_private

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.ProgramEncoding.Examples.actual_program_preserved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.ProgramEncoding.Examples.actual_program_preserved

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.ProgramEncoding.Examples.repeatedRoot' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.ProgramEncoding.Examples.repeatedRoot

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.ProgramEncoding.Examples.repeated_root_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.ProgramEncoding.Examples.repeated_root_length

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.ProgramEncoding.Examples.repeated_root_meaning' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.ProgramEncoding.Examples.repeated_root_meaning

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.ProgramEncoding.Examples.common_semantic_family' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.ProgramEncoding.Examples.common_semantic_family
