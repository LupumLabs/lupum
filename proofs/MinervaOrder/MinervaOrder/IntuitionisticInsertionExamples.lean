import MinervaOrder.IntuitionisticInsertion
import MinervaOrder.IntuitionisticPaletteExamples

namespace MinervaOrder.Intuitionistic.Finite.InsertionExamples

open PaletteExamples Palette.Insertion

def cycle : Frame 2 where
  access _ _ := true
  refl _ := rfl
  trans _ _ := rfl

def observed : Presentation cycle where
  rows w := if w = 0 then ⟨[none, some 1, some 1], true⟩ else ⟨[some 0], false⟩
  access_iff_reach w v := by
    constructor
    · intro _
      fin_cases w <;> fin_cases v
      · exact Relation.ReflTransGen.refl
      · apply Spine.LTS.Reach.single (a := ()); simp [rowSystem]
      · apply Spine.LTS.Reach.single (a := ()); simp [rowSystem]
      · exact Relation.ReflTransGen.refl
    · intro _
      rfl

def valuation : Model cycle (Fin 3) where
  value atom _ := atom == 2
  persistent _ {_ _} _ truth := truth

def bits : Fin 8 → Fin 2 → Bool := fun node _ => node == 6

theorem compatible : Compatible observed (known observed valuation shared bits) future := by
  simp only [Compatible, Matches, known, Palette.Includes, Presentation.system, rowSystem]
  decide

def inserted : Completion (observed.exploration valuation) :=
  completion observed valuation shared bits future compatible

theorem closed_rows_and_distinct_worlds :
    ¬inserted.system.step (.inl 0) () (.inr 0) ∧
      inserted.system.step (.inl 0) () (.inl 1) ∧
      inserted.system.step (.inl 1) () (.inl 0) ∧
      inserted.embed 0 ≠ inserted.embed 1 ∧ inserted.embed 0 ≠ Sum.inr 0 := by
  simp only [inserted, completion, system, Includes, Presentation.system, rowSystem]
  decide

theorem closed_root_nested_truth :
    ¬inserted.Forces 0 (shared.formulas 4) ∧ inserted.Forces 0 (shared.formulas 6) := by
  constructor
  · intro truth
    have bit := (forces_known_iff observed valuation shared bits future future_supported compatible 4 0).mp truth
    have missing : shared.reconstruct observed valuation bits 4 0 = false := by decide
    exact Bool.false_ne_true (missing.symm.trans bit)
  · apply (forces_known_iff observed valuation shared bits future future_supported compatible 6 0).mpr
    decide

theorem fresh_witness_from_closed_root :
    inserted.system.Reach (.inl 0) (.inr 1) ∧
      inserted.model.Forces ⟨.inr 1⟩ (shared.formulas 0) ∧
      ¬inserted.model.Forces ⟨.inr 1⟩ (shared.formulas 1) := by
  refine ⟨?_, ?_, ?_⟩
  · apply Spine.LTS.Reach.tail (a := ())
      (Spine.LTS.Reach.single (a := ()) (show inserted.system.step (.inl 0) () (.inl 1) by
        simp only [inserted, completion, system, Presentation.system, rowSystem]; decide))
    simp only [inserted, completion, system, Includes]
    decide
  · exact (forces_anonymous_iff observed valuation shared bits future future_supported compatible 0 1).mpr rfl
  · intro truth
    have bit := (forces_anonymous_iff observed valuation shared bits future future_supported compatible 1 1).mp truth
    contradiction

theorem counterclaims :
    ¬(observed.exploration valuation).Forces 0 (shared.formulas 4) ∧
      ¬(observed.exploration valuation).NotForces 1 (shared.formulas 6) :=
  ⟨refutes_universal_forcing observed valuation shared bits future future_supported compatible 4 0 (by decide),
    refutes_universal_nonforcing observed valuation shared bits future future_supported compatible 6 1 (by decide)⟩

def fullyClosed : Presentation cycle where
  rows w := { observed.rows w with closed := true }
  access_iff_reach := observed.access_iff_reach

theorem empty_palette_compatible :
    Compatible fullyClosed (known fullyClosed valuation shared bits) empty := by
  simp only [Compatible, Matches, known, Palette.Includes, Presentation.system, rowSystem]
  decide

theorem fully_closed_needs_no_anonymous_world :
    @Fintype.card (completion fullyClosed valuation shared bits empty empty_palette_compatible).World
      (finite fullyClosed valuation shared bits empty empty_palette_compatible) = 2 ∧
      (completion fullyClosed valuation shared bits empty empty_palette_compatible).Forces 1
        (shared.formulas 4) := by
  constructor
  · exact cardinal fullyClosed valuation shared bits empty empty_palette_compatible
  · apply (forces_known_iff fullyClosed valuation shared bits empty empty_supported
      empty_palette_compatible 4 1).mpr
    decide

def forgottenAtom : Palette 3 8 2 where
  atomValues atom world := atom == 0 && world == 1
  nodeValues := future.nodeValues

theorem unused_atom_cannot_be_forgotten :
    forgottenAtom.Supported shared ∧
      ¬Compatible observed (known observed valuation shared bits) forgottenAtom := by
  constructor
  · simp only [Palette.Supported, shared, Program.Local, Program.Witnesses,
      Instruction.Local, Instruction.Witnesses]
    decide
  · intro admitted
    obtain ⟨t, profiles⟩ := admitted.1 1 rfl
    have value := profiles.1 2
    change true = false at value
    exact Bool.false_ne_true value.symm

end MinervaOrder.Intuitionistic.Finite.InsertionExamples

/-- info: 'MinervaOrder.Intuitionistic.Finite.InsertionExamples.compatible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.InsertionExamples.compatible

/-- info: 'MinervaOrder.Intuitionistic.Finite.InsertionExamples.closed_rows_and_distinct_worlds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.InsertionExamples.closed_rows_and_distinct_worlds

/-- info: 'MinervaOrder.Intuitionistic.Finite.InsertionExamples.closed_root_nested_truth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.InsertionExamples.closed_root_nested_truth

/-- info: 'MinervaOrder.Intuitionistic.Finite.InsertionExamples.fresh_witness_from_closed_root' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.InsertionExamples.fresh_witness_from_closed_root

/-- info: 'MinervaOrder.Intuitionistic.Finite.InsertionExamples.counterclaims' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.InsertionExamples.counterclaims

/-- info: 'MinervaOrder.Intuitionistic.Finite.InsertionExamples.empty_palette_compatible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.InsertionExamples.empty_palette_compatible

/-- info: 'MinervaOrder.Intuitionistic.Finite.InsertionExamples.fully_closed_needs_no_anonymous_world' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.InsertionExamples.fully_closed_needs_no_anonymous_world

/-- info: 'MinervaOrder.Intuitionistic.Finite.InsertionExamples.unused_atom_cannot_be_forgotten' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.InsertionExamples.unused_atom_cannot_be_forgotten
