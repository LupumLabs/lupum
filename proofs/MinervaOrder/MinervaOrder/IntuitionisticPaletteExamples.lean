import MinervaOrder.IntuitionisticPalette

namespace MinervaOrder.Intuitionistic.Finite.PaletteExamples

def shared : Program (Fin 3) 8 :=
  .snoc (.snoc (.snoc (.snoc (.snoc (.snoc (.snoc (.snoc .nil (.atom 0))
    (.atom 1)) (.and 0 1)) (.or 0 1)) (.imp 0 1)) .bot) (.imp 4 5)) .top

def future : Palette 3 8 2 where
  atomValues atom world := if atom = 2 then true else atom == 0 && world == 1
  nodeValues node world := match node.val with
    | 0 | 3 => world == 1
    | 6 | 7 => true
    | _ => false

theorem future_supported : future.Supported shared := by
  simp only [Palette.Supported, shared, Program.Local, Program.Witnesses,
    Instruction.Local, Instruction.Witnesses]
  decide

theorem nested_negation :
    future.model.semantic.Forces ⟨0⟩ (shared.formulas 6) :=
  (future.forces_iff shared future_supported 6 0).mpr rfl

theorem strict_future_witness :
    ∃ v, future.access 0 v = true ∧ future.nodeValues 0 v = true ∧
      future.nodeValues 1 v = false ∧ v ≠ 0 := by
  exact ⟨1, rfl, rfl, rfl, by decide⟩

def implication : Program (Fin 2) 3 :=
  .snoc (.snoc (.snoc .nil (.atom 0)) (.atom 1)) (.imp 0 1)

def unsupported : Palette 2 3 1 where
  atomValues atom _ := atom == 1
  nodeValues node _ := node == 1

theorem local_is_insufficient :
    implication.Local unsupported.atomValues unsupported.nodeValues ∧
      ¬unsupported.Supported implication := by
  simp only [Palette.Supported, implication, Program.Local, Program.Witnesses,
    Instruction.Local, Instruction.Witnesses]
  decide

def duplicate : Palette 2 3 2 where
  atomValues atom _ := atom == 0
  nodeValues node _ := node == 0

theorem duplicate_cycle :
    duplicate.Supported implication ∧ duplicate.access 0 1 = true ∧
      duplicate.access 1 0 = true ∧ (0 : Fin 2) ≠ 1 := by
  simp only [Palette.Supported, implication, Program.Local, Program.Witnesses,
    Instruction.Local, Instruction.Witnesses]
  decide

def unusedAtom : Palette 1 0 2 where
  atomValues _ world := world == 0
  nodeValues := Fin.elim0

theorem unused_atom_persists :
    unusedAtom.Supported .nil ∧ unusedAtom.access 0 1 = false ∧
      unusedAtom.access 1 0 = true := by
  simp only [Palette.Supported, Program.Local, Program.Witnesses]
  decide

def empty : Palette 3 8 0 where
  atomValues _ := Fin.elim0
  nodeValues _ := Fin.elim0

theorem empty_supported : empty.Supported shared := by
  simp only [Palette.Supported, shared, Program.Local, Program.Witnesses,
    Instruction.Local, Instruction.Witnesses]
  decide

end MinervaOrder.Intuitionistic.Finite.PaletteExamples

/-- info: 'MinervaOrder.Intuitionistic.Finite.PaletteExamples.future_supported' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.PaletteExamples.future_supported

/-- info: 'MinervaOrder.Intuitionistic.Finite.PaletteExamples.nested_negation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.PaletteExamples.nested_negation

/-- info: 'MinervaOrder.Intuitionistic.Finite.PaletteExamples.strict_future_witness' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.PaletteExamples.strict_future_witness

/-- info: 'MinervaOrder.Intuitionistic.Finite.PaletteExamples.local_is_insufficient' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.PaletteExamples.local_is_insufficient

/-- info: 'MinervaOrder.Intuitionistic.Finite.PaletteExamples.duplicate_cycle' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.PaletteExamples.duplicate_cycle

/-- info: 'MinervaOrder.Intuitionistic.Finite.PaletteExamples.unused_atom_persists' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.PaletteExamples.unused_atom_persists

/-- info: 'MinervaOrder.Intuitionistic.Finite.PaletteExamples.empty_supported' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.PaletteExamples.empty_supported
