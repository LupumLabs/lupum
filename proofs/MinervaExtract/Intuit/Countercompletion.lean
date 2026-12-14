import Intuit.Presentation
import MinervaOrder.IntuitionisticAdmissibility

/-! Admissibility is indexed by the retained source value. The construction module proves generated validation. -/

namespace Intuit.Countercompletion

open Aeneas Aeneas.Std intuit
open MinervaOrder.Intuitionistic

abbrev mapped (C : completion.Completion) (world : Nat) : Nat :=
  (C.embedding.val.getD world 0#usize).val

structure Shape (C : completion.Completion) : Prop where
  observation : Presentation.Valid C.observation
  candidate : Presentation.Valid C.candidate
  vocabulary : C.observation.atoms = C.candidate.atoms
  size : C.embedding.val.length = C.observation.reachability.frame.worlds.val
  bounded : ∀ world : Fin C.observation.reachability.frame.worlds.val,
    mapped C world.val < C.candidate.reachability.frame.worlds.val
  distinct : Function.Injective (fun world : Fin C.observation.reachability.frame.worlds.val =>
    mapped C world.val)

def embedding (C : completion.Completion) (shape : Shape C) :
    Fin C.observation.reachability.frame.worlds.val ↪ Fin C.candidate.reachability.frame.worlds.val where
  toFun world := ⟨mapped C world.val, shape.bounded world⟩
  inj' _ _ same := shape.distinct
    (congrArg (fun world : Fin C.candidate.reachability.frame.worlds.val => world.val) same)

/-- The shared positional vocabulary changes index bounds, never atom identities. -/
def observationModel (C : completion.Completion) (shape : Shape C) :
    Finite.Model (Intuit.Frame.semantic C.observation.reachability.frame shape.observation.model.1)
      (Fin C.candidate.atoms.val) where
  value atom world := (Intuit.Model.semantic (Presentation.rawModel C.observation)
    shape.observation.model).value (Fin.cast (congrArg UScalar.val shape.vocabulary.symm) atom) world
  persistent atom := (Intuit.Model.semantic (Presentation.rawModel C.observation)
    shape.observation.model).persistent (Fin.cast (congrArg UScalar.val shape.vocabulary.symm) atom)

structure Valid (C : completion.Completion) : Prop extends Shape C where
  atoms : ∀ (world : Fin C.observation.reachability.frame.worlds.val) (atom : Fin C.candidate.atoms.val),
    Intuit.Model.value (Presentation.rawModel C.candidate) (mapped C world.val) atom.val =
      Intuit.Model.value (Presentation.rawModel C.observation) world.val atom.val
  steps : ∀ {world next}, some next ∈ ((Presentation.semantic observation).rows world).slots →
    some (embedding C toShape next) ∈ ((Presentation.semantic candidate).rows (embedding C toShape world)).slots
  closed : ∀ world, ((Presentation.semantic observation).rows world).closed = true → ∀ next,
    some next ∈ ((Presentation.semantic candidate).rows (embedding C toShape world)).slots →
      ∃ known, some known ∈ ((Presentation.semantic observation).rows world).slots ∧
        embedding C toShape known = next

def semantic (C : completion.Completion) (valid : Valid C) :
    Finite.Admissible (Presentation.semantic valid.observation) (observationModel C valid.toShape)
      (Presentation.semantic valid.candidate)
      (Intuit.Model.semantic (Presentation.rawModel C.candidate) valid.candidate.model) where
  embed := embedding C valid.toShape
  atoms := valid.atoms
  steps := valid.steps
  closed := valid.closed

abbrev exploration (C : completion.Completion) (valid : Valid C) :=
  (Presentation.semantic valid.observation).exploration (observationModel C valid.toShape)

end Intuit.Countercompletion

/-- info: 'Intuit.Countercompletion.mapped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Countercompletion.mapped

/-- info: 'Intuit.Countercompletion.Shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Countercompletion.Shape

/-- info: 'Intuit.Countercompletion.embedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Countercompletion.embedding

/-- info: 'Intuit.Countercompletion.observationModel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Countercompletion.observationModel

/-- info: 'Intuit.Countercompletion.Valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Countercompletion.Valid

/-- info: 'Intuit.Countercompletion.semantic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Countercompletion.semantic

/-- info: 'Intuit.Countercompletion.exploration' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Countercompletion.exploration
