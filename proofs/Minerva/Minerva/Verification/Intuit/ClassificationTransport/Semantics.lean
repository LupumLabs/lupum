import Minerva.Verification.Intuit.ClassificationTransport.Model
import Minerva.Intuit.FiniteFuture

/-! Accepted maps preserve every formula, then the exact retained classification. -/

namespace Minerva.Verification.Intuit.ClassificationTransport

open Aeneas Aeneas.Std intuit
open MinervaOrder.Intuitionistic MinervaOrder.Intuitionistic.Finite

def worldMap (source target : model.Model) (sourceValid : Intuit.Model.Valid source)
    (targetValid : Intuit.Model.Valid target) (mapping : Slice Std.Usize)
    (ranges : Ranges source target mapping)
    (order : ∀ world, world < source.frame.worlds.val →
      ∀ future, future < source.frame.worlds.val → Order source target mapping world future) :
    World (Intuit.Frame.semantic source.frame sourceValid.1) →o
      World (Intuit.Frame.semantic target.frame targetValid.1) where
  toFun w := ⟨⟨(image mapping w.index.val).val, ranges w.index.val w.index.isLt⟩⟩
  monotone' w v edge := order w.index.val w.index.isLt v.index.val v.index.isLt edge

theorem worldMap_uplift (source target : model.Model) (sourceValid : Intuit.Model.Valid source)
    (targetValid : Intuit.Model.Valid target) (mapping : Slice Std.Usize)
    (ranges : Ranges source target mapping)
    (properties : Properties source target mapping) :
    MinervaOrder.ResidualReindexing.UpLift
      (worldMap source target sourceValid targetValid mapping ranges
        (fun w hw => (properties w hw).2.1)) := by
  intro w v future
  obtain ⟨z, inside, edge, same⟩ :=
    (properties w.index.val w.index.isLt).2.2 v.index.val v.index.isLt future
  refine ⟨⟨⟨z, inside⟩⟩, edge, ?_⟩
  apply congrArg World.mk
  exact Fin.ext same

theorem forcingExact (sourceFrame targetFrame : frame.Frame) (atoms : Std.Usize)
    (sourceValues targetValues : Slice Bool)
    (sourceValid : Intuit.Model.Valid ⟨sourceFrame, atoms, sourceValues⟩)
    (targetValid : Intuit.Model.Valid ⟨targetFrame, atoms, targetValues⟩)
    (mapping : Slice Std.Usize)
    (ranges : Ranges ⟨sourceFrame, atoms, sourceValues⟩ ⟨targetFrame, atoms, targetValues⟩ mapping)
    (properties : Properties ⟨sourceFrame, atoms, sourceValues⟩ ⟨targetFrame, atoms, targetValues⟩ mapping) :
    Minerva.Intuit.ForcingExact
      (Intuit.Model.semantic ⟨sourceFrame, atoms, sourceValues⟩ sourceValid).semantic
      (Intuit.Model.semantic ⟨targetFrame, atoms, targetValues⟩ targetValid).semantic
      (worldMap _ _ sourceValid targetValid mapping ranges
        (fun w hw => (properties w hw).2.1)) := by
  apply Minerva.Intuit.forcingExact_of_atoms_uplift
  · intro w atom
    change Intuit.Model.value ⟨sourceFrame, atoms, sourceValues⟩ w.index.val atom.val = true ↔
      Intuit.Model.value ⟨targetFrame, atoms, targetValues⟩ (image mapping w.index.val).val atom.val = true
    rw [(properties w.index.val w.index.isLt).1 atom.val atom.isLt]
  · exact worldMap_uplift _ _ sourceValid targetValid mapping ranges properties

theorem classifies_of_accepted (origin current : query.Query) (truth : evaluate.Truth)
    (originClass : Classifies origin truth) (targetValid : Intuit.Model.Valid current.model)
    (currentValid : Intuit.Query.Valid current)
    (formula : current.formula = origin.formula) (mapping : Slice Std.Usize)
    (accepted : Accepted origin.model current.model mapping origin.world current.world) :
    Classifies current truth := by
  obtain ⟨sourceValid, originValid, classified⟩ := originClass
  rcases origin with ⟨⟨sourceFrame, sourceAtoms, sourceValues⟩, sourceFormula, sourceWorld, sourceCells⟩
  rcases current with ⟨⟨targetFrame, targetAtoms, targetValues⟩, targetFormula, targetWorld, targetCells⟩
  dsimp at formula
  subst targetFormula
  have vocabulary : sourceAtoms = targetAtoms := accepted.vocabulary
  subst targetAtoms
  have exact := forcingExact sourceFrame targetFrame sourceAtoms sourceValues targetValues
    sourceValid targetValid mapping accepted.ranges accepted.properties
  have root : (worldMap _ _ sourceValid targetValid mapping accepted.ranges
      (fun w hw => (accepted.properties w hw).2.1))
      ⟨⟨sourceWorld.val, originValid.subject.world⟩⟩ =
      ⟨⟨targetWorld.val, currentValid.subject.world⟩⟩ := by
    apply congrArg World.mk
    apply Fin.ext
    exact congrArg UScalar.val accepted.root
  refine ⟨targetValid, currentValid, ?_⟩
  have sameFormula : Intuit.Evaluation.rootFormula currentValid.subject =
      Intuit.Evaluation.rootFormula originValid.subject := rfl
  rw [sameFormula]
  cases truth <;> dsimp only [Intuit.ForcesTruth] at classified ⊢
  · simpa only [root] using (exact _ _).mp classified
  · constructor
    · intro forced
      exact classified.1 ((exact _ _).mpr (root ▸ forced))
    · intro forced
      exact classified.2 ((exact _ _).mpr (root ▸ forced))
  · simpa only [root] using (exact _ _).mp classified

end Minerva.Verification.Intuit.ClassificationTransport

/-- info: 'Minerva.Verification.Intuit.ClassificationTransport.worldMap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.ClassificationTransport.worldMap
/-- info: 'Minerva.Verification.Intuit.ClassificationTransport.worldMap_uplift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.ClassificationTransport.worldMap_uplift
/-- info: 'Minerva.Verification.Intuit.ClassificationTransport.forcingExact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.ClassificationTransport.forcingExact
/-- info: 'Minerva.Verification.Intuit.ClassificationTransport.classifies_of_accepted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.ClassificationTransport.classifies_of_accepted
