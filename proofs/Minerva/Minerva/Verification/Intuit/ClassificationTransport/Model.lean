import Intuit.Evaluation

/-! Independent pointed-map conditions over complete immutable input tables. -/

namespace Minerva.Verification.Intuit.ClassificationTransport

open Aeneas Aeneas.Std Result intuit

abbrev image (mapping : Slice Std.Usize) (world : ℕ) : Std.Usize :=
  mapping.val.getD world 0#usize

def Ranges (source target : model.Model) (mapping : Slice Std.Usize) : Prop :=
  ∀ world, world < source.frame.worlds.val → (image mapping world).val < target.frame.worlds.val

def Atoms (source target : model.Model) (mapping : Slice Std.Usize) (world atom : ℕ) : Prop :=
  Intuit.Model.value source world atom = Intuit.Model.value target (image mapping world).val atom

def Order (source target : model.Model) (mapping : Slice Std.Usize) (world future : ℕ) : Prop :=
  Intuit.Frame.access source.frame world future = true →
    Intuit.Frame.access target.frame (image mapping world).val (image mapping future).val = true

def Lift (source : model.Model) (mapping : Slice Std.Usize) (world target : ℕ) : Prop :=
  ∃ future, future < source.frame.worlds.val ∧
    Intuit.Frame.access source.frame world future = true ∧ (image mapping future).val = target

def Future (source target : model.Model) (mapping : Slice Std.Usize) (world future : ℕ) : Prop :=
  Intuit.Frame.access target.frame (image mapping world).val future = true →
    Lift source mapping world future

def Properties (source target : model.Model) (mapping : Slice Std.Usize) : Prop :=
  ∀ world, world < source.frame.worlds.val →
    (∀ atom, atom < source.atoms.val → Atoms source target mapping world atom) ∧
    (∀ future, future < source.frame.worlds.val → Order source target mapping world future) ∧
    (∀ future, future < target.frame.worlds.val → Future source target mapping world future)

structure Accepted (source target : model.Model) (mapping : Slice Std.Usize)
    (sourceWorld targetWorld : Std.Usize) : Prop where
  vocabulary : source.atoms = target.atoms
  length : mapping.val.length = source.frame.worlds.val
  ranges : Ranges source target mapping
  root : image mapping sourceWorld.val = targetWorld
  properties : Properties source target mapping

def work (source target : model.Model) : ℕ :=
  source.frame.worlds.val + source.frame.worlds.val *
    (1 + source.atoms.val + source.frame.worlds.val +
      target.frame.worlds.val * (1 + source.frame.worlds.val))

structure Capacity (origin : query.Query) (target : model.Model)
    (mapping : Slice Std.Usize) (limits : error.Limits) : Prop where
  length : mapping.val.length = origin.model.frame.worlds.val
  sourceWorlds : origin.model.frame.worlds.val ≤ limits.worlds.val
  targetWorlds : target.frame.worlds.val ≤ limits.worlds.val
  atoms : origin.model.atoms.val ≤ limits.atoms.val
  nodes : origin.formula.nodes.val.length ≤ limits.nodes.val
  sourceAccess : origin.model.frame.access.val.length ≤ limits.cells.val
  targetAccess : target.frame.access.val.length ≤ limits.cells.val
  sourceValues : origin.model.values.val.length ≤ limits.cells.val
  targetValues : target.values.val.length ≤ limits.cells.val
  mapping : mapping.val.length ≤ limits.cells.val

def Ready (origin : query.Query) (target : model.Model) (targetWorld : Std.Usize)
    (mapping : Slice Std.Usize) (limits : error.Limits) : Prop :=
  Intuit.Query.Ready target origin.formula targetWorld ∧
    Capacity origin target mapping limits ∧
    Accepted origin.model target mapping origin.world targetWorld ∧
    work origin.model target ≤ limits.work.val

def Classifies (subject : query.Query) (truth : evaluate.Truth) : Prop :=
  ∃ valid : Intuit.Model.Valid subject.model, ∃ checked : Intuit.Query.Valid subject,
    Intuit.ForcesTruth (Intuit.Model.semantic subject.model valid).semantic
      ⟨⟨subject.world.val, checked.subject.world⟩⟩
      (Intuit.Evaluation.rootFormula checked.subject) truth

end Minerva.Verification.Intuit.ClassificationTransport

/-- info: 'Minerva.Verification.Intuit.ClassificationTransport.image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.ClassificationTransport.image
/-- info: 'Minerva.Verification.Intuit.ClassificationTransport.Ranges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.ClassificationTransport.Ranges
/-- info: 'Minerva.Verification.Intuit.ClassificationTransport.Atoms' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.ClassificationTransport.Atoms
/-- info: 'Minerva.Verification.Intuit.ClassificationTransport.Order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.ClassificationTransport.Order
/-- info: 'Minerva.Verification.Intuit.ClassificationTransport.Lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.ClassificationTransport.Lift
/-- info: 'Minerva.Verification.Intuit.ClassificationTransport.Future' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.ClassificationTransport.Future
/-- info: 'Minerva.Verification.Intuit.ClassificationTransport.Properties' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.ClassificationTransport.Properties
/-- info: 'Minerva.Verification.Intuit.ClassificationTransport.Accepted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.ClassificationTransport.Accepted
/-- info: 'Minerva.Verification.Intuit.ClassificationTransport.work' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.ClassificationTransport.work
/-- info: 'Minerva.Verification.Intuit.ClassificationTransport.Capacity' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.ClassificationTransport.Capacity
/-- info: 'Minerva.Verification.Intuit.ClassificationTransport.Ready' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.ClassificationTransport.Ready
/-- info: 'Minerva.Verification.Intuit.ClassificationTransport.Classifies' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.ClassificationTransport.Classifies
