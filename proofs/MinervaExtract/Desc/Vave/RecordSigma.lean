import Desc.Vave.ContinuationResult
import Vav.RecordSigma

open Aeneas Aeneas.Std Result affectio vav_core CategoryTheory
open MinervaOrder MinervaOrder.FutureEvidence FunctorToTypesSlice

namespace Desc.Vave.Record

/-- Snapshot interpretation uses the actual endpoint, without a native heap-world premise. -/
theorem binding_sigma {C : Type} [Category.{0} C]
    {program : record.Program} {owner : record.continuation.Continuation}
    (checked : Checked program owner) (world : C)
    (behavior : Behavior ((Functor.const C).obj vave.Endpoint) world)
    (witness : (Assignment.support ((Functor.const C).obj vave.Endpoint)).obj ⟨world, behavior⟩)
    (values : Vav.Indexed.Env checked.declaration.«parameters».val) (captures : Slice Bool)
    (agree : Vav.Evaluation.Captures values captures)
    (binding : Binding program owner witness.val captures) :
    let code := checked.realized.checked.code.recordCode checked.entry
    let expanded := code.expanded snapshotReadout values behavior witness
    let packed := (Assignment.recordDisplayIso ((Functor.const C).obj (ULift Bool))).hom.app world expanded
    Vav.RecordSigma.observe binding.record = Vav.RecordSigma.observeRecord packed.1
      (Vav.Indexed.eval checked.realized.checked.code.condition (cursorReadout witness.val, values))
      packed.2 :=
  Vav.RecordSigma.bind_observation program checked.declaration checked.view checked.realized
    checked.entry checked.body snapshotReadout values behavior witness captures agree binding.record
    ((bind_eq witness.val program captures).symm.trans binding.bound)

end Desc.Vave.Record

namespace Desc.Vave.Continuation

/-- The retained sum has the same read interface after every classified tail outcome. -/
theorem retained_sigma {C : Type} [Category.{0} C]
    {source : owned.continuation.Captured} (checked : Checked source) (world : C)
    (behavior : Behavior ((Functor.const C).obj vave.Endpoint) world)
    (witness : (Assignment.support ((Functor.const C).obj vave.Endpoint)).obj ⟨world, behavior⟩)
    (tail : core.result.Result vave.Invocation desc.Refusal) :
    let binding := checked.binding witness.val
    let code := checked.record.realized.checked.code.recordCode checked.record.entry
    let expanded := code.expanded snapshotReadout checked.values behavior witness
    let packed := (Assignment.recordDisplayIso ((Functor.const C).obj (ULift Bool))).hom.app world expanded
    vave.continuation.Execution.retained ⟨source, .Continued witness.val tail⟩ =
      ok (some ⟨source, witness.val⟩) ∧
    vave.continuation.Retained.record ⟨source, witness.val⟩ = ok binding.record ∧
    Vav.RecordSigma.observe binding.record = Vav.RecordSigma.observeRecord packed.1
      (Vav.Indexed.eval checked.record.realized.checked.code.condition
        (cursorReadout witness.val, checked.values)) packed.2 ∧
    binding.bit = checked.record.cases.eval (code.eval checked.values (cursorReadout witness.val)) := by
  have retained := retained_interprets checked witness.val tail
  exact ⟨retained.1, retained.2.1,
    Record.binding_sigma checked.record world behavior witness checked.values _ checked.agree
      (checked.binding witness.val), retained.2.2.1⟩

end Desc.Vave.Continuation

/-- info: 'Desc.Vave.Record.binding_sigma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Record.binding_sigma

/-- info: 'Desc.Vave.Continuation.retained_sigma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Continuation.retained_sigma
