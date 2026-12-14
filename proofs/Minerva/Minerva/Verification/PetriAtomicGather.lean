import Minerva.Integration.PetriAtomicPlan
import Minerva.Verification.PetriCleanup

/-!
# Atomic participants at the generated preparation boundary

The returned candidate admits an exact participant interpretation. The selection
is a mathematical witness; the generated Rust does not execute a channel gather.
The finite layout determines the plan. The caller supplies complete row agreement
and the actual generated return; no communication protocol is inferred.
-/

namespace Minerva.Verification.PetriAtomicGather

open Aeneas Aeneas.Std Result
open minerva.metis.petri
open Minerva.Integration.PetriCleanup Minerva.Integration.PetriAtomicGather
open Minerva.Verification.PetriCleanup

variable {R : Type*} [DecidableEq R]

def plan {width : ℕ} (layout : Fin width ≃ Place R) (action : Action R) : Plan net action :=
  Plan.ofLayout layout net action (preset_nonempty action)

theorem prepare_selects {marking pre post scratch candidate : Slice Std.U64}
    {layout : Fin marking.val.length ≃ Place R} {action : Action R} {remaining : Std.U64}
    (rows : RowsAgree marking pre post scratch layout action)
    (returned : firing.prepare marking pre post remaining scratch = ok (.Ok (), candidate)) :
    candidate.val.length = marking.val.length ∧ remaining ≠ 0#u64 ∧
      ∃ selection : Selection (plan layout action) (read layout marking),
        read layout candidate = fun p => read layout marking p -
          ((plan layout action).leader :: selection.offered).count p + net.post p action := by
  obtain ⟨width, budget, enabled, equation⟩ := prepare_realizes rows returned
  refine ⟨width, budget, (plan layout action).select enabled, ?_⟩
  exact equation.trans ((plan layout action).select enabled).fire

end Minerva.Verification.PetriAtomicGather

/-- info: 'Minerva.Verification.PetriAtomicGather.prepare_selects' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAtomicGather.prepare_selects
