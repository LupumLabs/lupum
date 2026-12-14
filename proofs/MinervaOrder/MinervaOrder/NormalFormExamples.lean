import MinervaOrder.NormalForm
import MinervaOrder.RankedDemandExamples

/-!
# Normal-form certificate boundaries

The existing inhibited separator has a valid label without leastness. Ranked
repair supplies a monotone label at every height. Finite checks reject each
local obligation independently; a cycle exhibits the termination premise.
-/

namespace MinervaOrder.FairClosure.NormalForm.Examples

open MinervaOrder.SignedEnvelope
open MinervaOrder.RankedDemand.Examples

private def bitBoxEquiv : (∀ i : Fin 2, Fin (![1, 1] i + 1)) ≃ Box ![1, 1] where
  toFun s := ⟨fun i => (s i).val, fun i => Nat.le_of_lt_succ (s i).isLt⟩
  invFun s i := ⟨s.1 i, Nat.lt_succ_of_le (s.2 i)⟩
  left_inv s := by funext i; rfl
  right_inv _ := rfl

local instance : Fintype (Box ![1, 1]) := Fintype.ofEquiv _ bitBoxEquiv

theorem separator_certificate : Certificate (unit separator) separator :=
  check_iff.mp (by decide)

theorem separator_determinate (s : Box ![1, 1]) : Determinate (unit separator) s :=
  separator_certificate.determinate (isPotential_of_finite fun x _ i => le_unit separator i x)

theorem separator_label_not_monotone : ¬Monotone separator :=
  fun h => separator_not_barrier (separator_certificate.barrier (le_unit separator) h)

/-- The ranked completion is reused with its exact action family and endpoint. -/
def repaired_label_certificate (H : ℕ) :
    Certificate (unit (repaired H))
      ((repaired_certificate H).completion (repairDemand_monotone H)).endpoint :=
  ofCompletion _ ((repaired_certificate H).barrier (repairDemand_monotone H))
    (le_unit (repaired H))

theorem repaired_label_leastClosure (H : ℕ) (s : Box ![1, H]) :
    LeastClosure (unit (repaired H)) s :=
  (repaired_label_certificate H).leastClosure (le_unit (repaired H))
    (MinervaOrder.FairClosure.Completion.monotone _) s

/-- Identity fixes every terminal state but fails action invariance. -/
theorem identity_label_rejected : check (unit separator) id = false := by decide

/-- A constant label preserves every action but mislabels other fixed points. -/
theorem constant_label_rejected :
    check (unit separator) (fun _ => (⟨![1, 1], by decide⟩ : Box ![1, 1])) = false := by decide

/-- With no actions, every state is fixed and its only valid label is itself. -/
theorem empty_actions_identity :
    check (fun i : Empty => nomatch i) (id : Fin 3 → Fin 3) = true := by decide

theorem empty_actions_leastClosure (s : Fin 3) :
    LeastClosure (fun i : Empty => nomatch i) s :=
  (check_iff.mp empty_actions_identity).leastClosure (fun i => nomatch i) monotone_id s

theorem empty_carrier : check (fun _ : Unit => (id : Empty → Empty)) id = true := by decide

theorem zero_height : check (fun _ : Unit => (id : Fin 1 → Fin 1)) id = true := by decide

def cycle (_ : Unit) (s : Bool) : Bool := !s

theorem cycle_label_passes : check cycle (fun _ => false) = true := by decide

/-- Label validation does not manufacture a bounded termination potential. -/
theorem cycle_no_potential (μ : Bool → ℕ) (M : ℕ) : ¬IsPotential cycle false μ M := by
  intro h
  have h₀ := h.strict false (Reachable.refl cycle false) () (by decide)
  have hr : Reachable cycle false true := ⟨[()], rfl⟩
  have h₁ := h.strict true hr () (by decide)
  simp only [cycle, Bool.not_false, Bool.not_true] at h₀ h₁
  omega

end MinervaOrder.FairClosure.NormalForm.Examples

/-- info: 'MinervaOrder.FairClosure.NormalForm.Examples.separator_certificate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.NormalForm.Examples.separator_certificate

/-- info: 'MinervaOrder.FairClosure.NormalForm.Examples.separator_determinate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.NormalForm.Examples.separator_determinate

/-- info: 'MinervaOrder.FairClosure.NormalForm.Examples.separator_label_not_monotone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.NormalForm.Examples.separator_label_not_monotone

/-- info: 'MinervaOrder.FairClosure.NormalForm.Examples.repaired_label_leastClosure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.NormalForm.Examples.repaired_label_leastClosure

/-- info: 'MinervaOrder.FairClosure.NormalForm.Examples.identity_label_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.NormalForm.Examples.identity_label_rejected

/-- info: 'MinervaOrder.FairClosure.NormalForm.Examples.constant_label_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.NormalForm.Examples.constant_label_rejected

/-- info: 'MinervaOrder.FairClosure.NormalForm.Examples.empty_actions_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.NormalForm.Examples.empty_actions_identity

/-- info: 'MinervaOrder.FairClosure.NormalForm.Examples.empty_actions_leastClosure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.NormalForm.Examples.empty_actions_leastClosure

/-- info: 'MinervaOrder.FairClosure.NormalForm.Examples.empty_carrier' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.NormalForm.Examples.empty_carrier

/-- info: 'MinervaOrder.FairClosure.NormalForm.Examples.zero_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.NormalForm.Examples.zero_height

/-- info: 'MinervaOrder.FairClosure.NormalForm.Examples.cycle_label_passes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.NormalForm.Examples.cycle_label_passes

/-- info: 'MinervaOrder.FairClosure.NormalForm.Examples.cycle_no_potential' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.NormalForm.Examples.cycle_no_potential
