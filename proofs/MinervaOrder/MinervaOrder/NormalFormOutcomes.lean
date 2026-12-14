import MinervaOrder.SpineOutcomes
import MinervaOrder.SpineInstances
import MinervaOrder.NormalForm

/-!
# Normal-form outcomes on strict executions

The label certificate alone gives coverage. A completed execution gives
realizability; finite inflationarity supplies one without selecting an evaluator.
-/

namespace MinervaOrder.FairClosure.NormalForm

open Spine

variable {ι α O : Type*} {U : ι → α → α} {label : α → α}

theorem Certificate.covers (cert : Certificate U label) (observe : α → O) (s : α) :
    (Spine.FairClosure.strict U).Covers observe s {observe (label s)} := by
  rintro o ⟨z, hsz, hz, ho⟩
  have hr : Reduces U s z := hsz
  have heq := cert.terminal_eq (hr.reachable (Reachable.refl U s))
    ((Spine.FairClosure.commonFixed_iff_terminal U z).mpr hz)
  exact ho.symm.trans (congrArg observe heq)

/-- Completion existence is sufficient; no order or finiteness is needed here. -/
theorem Certificate.outcomes_of_completion (cert : Certificate U label)
    (observe : α → O) (s : α) (hc : (Spine.FairClosure.strict U).HasCompletion s) :
    (Spine.FairClosure.strict U).outcomes observe s = {observe (label s)} := by
  apply Set.Subset.antisymm (cert.covers observe s)
  intro o ho
  obtain ⟨v, hv⟩ := (LTS.outcomes_nonempty_iff (observe := observe)).mpr hc
  have heq : v = observe (label s) := cert.covers observe s hv
  exact (heq.trans (show o = observe (label s) from ho).symm) ▸ hv

section Finite

variable [PartialOrder α] [Finite α] [Fintype ι]

theorem Certificate.hasCompletion (cert : Certificate U label)
    (hinfl : ∀ i s, s ≤ U i s) (s : α) : (Spine.FairClosure.strict U).HasCompletion s :=
  ⟨label s, cert.reduces hinfl s,
    (Spine.FairClosure.commonFixed_iff_terminal U (label s)).mp (cert.commonFixed hinfl s)⟩

theorem Certificate.outcomes_singleton (cert : Certificate U label)
    (hinfl : ∀ i s, s ≤ U i s) (observe : α → O) (s : α) :
    (Spine.FairClosure.strict U).outcomes observe s = {observe (label s)} :=
  cert.outcomes_of_completion observe s (cert.hasCompletion hinfl s)

/-- Terminal observations cannot count internal inhibition or repair stages. -/
theorem Certificate.outcomes_unchanged (cert : Certificate U label)
    (hinfl : ∀ i s, s ≤ U i s) (observe : α → O) {s t : α}
    (hst : (Spine.FairClosure.strict U).Reach s t) :
    (Spine.FairClosure.strict U).outcomes observe s =
      (Spine.FairClosure.strict U).outcomes observe t := by
  rw [cert.outcomes_singleton hinfl, cert.outcomes_singleton hinfl]
  have hr : Reduces U s t := hst
  rw [cert.reachable_invariant (hr.reachable (Reachable.refl U s))]

theorem Certificate.outcomesFrom_eq (cert : Certificate U label)
    (hinfl : ∀ i s, s ≤ U i s) (observe : α → O) (seeds : Set α) :
    (Spine.FairClosure.strict U).outcomesFrom observe seeds = (observe ∘ label) '' seeds :=
  LTS.outcomesFrom_eq_image (fun s _ => cert.outcomes_singleton hinfl observe s)

end Finite

end MinervaOrder.FairClosure.NormalForm

/-- info: 'MinervaOrder.FairClosure.NormalForm.Certificate.covers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.NormalForm.Certificate.covers

/-- info: 'MinervaOrder.FairClosure.NormalForm.Certificate.outcomes_of_completion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.NormalForm.Certificate.outcomes_of_completion

/-- info: 'MinervaOrder.FairClosure.NormalForm.Certificate.hasCompletion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.NormalForm.Certificate.hasCompletion

/-- info: 'MinervaOrder.FairClosure.NormalForm.Certificate.outcomes_singleton' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.NormalForm.Certificate.outcomes_singleton

/-- info: 'MinervaOrder.FairClosure.NormalForm.Certificate.outcomes_unchanged' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.NormalForm.Certificate.outcomes_unchanged

/-- info: 'MinervaOrder.FairClosure.NormalForm.Certificate.outcomesFrom_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.NormalForm.Certificate.outcomesFrom_eq
