import MinervaOrder.FairClosure

/-!
# Full-carrier barriers and observed completion

A barrier preserves every common fixed upper bound, independently of the seed.
Finite inflationary systems equate this with all-seed fair least closure. An
observed terminal execution needs neither a finite carrier nor fairness.
-/

namespace MinervaOrder.FairClosure

variable {ι κ α : Type*} [PartialOrder α] {U : ι → α → α}

/-- Every action preserves every common fixed upper bound on the full carrier. -/
def Barrier (U : ι → α → α) : Prop :=
  ∀ x z, x ≤ z → CommonFixed U z → ∀ i, U i x ≤ z

theorem Barrier.cfpb (hb : Barrier U) (a : α) : CFPB U a :=
  fun x _ z hx hz i => hb x z hx hz i

theorem barrier_iff_all_cfpb : Barrier U ↔ ∀ a, CFPB U a :=
  ⟨fun hb => hb.cfpb, fun hb x z hx hz i => hb x x (Reachable.refl U x) z hx hz i⟩

/-- No monotonicity of the actions is assumed. Empty action families are admitted. -/
theorem barrier_iff_all_leastClosure [Finite α] [Fintype ι]
    (hinfl : ∀ i x, x ≤ U i x) : Barrier U ↔ ∀ a, LeastClosure U a := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl hempty =>
    constructor
    · intro _ a
      refine ⟨a, ⟨fun i => isEmptyElim i, le_rfl, fun _ ha _ => ha⟩, ?_⟩
      intro σ _
      exact isEmptyElim (σ 0)
    · intro _ _ _ _ _ i
      exact isEmptyElim i
  | inr hnonempty =>
    rw [barrier_iff_all_cfpb]
    exact forall_congr' fun a => cfpb_iff_leastClosure
      (fun x _ i => hinfl i x) (isPotential_of_finite fun x _ i => hinfl i x)

/-- Containment supplies leastness once the observed endpoint is above its seed. -/
theorem Barrier.leastCommonFixed_of_reachable (hb : Barrier U) {a z : α}
    (hz : Reachable U a z) (ha : a ≤ z) (hfixed : CommonFixed U z) :
    LeastCommonFixed U a z :=
  ⟨hfixed, ha, fun _ hay hy => hz.le_of_cfpb (hb.cfpb a) hay hy⟩

/-- Reachable inflationarity discharges the seed bound without a liveness premise. -/
theorem Barrier.observed_completion (hb : Barrier U) {a z : α}
    (hinfl : InflationaryOn U a) (hz : Reachable U a z) (hfixed : CommonFixed U z) :
    LeastCommonFixed U a z := by
  apply hb.leastCommonFixed_of_reachable hz _ hfixed
  obtain ⟨w, rfl⟩ := hz
  exact hinfl.le_stepWord (Reachable.refl U a) w

/-- Unchanged families link on one full order; no commutation premise is needed. -/
theorem Barrier.sum {V : κ → α → α} (hu : Barrier U) (hv : Barrier V) :
    Barrier (Sum.elim U V) := by
  intro x z hx hz i
  cases i with
  | inl i => exact hu x z hx (fun j => hz (.inl j)) i
  | inr i => exact hv x z hx (fun j => hz (.inr j)) i

end MinervaOrder.FairClosure

/-- info: 'MinervaOrder.FairClosure.Barrier.cfpb' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.Barrier.cfpb

/-- info: 'MinervaOrder.FairClosure.barrier_iff_all_cfpb' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.barrier_iff_all_cfpb

/-- info: 'MinervaOrder.FairClosure.barrier_iff_all_leastClosure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.barrier_iff_all_leastClosure

/-- info: 'MinervaOrder.FairClosure.Barrier.leastCommonFixed_of_reachable' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.Barrier.leastCommonFixed_of_reachable

/-- info: 'MinervaOrder.FairClosure.Barrier.observed_completion' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.Barrier.observed_completion

/-- info: 'MinervaOrder.FairClosure.Barrier.sum' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.Barrier.sum
