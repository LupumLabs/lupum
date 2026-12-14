import Minerva.Experiments.FutureEvidence.RetiredDemandGate

/-! # Gates for indefinitely persistent receipt disagreements

The two receipts are a universe-lifted copy of Bool with identity transport.
The use is active only at bottom and checks its complete future suffix.
A later challenger can leave every inspected row unchanged. -/

namespace Minerva.Experiments.FutureEvidence.UnboundedDemandGate

open CategoryTheory
open MinervaOrder.FutureEvidence
open Minerva.Experiments.FutureEvidence.ReceiptDemandGate
open Minerva.Experiments.FutureEvidence.RetiredDemandGate
open Minerva.Experiments.FutureEvidence.GateSeparation (GateThin)

universe u

variable (W : Type u) [PartialOrder W] [OrderBot W]

def receipts : W ⥤ Type u := (Functor.const W).obj (ULift.{u} Bool)

def display : (Functor.const W).obj PUnit.{u+1} ⟶ receipts W :=
  (Functor.const W).map (↾fun _ : PUnit.{u+1} => (⟨false⟩ : ULift.{u} Bool))

def demand : PureDemand (display W) (ReturnDisplay.tail (receipts W)) := fun {d} _ _ => d = ⊥

abbrev Safe (U : Set W) : Prop := AllTailsSafe (display W) (ReturnDisplay.negative (receipts W)) (demand W) U

abbrev Cofinal (U : Set W) : Prop := ∀ w : W, ∃ z : W, w ≤ z ∧ z ∈ U

variable {W}

private theorem different : (⟨false⟩ : ULift.{u} Bool) ≠ (⟨true⟩ : ULift.{u} Bool) :=
  fun same => Bool.false_ne_true (congrArg ULift.down same)

noncomputable def bornAt (w : W) : Behavior (receipts W) ⊥ :=
  delayedPair (homOfLE (bot_le : ⊥ ≤ w)) ⟨false⟩ ⟨true⟩

private theorem original (w z : W) (g : ⊥ ⟶ z) : (⟨false⟩ : ULift.{u} Bool) ∈ (bornAt w).app g :=
  (mem_delayedPair (A := receipts W) _ _ _ g _).mpr (Or.inl rfl)

private theorem challenger {w z : W} (wz : w ≤ z) (g : ⊥ ⟶ z) :
    (⟨true⟩ : ULift.{u} Bool) ∈ (bornAt w).app g :=
  (mem_delayedPair (A := receipts W) _ _ _ g _).mpr (Or.inr ⟨homOfLE wz, rfl⟩)

/-- A delayed persistent challenger makes every row of its upset wide. -/
theorem bornAt_thin_iff (w : W) (U : Set W) : GateThin U (bornAt w) ↔ ∀ z : W, w ≤ z → z ∉ U := by
  constructor
  · intro thin z wz hit
    let g : ⊥ ⟶ z := homOfLE bot_le
    exact different (Finset.card_le_one.mp (thin z g hit) _ (original w z g) _ (challenger wz g))
  · intro misses z g hit
    have unique (v : (receipts W).obj z) (hv : v ∈ (bornAt w).app g) : v = ⟨false⟩ := by
      rcases (mem_delayedPair (A := receipts W) _ _ _ g v).mp hv with same | ⟨h, _⟩
      · exact same
      · exact (misses z (leOfHom h) hit).elim
    exact Finset.card_le_one.mpr fun v hv v' hv' => (unique v hv).trans (unique v' hv').symm

/-- The actual unit tail exposes the displayed false receipt at bottom. -/
theorem bornAt_unsafe (w : W) :
    ¬DemandSafe (display W) (ReturnDisplay.negative (receipts W)) (demand W) (R := bornAt w) PUnit.unit := by
  intro safe
  have same := safe ⊥ (𝟙 ⊥) PUnit.unit (original w ⊥ (𝟙 ⊥)) rfl
  rw [Behavior.restrict_id] at same
  let k : ⊥ ⟶ w := homOfLE bot_le
  have bad := challenger (w := w) le_rfl k
  rw [same] at bad
  exact different ((Behavior.pure_app_mem _ k _).mp bad).symm

/-- A safe gate meets every possible persistent challenger cone. Conversely both
receipts transport to any gate check above their first observed disagreement. -/
theorem safe_iff_cofinal (U : Set W) : Safe W U ↔ Cofinal W U := by
  constructor
  · intro safe w
    by_contra miss
    have thin := (bornAt_thin_iff w U).mpr (fun z wz hit => miss ⟨z, wz, hit⟩)
    exact bornAt_unsafe w (safe ⊥ (bornAt w) thin PUnit.unit)
  · intro cofinal c R thin δ d f x hx _
    apply Behavior.ext_mem
    intro w g v
    rw [Behavior.pure_app_mem]
    constructor
    · intro hv
      obtain ⟨z, wz, hit⟩ := cofinal w
      let k : w ⟶ z := homOfLE wz
      exact Finset.card_le_one.mp (thin z (f ≫ g ≫ k) hit) _
        (R.transport (f ≫ g) k hv) _ (R.transport f (g ≫ k) hx)
    · rintro rfl
      exact R.transport f g hx

def maxima (W : Type u) [PartialOrder W] : Set W := {m | ∀ z : W, m ≤ z → z = m}

/-- In this model the earlier fragile-pair construction picks out exactly the maximal worlds. -/
theorem delayedForcedGate_eq_maxima :
    delayedForcedGate (display W) (ReturnDisplay.negative (receipts W)) (demand W) = maxima W := by
  ext w
  constructor
  · rintro ⟨_, _, _, _, fragile, _, _⟩ z wz
    by_contra differentWorld
    exact fragile.1 (fragile.2 z (homOfLE wz) (lt_of_le_of_ne wz (Ne.symm differentWorld)))
  · intro maximal
    refine ⟨⊥, homOfLE bot_le, PUnit.unit, (⟨true⟩ : ULift.{u} Bool), ⟨different, ?_⟩, PUnit.unit, rfl⟩
    intro z _ strict
    exact (strict.ne (maximal z strict.le).symm).elim

theorem complement_safe_iff (m : W) : Safe W ({m}ᶜ) ↔ m ∉ maxima W := by
  rw [safe_iff_cofinal]
  constructor
  · intro cofinal maximal
    obtain ⟨z, mz, outside⟩ := cofinal m
    exact outside (maximal z mz)
  · intro nonmax w
    by_cases same : w = m
    · subst w
      by_contra miss
      apply nonmax
      intro z mz
      by_contra distinct
      exact miss ⟨z, mz, distinct⟩
    · exact ⟨w, le_rfl, same⟩

private theorem maxima_mandatory {U : Set W} (safe : Safe W U) : maxima W ⊆ U := by
  intro m maximal
  obtain ⟨z, mz, hit⟩ := (safe_iff_cofinal U).mp safe m
  exact maximal z mz ▸ hit

/-- A least safe gate exists precisely when every world has a maximal future. -/
theorem least_safe_iff (U : Set W) :
    IsLeast {V : Set W | Safe W V} U ↔ U = maxima W ∧ Cofinal W (maxima W) := by
  constructor
  · intro least
    have same : U = maxima W := by
      apply Set.Subset.antisymm _ (maxima_mandatory least.1)
      intro m member
      by_contra nonmax
      exact least.2 ((complement_safe_iff m).mpr nonmax) member (Set.mem_singleton m)
    exact ⟨same, same ▸ (safe_iff_cofinal U).mp least.1⟩
  · rintro ⟨rfl, cofinal⟩
    exact ⟨(safe_iff_cofinal _).mpr cofinal, fun _ => maxima_mandatory⟩

theorem exists_least_iff : (∃ U : Set W, IsLeast {V : Set W | Safe W V} U) ↔ Cofinal W (maxima W) :=
  ⟨fun ⟨U, least⟩ => ((least_safe_iff U).mp least).2,
    fun cofinal => ⟨maxima W, (least_safe_iff _).mpr ⟨rfl, cofinal⟩⟩⟩

theorem nat_no_maxima : maxima Nat = ∅ := by
  apply Set.Subset.antisymm _ (Set.empty_subset _)
  intro m maximal
  exact (Nat.succ_ne_self m (maximal (m+1) (Nat.le_succ _))).elim

theorem nat_complement_safe (m : Nat) : Safe Nat ({m}ᶜ) := (complement_safe_iff m).mpr (nat_no_maxima ▸ id)

/-- Each omitted check is optional individually. No set is the least safe gate. -/
theorem nat_no_least : ¬ ∃ U : Set Nat, IsLeast {V : Set Nat | Safe Nat V} U := by
  intro existsLeast
  obtain ⟨_, _, hit⟩ := (exists_least_iff.mp existsLeast) 0
  rw [nat_no_maxima] at hit
  exact hit

/-- The candidate gate from fragile terminal disagreements is actually unsafe on Nat. -/
theorem nat_fragile_gate_empty_unsafe :
    delayedForcedGate (display Nat) (ReturnDisplay.negative (receipts Nat)) (demand Nat) = ∅ ∧ ¬Safe Nat ∅ := by
  refine ⟨delayedForcedGate_eq_maxima.trans nat_no_maxima, ?_⟩
  intro safe
  obtain ⟨_, _, hit⟩ := (safe_iff_cofinal ∅).mp safe 0
  exact hit

/-- Any one checkpoint can be removed even from a specified safe gate on Nat. -/
theorem nat_remove_one_safe {U : Set Nat} (safe : Safe Nat U) (m : Nat) : Safe Nat (U ∩ ({m} : Set Nat)ᶜ) := by
  apply (safe_iff_cofinal _).mpr
  intro w
  obtain ⟨z, later, hit⟩ := (safe_iff_cofinal U).mp safe (max w (m + 1))
  refine ⟨z, (le_max_left _ _).trans later, hit, ?_⟩
  exact (Nat.lt_of_succ_le ((le_max_right _ _).trans later)).ne.symm

theorem safe_iff_contains_top [OrderTop W] (U : Set W) : Safe W U ↔ ⊤ ∈ U := by
  rw [safe_iff_cofinal]
  constructor
  · intro cofinal
    obtain ⟨z, topz, hit⟩ := cofinal ⊤
    exact le_antisymm le_top topz ▸ hit
  · intro hit w
    exact ⟨⊤, le_top, hit⟩

theorem prefix_least (n : Nat) :
    IsLeast {U : Set (Fin (n+1)) | Safe (Fin (n+1)) U} {Fin.last n} := by
  refine ⟨(safe_iff_contains_top _).mpr (Set.mem_singleton _), ?_⟩
  intro U safe
  exact Set.singleton_subset_iff.mpr ((safe_iff_contains_top U).mp safe)

def AgreeThrough (n : Nat) (R S : Behavior (receipts Nat) ⊥) : Prop :=
  ∀ (world : Nat) (reach : ⊥ ⟶ world), world ≤ n → R.app reach = S.app reach

/-- The original unit tail and bottom activation stay fixed as the horizon grows. -/
theorem late_challenger_agrees (n : Nat) :
    AgreeThrough n (Behavior.pure ⟨false⟩) (bornAt (n + 1)) := by
  intro world reach cutoff
  apply Finset.ext
  intro value
  rw [Behavior.pure_app_mem, bornAt, mem_delayedPair]
  refine ⟨Or.inl, ?_⟩
  rintro (anchor | ⟨birthToWorld, _⟩)
  · exact anchor
  · exact False.elim (Nat.not_succ_le_self n ((leOfHom birthToWorld).trans cutoff))

/-- A sound verdict based only on a finite prefix cannot authorize even the pure
profile in this unrestricted future class. -/
theorem pure_prefix_cannot_authorize (n : Nat)
    (accepts : Behavior (receipts Nat) ⊥ → Prop)
    (prefixOnly : ∀ R S, AgreeThrough n R S → accepts R → accepts S)
    (sound : ∀ R, accepts R →
      DemandSafe (display Nat) (ReturnDisplay.negative (receipts Nat)) (demand Nat)
        (R := R) PUnit.unit) :
    ¬ accepts (Behavior.pure ⟨false⟩) := by
  intro accepted
  apply bornAt_unsafe (n + 1)
  exact sound _ (prefixOnly _ _ (late_challenger_agrees n) accepted)

end Minerva.Experiments.FutureEvidence.UnboundedDemandGate

/-- info: 'Minerva.Experiments.FutureEvidence.UnboundedDemandGate.receipts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.UnboundedDemandGate.receipts

/-- info: 'Minerva.Experiments.FutureEvidence.UnboundedDemandGate.display' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.UnboundedDemandGate.display

/-- info: 'Minerva.Experiments.FutureEvidence.UnboundedDemandGate.demand' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.UnboundedDemandGate.demand

/-- info: 'Minerva.Experiments.FutureEvidence.UnboundedDemandGate.Safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.UnboundedDemandGate.Safe

/-- info: 'Minerva.Experiments.FutureEvidence.UnboundedDemandGate.Cofinal' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.UnboundedDemandGate.Cofinal

/-- info: 'Minerva.Experiments.FutureEvidence.UnboundedDemandGate.bornAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.UnboundedDemandGate.bornAt

/-- info: 'Minerva.Experiments.FutureEvidence.UnboundedDemandGate.bornAt_thin_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.UnboundedDemandGate.bornAt_thin_iff

/-- info: 'Minerva.Experiments.FutureEvidence.UnboundedDemandGate.bornAt_unsafe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.UnboundedDemandGate.bornAt_unsafe

/-- info: 'Minerva.Experiments.FutureEvidence.UnboundedDemandGate.safe_iff_cofinal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.UnboundedDemandGate.safe_iff_cofinal

/-- info: 'Minerva.Experiments.FutureEvidence.UnboundedDemandGate.maxima' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.UnboundedDemandGate.maxima

/-- info: 'Minerva.Experiments.FutureEvidence.UnboundedDemandGate.delayedForcedGate_eq_maxima' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.UnboundedDemandGate.delayedForcedGate_eq_maxima

/-- info: 'Minerva.Experiments.FutureEvidence.UnboundedDemandGate.complement_safe_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.UnboundedDemandGate.complement_safe_iff

/-- info: 'Minerva.Experiments.FutureEvidence.UnboundedDemandGate.least_safe_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.UnboundedDemandGate.least_safe_iff

/-- info: 'Minerva.Experiments.FutureEvidence.UnboundedDemandGate.exists_least_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.UnboundedDemandGate.exists_least_iff

/-- info: 'Minerva.Experiments.FutureEvidence.UnboundedDemandGate.nat_no_maxima' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.UnboundedDemandGate.nat_no_maxima

/-- info: 'Minerva.Experiments.FutureEvidence.UnboundedDemandGate.nat_complement_safe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.UnboundedDemandGate.nat_complement_safe

/-- info: 'Minerva.Experiments.FutureEvidence.UnboundedDemandGate.nat_no_least' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.UnboundedDemandGate.nat_no_least

/-- info: 'Minerva.Experiments.FutureEvidence.UnboundedDemandGate.nat_fragile_gate_empty_unsafe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.UnboundedDemandGate.nat_fragile_gate_empty_unsafe

/-- info: 'Minerva.Experiments.FutureEvidence.UnboundedDemandGate.nat_remove_one_safe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.UnboundedDemandGate.nat_remove_one_safe

/-- info: 'Minerva.Experiments.FutureEvidence.UnboundedDemandGate.safe_iff_contains_top' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.UnboundedDemandGate.safe_iff_contains_top

/-- info: 'Minerva.Experiments.FutureEvidence.UnboundedDemandGate.prefix_least' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.UnboundedDemandGate.prefix_least

/-- info: 'Minerva.Experiments.FutureEvidence.UnboundedDemandGate.AgreeThrough' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.UnboundedDemandGate.AgreeThrough

/-- info: 'Minerva.Experiments.FutureEvidence.UnboundedDemandGate.late_challenger_agrees' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.UnboundedDemandGate.late_challenger_agrees

/-- info: 'Minerva.Experiments.FutureEvidence.UnboundedDemandGate.pure_prefix_cannot_authorize' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.UnboundedDemandGate.pure_prefix_cannot_authorize
