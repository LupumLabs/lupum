import Minerva.Experiments.FutureEvidence.SignedGateCoverage

/-!
# A delayed competitor that disappears between observations

The full rows at three worlds are `{false}`, `{false, true}` and `{()}`.
The use at zero is active for the true producer tail. Its competitor first
appears after demand has retired, then merges with the anchor at the exit.
-/

namespace Minerva.Experiments.FutureEvidence.SignedGateCoverageExamples

open CategoryTheory MinervaOrder.FutureEvidence
open ReceiptDemandGate (PureDemand Exposed DemandSafe)
open RetiredDemandGate (delayedPair mem_delayedPair)
open SignedGateCoverage

abbrev World := Fin 3

abbrev receipts : World ⥤ Type := ComposableArrows.mk₂ (↾id : Bool ⟶ Bool) (↾fun _ : Bool => ())

abbrev display := 𝟙 receipts
abbrev flags := (Functor.const World).obj Bool
abbrev tails := CategoryOfElements.π (diagram receipts) ⋙ flags
abbrev negative := Refinement.NegativeTail.constant (A := receipts) flags

def demand : PureDemand display tails := fun {w} _ flag => w = 0 ∧ flag = true

def birth : (0 : World) ⟶ 1 := homOfLE (by decide)
def exitStep : (1 : World) ⟶ 2 := homOfLE (by decide)

noncomputable def producer : Behavior receipts 0 := delayedPair birth false true

private theorem start_exact : producer.app (𝟙 0) = {false} := by
  apply Finset.ext
  intro b
  apply (mem_delayedPair (A := receipts) birth false true (𝟙 0) b).trans
  constructor
  · rintro (eq | ⟨h, _⟩)
    · exact Finset.mem_singleton.mpr eq
    · exact ((by decide : ¬ (1 : World) ≤ 0) (leOfHom h)).elim
  · intro member
    exact Or.inl (Finset.mem_singleton.mp member)

noncomputable def original : Exposure display negative demand (R := producer) true :=
  ⟨0, 𝟙 0, false, start_exact ▸ Finset.mem_singleton_self false, ⟨rfl, rfl⟩⟩

/-- The challenger belongs to the original producer, with a distinct receipt at its birth. -/
theorem birth_bad : original.BadPair birth true := by
  change true ∈ producer.app birth ∧ true ≠ false
  exact ⟨(mem_delayedPair (A := receipts) birth false true birth true).mpr (Or.inr ⟨𝟙 1, rfl⟩),
    Ne.symm Bool.false_ne_true⟩

/-- At the competitor's birth the original display is still supported, although retesting demand there fails. -/
theorem activation_retires :
    Exposed display negative demand (R := producer) true original.fromRoot original.value original.supported ∧
    ∃ hx : display.app 1 (receipts.map birth false) ∈ producer.app birth,
      ¬ Exposed display negative demand (R := producer) true birth (receipts.map birth false) hx := by
  refine ⟨original.active, producer.transport original.fromRoot birth original.supported, ?_⟩
  exact fun active => (by decide : (1 : World) ≠ 0) active.1

private theorem exit_exact (f : (0 : World) ⟶ 2) : producer.app f = {()} := by
  apply Finset.ext
  intro b
  apply (mem_delayedPair (A := receipts) birth false true f b).trans
  exact ⟨fun _ => Finset.mem_singleton.mpr (Subsingleton.elim (α := Unit) b ()),
    fun _ => Or.inl (Subsingleton.elim (α := Unit) _ _)⟩

/-- A thin exit can hide the entire distinction window of an earlier supported competitor. -/
theorem skipped_collision :
    original.ExactRow (𝟙 0) ∧ original.BadPair birth true ∧ original.ExactRow (birth ≫ exitStep) ∧
    ¬ original.InWindow birth true exitStep ∧ ¬ original.Reflects birth exitStep ∧
    ¬ DemandSafe display negative demand (R := producer) true := by
  refine ⟨start_exact, birth_bad, exit_exact _, fun apart => apart rfl, ?_, ?_⟩
  · intro reflects
    exact birth_bad.2 (reflects true birth_bad.1 rfl)
  · exact not_demandSafe_iff_exists_badPair.mpr ⟨original, 1, birth, true, birth_bad⟩

/-- Changing only the signed tail changes frame safety for the very same row diagram. -/
theorem safety_depends_on_original_tail :
    DemandSafe display negative demand (R := producer) false ∧ ¬ DemandSafe display negative demand (R := producer) true := by
  refine ⟨?_, not_demandSafe_iff_exists_badPair.mpr ⟨original, 1, birth, true, birth_bad⟩⟩
  intro _ _ _ _ active
  exact (Bool.false_ne_true active.2).elim

/-- The observation sites are chosen before checking. The use is recorded at zero and a check
for that exposure occurs at each subsequently selected site. -/
noncomputable def trace (sites : Set ℕ) : Trace display negative demand (R := producer) true where
  cuts := {n | n ∈ sites ∧ n < 3}
  world := ⟨fun i => ⟨i.val, i.property.2⟩, fun _ _ h => h⟩
  rooted _ := Fin.zero_le _
  uses i := if i.val = 0 then {original} else ∅
  use_world := by
    intro i e member
    split_ifs at member with zero
    · obtain rfl := Finset.mem_singleton.mp member
      exact Fin.ext zero.symm
    · exact (Finset.notMem_empty _ member).elim
  checked i e := i.val ≠ 0 ∧ e = original

noncomputable abbrev sampled := trace ({0, 2} : Set ℕ)
noncomputable abbrev allCuts := trace Set.univ

private theorem sampled_endpoints (j : sampled.cuts) : sampled.world j = 0 ∨ sampled.world j = 2 := by
  have sites : j.val = 0 ∨ j.val = 2 := j.property.1
  exact sites.imp (fun eq => Fin.ext eq) (fun eq => Fin.ext eq)

private theorem exit_thin {w : World} (f : (0 : World) ⟶ w) (atExit : w = 2) : (producer.app f).card ≤ 1 := by
  subst w
  exact (exit_exact f) ▸ le_of_eq (Finset.card_singleton ())

/-- The same check does reflect equality for the supported row at zero. It does not require
injective transport on the two Boolean receipts. -/
theorem reflected_start :
    original.Reflects (𝟙 0) (birth ≫ exitStep) ∧ original.ExactRow (𝟙 0) := by
  have reflects : original.Reflects (𝟙 0) (birth ≫ exitStep) := by
    intro b member _
    exact Finset.mem_singleton.mp (start_exact ▸ member)
  exact ⟨reflects, original.row_eq_singleton_of_reflects (𝟙 0) (birth ≫ exitStep) reflects (exit_thin _ rfl)⟩

private theorem sampled_success (e : Exposure display negative demand (R := producer) true) :
    sampled.ChecksSucceedFor e := by
  intro t checked
  rcases sampled_endpoints t with early | late
  · exact (checked.1 (congrArg Fin.val early)).elim
  · exact exit_thin _ late

private theorem endpoint_exact {w : World} (g : original.world ⟶ w) (endpoint : w = 0 ∨ w = 2) :
    original.ExactRow g := by
  rcases endpoint with rfl | rfl
  · exact start_exact
  · exact exit_exact _

private theorem sampled_path_safe : sampled.PathSafeFor (fun i e => e ∈ sampled.uses i) := by
  intro i e used atWorld j later
  change e ∈ (if i.val = 0 then {original} else ∅ : Finset _) at used
  split_ifs at used with start
  · obtain rfl := Finset.mem_singleton.mp used
    exact endpoint_exact _ (sampled_endpoints j)
  · exact (Finset.notMem_empty _ used).elim

/-- Both sampled endpoints occur and the actual exit check succeeds. Every bounded observation
on this path passes, although its check misses the middle pair and the whole frame is unsafe. -/
theorem passing_prefixes_miss_window :
    (∃ i t : sampled.cuts, original ∈ sampled.uses i ∧ i ≤ t ∧ sampled.checked t original) ∧
    (∀ e, sampled.ChecksSucceedFor e) ∧ (∀ n, sampled.PrefixSafe n) ∧
    ¬ sampled.ChecksWindow original birth true ∧ ¬ DemandSafe display negative demand (R := producer) true := by
  refine ⟨?_, sampled_success, sampled.actualUseSafe_iff_all_prefixes.mp sampled_path_safe, ?_,
    safety_depends_on_original_tail.2⟩
  · let i : sampled.cuts := ⟨0, Or.inl rfl, by decide⟩
    let t : sampled.cuts := ⟨2, Or.inr rfl, by decide⟩
    exact ⟨i, t, Finset.mem_singleton_self _, by decide, by decide, rfl⟩
  · intro covered
    obtain ⟨t, checked, wide⟩ := sampled.exists_failedCheck_of_checksWindow birth_bad covered
    exact (not_lt_of_ge (sampled_success original t checked)) wide

/-- Including the middle cut on the same signed producer yields a failing full-row check. -/
theorem retained_use_detected :
    allCuts.ChecksWindow original birth true ∧
    ∃ t : allCuts.cuts, allCuts.checked t original ∧ 1 < (producer.app (homOfLE (allCuts.rooted t))).card := by
  have covered : allCuts.ChecksWindow original birth true := by
    let i : allCuts.cuts := ⟨0, Set.mem_univ _, by decide⟩
    let t : allCuts.cuts := ⟨1, Set.mem_univ _, by decide⟩
    exact ⟨i, t, Finset.mem_singleton_self _, by decide, ⟨by decide, rfl⟩, 𝟙 1, Ne.symm Bool.false_ne_true⟩
  exact ⟨covered, allCuts.exists_failedCheck_of_checksWindow birth_bad covered⟩

private theorem only_original (e : Exposure display negative demand (R := producer) true) : e = original := by
  obtain ⟨w, f, x, member, active⟩ := e
  obtain rfl : w = 0 := active.1
  have same : x = false := Finset.mem_singleton.mp (start_exact ▸ member)
  subst x
  rfl

/-- Every original exposure and every possible witness world appear in the full three-cut prefix. -/
theorem allCuts_represent (e : Exposure display negative demand (R := producer) true) (w : World) :
    allCuts.RepresentsThrough 2 e w := by
  obtain rfl := only_original e
  let i : allCuts.cuts := ⟨0, Set.mem_univ _, by decide⟩
  let j : allCuts.cuts := ⟨w.val, Set.mem_univ _, w.isLt⟩
  exact ⟨i, j, Finset.mem_singleton_self _, Nat.zero_le _, Nat.le_of_lt_succ w.isLt, Fin.ext rfl⟩

/-- The full compatible prefix decides this frame. The shorter endpoint-only observations pass. -/
theorem full_prefix_iff_frame :
    allCuts.PrefixSafe 2 ↔ DemandSafe display negative demand (R := producer) true := by
  have complete := demandSafe_iff_all_finite_observations (fun _ : Unit => allCuts) (fun _ => 2)
    Set.univ (fun e w _ _ _ => ⟨(), Set.mem_univ _, allCuts_represent e w⟩)
  exact ⟨fun safe => complete.mpr (fun _ _ => safe), fun safe => complete.mp safe () (Set.mem_univ _)⟩

end Minerva.Experiments.FutureEvidence.SignedGateCoverageExamples

/-- info: 'Minerva.Experiments.FutureEvidence.SignedGateCoverageExamples.World' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.SignedGateCoverageExamples.World

/-- info: 'Minerva.Experiments.FutureEvidence.SignedGateCoverageExamples.receipts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.SignedGateCoverageExamples.receipts

/-- info: 'Minerva.Experiments.FutureEvidence.SignedGateCoverageExamples.display' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.SignedGateCoverageExamples.display

/-- info: 'Minerva.Experiments.FutureEvidence.SignedGateCoverageExamples.flags' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.SignedGateCoverageExamples.flags

/-- info: 'Minerva.Experiments.FutureEvidence.SignedGateCoverageExamples.tails' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.SignedGateCoverageExamples.tails

/-- info: 'Minerva.Experiments.FutureEvidence.SignedGateCoverageExamples.negative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.SignedGateCoverageExamples.negative

/-- info: 'Minerva.Experiments.FutureEvidence.SignedGateCoverageExamples.demand' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.SignedGateCoverageExamples.demand

/-- info: 'Minerva.Experiments.FutureEvidence.SignedGateCoverageExamples.birth' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.SignedGateCoverageExamples.birth

/-- info: 'Minerva.Experiments.FutureEvidence.SignedGateCoverageExamples.exitStep' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.SignedGateCoverageExamples.exitStep

/-- info: 'Minerva.Experiments.FutureEvidence.SignedGateCoverageExamples.producer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.SignedGateCoverageExamples.producer

/-- info: 'Minerva.Experiments.FutureEvidence.SignedGateCoverageExamples.original' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.SignedGateCoverageExamples.original

/-- info: 'Minerva.Experiments.FutureEvidence.SignedGateCoverageExamples.birth_bad' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.SignedGateCoverageExamples.birth_bad

/-- info: 'Minerva.Experiments.FutureEvidence.SignedGateCoverageExamples.activation_retires' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.SignedGateCoverageExamples.activation_retires

/-- info: 'Minerva.Experiments.FutureEvidence.SignedGateCoverageExamples.skipped_collision' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.SignedGateCoverageExamples.skipped_collision

/-- info: 'Minerva.Experiments.FutureEvidence.SignedGateCoverageExamples.safety_depends_on_original_tail' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.SignedGateCoverageExamples.safety_depends_on_original_tail

/-- info: 'Minerva.Experiments.FutureEvidence.SignedGateCoverageExamples.trace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.SignedGateCoverageExamples.trace

/-- info: 'Minerva.Experiments.FutureEvidence.SignedGateCoverageExamples.sampled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.SignedGateCoverageExamples.sampled

/-- info: 'Minerva.Experiments.FutureEvidence.SignedGateCoverageExamples.allCuts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.SignedGateCoverageExamples.allCuts

/-- info: 'Minerva.Experiments.FutureEvidence.SignedGateCoverageExamples.reflected_start' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.SignedGateCoverageExamples.reflected_start

/-- info: 'Minerva.Experiments.FutureEvidence.SignedGateCoverageExamples.passing_prefixes_miss_window' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.SignedGateCoverageExamples.passing_prefixes_miss_window

/-- info: 'Minerva.Experiments.FutureEvidence.SignedGateCoverageExamples.retained_use_detected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.SignedGateCoverageExamples.retained_use_detected

/-- info: 'Minerva.Experiments.FutureEvidence.SignedGateCoverageExamples.allCuts_represent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.SignedGateCoverageExamples.allCuts_represent

/-- info: 'Minerva.Experiments.FutureEvidence.SignedGateCoverageExamples.full_prefix_iff_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.SignedGateCoverageExamples.full_prefix_iff_frame
