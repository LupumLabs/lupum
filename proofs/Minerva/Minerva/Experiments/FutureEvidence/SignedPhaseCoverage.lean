import Minerva.Experiments.FutureEvidence.DemandPhaseProgress
import Minerva.Experiments.FutureEvidence.SignedGateCoverage

/-!
Phase progress serves one original signed use and one potential competitor.
The phase clock names represented cuts. Checked coverage compares the
original pair at a recorded cut where its two receipts still differ.
-/

namespace Minerva.Experiments.FutureEvidence.SignedPhaseCoverage

open CategoryTheory
open MinervaOrder.FutureEvidence
open MinervaOrder.FutureEvidence.Refinement (NegativeTail)
open ReceiptDemandGate (PureDemand DemandSafe)
open SignedGateCoverage (Exposure Trace)
open DemandPhaseProgress (BoundedProgress Preserves Progress eventually_checked eventually_checked_within)

universe u v

variable {W : Type u} [PartialOrder W] {A X : W ⥤ Type u}
variable {Θ : (diagram A).Elements ⥤ Type u} {c : W} {R : Behavior A c}
variable {π : X ⟶ A} {N : NegativeTail Θ} {D : PureDemand π Θ} {δ : Θ.obj ⟨c, R⟩}
variable {w : W}

def comparesAt (r : Trace π N D δ) (e : Exposure π N D δ) (g : e.world ⟶ w)
    (b : A.obj w) (cut : r.cuts) : Prop :=
  r.checked cut e ∧ ∃ k : w ⟶ r.world cut, e.InWindow g b k

/-- The original use and its retained comparison debt on a particular execution. -/
structure ComparisonTrace (r : Trace π N D δ) (e : Exposure π N D δ)
    (g : e.world ⟶ w) (b : A.obj w) where
  ticks : Nat →o r.cuts
  entry : Nat
  used : e ∈ r.uses (ticks entry)
  pending : Nat → Prop
  initial : pending entry
  preserves : Preserves e (fun _ => pending)
    (fun _ tick => comparesAt r e g b (ticks tick))

/-- The comparison has a well-founded progress proof along the represented execution. -/
structure PhaseComparison (Rank : Type v) (r : Trace π N D δ) (e : Exposure π N D δ)
    (g : e.world ⟶ w) (b : A.obj w) extends ComparisonTrace r e g b where
  rank : Nat → Rank
  smaller : Rank → Rank → Prop
  wellFounded : WellFounded smaller
  progress : Progress e (fun _ => pending)
    (fun _ tick => comparesAt r e g b (ticks tick)) rank smaller

/-- Each decrease of the natural rank or serving comparison has a common tick bound. -/
structure BoundedPhaseComparison (r : Trace π N D δ) (e : Exposure π N D δ)
    (g : e.world ⟶ w) (b : A.obj w) extends ComparisonTrace r e g b where
  rank : Nat → Nat
  delay : Nat
  progress : BoundedProgress e (fun _ => pending)
    (fun _ tick => comparesAt r e g b (ticks tick)) rank delay

namespace BoundedPhaseComparison

variable {r : Trace π N D δ} {e : Exposure π N D δ} {g : e.world ⟶ w} {b : A.obj w}
variable (phase : BoundedPhaseComparison r e g b)

/-- The initial rank bounds the decreases, and the final comparison contributes one wait. -/
def deadlineTick : Nat := phase.entry + (phase.rank phase.entry + 1) * phase.delay

/-- The same clock gives both a service deadline and a cutoff in represented cuts. -/
theorem checksWindowWithin :
    ∃ tick, phase.entry ≤ tick ∧ tick ≤ phase.deadlineTick ∧
      phase.ticks phase.entry ≤ phase.ticks tick ∧ phase.ticks tick ≤ phase.ticks phase.deadlineTick ∧
      comparesAt r e g b (phase.ticks tick) := by
  obtain ⟨tick, after, within, compared⟩ :=
    eventually_checked_within phase.preserves phase.progress phase.initial
  exact ⟨tick, after, within, phase.ticks.monotone after, phase.ticks.monotone within, compared⟩

/-- A comparison that serves the original bad pair detects a wide row by the cutoff. -/
theorem failedCheckWithin (bad : e.BadPair g b) :
    ∃ tick, phase.entry ≤ tick ∧ tick ≤ phase.deadlineTick ∧
      phase.ticks phase.entry ≤ phase.ticks tick ∧ phase.ticks tick ≤ phase.ticks phase.deadlineTick ∧
      r.checked (phase.ticks tick) e ∧ 1 < (R.app (homOfLE (r.rooted (phase.ticks tick)))).card := by
  obtain ⟨tick, after, within, afterUse, beforeCutoff, checked, k, survives⟩ := phase.checksWindowWithin
  exact ⟨tick, after, within, afterUse, beforeCutoff, checked, e.wide_of_inWindow bad.1 k survives⟩

end BoundedPhaseComparison

theorem PhaseComparison.checksWindow {Rank : Type v} {r : Trace π N D δ}
    {e : Exposure π N D δ} {g : e.world ⟶ w} {b : A.obj w}
    (phase : PhaseComparison Rank r e g b) : r.ChecksWindow e g b := by
  obtain ⟨tick, later, compared⟩ :=
    eventually_checked phase.preserves phase.progress phase.wellFounded phase.initial
  exact ⟨phase.ticks phase.entry, phase.ticks tick, phase.used, phase.ticks.monotone later,
    compared.1, compared.2⟩

/-- Progress alone yields a detecting check if this original pair is bad. -/
theorem PhaseComparison.failedCheck {Rank : Type v} {r : Trace π N D δ}
    {e : Exposure π N D δ} {g : e.world ⟶ w} {b : A.obj w}
    (phase : PhaseComparison Rank r e g b) (bad : e.BadPair g b) :
    ∃ t : r.cuts, r.checked t e ∧ 1 < (R.app (homOfLE (r.rooted t))).card :=
  r.exists_failedCheck_of_checksWindow bad phase.checksWindow

/-- Relate inherited progress on admitted continuations to exact frame safety.
The phase comparison reaches a relevant check. Success of the checks is
an independent premise on the declared family. -/
theorem demandSafe_of_phase_comparisons {Rank Run : Type v}
    (observe : Run → Trace π N D δ) (admitted : Exposure π N D δ → Run → Prop)
    (phases : ∀ (e : Exposure π N D δ) (w : W) (g : e.world ⟶ w) (b : A.obj w),
      e.BadPair g b → ∃ r : Run, admitted e r ∧ Nonempty (PhaseComparison Rank (observe r) e g b))
    (succeeds : ∀ e r, admitted e r → (observe r).ChecksSucceedFor e) : DemandSafe π N D δ := by
  apply SignedGateCoverage.demandSafe_of_checked_coverage observe admitted _ succeeds
  intro e w g b bad
  obtain ⟨r, allowed, ⟨phase⟩⟩ := phases e w g b bad
  exact ⟨r, allowed, phase.checksWindow⟩

end Minerva.Experiments.FutureEvidence.SignedPhaseCoverage

/-- info: 'Minerva.Experiments.FutureEvidence.SignedPhaseCoverage.comparesAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.SignedPhaseCoverage.comparesAt

/-- info: 'Minerva.Experiments.FutureEvidence.SignedPhaseCoverage.ComparisonTrace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.SignedPhaseCoverage.ComparisonTrace

/-- info: 'Minerva.Experiments.FutureEvidence.SignedPhaseCoverage.PhaseComparison' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.SignedPhaseCoverage.PhaseComparison

/-- info: 'Minerva.Experiments.FutureEvidence.SignedPhaseCoverage.BoundedPhaseComparison' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.SignedPhaseCoverage.BoundedPhaseComparison

/-- info: 'Minerva.Experiments.FutureEvidence.SignedPhaseCoverage.BoundedPhaseComparison.deadlineTick' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.SignedPhaseCoverage.BoundedPhaseComparison.deadlineTick

/-- info: 'Minerva.Experiments.FutureEvidence.SignedPhaseCoverage.BoundedPhaseComparison.checksWindowWithin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.SignedPhaseCoverage.BoundedPhaseComparison.checksWindowWithin

/-- info: 'Minerva.Experiments.FutureEvidence.SignedPhaseCoverage.BoundedPhaseComparison.failedCheckWithin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.SignedPhaseCoverage.BoundedPhaseComparison.failedCheckWithin

/-- info: 'Minerva.Experiments.FutureEvidence.SignedPhaseCoverage.PhaseComparison.checksWindow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.SignedPhaseCoverage.PhaseComparison.checksWindow

/-- info: 'Minerva.Experiments.FutureEvidence.SignedPhaseCoverage.PhaseComparison.failedCheck' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.SignedPhaseCoverage.PhaseComparison.failedCheck

/-- info: 'Minerva.Experiments.FutureEvidence.SignedPhaseCoverage.demandSafe_of_phase_comparisons' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.SignedPhaseCoverage.demandSafe_of_phase_comparisons
