import Minerva.Experiments.RunKoszul.HelperCreditFront
import Minerva.Experiments.RunKoszul.OrderedStageCredit

/-! A source prefix certified by the helper scan is the stage theorem's same-index witness. -/

namespace Minerva.Experiments.RunKoszul.OrderedStageCredit

open Minerva.Experiments.RunKoszul.HelperCreditFront (profile finish)

private theorem single_load (charge : Charge) : (finish [charge]).load = charge := by
  rcases charge with ⟨x, y⟩
  simp [finish, HelperCreditFront.Point.advance, HelperCreditFront.Point.origin, HelperCreditFront.plus]

private theorem single_peak (charge : Charge) : (finish [charge]).peak = maxCharge 0 charge := by
  rcases charge with ⟨x, y⟩
  simp [finish, HelperCreditFront.Point.advance, HelperCreditFront.Point.origin,
    HelperCreditFront.plus, HelperCreditFront.peakJoin, maxCharge]

theorem finish_load_eq_sum (helper : List Charge) : (finish helper).load = helper.sum := by
  induction helper with
  | nil => rfl
  | cons charge tail ih =>
    have appended := HelperCreditFront.finish_append [charge] tail
    change finish (charge :: tail) = _ at appended
    rw [appended]
    change HelperCreditFront.plus (finish [charge]).load (finish tail).load = charge + tail.sum
    rw [single_load, ih]
    rfl

private theorem peak_collapse (first credit : Int) (nonneg : 0 ≤ credit) :
    max (max 0 first) (first + credit) = max 0 (first + credit) := by
  rw [max_assoc, max_eq_right (show first ≤ first + credit by omega)]

theorem finish_peak_eq_prefixPeak (helper : List Charge) : (finish helper).peak = prefixPeak helper := by
  induction helper with
  | nil => rfl
  | cons charge tail ih =>
    have appended := HelperCreditFront.finish_append [charge] tail
    change finish (charge :: tail) = _ at appended
    rw [appended, prefixPeak]
    change HelperCreditFront.peakJoin (finish [charge]).peak
      (HelperCreditFront.plus (finish [charge]).load (finish tail).peak) = _
    rw [single_peak, single_load, ih]
    have low : (0 : Charge) ≤ prefixPeak tail :=
      (prefixPeak_le_iff.mp le_rfl) [] List.nil_prefix
    exact Prod.ext (peak_collapse _ _ (Prod.le_def.mp low).1) (peak_collapse _ _ (Prod.le_def.mp low).2)

private theorem witness_bounds {cap : Charge} {helper : List Charge} {stage : Stage} {tail : List Stage}
    {index : Nat} :
    (finish (helper.take index)).Below ⟨cap - stagePeak (stage :: tail), cap - (stage.a + stage.b)⟩ ↔
      prefixPeak (helper.take index) + stagePeak (stage :: tail) ≤ cap ∧
        (helper.take index).sum + (stage.a + stage.b) ≤ cap := by
  change ((finish (helper.take index)).peak ≤ cap - stagePeak (stage :: tail) ∧
    (finish (helper.take index)).load ≤ cap - (stage.a + stage.b)) ↔ _
  rw [finish_peak_eq_prefixPeak, finish_load_eq_sum, le_sub_iff_add_le, le_sub_iff_add_le]

theorem stageWitness_iff_profile (cap : Charge) (helper : List Charge) (stage : Stage) (tail : List Stage) :
    StageWitness cap helper stage tail ↔
      HelperCreditFront.Witness helper (cap - stagePeak (stage :: tail)) (cap - (stage.a + stage.b)) := by
  rw [← HelperCreditFront.index_witness_iff]
  constructor
  · rintro ⟨index, inside, inequalities⟩
    exact ⟨index, (HelperCreditFront.checkIndex_iff _ _ _ _).mpr
      ⟨finish (helper.take index), HelperCreditFront.profile_prefix _ inside, witness_bounds.mpr inequalities⟩⟩
  · rintro ⟨index, checked⟩
    obtain ⟨point, found, below⟩ := (HelperCreditFront.checkIndex_iff _ _ _ _).mp checked
    obtain ⟨bound, _⟩ := List.getElem?_eq_some_iff.mp found
    rw [HelperCreditFront.profile_length] at bound
    have inside : index ≤ helper.length := by omega
    have same := Option.some.inj ((HelperCreditFront.profile_prefix helper inside).symm.trans found)
    exact ⟨index, inside, witness_bounds.mp (by rwa [same])⟩

theorem stageWitness_iff_scan (cap : Charge) (helper : List Charge) (stage : Stage) (tail : List Stage) :
    StageWitness cap helper stage tail ↔
      HelperCreditFront.checkWitness helper (cap - stagePeak (stage :: tail)) (cap - (stage.a + stage.b)) = true :=
  (stageWitness_iff_profile cap helper stage tail).trans (HelperCreditFront.checkWitness_iff _ _ _).symm

/-- At each differing stage, a successful scan of the actual helper is necessary and sufficient. -/
theorem connected_iff_scans (stages : List Stage) (helper : List Charge) (cap : Charge)
    (source target : Nat → Bool) :
    Connected stages helper cap (endpoint stages helper source) (endpoint stages helper target) ↔
      stagePeak stages ≤ cap ∧ (finish helper).peak ≤ cap ∧
        ∀ earlier stage later, earlier ++ stage :: later = stages →
          source earlier.length ≠ target earlier.length →
          HelperCreditFront.checkWitness helper (cap - stagePeak (stage :: later))
            (cap - (stage.a + stage.b)) = true := by
  simp only [connected_iff_stageWitnesses, finish_peak_eq_prefixPeak, StagesCredited, stageWitness_iff_scan]

/-- info: 'Minerva.Experiments.RunKoszul.OrderedStageCredit.finish_load_eq_sum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms finish_load_eq_sum

/-- info: 'Minerva.Experiments.RunKoszul.OrderedStageCredit.finish_peak_eq_prefixPeak' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms finish_peak_eq_prefixPeak

/-- info: 'Minerva.Experiments.RunKoszul.OrderedStageCredit.stageWitness_iff_profile' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms stageWitness_iff_profile

/-- info: 'Minerva.Experiments.RunKoszul.OrderedStageCredit.stageWitness_iff_scan' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms stageWitness_iff_scan

/--
info: 'Minerva.Experiments.RunKoszul.OrderedStageCredit.connected_iff_scans' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms connected_iff_scans

end Minerva.Experiments.RunKoszul.OrderedStageCredit
