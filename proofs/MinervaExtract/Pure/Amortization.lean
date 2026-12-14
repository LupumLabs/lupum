import MinervaOrder.Amortization
import Pure.Grades

/-!
Semantic prefix-advance accounting over canonical rows and station-tagged frames.

The frame ledger is station-indexed. Each coordinate projects to the shared
finite-support ledger, so no global frame floor or scalarized station identity
enters the model. Work remains semantic prefix advance, not runtime cost.
-/
open MinervaExtract

namespace MinervaExtract.RowGrade

open CanonicalRows

/-- Prefix advance when two canonical-row denotations merge. -/
def mergeAdvance {ceiling : Nat} (left right : Row ceiling) : Nat :=
  MinervaOrder.Amortization.advance left.dots right.dots

/-- Canonical row exceptions fund prefix advance, surviving exceptions, and overlap. -/
theorem merge_cert {ceiling : Nat} (left right : Row ceiling)
    (leftCanonical : left.Canonical) (rightCanonical : right.Canonical) :
    mergeAdvance left right +
          MinervaOrder.FiniteSupport.excess (left.dots ∪ right.dots) +
          MinervaOrder.FiniteSupport.excess (left.dots ∩ right.dots) =
      (ofRow left).exceptions + (ofRow right).exceptions := by
  rw [ofRow_exceptions_eq_support leftCanonical,
    ofRow_exceptions_eq_support rightCanonical]
  exact MinervaOrder.Amortization.merge_cert left.dots right.dots

end MinervaExtract.RowGrade

namespace pure.FrameSupport

namespace Ledger

abbrev LocalStep := MinervaOrder.Amortization.Step

/-- A whole-frame semantic step. -/
inductive Step : Type
  | merge (incoming : FrameSupport)
  | erase (dot : Nat × Nat)

namespace Step

/-- Apply a whole-frame step to its station-tagged denotation. -/
def apply : Step → FrameSupport → FrameSupport
  | .merge incoming, support => FrameSupport.merge support incoming
  | .erase dot, support => FrameSupport.erase support dot

/-- Project a whole-frame step to one station's finite-support step. -/
def atStation : Step → Nat → LocalStep
  | .merge incoming, station => .merge (incoming.atStation station)
  | .erase dot, station =>
      if dot.1 = station then .remove dot.2 else .merge ∅

/-- Step application commutes with projection to a station. -/
@[simp]
theorem apply_atStation (step : Step) (support : FrameSupport) (station : Nat) :
    (step.apply support).atStation station =
      (step.atStation station).apply (support.atStation station) := by
  cases step with
  | merge incoming =>
      simp [apply, atStation, MinervaOrder.Amortization.Step.apply]
  | erase dot =>
      by_cases selected : dot.1 = station
      · simp [apply, atStation, selected,
          MinervaOrder.Amortization.Step.apply]
      · simp [apply, atStation, selected,
          MinervaOrder.Amortization.Step.apply]

/-- Semantic prefix advance at one station. -/
def workAt (step : Step) (station : Nat) (support : FrameSupport) : Nat :=
  (step.atStation station).work (support.atStation station)

/-- Presented exception traffic or removal funding at one station. -/
def chargeAt (step : Step) (station : Nat) (support : FrameSupport) : Nat :=
  (step.atStation station).charge (support.atStation station)

/-- Redundant exception traffic released at one station. -/
def releaseAt (step : Step) (station : Nat) (support : FrameSupport) : Nat :=
  (step.atStation station).release (support.atStation station)

/-- Every whole-frame step satisfies the exact ledger independently at each station. -/
theorem certAt (step : Step) (support : FrameSupport) (station : Nat) :
    step.workAt station support +
          (step.apply support).excessAt station +
          step.releaseAt station support =
      support.excessAt station + step.chargeAt station support := by
  rw [excessAt, apply_atStation]
  exact MinervaOrder.Amortization.step_cert
    (step.atStation station) (support.atStation station)

end Step

open MinervaOrder.Amortization

/-- A frame trace conserves exception potential independently at every station. -/
theorem session_ledger_at (steps : List Step) (support : FrameSupport)
    (station : Nat) :
    spend Step.apply (fun step => step.workAt station) steps support +
          (final Step.apply steps support).excessAt station +
          spend Step.apply (fun step => step.releaseAt station) steps support =
      support.excessAt station +
        spend Step.apply (fun step => step.chargeAt station) steps support :=
  conservation Step.apply (fun state => state.excessAt station)
    (fun step => step.workAt station)
    (fun step => step.chargeAt station)
    (fun step => step.releaseAt station)
    (fun step state => step.certAt state station) steps support

/-- Station-local semantic advance is bounded by initial and charged exceptions. -/
theorem session_work_at_le (steps : List Step) (support : FrameSupport)
    (station : Nat) :
    spend Step.apply (fun step => step.workAt station) steps support ≤
      support.excessAt station +
        spend Step.apply (fun step => step.chargeAt station) steps support := by
  have balanced := session_ledger_at steps support station
  omega

/-- Station-local redundant traffic is bounded by initial and charged exceptions. -/
theorem session_release_at_le (steps : List Step) (support : FrameSupport)
    (station : Nat) :
    spend Step.apply (fun step => step.releaseAt station) steps support ≤
      support.excessAt station +
        spend Step.apply (fun step => step.chargeAt station) steps support := by
  have balanced := session_ledger_at steps support station
  omega

/-- Station-local final potential is bounded by initial and charged exceptions. -/
theorem session_potential_at_le (steps : List Step) (support : FrameSupport)
    (station : Nat) :
    (final Step.apply steps support).excessAt station ≤
      support.excessAt station +
        spend Step.apply (fun step => step.chargeAt station) steps support := by
  have balanced := session_ledger_at steps support station
  omega

/-- Merge-only charge is exactly the incoming exception stream at one station. -/
theorem spend_charge_merges_at (incoming : List FrameSupport)
    (support : FrameSupport) (station : Nat) :
    spend Step.apply (fun step => step.chargeAt station)
        (incoming.map Step.merge) support =
      (incoming.map fun frame => frame.excessAt station).sum := by
  induction incoming generalizing support with
  | nil => rfl
  | cons frame rest ih =>
      simp only [List.map_cons, spend, List.sum_cons, Step.chargeAt,
        Step.atStation, MinervaOrder.Amortization.Step.charge, Step.apply]
      rw [ih]
      rfl

/-- Merge-only frame accounting is the set-level identity at every station. -/
theorem merge_session_at (incoming : List FrameSupport)
    (support : FrameSupport) (station : Nat) :
    spend Step.apply (fun step => step.workAt station)
          (incoming.map Step.merge) support +
        (final Step.apply (incoming.map Step.merge) support).excessAt station +
        spend Step.apply (fun step => step.releaseAt station)
          (incoming.map Step.merge) support =
      support.excessAt station +
        (incoming.map fun frame => frame.excessAt station).sum := by
  rw [← spend_charge_merges_at incoming support station]
  exact session_ledger_at (incoming.map Step.merge) support station

end Ledger

end pure.FrameSupport

/-! ## Axiom footprint -/

/-- info: 'MinervaExtract.RowGrade.merge_cert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms MinervaExtract.RowGrade.merge_cert

/-- info: 'pure.FrameSupport.Ledger.Step.apply_atStation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pure.FrameSupport.Ledger.Step.apply_atStation

/-- info: 'pure.FrameSupport.Ledger.Step.certAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pure.FrameSupport.Ledger.Step.certAt

/-- info: 'pure.FrameSupport.Ledger.session_ledger_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pure.FrameSupport.Ledger.session_ledger_at

/-- info: 'pure.FrameSupport.Ledger.session_work_at_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pure.FrameSupport.Ledger.session_work_at_le

/-- info: 'pure.FrameSupport.Ledger.session_release_at_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pure.FrameSupport.Ledger.session_release_at_le

/-- info: 'pure.FrameSupport.Ledger.session_potential_at_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pure.FrameSupport.Ledger.session_potential_at_le

/-- info: 'pure.FrameSupport.Ledger.spend_charge_merges_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pure.FrameSupport.Ledger.spend_charge_merges_at

/-- info: 'pure.FrameSupport.Ledger.merge_session_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pure.FrameSupport.Ledger.merge_session_at
