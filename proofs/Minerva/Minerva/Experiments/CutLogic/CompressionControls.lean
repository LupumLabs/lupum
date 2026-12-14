import Minerva.Experiments.CutLogic.FutureCompression
import Minerva.Experiments.CutLogic.EnabledCapacityExamples

/-! Finite controls for the uniqueness premise and for preservation of principal futures. -/

namespace Minerva.Experiments.CutLogic.CompressionControls

open MinervaOrder.FloorFamily MinervaOrder.ResidualReindexing
open EnabledCapacityExamples (JWorld)

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

namespace H3

/-- The five-event certificate uses events a, b, c, d, g in that order.
The initial events are a through d and g requires d or both a and c. -/
def family : Family (Fin 5) :=
  (Finset.univ : Finset (Fin 5)).powerset.filter fun X =>
    4 ∉ X ∨ 3 ∈ X ∨ ({0, 2} : Finset (Fin 5)) ⊆ X

abbrev Source := FeasiblePunctured family
abbrev Target := JWorld 2

private def mask (X : Finset (Fin 5)) : Fin 32 :=
  Fin.ofNat 32 ((if 0 ∈ X then 1 else 0) + (if 1 ∈ X then 2 else 0) +
    (if 2 ∈ X then 4 else 0) + (if 3 ∈ X then 8 else 0) + (if 4 ∈ X then 16 else 0))

private def index : Fin 32 → Fin 7 :=
  ![0, 2, 1, 4, 2, 2, 4, 4, 1, 6, 1, 6, 4, 6, 4, 6,
    0, 0, 0, 0, 0, 3, 0, 5, 1, 6, 3, 6, 4, 6, 5, 0]

/-- The certificate assigns labels in mask order. The source subtype excludes the completion. -/
def label (X : Source) : Target := ⟨index (mask X.val)⟩

def root : Source := ⟨∅, by decide⟩

theorem antimatroid : Antimatroid family ∧ Rooted family := by decide +kernel

theorem carrier_and_enabled :
    carrier family = Finset.univ ∧ enabled family root.val = {0, 1, 2, 3} := by
  decide +kernel

theorem root_fiber : ∀ X : Source, label X = (⟨0⟩ : Target) ↔ X = root := by
  decide +kernel

/-- Every proper feasible world has exactly the corresponding target principal future. -/
theorem principalFuture :
    ∀ X : Source, ∀ q : Target, (∃ Y : Source, X ≤ Y ∧ label Y = q) ↔ label X ≤ q := by
  decide +kernel

def projection : Source →o Target :=
  ⟨label, fun X Y h => (principalFuture X (label Y)).mp ⟨Y, h, rfl⟩⟩

/-- Each of the two first-layer points has exactly two unit lifts at the root. -/
theorem first_layer_units :
    ∀ X : Source, X.val.card = 1 →
      (label X = (⟨1⟩ : Target) ↔ X.val = {1} ∨ X.val = {3}) ∧
      (label X = (⟨2⟩ : Target) ↔ X.val = {0} ∨ X.val = {2}) := by
  decide +kernel

/-- The maximal empty representative has four enabled events and five carrier events.
The four feasible singleton cuts split into two lifts for each first-layer label. -/
theorem saturation_without_unique_unit :
    UpLift projection ∧ MaximalFiber projection root ∧ projection root = (⟨0⟩ : Target) ∧
      (enabled family root.val).card = 4 ∧ (carrier family).card = 5 ∧
      ∀ X : Source, X.val.card = 1 → ∃ Y : Source, Y.val.card = 1 ∧ Y ≠ X ∧ label Y = label X := by
  refine ⟨fun {X q} h => (principalFuture X q).mpr h, ?_, by decide, by decide, by decide, ?_⟩
  · intro Y _ hit
    have atRoot : projection root = (⟨0⟩ : Target) := by decide
    exact ((root_fiber Y).mp (hit.trans atRoot)).le
  · decide +kernel

end H3

namespace H2

/-- Principal ideals of the root, the first pair, and the maximal pair of H₂. -/
def frame : Family (Fin 5) :=
  {{0}, {0, 1}, {0, 2}, {0, 1, 2, 3}, {0, 1, 2, 4}}

abbrev Target := Feasible frame

def world (i : Fin 5) : Target :=
  (![⟨{0}, by decide⟩, ⟨{0, 1}, by decide⟩, ⟨{0, 2}, by decide⟩,
    ⟨{0, 1, 2, 3}, by decide⟩, ⟨{0, 1, 2, 4}, by decide⟩] : Fin 5 → Target) i


theorem peaks_iff (q : Target) : IsMax q ↔ q = world 3 ∨ q = world 4 := by
  have classified : ∀ q : Target, (q = world 3 ∨ q = world 4) ∨ ∃ r : Target, q < r := by
    decide +kernel
  have maximal : ∀ q r : Target, (q = world 3 ∨ q = world 4) → q ≤ r → r ≤ q := by
    decide +kernel
  constructor
  · intro last
    rcases classified q with top | ⟨r, strict⟩
    · exact top
    · exact False.elim (strict.not_ge (last strict.le))
  · exact fun peak _ h => maximal q _ peak h

theorem root_no_peak_cover {q : Target} (peak : IsMax q) : ¬ world 0 ⋖ q := by
  have between : ∀ q : Target, (q = world 3 ∨ q = world 4) →
      world 0 < world 1 ∧ world 1 < q := by decide +kernel
  intro cover
  obtain ⟨left, right⟩ := between q ((peaks_iff q).mp peak)
  exact cover.2 left right

/-- The three-event antimatroid where the hidden event g needs a or b. -/
abbrev Source := FeasiblePunctured A0

def root : Source := ⟨∅, by decide⟩

def label (X : Finset (Fin 3)) : Target :=
  world (if X = ∅ then 0 else if X = {0} then 1 else if X = {1} then 2 else
    if X = {0, 1} then 3 else 4)

theorem principalFuture :
    ∀ X : Source, ∀ q : Target,
      (∃ Y : Source, X ≤ Y ∧ label Y.val = q) ↔ label X.val ≤ q := by
  decide +kernel

def projection : Source →o Target :=
  ⟨fun X => label X.val, fun X Y h => (principalFuture X _).mp ⟨Y, h, rfl⟩⟩

theorem original_root :
    (∀ X : Source, projection X = world 0 ↔ X = root) ∧ enabled A0 root.val = {0, 1} := by
  decide +kernel

/-- Deletion keeps cuts contained in the visible carrier. Trace intersects every cut with it. -/
def visible : Finset (Fin 3) := {0, 1}

def deletion : Family (Fin 3) := A0.filter (· ⊆ visible)

def trace : Family (Fin 3) := A0.image (· ∩ visible)

theorem deletion_eq_trace :
    deletion = trace ∧ Antimatroid deletion ∧ carrier deletion = visible := by
  decide +kernel

abbrev Reduced := FeasiblePunctured deletion

def reducedRoot : Reduced := ⟨∅, by decide⟩

def retainedLabels : Reduced →o Target :=
  ⟨fun X => label X.val, by
    have h : ∀ X Y : Reduced, X ≤ Y → label X.val ≤ label Y.val := by decide +kernel
    exact h⟩

theorem deletion_root :
    (∀ X : Reduced, retainedLabels X = world 0 ↔ X = reducedRoot) ∧
      enabled deletion reducedRoot.val = enabled A0 root.val := by
  decide +kernel

/-- At each retained first-layer singleton, both required peak cover lifts are lost. -/
theorem deletion_loses_peak_covers :
    ∀ X : Reduced, X.val.card = 1 →
      ∀ z : Target, (z = world 3 ∨ z = world 4) →
        retainedLabels X ⋖ z ∧ ¬ ∃ Y : Reduced, X ≤ Y ∧ retainedLabels Y = z := by
  have lost : ∀ X : Reduced, X.val.card = 1 →
      ∀ z : Target, (z = world 3 ∨ z = world 4) →
        retainedLabels X < z ∧ ¬ ∃ Y : Reduced, X ≤ Y ∧ retainedLabels Y = z := by
    decide +kernel
  have noBetween : ∀ X : Reduced, X.val.card = 1 →
      ∀ z : Target, (z = world 3 ∨ z = world 4) →
        ∀ v : Target, retainedLabels X < v → ¬ v < z := by decide +kernel
  intro X unit z peak
  obtain ⟨below, missing⟩ := lost X unit z peak
  exact ⟨⟨below, fun v => noBetween X unit z peak v⟩, missing⟩

/-- The largest old feasible set whose trace is contained in the new cut. -/
def traceLift (I : Finset (Fin 3)) : Finset (Fin 3) :=
  carrier (A0.filter fun X => X ∩ visible ⊆ I)

theorem trace_lifts :
    traceLift ∅ = ∅ ∧ traceLift {0} = {0, 2} ∧ traceLift {1} = {1, 2} := by
  decide +kernel

def largestLiftLabels : Reduced →o Target :=
  ⟨fun I => label (traceLift I.val), by
    have h : ∀ I J : Reduced, I ≤ J → label (traceLift I.val) ≤ label (traceLift J.val) := by
      decide +kernel
    exact h⟩

theorem trace_root :
    ∀ I : Reduced, largestLiftLabels I = world 0 ↔ I = reducedRoot := by
  decide +kernel

/-- The positive nonpeak representatives are enlarged past their labels.
Both first-layer covers are lost in the largest-lift map from the reduced root. -/
theorem trace_loses_first_layer :
    ∀ q : Target, q = world 1 ∨ q = world 2 →
      largestLiftLabels reducedRoot ⋖ q ∧
        ¬ ∃ I : Reduced, reducedRoot ≤ I ∧ largestLiftLabels I = q := by
  have lost : ∀ q : Target, q = world 1 ∨ q = world 2 →
      largestLiftLabels reducedRoot < q ∧
        ¬ ∃ I : Reduced, reducedRoot ≤ I ∧ largestLiftLabels I = q := by decide +kernel
  have noBetween : ∀ q : Target, q = world 1 ∨ q = world 2 →
      ∀ v : Target, largestLiftLabels reducedRoot < v → ¬ v < q := by decide +kernel
  intro q first
  obtain ⟨below, missing⟩ := lost q first
  exact ⟨⟨below, fun v => noBetween q first v⟩, missing⟩

end H2


namespace HiddenChain

open FutureCompression

/-- A visible a or b starts the three hidden events, which can occur only in order. -/
def family : Family (Fin 5) :=
  (Finset.univ : Finset (Fin 5)).powerset.filter fun X =>
    X = ∅ ∨ (0 ∈ X ∨ 1 ∈ X) ∧ (3 ∈ X → 2 ∈ X) ∧ (4 ∈ X → 3 ∈ X)

abbrev Source := FeasiblePunctured family

def label (X : Source) : H2.Target :=
  H2.world (if X.val = ∅ then 0 else if 4 ∈ X.val then 4 else
    if ({0, 1} : Finset (Fin 5)) ⊆ X.val then 3 else if 0 ∈ X.val then 1 else 2)

def merge : Fin 5 → Fin 4 := ![0, 1, 2, 2, 3]

theorem source_antimatroid : Antimatroid family ∧ Rooted family := by decide +kernel

theorem source_principalFuture :
    ∀ X : Source, ∀ q : H2.Target, (∃ Y : Source, X ≤ Y ∧ label Y = q) ↔ label X ≤ q := by
  decide +kernel

def projection : Source →o H2.Target :=
  ⟨label, fun X Y h => (source_principalFuture X _).mp ⟨Y, h, rfl⟩⟩

private theorem maximal_nonpeak (X : Source) (last : MaximalFiber projection X)
    (nonpeak : ¬ IsMax (projection X)) :
    X.val = ∅ ∨ X.val = {0, 2, 3} ∨ X.val = {1, 2, 3} := by
  have checked : ∀ X : Source, (label X = H2.world 3 ∨ label X = H2.world 4) ∨
      (X.val = ∅ ∨ X.val = {0, 2, 3} ∨ X.val = {1, 2, 3}) ∨
      ∃ Y : Source, X < Y ∧ label Y = label X := by decide +kernel
  rcases checked X with peak | rootOrMiddle | ⟨Y, strict, same⟩
  · exact False.elim (nonpeak ((H2.peaks_iff (label X)).mpr peak))
  · exact rootOrMiddle
  · exact False.elim (strict.not_ge (last strict.le same))

private theorem saturates (X : Source) (last : MaximalFiber projection X)
    (nonpeak : ¬ IsMax (projection X)) : ClassSaturated merge family X.val := by
  have checked : ∀ X : Source, (X.val = ∅ ∨ X.val = {0, 2, 3} ∨ X.val = {1, 2, 3}) →
      ∀ a : Fin 5, a ∈ carrier family → merge a ∈ X.val.image merge → a ∈ X.val := by
    decide +kernel
  exact fun a => checked X (maximal_nonpeak X last nonpeak) a

private def sentinelEvent (X : Source) (q : H2.Target) : Fin 5 :=
  if q = H2.world 3 then 4 else if 0 ∈ X.val then 1 else 0

private theorem sentinels (X : Source) (q : H2.Target) (last : MaximalFiber projection X)
    (cover : projection X ⋖ q) (peak : IsMax q) :
    ∃ a ∈ endpointBlock projection X q, SingletonClass merge family a := by
  have checked : ∀ X : Source, ∀ q : H2.Target,
      (X.val = {0, 2, 3} ∨ X.val = {1, 2, 3}) → (q = H2.world 3 ∨ q = H2.world 4) →
      sentinelEvent X q ∈ carrier family ∧ sentinelEvent X q ∉ X.val ∧
      ∃ Y : Source, Y.val = (carrier family).erase (sentinelEvent X q) ∧ label Y = q := by
    decide +kernel
  have singleton : ∀ X : Source, ∀ q : H2.Target, ∀ b : Fin 5, b ∈ carrier family →
      merge b = merge (sentinelEvent X q) → b = sentinelEvent X q := by decide +kernel
  have middle := (maximal_nonpeak X last (fun h => cover.lt.not_ge (h cover.le))).resolve_left
    (fun empty => H2.root_no_peak_cover peak (by simpa [projection, label, empty] using cover))
  exact ⟨sentinelEvent X q, checked X q middle ((H2.peaks_iff q).mp peak), fun b => singleton X q b⟩

abbrev Reduced := FeasiblePunctured (eventImage merge family)

def induced : Reduced →o H2.Target := compressedMap merge source_antimatroid.1.2 projection

/-- The event map merges the first two hidden events, leaving four carrier events. -/
theorem genuinely_reduced :
    merge 2 = merge 3 ∧ (carrier family).card = 5 ∧
      (carrier (eventImage merge family)).card = 4 := by
  decide +kernel

/-- The largest-lift map preserves every principal future after the genuine merge. -/
theorem reduced_principalFuture (I : Reduced) (q : H2.Target) :
    (∃ J : Reduced, I ≤ J ∧ induced J = q) ↔ induced I ≤ q :=
  principalFuture_of_upLift
    (upLift_of_saturated_fibers_and_peak_sentinels source_antimatroid.1.2
      (fun {X q} h => (source_principalFuture X q).mpr h) saturates sentinels) I q

theorem reduced_root_and_enabled :
    (∀ I : Reduced, induced I = H2.world 0 ↔ I.val = ∅) ∧
      (enabled (eventImage merge family) ∅).card = 2 := by
  constructor
  · have source_root : ∀ X : Source, label X = H2.world 0 ↔ X.val = ∅ := by decide +kernel
    exact root_fiber_preserved source_antimatroid.1.2 projection source_root
  · have singleton : ∀ a : Fin 5, a ∈ enabled family ∅ →
        ∀ b : Fin 5, b ∈ carrier family → merge b = merge a → b = a := by decide +kernel
    rw [enabled_eventImage_empty_card source_antimatroid.1 source_antimatroid.2
      (fun a ha b => singleton a ha b)]
    decide +kernel

end HiddenChain


namespace MissingSentinel

open FutureCompression

/-- Initially a or b can occur. After a, c can occur and then d.
After b, d can occur and then c. -/
def family : Family (Fin 4) :=
  {∅, {0}, {1}, {0, 1}, {0, 2}, {1, 3}, {0, 1, 2}, {0, 1, 3},
    {0, 2, 3}, {1, 2, 3}, {0, 1, 2, 3}}

abbrev Source := FeasiblePunctured family

def label (X : Source) : H2.Target :=
  H2.world (if X.val = ∅ then 0 else if X.val ⊆ {0, 2} then 1 else
    if X.val ⊆ {1, 3} then 2 else if ({0, 1} : Finset (Fin 4)) ⊆ X.val then 3 else 4)

def merge : Fin 4 → Fin 3 := ![0, 1, 0, 2]

theorem source_antimatroid : Antimatroid family ∧ Rooted family := by decide +kernel

theorem source_principalFuture :
    ∀ X : Source, ∀ q : H2.Target, (∃ Y : Source, X ≤ Y ∧ label Y = q) ↔ label X ≤ q := by
  decide +kernel

def projection : Source →o H2.Target :=
  ⟨label, fun X Y h => (source_principalFuture X _).mp ⟨Y, h, rfl⟩⟩

theorem saturated_nonpeak (X : Source) (last : MaximalFiber projection X)
    (nonpeak : ¬ IsMax (projection X)) : ClassSaturated merge family X.val := by
  have checked : ∀ X : Source, (label X = H2.world 3 ∨ label X = H2.world 4) ∨
      (X.val = ∅ ∨ X.val = {0, 2} ∨ X.val = {1, 3}) ∨
      ∃ Y : Source, X < Y ∧ label Y = label X := by decide +kernel
  have saturated : ∀ X : Source, (X.val = ∅ ∨ X.val = {0, 2} ∨ X.val = {1, 3}) →
      ∀ a : Fin 4, a ∈ carrier family → merge a ∈ X.val.image merge → a ∈ X.val := by
    decide +kernel
  rcases checked X with peak | representatives | ⟨Y, strict, same⟩
  · exact False.elim (nonpeak ((H2.peaks_iff (label X)).mpr peak))
  · exact fun a => saturated X representatives a
  · exact False.elim (strict.not_ge (last strict.le same))

def oldBase : Source := ⟨{1, 3}, by decide⟩

/-- The only coatom in this peak block omits c, whose class also contains a. -/
theorem peak_has_no_singleton_omission :
    ∀ e ∈ endpointBlock projection oldBase (H2.world 3), ¬ SingletonClass merge family e := by
  have omitted : ∀ (e : Fin 4) (Y : Source), e ∈ carrier family → e ∉ oldBase.val →
      Y.val = (carrier family).erase e → label Y = H2.world 3 → e = 2 := by decide +kernel
  rintro e ⟨mem, absent, Y, erase, hit⟩
  have eq := omitted e Y mem absent erase hit
  subst e
  intro singleton
  have eq : (0 : Fin 4) = 2 := singleton (by decide) (by decide)
  exact (by decide : (0 : Fin 4) ≠ 2) eq

abbrev Reduced := FeasiblePunctured (eventImage merge family)

def induced : Reduced →o H2.Target := compressedMap merge source_antimatroid.1.2 projection

def newBase : Reduced := ⟨{1, 2}, by decide⟩

/-- The quotient retains the first-layer representative as a coatom. Both peak labels are
still represented elsewhere, but neither of its own peak obligations has a lift. -/
theorem loses_peak_at_saturated_cut :
    induced newBase = H2.world 2 ∧
      (∀ q : H2.Target, (q = H2.world 3 ∨ q = H2.world 4) → ∃ J : Reduced, induced J = q) ∧
      ∀ q : H2.Target, (q = H2.world 3 ∨ q = H2.world 4) →
        induced newBase < q ∧ ¬ ∃ J : Reduced, newBase ≤ J ∧ induced J = q := by
  refine ⟨by decide +kernel, ?_, ?_⟩ <;> decide +kernel

end MissingSentinel

end Minerva.Experiments.CutLogic.CompressionControls

/-- info: 'Minerva.Experiments.CutLogic.CompressionControls.H3.antimatroid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.CompressionControls.H3.antimatroid
/-- info: 'Minerva.Experiments.CutLogic.CompressionControls.H3.carrier_and_enabled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.CompressionControls.H3.carrier_and_enabled
/-- info: 'Minerva.Experiments.CutLogic.CompressionControls.H3.root_fiber' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.CompressionControls.H3.root_fiber
/-- info: 'Minerva.Experiments.CutLogic.CompressionControls.H3.principalFuture' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.CompressionControls.H3.principalFuture
/-- info: 'Minerva.Experiments.CutLogic.CompressionControls.H3.first_layer_units' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.CompressionControls.H3.first_layer_units
/-- info: 'Minerva.Experiments.CutLogic.CompressionControls.H3.saturation_without_unique_unit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.CompressionControls.H3.saturation_without_unique_unit
/-- info: 'Minerva.Experiments.CutLogic.CompressionControls.H2.principalFuture' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.CompressionControls.H2.principalFuture
/-- info: 'Minerva.Experiments.CutLogic.CompressionControls.H2.original_root' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.CompressionControls.H2.original_root
/-- info: 'Minerva.Experiments.CutLogic.CompressionControls.H2.deletion_eq_trace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.CompressionControls.H2.deletion_eq_trace
/-- info: 'Minerva.Experiments.CutLogic.CompressionControls.H2.deletion_root' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.CompressionControls.H2.deletion_root
/-- info: 'Minerva.Experiments.CutLogic.CompressionControls.H2.deletion_loses_peak_covers' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.CompressionControls.H2.deletion_loses_peak_covers
/-- info: 'Minerva.Experiments.CutLogic.CompressionControls.H2.trace_lifts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.CompressionControls.H2.trace_lifts
/-- info: 'Minerva.Experiments.CutLogic.CompressionControls.H2.trace_root' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.CompressionControls.H2.trace_root
/-- info: 'Minerva.Experiments.CutLogic.CompressionControls.H2.trace_loses_first_layer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.CompressionControls.H2.trace_loses_first_layer
/-- info: 'Minerva.Experiments.CutLogic.CompressionControls.HiddenChain.source_antimatroid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.CompressionControls.HiddenChain.source_antimatroid
/-- info: 'Minerva.Experiments.CutLogic.CompressionControls.HiddenChain.source_principalFuture' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.CompressionControls.HiddenChain.source_principalFuture
/-- info: 'Minerva.Experiments.CutLogic.CompressionControls.HiddenChain.genuinely_reduced' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.CompressionControls.HiddenChain.genuinely_reduced
/-- info: 'Minerva.Experiments.CutLogic.CompressionControls.HiddenChain.reduced_principalFuture' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.CompressionControls.HiddenChain.reduced_principalFuture
/-- info: 'Minerva.Experiments.CutLogic.CompressionControls.HiddenChain.reduced_root_and_enabled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.CompressionControls.HiddenChain.reduced_root_and_enabled
/-- info: 'Minerva.Experiments.CutLogic.CompressionControls.H2.peaks_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.CompressionControls.H2.peaks_iff
/-- info: 'Minerva.Experiments.CutLogic.CompressionControls.H2.root_no_peak_cover' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.CompressionControls.H2.root_no_peak_cover
/-- info: 'Minerva.Experiments.CutLogic.CompressionControls.MissingSentinel.source_antimatroid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.CompressionControls.MissingSentinel.source_antimatroid
/-- info: 'Minerva.Experiments.CutLogic.CompressionControls.MissingSentinel.source_principalFuture' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.CompressionControls.MissingSentinel.source_principalFuture
/-- info: 'Minerva.Experiments.CutLogic.CompressionControls.MissingSentinel.saturated_nonpeak' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.CompressionControls.MissingSentinel.saturated_nonpeak
/-- info: 'Minerva.Experiments.CutLogic.CompressionControls.MissingSentinel.peak_has_no_singleton_omission' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.CompressionControls.MissingSentinel.peak_has_no_singleton_omission
/-- info: 'Minerva.Experiments.CutLogic.CompressionControls.MissingSentinel.loses_peak_at_saturated_cut' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.CompressionControls.MissingSentinel.loses_peak_at_saturated_cut
