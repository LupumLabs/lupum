import Lupum.Order.FirstCrossing
import MinervaOrder.PetriHybrid

/-!
# First crossing as the greatest hybrid delay

`FlowsAbove H g θ` states that flow is permitted exactly while the guard reading
is above `θ`. The reading can depend on the marking. Under this law:

* The first crossing `τ` of `t ↦ g m (evolve m t x)`, with validity on `[0, τ]`,
  is the greatest admissible segment duration. No continuity or antitonicity is
  needed.
* No positive delay starts at a contact.
* A committed prefix `u ≤ τ` leaves the first crossing at `τ - u`.
* Conversely, a greatest duration is the first crossing when validity holds along
  the whole flow and the reading is continuous from the right at it.

The generic crossing laws are in `Lupum.Order.FirstCrossing`. The hybrid
carrier stays in the legacy `MinervaOrder.PetriHybrid` module.
-/

namespace Minerva.Integration.HybridFirstCrossing

open MinervaOrder.PetriNet MinervaOrder.PetriNet.Hybrid Lupum.Order
open scoped NNReal Topology

variable {P A X : Type*}

/-- Flow is permitted exactly while the reading is above the threshold. -/
def FlowsAbove (H : Model P A X) (g : (P → ℕ) → X → ℝ) (θ : ℝ) : Prop :=
  ∀ m x, H.canFlow m x ↔ θ < g m x

variable {H : Model P A X} {g : (P → ℕ) → X → ℝ} {θ : ℝ}

theorem segment_iff_above (flow : FlowsAbove H g θ) (m : P → ℕ) (d : ℝ≥0) (x : X) :
    H.Segment m d x (H.evolve m d x) ↔
      (∀ t ≤ d, H.valid m (H.evolve m t x)) ∧ ∀ t < d, θ < g m (H.evolve m t x) := by
  constructor
  · intro s
    exact ⟨s.valid, fun t lt => (flow m _).mp (s.canFlow t lt)⟩
  · rintro ⟨valid, above⟩
    exact ⟨rfl, valid, fun t lt => (flow m _).mpr (above t lt)⟩

/-- The first crossing is the greatest admissible delay. -/
theorem isGreatest_delay (flow : FlowsAbove H g θ) {m : P → ℕ} {x : X} {τ : ℝ≥0}
    (h : FirstCrossing (H.evolve m · x) (g m) θ τ)
    (valid : ∀ t ≤ τ, H.valid m (H.evolve m t x)) :
    IsGreatest {d | ∃ y, H.Segment m d x y} τ := by
  refine ⟨⟨_, (segment_iff_above flow m τ x).mpr ⟨valid, h.2⟩⟩, ?_⟩
  rintro d ⟨y, s⟩
  by_contra lt
  exact (not_lt.mpr h.1) ((flow m _).mp (s.canFlow τ (not_le.mp lt)))

/-- No positive delay starts at a contact. -/
theorem no_delay_at_contact (flow : FlowsAbove H g θ) (s : H.State)
    (contact : g s.val.1 s.val.2 ≤ θ) (d : PositiveDuration) (t : H.State) :
    ¬H.system.step s (.delay d) t := by
  rintro ⟨-, seg⟩
  have above := (flow _ _).mp (seg.canFlow 0 d.property)
  rw [H.evolve_zero] at above
  exact (not_lt.mpr contact) above

/-- A committed prefix leaves the remaining first crossing. -/
theorem firstCrossing_shift {m : P → ℕ} {x : X} {τ u : ℝ≥0}
    (h : FirstCrossing (H.evolve m · x) (g m) θ τ) (hu : u ≤ τ) :
    FirstCrossing (H.evolve m · (H.evolve m u x)) (g m) θ (τ - u) := by
  refine ⟨?_, fun t lt => ?_⟩
  · have := h.1
    simp only [← H.evolve_add, add_tsub_cancel_of_le hu]
    exact this
  · have := h.2 (u + t) (lt_tsub_iff_left.mp lt)
    simp only [← H.evolve_add]
    exact this

/-- After a committed prefix `u ≤ τ`, the greatest remaining delay is `τ - u`. -/
theorem isGreatest_delay_shift (flow : FlowsAbove H g θ) {m : P → ℕ} {x : X} {τ u : ℝ≥0}
    (h : FirstCrossing (H.evolve m · x) (g m) θ τ)
    (valid : ∀ t ≤ τ, H.valid m (H.evolve m t x)) (hu : u ≤ τ) :
    H.Segment m u x (H.evolve m u x) ∧
      IsGreatest {d | ∃ y, H.Segment m d (H.evolve m u x) y} (τ - u) := by
  have whole : H.Segment m (u + (τ - u)) x (H.evolve m τ x) := by
    rw [add_tsub_cancel_of_le hu]
    exact (segment_iff_above flow m τ x).mpr ⟨valid, h.2⟩
  obtain ⟨first, second⟩ := (H.segment_add_iff m u (τ - u) x _).mp whole
  refine ⟨first, isGreatest_delay flow (firstCrossing_shift h hu) fun t le => ?_⟩
  exact second.valid t le

/-- Converse under validity along the flow and right continuity of the reading. -/
theorem firstCrossing_of_isGreatest (flow : FlowsAbove H g θ) {m : P → ℕ} {x : X} {τ : ℝ≥0}
    (greatest : IsGreatest {d | ∃ y, H.Segment m d x y} τ)
    (valid : ∀ t, H.valid m (H.evolve m t x))
    (cont : ContinuousWithinAt (fun t => g m (H.evolve m t x)) (Set.Ioi τ) τ) :
    FirstCrossing (H.evolve m · x) (g m) θ τ := by
  obtain ⟨y, seg⟩ := greatest.1
  have before : ∀ t < τ, θ < g m (H.evolve m t x) := fun t lt => (flow m _).mp (seg.canFlow t lt)
  refine ⟨not_lt.mp fun above => ?_, before⟩
  have near : ∀ᶠ t in 𝓝[>] τ, θ < g m (H.evolve m t x) := cont.eventually (lt_mem_nhds above)
  obtain ⟨u, hu, sub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).mp near
  obtain ⟨d, hτd, hdu⟩ := exists_between (Set.mem_Ioi.mp hu)
  have longer : H.Segment m d x (H.evolve m d x) := by
    refine (segment_iff_above flow m d x).mpr ⟨fun t _ => valid t, fun t lt => ?_⟩
    rcases lt_trichotomy t τ with lt' | eq | gt
    · exact before t lt'
    · exact eq ▸ above
    · exact sub ⟨gt, lt.trans hdu⟩
  exact (not_le.mpr hτd) (greatest.2 ⟨_, longer⟩)

end Minerva.Integration.HybridFirstCrossing

/-- info: 'Minerva.Integration.HybridFirstCrossing.segment_iff_above' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.HybridFirstCrossing.segment_iff_above

/-- info: 'Minerva.Integration.HybridFirstCrossing.isGreatest_delay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.HybridFirstCrossing.isGreatest_delay

/-- info: 'Minerva.Integration.HybridFirstCrossing.no_delay_at_contact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.HybridFirstCrossing.no_delay_at_contact

/-- info: 'Minerva.Integration.HybridFirstCrossing.firstCrossing_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.HybridFirstCrossing.firstCrossing_shift

/-- info: 'Minerva.Integration.HybridFirstCrossing.isGreatest_delay_shift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.HybridFirstCrossing.isGreatest_delay_shift

/-- info: 'Minerva.Integration.HybridFirstCrossing.firstCrossing_of_isGreatest' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.HybridFirstCrossing.firstCrossing_of_isGreatest
