/- Visible support retains exactly the successful images of visible source slots. -/
import EpochBasis.SlotFold

open Aeneas Aeneas.Std Result ControlFlow Error WP
open minerva

namespace EpochBasis.ConsignmentSupport

abbrev Slot := SlotFold.Slot
abbrev Map := SlotFold.Map

/-- Source multiplicity is retained by the witness; the observed support is a set. -/
def VisibleImage (map : Map) (entries : List Slot) (tagged : Nat × Nat) : Prop :=
  ∃ slot ∈ entries, slot.2 = true ∧ ∃ image,
    Refound.Image map slot.1 (some image) ∧
      tagged = Station.taggedDot image

/-- Reordering source slots preserves image support, independently of placement order. -/
theorem VisibleImage.permutation (map : Map) {before after : List Slot}
    (same : before.Perm after) (tagged : Nat × Nat) :
    VisibleImage map before tagged ↔ VisibleImage map after tagged := by
  simp only [VisibleImage, same.mem_iff]

private theorem visible_cons (map : Map) (slot : Slot) (rest : List Slot) (tagged : Nat × Nat) :
    VisibleImage map (slot :: rest) tagged ↔
      VisibleImage map [slot] tagged ∨ VisibleImage map rest tagged := by
  simp only [VisibleImage, List.mem_cons]
  aesop

private theorem singleton_support (map : Map) (slot : Slot) :
    ∃ support : Finset (Nat × Nat),
      (∀ tagged, tagged ∈ support ↔ VisibleImage map [slot] tagged) ∧
      support.card ≤ [slot].countP Prod.snd := by
  classical
  by_cases shown : slot.2 = true
  · by_cases found : ∃ image, Refound.Image map slot.1 (some image)
    · obtain ⟨image, admitted⟩ := found
      refine ⟨{Station.taggedDot image}, ?_, by simp [shown]⟩
      intro tagged
      simp only [Finset.mem_singleton, VisibleImage, List.mem_singleton]
      constructor
      · intro same
        exact ⟨slot, rfl, shown, image, admitted, same⟩
      · rintro ⟨source, rfl, _, other, otherImage, rfl⟩
        have same := Result.ok.inj (otherImage.returns.symm.trans admitted.returns)
        exact congrArg Station.taggedDot (Option.some.inj same)
    · refine ⟨∅, ?_, by simp⟩
      intro tagged
      simp only [Finset.notMem_empty, false_iff, VisibleImage, List.mem_singleton]
      rintro ⟨source, rfl, _, image, admitted, _⟩
      exact found ⟨image, admitted⟩
  · refine ⟨∅, ?_, by simp⟩
    intro tagged
    simp [VisibleImage, shown]

/-- Every visible occurrence contributes at most one image, including repeated identities. -/
theorem finite_support (map : Map) (entries : List Slot) :
    ∃ support : Finset (Nat × Nat),
      (∀ tagged, tagged ∈ support ↔ VisibleImage map entries tagged) ∧
      support.card ≤ entries.countP Prod.snd := by
  induction entries with
  | nil => exact ⟨∅, by simp [VisibleImage], by simp⟩
  | cons slot rest ih =>
      obtain ⟨first, head, headBound⟩ := singleton_support map slot
      obtain ⟨later, tail, tailBound⟩ := ih
      refine ⟨first ∪ later, ?_, ?_⟩
      · intro tagged
        rw [Finset.mem_union, head, tail, visible_cons map slot rest tagged]
      · have bound := (Finset.card_union_le first later).trans
          (Nat.add_le_add headBound tailBound)
        simpa [List.countP_cons, Nat.add_comm] using bound

/-- Exact support bounds any finite denotation without an image-existence or injectivity premise. -/
theorem card_le (map : Map) (entries : List Slot) (visible : Finset (Nat × Nat))
    (exact : ∀ tagged, tagged ∈ visible ↔ VisibleImage map entries tagged) :
    visible.card ≤ entries.countP Prod.snd := by
  obtain ⟨support, meaning, bound⟩ := finite_support map entries
  have same : visible = support := Finset.ext (fun tagged => (exact tagged).trans (meaning tagged).symm)
  simpa only [same] using bound

/-- Hidden slots never add visible support, even when they update placement or skeleton state. -/
theorem advance_spec (map : Map) (state : SlotFold.State) (slot : Slot)
    (canonical : Station.WholeCanonical state.2.1)
    (bounded : (Refound.live map slot.1).val ≤ (Refound.ceiling map slot.1).val) :
    SlotFold.advance map state slot ⦃ next => Station.WholeCanonical next.2.1 ∧
      ∀ tagged, tagged ∈ (Station.denoteWhole next.2.1).dots ↔
        tagged ∈ (Station.denoteWhole state.2.1).dots ∨ VisibleImage map [slot] tagged ⦄ := by
  obtain ⟨image, translated, _⟩ := WP.spec_imp_exists (Refound.translate_spec map slot.1 bounded)
  have images (candidate : SlotFold.Dot) : Refound.Image map slot.1 (some candidate) ↔ image = some candidate := by
    rw [← Refound.translate_iff map slot.1 bounded, translated]
    simp only [Result.ok.injEq]
  have carried := Materialization.carry_exact state.2.2 map slot.1 slot.2
  unfold metis.rhapsody.refound.consignment.consignment_cursor_extraction_root at carried
  rw [translated, bind_tc_ok] at carried
  rw [SlotFold.advance, carried, bind_tc_ok]
  cases image with
  | none =>
      simp only [Materialization.transition]
      exact ⟨canonical, by simp [VisibleImage, images]⟩
  | some dot =>
      rcases slot with ⟨old, visible⟩
      cases visible with
      | false =>
          by_cases omitted : (Refound.ceiling map old).val < old.counter.val.val
          all_goals simp [Materialization.transition, omitted, Refound.insert_exact, VisibleImage, canonical]
      | true =>
          simp only [Materialization.transition, Bool.not_true, Bool.false_and,
            Bool.false_eq_true, ↓reduceIte, Refound.insert_exact, bind_tc_ok]
          obtain ⟨result, inserted, valid, meaning⟩ := WP.spec_imp_exists
            (Station.dot_set_insert_method_spec state.2.1 dot canonical)
          dsimp! only
          rw [inserted, bind_tc_ok]
          exact ⟨valid, by simp [meaning, VisibleImage, images, or_comm]⟩

/-- The complete fold adds exactly the visible image support to its initial accumulator. -/
theorem materialize_spec (map : Map) (state : SlotFold.State) (entries : List Slot)
    (canonical : Station.WholeCanonical state.2.1)
    (bounded : ∀ slot ∈ entries, (Refound.live map slot.1).val ≤ (Refound.ceiling map slot.1).val) :
    SlotFold.materialize map state entries ⦃ result => Station.WholeCanonical result.2 ∧
      ∀ tagged, tagged ∈ (Station.denoteWhole result.2).dots ↔
        tagged ∈ (Station.denoteWhole state.2.1).dots ∨ VisibleImage map entries tagged ⦄ := by
  induction entries generalizing state with
  | nil => exact ⟨canonical, by simp [VisibleImage]⟩
  | cons slot rest ih =>
      obtain ⟨next, advanced, valid, head⟩ := WP.spec_imp_exists
        (advance_spec map state slot canonical (bounded slot (by simp)))
      obtain ⟨result, materialized, canonicalResult, tail⟩ := WP.spec_imp_exists
        (ih next valid (fun entry present => bounded entry (by simp [present])))
      simp only [SlotFold.materialize, advanced, bind_tc_ok, materialized]
      refine ⟨canonicalResult, ?_⟩
      intro tagged
      rw [tail, head, visible_cons map slot rest]
      exact or_assoc

/-- Materialization adds at most one visible identity per visible source occurrence. -/
theorem materialize_card_spec (map : Map) (state : SlotFold.State) (entries : List Slot)
    (canonical : Station.WholeCanonical state.2.1)
    (bounded : ∀ slot ∈ entries, (Refound.live map slot.1).val ≤ (Refound.ceiling map slot.1).val) :
    SlotFold.materialize map state entries ⦃ result =>
      (Station.denoteWhole result.2).dots.card ≤
        (Station.denoteWhole state.2.1).dots.card + entries.countP Prod.snd ⦄ := by
  apply WP.spec_mono (materialize_spec map state entries canonical bounded)
  rintro result ⟨_, meaning⟩
  obtain ⟨support, images, bound⟩ := finite_support map entries
  have exact : (Station.denoteWhole result.2).dots =
      (Station.denoteWhole state.2.1).dots ∪ support := by
    apply Finset.ext
    intro tagged
    rw [Finset.mem_union, images, meaning]
  rw [exact]
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add_left bound _)

/-- The source root returns precisely the translated visible identities in its finite trace. -/
theorem root_spec (thread : SlotFold.Thread) (map : Map) (entries : List Slot)
    (trace : SlotFold.Trace (SlotFold.initialSlots thread) entries)
    (bounded : ∀ slot ∈ entries, (Refound.live map slot.1).val ≤ (Refound.ceiling map slot.1).val) :
    metis.rhapsody.refound.consignment.consignment_parts_extraction_root thread map
      ⦃ parts => Station.WholeCanonical parts.visible ∧
        SlotFold.materialize map SlotFold.initialState entries = ok (parts.skeleton, parts.visible) ∧
        ∀ tagged, tagged ∈ (Station.denoteWhole parts.visible).dots ↔ VisibleImage map entries tagged ⦄ := by
  obtain ⟨result, materialized, canonical, meaning⟩ := WP.spec_imp_exists
    (materialize_spec map SlotFold.initialState entries
      (by simp [SlotFold.initialState, Station.WholeCanonical, Station.RowsOrdered]) bounded)
  rcases result with ⟨skeleton, visible⟩
  rw [SlotFold.root_exact thread map entries trace, materialized, bind_tc_ok]
  refine ⟨canonical, rfl, ?_⟩
  simpa [SlotFold.initialState, Station.denoteWhole, Station.denoteRows, pure.FrameSupport.empty] using meaning

end EpochBasis.ConsignmentSupport

/-- info: 'EpochBasis.ConsignmentSupport.VisibleImage.permutation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.ConsignmentSupport.VisibleImage.permutation

/-- info: 'EpochBasis.ConsignmentSupport.advance_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.ConsignmentSupport.advance_spec

/-- info: 'EpochBasis.ConsignmentSupport.materialize_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.ConsignmentSupport.materialize_spec

/-- info: 'EpochBasis.ConsignmentSupport.root_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.ConsignmentSupport.root_spec

/-- info: 'EpochBasis.ConsignmentSupport.finite_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.ConsignmentSupport.finite_support

/-- info: 'EpochBasis.ConsignmentSupport.card_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.ConsignmentSupport.card_le

/-- info: 'EpochBasis.ConsignmentSupport.materialize_card_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.ConsignmentSupport.materialize_card_spec
