/- Construction and materialization compose without replacing either generated source root. -/
import EpochBasis.ArenaBuilder
import EpochBasis.ConsignmentSupport

open Aeneas Aeneas.Std Result ControlFlow Error WP
open minerva

namespace EpochBasis.ConstructedConsignment

abbrev Fragments := alloc.vec.Vec SlotBuffers.Fragment
abbrev Map := SlotFold.Map
abbrev Parts := SlotFold.Parts

/-- The composition owns the input vector and borrows the constructed thread for materialization. -/
def construct (frags : Fragments) (map : Map) : Result Parts := do
  let thread ← metis.rhapsody.thread.arena.thread_construction_extraction_root frags
  metis.rhapsody.refound.consignment.consignment_parts_extraction_root thread map

/-- Constructor bounds discharge traversal while retaining every materialization outcome. -/
theorem exact (frags : Fragments) (map : Map)
    (capacity : ArenaBuilder.nodeBudget frags.val.length ≤ Std.U32.max)
    (widths : ∀ frag ∈ frags.val, frag.len.val ≤ 64)
    (slotsFit : ArenaRefresh.leafSlots frags.val ≤ Std.Usize.max)
    (visibleFit : ArenaRefresh.leafVisible frags.val ≤ Std.Usize.max) :
    construct frags map =
      (do
        let (skeleton, visible) ← SlotFold.materialize map SlotFold.initialState
          (frags.val.flatMap SlotBuffers.fragmentSlots)
        ok ({ skeleton, visible } : Parts)) := by
  obtain ⟨thread, built, trace⟩ := WP.spec_imp_exists
    (ArenaBuilder.construct_trace frags capacity widths slotsFit visibleFit)
  simp only [construct, built, bind_tc_ok]
  exact SlotFold.root_exact thread map _ trace

/-- The finite source schedule determines both exact parts and station-tagged visible support. -/
def Subject (frags : Fragments) (map : Map) (parts : Parts) : Prop :=
  Station.WholeCanonical parts.visible ∧
    SlotFold.materialize map SlotFold.initialState (frags.val.flatMap SlotBuffers.fragmentSlots) =
      ok (parts.skeleton, parts.visible) ∧
    ∀ tagged, tagged ∈ (Station.denoteWhole parts.visible).dots ↔
      ConsignmentSupport.VisibleImage map (frags.val.flatMap SlotBuffers.fragmentSlots) tagged

/-- Queried station bounds make the composed source roots total with exact semantic support. -/
theorem construct_spec (frags : Fragments) (map : Map)
    (capacity : ArenaBuilder.nodeBudget frags.val.length ≤ Std.U32.max)
    (widths : ∀ frag ∈ frags.val, frag.len.val ≤ 64)
    (slotsFit : ArenaRefresh.leafSlots frags.val ≤ Std.Usize.max)
    (visibleFit : ArenaRefresh.leafVisible frags.val ≤ Std.Usize.max)
    (bounded : ∀ slot ∈ frags.val.flatMap SlotBuffers.fragmentSlots,
      (Refound.live map slot.1).val ≤ (Refound.ceiling map slot.1).val) :
    construct frags map ⦃ Subject frags map ⦄ := by
  obtain ⟨thread, built, trace⟩ := WP.spec_imp_exists
    (ArenaBuilder.construct_trace frags capacity widths slotsFit visibleFit)
  simp only [construct, built, bind_tc_ok]
  exact ConsignmentSupport.root_spec thread map _ trace bounded

/-- The actual contains operation observes the same source image support and retains its owned set. -/
theorem contains_spec (frags : Fragments) (map : Map) (query : SlotFold.Dot)
    (capacity : ArenaBuilder.nodeBudget frags.val.length ≤ Std.U32.max)
    (widths : ∀ frag ∈ frags.val, frag.len.val ≤ 64)
    (slotsFit : ArenaRefresh.leafSlots frags.val ≤ Std.Usize.max)
    (visibleFit : ArenaRefresh.leafVisible frags.val ≤ Std.Usize.max)
    (bounded : ∀ slot ∈ frags.val.flatMap SlotBuffers.fragmentSlots,
      (Refound.live map slot.1).val ≤ (Refound.ceiling map slot.1).val) :
    (do
      let parts ← construct frags map
      metis.dot_set.dot_set_contains_extraction_root parts.visible query)
      ⦃ result => ∃ parts, construct frags map = ok parts ∧ Subject frags map parts ∧
        result.1 = parts.visible ∧
        (result.2 = true ↔ ConsignmentSupport.VisibleImage map
          (frags.val.flatMap SlotBuffers.fragmentSlots) (Station.taggedDot query)) ⦄ := by
  obtain ⟨parts, built, subject⟩ := WP.spec_imp_exists
    (construct_spec frags map capacity widths slotsFit visibleFit bounded)
  rw [built, bind_tc_ok, Station.dot_set_contains_exact parts.visible subject.1 query]
  refine ⟨parts, rfl, subject, rfl, ?_⟩
  simpa using subject.2.2 (Station.taggedDot query)

/-- Reordered source schedules have equal visible denotations; skeleton order is retained separately. -/
theorem Subject.visible_permutation {left right : Fragments} {map : Map} {before after : Parts}
    (leftSubject : Subject left map before) (rightSubject : Subject right map after)
    (same : (left.val.flatMap SlotBuffers.fragmentSlots).Perm (right.val.flatMap SlotBuffers.fragmentSlots)) :
    Station.denoteWhole before.visible = Station.denoteWhole after.visible := by
  have equal : (Station.denoteWhole before.visible).dots = (Station.denoteWhole after.visible).dots := by
    ext tagged
    rw [leftSubject.2.2, rightSubject.2.2]
    exact ConsignmentSupport.VisibleImage.permutation map same tagged
  exact congrArg pure.FrameSupport.mk equal

abbrev Certified (frags : Fragments) (map : Map) := { parts : Parts // Subject frags map parts }

noncomputable def certify (frags : Fragments) (map : Map)
    (capacity : ArenaBuilder.nodeBudget frags.val.length ≤ Std.U32.max)
    (widths : ∀ frag ∈ frags.val, frag.len.val ≤ 64)
    (slotsFit : ArenaRefresh.leafSlots frags.val ≤ Std.Usize.max)
    (visibleFit : ArenaRefresh.leafVisible frags.val ≤ Std.Usize.max)
    (bounded : ∀ slot ∈ frags.val.flatMap SlotBuffers.fragmentSlots,
      (Refound.live map slot.1).val ≤ (Refound.ceiling map slot.1).val) :
    Result (Certified frags map) :=
  match returned : construct frags map with
  | ok parts => ok ⟨parts, by
      have subject := construct_spec frags map capacity widths slotsFit visibleFit bounded
      rw [returned] at subject
      exact subject⟩
  | fail error => fail error
  | div => div

/-- Erasing the certificate preserves the exact composed result, including every failure branch. -/
theorem certify_erases (frags : Fragments) (map : Map)
    (capacity : ArenaBuilder.nodeBudget frags.val.length ≤ Std.U32.max)
    (widths : ∀ frag ∈ frags.val, frag.len.val ≤ 64)
    (slotsFit : ArenaRefresh.leafSlots frags.val ≤ Std.Usize.max)
    (visibleFit : ArenaRefresh.leafVisible frags.val ≤ Std.Usize.max)
    (bounded : ∀ slot ∈ frags.val.flatMap SlotBuffers.fragmentSlots,
      (Refound.live map slot.1).val ≤ (Refound.ceiling map slot.1).val) :
    (do let parts ← certify frags map capacity widths slotsFit visibleFit bounded
        ok parts.val) = construct frags map := by
  unfold certify
  split <;> simp_all

end EpochBasis.ConstructedConsignment

/-- info: 'EpochBasis.ConstructedConsignment.exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.ConstructedConsignment.exact

/-- info: 'EpochBasis.ConstructedConsignment.construct_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.ConstructedConsignment.construct_spec

/-- info: 'EpochBasis.ConstructedConsignment.contains_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.ConstructedConsignment.contains_spec

/-- info: 'EpochBasis.ConstructedConsignment.Subject.visible_permutation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.ConstructedConsignment.Subject.visible_permutation

/-- info: 'EpochBasis.ConstructedConsignment.certify_erases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.ConstructedConsignment.certify_erases
