/- Source-produced fragments and decoded-map bounds discharge materialization premises. -/
import EpochBasis.FragmentConstruction
import EpochBasis.RefoundDecode
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Setoid.Basic

open Aeneas Aeneas.Std Result ControlFlow Error WP
open minerva

namespace EpochBasis.SourceConsignment

abbrev Slots := FragmentConstruction.Slots
abbrev Map := SlotFold.Map
abbrev Parts := SlotFold.Parts

/-- Materialize the thread returned by the actual owned-slot constructor. -/
def construct (slots : Slots) (map : Map) : Result Parts := do
  let thread ← metis.rhapsody.thread.arena.thread_from_slots_extraction_root slots
  metis.rhapsody.refound.consignment.consignment_parts_extraction_root thread map

/-- Composition retains both generated computations and their effect ordering. -/
theorem construct_eq (slots : Slots) (map : Map) :
    construct slots map = (do
      let frags ← metis.rhapsody.thread.arena.fragment_construction_extraction_root slots
      ConstructedConsignment.construct frags map) := by
  simp only [construct, FragmentConstruction.thread_source_eq,
    ConstructedConsignment.construct, bind_assoc_eq]

/-- The original input determines both exact parts and station-tagged visible support. -/
def Subject (slots : Slots) (map : Map) (parts : Parts) : Prop :=
  Station.WholeCanonical parts.visible ∧
    SlotFold.materialize map SlotFold.initialState slots.val = ok (parts.skeleton, parts.visible) ∧
    ∀ tagged, tagged ∈ (Station.denoteWhole parts.visible).dots ↔
      ConsignmentSupport.VisibleImage map slots.val tagged

/-- Duplicate or omitted images can reduce output cardinality, never increase it. -/
theorem Subject.visible_card_le {slots : Slots} {map : Map} {parts : Parts}
    (subject : Subject slots map parts) :
    (Station.denoteWhole parts.visible).dots.card ≤ slots.val.countP Prod.snd :=
  ConsignmentSupport.card_le map slots.val _ subject.2.2

/-- The input-indexed subject recovers the actual producer and its materialization witness. -/
theorem Subject.produced {slots : Slots} {map : Map} {parts : Parts}
    (subject : Subject slots map parts) :
    ∃ frags : FragmentConstruction.Certified slots,
      metis.rhapsody.thread.arena.fragment_construction_extraction_root slots = ok frags.val ∧
      ConstructedConsignment.Subject frags.val map parts := by
  obtain ⟨frags, certified, _⟩ := WP.spec_imp_exists (FragmentConstruction.certify_spec slots)
  refine ⟨frags, (FragmentConstruction.certify_success slots frags).mp certified, ?_⟩
  simpa only [Subject, ConstructedConsignment.Subject, frags.sequence] using subject

/-- Sequence preservation identifies the complete materialization result, including refusal. -/
theorem exact (slots : Slots) (map : Map)
    (capacity : ArenaBuilder.nodeBudget slots.val.length ≤ Std.U32.max) :
    construct slots map = (do
      let (skeleton, visible) ← SlotFold.materialize map SlotFold.initialState slots.val
      ok ({ skeleton, visible } : Parts)) := by
  obtain ⟨thread, built, _, _, _, trace⟩ := WP.spec_imp_exists
    (FragmentConstruction.thread_trace slots capacity)
  simp only [construct, built, bind_tc_ok]
  exact SlotFold.root_exact thread map slots.val trace

/-- Source construction and decoded bounds leave only the input node budget explicit. -/
theorem construct_spec (slots : Slots) (map : RefoundDecode.Certified)
    (capacity : ArenaBuilder.nodeBudget slots.val.length ≤ Std.U32.max) :
    construct slots map.val ⦃ Subject slots map.val ⦄ := by
  obtain ⟨frags, certified, _⟩ := WP.spec_imp_exists (FragmentConstruction.certify_spec slots)
  have generated := (FragmentConstruction.certify_success slots frags).mp certified
  obtain ⟨nodeFit, slotsFit, visibleFit⟩ := FragmentConstruction.builder_bounds slots frags capacity
  obtain ⟨parts, built, subject⟩ := WP.spec_imp_exists
    (map.construct_spec frags.val nodeFit frags.widths slotsFit visibleFit)
  rw [construct_eq, generated, bind_tc_ok, built]
  simpa only [WP.spec_ok, Subject, ConstructedConsignment.Subject, frags.sequence] using subject

/-- The actual source constructor bounds emitted support by input-visible occurrences. -/
theorem construct_visible_bound (slots : Slots) (map : RefoundDecode.Certified)
    (capacity : ArenaBuilder.nodeBudget slots.val.length ≤ Std.U32.max) :
    construct slots map.val ⦃ parts =>
      (Station.denoteWhole parts.visible).dots.card ≤ slots.val.countP Prod.snd ⦄ := by
  apply WP.spec_mono (construct_spec slots map capacity)
  intro parts subject
  exact subject.visible_card_le

/-- The bound uses the actual materialized thread's cached field, with empty support at NIL. -/
theorem construct_cached_visible_bound (slots : Slots) (map : RefoundDecode.Certified)
    (capacity : ArenaBuilder.nodeBudget slots.val.length ≤ Std.U32.max) :
    construct slots map.val ⦃ parts => ∃ thread,
      metis.rhapsody.thread.arena.thread_from_slots_extraction_root slots = ok thread ∧
      metis.rhapsody.refound.consignment.consignment_parts_extraction_root thread map.val =
        ok parts ∧
      ((thread.root = metis.rhapsody.thread.NIL ∧
        (Station.denoteWhole parts.visible).dots = ∅) ∨
       (thread.root ≠ metis.rhapsody.thread.NIL ∧ ∃ node,
        thread.nodes.val[thread.root.val]? = some node ∧
        (Station.denoteWhole parts.visible).dots.card ≤ node.visible.val)) ⦄ := by
  obtain ⟨thread, built, cached⟩ := WP.spec_imp_exists
    (FragmentConstruction.root_cached_counts slots capacity)
  obtain ⟨parts, returned, subject⟩ := WP.spec_imp_exists (construct_spec slots map capacity)
  rw [returned]
  refine ⟨thread, built, ?_, ?_⟩
  · simpa only [construct, built, bind_tc_ok] using returned
  · rcases cached with ⟨nil, empty⟩ | ⟨live, node, read, _, count⟩
    · refine Or.inl ⟨nil, Finset.card_eq_zero.mp ?_⟩
      simpa only [empty, List.countP_nil, Nat.le_zero] using subject.visible_card_le
    · refine Or.inr ⟨live, node, read, ?_⟩
      rw [count]
      exact subject.visible_card_le

/-- Membership observes the original input's visible image and retains the owned set. -/
theorem contains_spec (slots : Slots) (map : RefoundDecode.Certified) (query : SlotFold.Dot)
    (capacity : ArenaBuilder.nodeBudget slots.val.length ≤ Std.U32.max) :
    (do
      let parts ← construct slots map.val
      metis.dot_set.dot_set_contains_extraction_root parts.visible query)
      ⦃ result => ∃ parts, construct slots map.val = ok parts ∧
          Subject slots map.val parts ∧
          result.1 = parts.visible ∧
          (result.2 = true ↔ ConsignmentSupport.VisibleImage map.val
            slots.val (Station.taggedDot query)) ⦄ := by
  obtain ⟨parts, built, subject⟩ :=
    WP.spec_imp_exists (construct_spec slots map capacity)
  rw [built, bind_tc_ok, Station.dot_set_contains_exact parts.visible subject.1 query]
  refine ⟨parts, rfl, subject, rfl, ?_⟩
  simpa using subject.2.2 (Station.taggedDot query)

abbrev Certified (slots : Slots) (map : Map) := { parts : Parts // Subject slots map parts }

theorem Certified.visible_card_le {slots : Slots} {map : Map} (parts : Certified slots map) :
    (Station.denoteWhole parts.val.visible).dots.card ≤ slots.val.countP Prod.snd :=
  parts.property.visible_card_le

/-- Both certificates must refer to the same original slot vector. -/
theorem Certified.cached_visible_bound {slots : Slots} {map : Map}
    (parts : Certified slots map) (frags : FragmentConstruction.Certified slots) :
    (Station.denoteWhole parts.val.visible).dots.card ≤
      ArenaRefresh.leafVisible frags.val.val := by
  rw [frags.visible_count]
  exact parts.visible_card_le

/-- Positions retain multiplicity; the image is tied to the generated translation. -/
structure Occurrence (slots : Slots) (map : Map) where
  position : Fin slots.val.length
  image : SlotFold.Dot
  shown : slots.val[position.val].2 = true
  admitted : Refound.Image map slots.val[position.val].1 (some image)

/-- One source position cannot carry two different successful images. -/
theorem Occurrence.position_injective (slots : Slots) (map : Map) :
    Function.Injective (Occurrence.position (slots := slots) (map := map)) := by
  rintro ⟨left, image, shown, admitted⟩ ⟨right, other, shown', admitted'⟩ same
  dsimp only at same
  cases same
  have images := Option.some.inj (Result.ok.inj (admitted.returns.symm.trans admitted'.returns))
  cases images
  rfl

instance (slots : Slots) (map : Map) : Finite (Occurrence slots map) :=
  Finite.of_injective _ (Occurrence.position_injective slots map)

noncomputable instance (slots : Slots) (map : Map) : Fintype (Occurrence slots map) :=
  Fintype.ofFinite _

def Occurrence.label {slots : Slots} {map : Map} (occurrence : Occurrence slots map) : Nat × Nat :=
  Station.taggedDot occurrence.image

def Occurrence.source {slots : Slots} {map : Map} (occurrence : Occurrence slots map) : SlotFold.Dot :=
  slots.val[occurrence.position.val].1

/-- Certified maps identify emitting occurrences exactly when they repeat a source identity. -/
theorem Occurrence.label_eq_iff_source_eq {slots : Slots} (map : RefoundDecode.Certified)
    (left right : Occurrence slots map.val) : left.label = right.label ↔ left.source = right.source := by
  constructor
  · intro same
    have station : left.image.station = right.image.station :=
      UScalar.eq_of_val_eq (congrArg Prod.fst same)
    have counter : left.image.counter = right.image.counter :=
      Subtype.ext (UScalar.eq_of_val_eq (congrArg Prod.snd same))
    have images : left.image = right.image := congrArg₂ metis.dot.Dot.mk station counter
    apply map.property.compacted.image_injective left.admitted
    rw [images]
    exact right.admitted
  · intro same
    have before := left.admitted.returns
    have after := right.admitted.returns
    change metis.rhapsody.refound.RefoundMap.translate map.val left.source = ok (some left.image) at before
    change metis.rhapsody.refound.RefoundMap.translate map.val right.source = ok (some right.image) at after
    rw [same] at before
    have images := Option.some.inj (Result.ok.inj (before.symm.trans after))
    exact congrArg Station.taggedDot images

theorem Occurrence.visible_image {slots : Slots} {map : Map} (occurrence : Occurrence slots map) :
    ConsignmentSupport.VisibleImage map slots.val occurrence.label :=
  ⟨_, List.getElem_mem occurrence.position.isLt, occurrence.shown,
    occurrence.image, occurrence.admitted, rfl⟩

abbrev VisibleSupport {slots : Slots} {map : Map} (parts : Certified slots map) :=
  { tagged // tagged ∈ (Station.denoteWhole parts.val.visible).dots }

def Certified.observe {slots : Slots} {map : Map} (parts : Certified slots map)
    (occurrence : Occurrence slots map) : VisibleSupport parts :=
  ⟨occurrence.label, (parts.property.2.2 _).mpr occurrence.visible_image⟩

/-- Every constructed visible identity has an emitting position in the original input. -/
theorem Certified.observe_surjective {slots : Slots} {map : Map} (parts : Certified slots map) :
    Function.Surjective parts.observe := by
  rintro ⟨tagged, member⟩
  obtain ⟨slot, sourceMember, shown, image, admitted, rfl⟩ := (parts.property.2.2 tagged).mp member
  obtain ⟨index, bound, entry⟩ := List.mem_iff_getElem.mp sourceMember
  let occurrence : Occurrence slots map :=
    ⟨⟨index, bound⟩, image, by simpa only [entry] using shown, by simpa only [entry] using admitted⟩
  exact ⟨occurrence, rfl⟩

/-- Only equal emitted identities are identified; source positions remain distinct before quotienting. -/
abbrev IdentityClasses (slots : Slots) (map : Map) :=
  Quotient (Setoid.ker (Occurrence.label (slots := slots) (map := map)))

noncomputable instance (slots : Slots) (map : Map) : Fintype (IdentityClasses slots map) :=
  Fintype.ofFinite _

theorem identity_class_eq_iff {slots : Slots} {map : Map} (left right : Occurrence slots map) :
    (⟦left⟧ : IdentityClasses slots map) = ⟦right⟧ ↔ left.label = right.label :=
  Quotient.eq

/-- The decoded-map quotient removes repeated emitting identities while retaining distinct ones. -/
theorem identity_class_eq_iff_source_eq {slots : Slots} (map : RefoundDecode.Certified)
    (left right : Occurrence slots map.val) :
    (⟦left⟧ : IdentityClasses slots map.val) = ⟦right⟧ ↔ left.source = right.source :=
  (identity_class_eq_iff left right).trans (Occurrence.label_eq_iff_source_eq map left right)

def Certified.observeClass {slots : Slots} {map : Map} (parts : Certified slots map) :
    IdentityClasses slots map → VisibleSupport parts :=
  Quotient.lift parts.observe (fun _ _ same => Subtype.ext same)

private theorem Certified.observeClass_bijective {slots : Slots} {map : Map}
    (parts : Certified slots map) : Function.Bijective parts.observeClass := by
  constructor
  · intro left right
    refine Quotient.inductionOn₂ left right ?_
    intro before after same
    exact Quotient.sound (congrArg Subtype.val same)
  · intro tagged
    obtain ⟨occurrence, observed⟩ := parts.observe_surjective tagged
    exact ⟨⟦occurrence⟧, observed⟩

/-- The constructed set is exactly the quotient of emitting source occurrences by image equality. -/
noncomputable def Certified.supportEquiv {slots : Slots} {map : Map} (parts : Certified slots map) :
    IdentityClasses slots map ≃ VisibleSupport parts :=
  Equiv.ofBijective parts.observeClass parts.observeClass_bijective

theorem Certified.supportEquiv_mk {slots : Slots} {map : Map} (parts : Certified slots map)
    (occurrence : Occurrence slots map) :
    parts.supportEquiv ⟦occurrence⟧ = parts.observe occurrence := rfl

theorem Certified.support_card_eq {slots : Slots} {map : Map} (parts : Certified slots map) :
    (Station.denoteWhole parts.val.visible).dots.card = Fintype.card (IdentityClasses slots map) := by
  rw [Fintype.card_congr parts.supportEquiv]
  exact (Fintype.card_coe _).symm

/-- The output retains the emitting-occurrence count exactly when no two images collide. -/
theorem Certified.support_card_eq_occurrences_iff {slots : Slots} {map : Map}
    (parts : Certified slots map) :
    (Station.denoteWhole parts.val.visible).dots.card = Fintype.card (Occurrence slots map) ↔
      Function.Injective (Occurrence.label (slots := slots) (map := map)) := by
  constructor
  · intro sameCard
    have same : Fintype.card (Occurrence slots map) = Fintype.card (VisibleSupport parts) := by
      simpa only [VisibleSupport, Fintype.card_coe] using sameCard.symm
    have bijective := (Fintype.bijective_iff_surjective_and_card parts.observe).mpr
      ⟨parts.observe_surjective, same⟩
    intro left right sameImage
    exact bijective.1 (Subtype.ext sameImage)
  · intro injective
    have bijective : Function.Bijective parts.observe :=
      ⟨fun _ _ same => injective (congrArg Subtype.val same), parts.observe_surjective⟩
    simpa only [VisibleSupport, Fintype.card_coe] using (Fintype.card_of_bijective bijective).symm

/-- A decoded map preserves the emitting count exactly when emitting source identities are unique. -/
theorem Certified.support_card_eq_occurrences_iff_sources {slots : Slots} (map : RefoundDecode.Certified)
    (parts : Certified slots map.val) :
    (Station.denoteWhole parts.val.visible).dots.card = Fintype.card (Occurrence slots map.val) ↔
      Function.Injective (Occurrence.source (slots := slots) (map := map.val)) := by
  rw [parts.support_card_eq_occurrences_iff]
  constructor
  · intro injective left right same
    exact injective ((Occurrence.label_eq_iff_source_eq map left right).mpr same)
  · intro injective left right same
    exact injective ((Occurrence.label_eq_iff_source_eq map left right).mp same)

/-- An observation descends precisely when it is constant on equal-image occurrences. -/
theorem Certified.observation_descends {slots : Slots} {map : Map} (parts : Certified slots map)
    (observe : Occurrence slots map → α) :
    (∃! descended : VisibleSupport parts → α, ∀ occurrence,
      descended (parts.observe occurrence) = observe occurrence) ↔
    ∀ left right, left.label = right.label → observe left = observe right := by
  constructor
  · rintro ⟨descended, factors, _⟩ left right same
    rw [← factors left, ← factors right, show parts.observe left = parts.observe right from Subtype.ext same]
  · intro respects
    let lifted : IdentityClasses slots map → α := Quotient.lift observe respects
    let descended : VisibleSupport parts → α := lifted ∘ parts.supportEquiv.symm
    have factors (occurrence : Occurrence slots map) :
        descended (parts.observe occurrence) = observe occurrence := by
      change lifted (parts.supportEquiv.symm (parts.supportEquiv ⟦occurrence⟧)) = _
      rw [parts.supportEquiv.symm_apply_apply]
      rfl
    refine ⟨descended, factors, ?_⟩
    intro other agrees
    funext tagged
    obtain ⟨occurrence, rfl⟩ := parts.observe_surjective tagged
    exact (agrees occurrence).trans (factors occurrence).symm

/-- A collided output cannot recover every original position. -/
theorem Certified.no_position_recovery {slots : Slots} {map : Map} (parts : Certified slots map)
    (left right : Occurrence slots map) (collision : left.label = right.label)
    (distinct : left.position ≠ right.position) :
    ¬ ∃ recover : VisibleSupport parts → Fin slots.val.length,
      ∀ occurrence, recover (parts.observe occurrence) = occurrence.position := by
  rintro ⟨recover, recovers⟩
  apply distinct
  rw [← recovers left, ← recovers right,
    show parts.observe left = parts.observe right from Subtype.ext collision]

/-- The quotient equivalence and its cardinality hold for the actual source constructor. -/
theorem construct_support_quotient (slots : Slots) (map : RefoundDecode.Certified)
    (capacity : ArenaBuilder.nodeBudget slots.val.length ≤ Std.U32.max) :
    construct slots map.val ⦃ parts =>
      (∃ meaning : IdentityClasses slots map.val ≃
          { tagged // tagged ∈ (Station.denoteWhole parts.visible).dots },
        ∀ occurrence : Occurrence slots map.val,
          (meaning ⟦occurrence⟧).val = occurrence.label) ∧
      (Station.denoteWhole parts.visible).dots.card = Fintype.card (IdentityClasses slots map.val) ⦄ := by
  apply WP.spec_mono (construct_spec slots map capacity)
  intro parts subject
  let certified : Certified slots map.val := ⟨parts, subject⟩
  exact ⟨⟨certified.supportEquiv, fun _ => rfl⟩, certified.support_card_eq⟩

noncomputable def certify (slots : Slots) (map : RefoundDecode.Certified)
    (capacity : ArenaBuilder.nodeBudget slots.val.length ≤ Std.U32.max) :
    Result (Certified slots map.val) :=
  match returned : construct slots map.val with
  | ok parts => ok ⟨parts, by
      have subject := construct_spec slots map capacity
      rw [returned] at subject
      exact subject⟩
  | fail error => fail error
  | div => div

/-- Proof erasure preserves the exact composed source result. -/
theorem certify_erases (slots : Slots) (map : RefoundDecode.Certified)
    (capacity : ArenaBuilder.nodeBudget slots.val.length ≤ Std.U32.max) :
    (do let parts ← certify slots map capacity; ok parts.val) = construct slots map.val := by
  unfold certify
  split <;> simp_all

theorem certify_success (slots : Slots) (map : RefoundDecode.Certified)
    (capacity : ArenaBuilder.nodeBudget slots.val.length ≤ Std.U32.max)
    (parts : Certified slots map.val) :
    certify slots map capacity = ok parts ↔ construct slots map.val = ok parts.val := by
  unfold certify
  split <;> simp_all [Subtype.ext_iff]

end EpochBasis.SourceConsignment

/-- info: 'EpochBasis.SourceConsignment.construct_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.SourceConsignment.construct_eq

/-- info: 'EpochBasis.SourceConsignment.construct_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.SourceConsignment.construct_spec

/-- info: 'EpochBasis.SourceConsignment.contains_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.SourceConsignment.contains_spec

/-- info: 'EpochBasis.SourceConsignment.certify_erases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.SourceConsignment.certify_erases

/-- info: 'EpochBasis.SourceConsignment.certify_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.SourceConsignment.certify_success

/-- info: 'EpochBasis.SourceConsignment.Subject.produced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.SourceConsignment.Subject.produced

/-- info: 'EpochBasis.SourceConsignment.exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.SourceConsignment.exact

/-- info: 'EpochBasis.SourceConsignment.Subject.visible_card_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.SourceConsignment.Subject.visible_card_le

/-- info: 'EpochBasis.SourceConsignment.construct_visible_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.SourceConsignment.construct_visible_bound

/-- info: 'EpochBasis.SourceConsignment.construct_cached_visible_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.SourceConsignment.construct_cached_visible_bound

/-- info: 'EpochBasis.SourceConsignment.Certified.visible_card_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.SourceConsignment.Certified.visible_card_le

/-- info: 'EpochBasis.SourceConsignment.Certified.cached_visible_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.SourceConsignment.Certified.cached_visible_bound

/-- info: 'EpochBasis.SourceConsignment.Occurrence.position_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.SourceConsignment.Occurrence.position_injective

/-- info: 'EpochBasis.SourceConsignment.Occurrence.visible_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.SourceConsignment.Occurrence.visible_image

/-- info: 'EpochBasis.SourceConsignment.Certified.observe_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.SourceConsignment.Certified.observe_surjective

/-- info: 'EpochBasis.SourceConsignment.identity_class_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.SourceConsignment.identity_class_eq_iff

/-- info: 'EpochBasis.SourceConsignment.Certified.supportEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.SourceConsignment.Certified.supportEquiv

/-- info: 'EpochBasis.SourceConsignment.Certified.supportEquiv_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.SourceConsignment.Certified.supportEquiv_mk

/-- info: 'EpochBasis.SourceConsignment.Certified.support_card_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.SourceConsignment.Certified.support_card_eq

/-- info: 'EpochBasis.SourceConsignment.Certified.support_card_eq_occurrences_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.SourceConsignment.Certified.support_card_eq_occurrences_iff

/-- info: 'EpochBasis.SourceConsignment.Certified.observation_descends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.SourceConsignment.Certified.observation_descends

/-- info: 'EpochBasis.SourceConsignment.Certified.no_position_recovery' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.SourceConsignment.Certified.no_position_recovery

/-- info: 'EpochBasis.SourceConsignment.construct_support_quotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.SourceConsignment.construct_support_quotient

/--
info: 'EpochBasis.SourceConsignment.Occurrence.label_eq_iff_source_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms EpochBasis.SourceConsignment.Occurrence.label_eq_iff_source_eq

/--
info: 'EpochBasis.SourceConsignment.identity_class_eq_iff_source_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms EpochBasis.SourceConsignment.identity_class_eq_iff_source_eq

/--
info: 'EpochBasis.SourceConsignment.Certified.support_card_eq_occurrences_iff_sources' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms EpochBasis.SourceConsignment.Certified.support_card_eq_occurrences_iff_sources
