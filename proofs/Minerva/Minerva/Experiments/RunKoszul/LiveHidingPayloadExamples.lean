import Minerva.Experiments.RunKoszul.CyclicLossExamples
import Minerva.Experiments.RunKoszul.LiveHidingPayload
import Minerva.Experiments.RunKoszul.LiveHidingRecords

/-!
# Retained payload and completion on one admitted history

The two-event history executes the visible occurrence and then an identity
transition. Its two final concrete cuts project to the same visible cut.
-/

namespace Minerva.Experiments.RunKoszul.LiveHidingPayloadExamples

open CategoryTheory MinervaOrder.FutureEvidence
open Minerva.Experiments.FutureEvidence
open EndingCells EndingCells.LiveHiding EndingCells.LiveHiding.CutWorlds
open EndingCells.LiveHiding.Payload CyclicLossExamples

def start : Worlds total := ⟨∅, by
  have cut := (empty_prefix.of_snoc terminal).isCut distinct
  simpa [occurrences_ofRun, Run.empty] using cut⟩

def before : Worlds total := ⟨{0}, by
  rw [← residual_occurrences]
  exact ((Prefix.refl residual).of_snoc terminal).isCut distinct⟩

def after : Worlds total := ⟨{0, 1}, by
  rw [← total_occurrences]
  exact (Prefix.refl total).isCut distinct⟩

def initial : Worlds residual := ⟨∅, by
  have cut := empty_prefix.isCut (distinct_of_snoc distinct terminal)
  simpa [occurrences_ofRun, Run.empty] using cut⟩

def retained : Worlds residual := ⟨{0}, by
  rw [← residual_occurrences]
  exact (Prefix.refl residual).isCut (distinct_of_snoc distinct terminal)⟩

def project : Worlds total ⥤ Worlds residual := erasure inverse distinct terminal

theorem project_start : project.obj start = initial := by
  apply Subtype.ext
  decide

theorem project_before : project.obj before = retained := by
  apply Subtype.ext
  decide

theorem project_after : project.obj after = retained := by
  apply Subtype.ext
  decide

theorem retained_count : retained.val.card = 1 := rfl

theorem initial_count : initial.val.card = 0 := rfl

def visibleStep : start ⟶ before := homOfLE (by decide)

def hiddenStep : before ⟶ after := homOfLE (by decide)

theorem visibleAppend : Append total 0 start.val before.val where
  source := start.property
  target := before.property
  fresh := by decide
  added := by decide

theorem hiddenAppend : Append total 1 before.val after.val where
  source := before.property
  target := after.property
  fresh := by decide
  added := by decide

theorem concrete_payload_lengths : (project.obj start).val.card = 0 ∧
    (project.obj before).val.card = 1 ∧ (project.obj after).val.card = 1 := by
  rw [project_start, project_before, project_after]
  exact ⟨initial_count, retained_count, retained_count⟩

def originalComplete (X : Worlds total) : Bool := decide (X.val = occurrences total)

theorem completion_control : Safe total residual 1 ∧
    originalComplete before = false ∧ originalComplete after = true ∧
    ¬∃ read : Worlds residual → Bool, ∀ X : Worlds total, originalComplete X = read (project.obj X) := by
  have incomplete : originalComplete before = false := by
    rw [originalComplete, total_occurrences]
    decide
  have complete : originalComplete after = true := by
    rw [originalComplete, total_occurrences]
    decide
  refine ⟨identity_safe_and_completion_observed.1, incomplete, complete, ?_⟩
  rintro ⟨read, agrees⟩
  have hbefore := agrees before
  have hafter := agrees after
  rw [project_before, incomplete] at hbefore
  rw [project_after, complete] at hafter
  exact Bool.noConfusion (hbefore.trans hafter.symm)

private abbrev Bits : Worlds residual ⥤ Type := (Functor.const _).obj Bool

private def payloadBit : Section Bits where
  app _ := ↾fun _ => false
  naturality _ _ _ := rfl

private def labelledOrigins : Worlds residual ⥤ Type where
  obj X := (origins residual).obj X × Bool
  map f := ↾fun p => ((origins residual).map f p.1, p.2)
  map_id _ := rfl
  map_comp _ _ := rfl

private def dropLabel : labelledOrigins ⟶ origins residual where
  app _ := ↾Prod.fst
  naturality _ _ _ := rfl

private def emptySource : labelledOrigins.obj (project.obj before) :=
  (⟨initial, Finset.empty_subset _⟩, true)

private def visibleSource : labelledOrigins.obj (project.obj before) :=
  (⟨project.obj before, le_rfl⟩, false)

private noncomputable def sourceProfile : Behavior labelledOrigins (project.obj before) :=
  (Behavior.pure emptySource).union (Behavior.pure visibleSource)

private def visibleTarget : (origins residual).obj (project.obj after) :=
  dropLabel.app _ (labelledOrigins.map (project.map hiddenStep) visibleSource)

private def emptyTarget : (origins residual).obj (project.obj after) :=
  dropLabel.app _ (labelledOrigins.map (project.map hiddenStep) emptySource)

private theorem visibleTarget_length : ((originRank residual).app _ visibleTarget).down = 1 := by
  change (project.obj before).val.card = 1
  rw [project_before]
  exact retained_count

/-- The one bit in the visible origin's retained tuple. -/
def retainedContent : (retainedPayload residual false).obj retained := fun _ => false

def savedRecord : RankedRecord (originRank residual) Bits (project.obj after) :=
  ⟨visibleTarget, fun i => retainedContent (Fin.cast (visibleTarget_length.trans retained_count.symm) i)⟩

def emptyRecord : RankedRecord (originRank residual) Bits (project.obj after) :=
  ⟨emptyTarget, fun _ => false⟩

theorem savedRecord_length : ((originRank residual).app _ savedRecord.1).down = 1 :=
  visibleTarget_length

theorem emptyRecord_length : ((originRank residual).app _ emptyRecord.1).down = 0 := rfl

theorem savedRecord_value (i : Fin ((originRank residual).app _ savedRecord.1).down) :
    savedRecord.2 i = false := rfl

noncomputable def concreteEntries : Finset (RankedRecord (originRank residual) Bits (project.obj after)) := by
  classical
  exact (recordExtension (Functor.whiskerLeft project (dropLabel ≫ originRank residual))
    (Functor.whiskerLeft project payloadBit) (sourceProfile.precompose project) hiddenStep).image
      (substituteRecord dropLabel (originRank residual))

noncomputable def residualEntries : Finset (RankedRecord (originRank residual) Bits (project.obj after)) :=
  recordExtension (originRank residual) payloadBit (sourceProfile.map dropLabel) (project.map hiddenStep)

theorem extension_projects : concreteEntries = residualEntries := by
  unfold concreteEntries residualEntries
  have law := recordExtension_projects_substitute inverse distinct terminal completion_control.1
    dropLabel payloadBit (CoveredProfiles.restrictProfile project sourceProfile) hiddenStep
  unfold project at law
  rw [CoveredProfiles.reconstruct_precompose] at law
  exact law

private theorem mem_sourceProfile {x : Worlds residual} (f : project.obj before ⟶ x) :
    labelledOrigins.map f emptySource ∈ sourceProfile.app f ∧
      labelledOrigins.map f visibleSource ∈ sourceProfile.app f := by
  classical
  change _ ∈ ({labelledOrigins.map f emptySource} : Finset _) ∪ {labelledOrigins.map f visibleSource} ∧
    _ ∈ ({labelledOrigins.map f emptySource} : Finset _) ∪ {labelledOrigins.map f visibleSource}
  exact ⟨Finset.mem_union.mpr (.inl (Finset.mem_singleton_self _)),
    Finset.mem_union.mpr (.inr (Finset.mem_singleton_self _))⟩

theorem savedRecord_in_extension : savedRecord ∈ concreteEntries := by
  classical
  rw [extension_projects]
  apply (mem_recordExtension _ _ _ _ savedRecord).mpr
  refine ⟨visibleTarget, ?_, rfl⟩
  exact Finset.mem_image.mpr ⟨_, (mem_sourceProfile (project.map hiddenStep)).2, rfl⟩

theorem emptyRecord_in_extension : emptyRecord ∈ concreteEntries := by
  classical
  rw [extension_projects]
  apply (mem_recordExtension _ _ _ _ emptyRecord).mpr
  refine ⟨emptyTarget, ?_, rfl⟩
  exact Finset.mem_image.mpr ⟨_, (mem_sourceProfile (project.map hiddenStep)).1, rfl⟩

/-- The one-element fibre observes data: replacing the bit changes the extension entry. -/
theorem changed_bit_excluded :
    (⟨visibleTarget, fun _ => true⟩ : RankedRecord (originRank residual) Bits (project.obj after)) ∉
      concreteEntries := by
  rw [extension_projects]
  intro member
  obtain ⟨w, _, same⟩ := (mem_recordExtension _ _ _ _ _).mp member
  obtain ⟨sameWitness, sameEntries⟩ := Sigma.mk.inj_iff.mp same
  subst w
  let i : Fin ((originRank residual).app _ visibleTarget).down :=
    ⟨0, by rw [visibleTarget_length]; decide⟩
  exact Bool.noConfusion (congrFun (eq_of_heq sameEntries) i)

end Minerva.Experiments.RunKoszul.LiveHidingPayloadExamples

/--
info: 'Minerva.Experiments.RunKoszul.LiveHidingPayloadExamples.project_start' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.LiveHidingPayloadExamples.project_start

/--
info: 'Minerva.Experiments.RunKoszul.LiveHidingPayloadExamples.project_before' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.LiveHidingPayloadExamples.project_before

/--
info: 'Minerva.Experiments.RunKoszul.LiveHidingPayloadExamples.project_after' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.LiveHidingPayloadExamples.project_after

/--
info: 'Minerva.Experiments.RunKoszul.LiveHidingPayloadExamples.retained_count' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.LiveHidingPayloadExamples.retained_count

/--
info: 'Minerva.Experiments.RunKoszul.LiveHidingPayloadExamples.initial_count' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.LiveHidingPayloadExamples.initial_count

/--
info: 'Minerva.Experiments.RunKoszul.LiveHidingPayloadExamples.visibleAppend' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.LiveHidingPayloadExamples.visibleAppend

/--
info: 'Minerva.Experiments.RunKoszul.LiveHidingPayloadExamples.hiddenAppend' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.LiveHidingPayloadExamples.hiddenAppend

/--
info: 'Minerva.Experiments.RunKoszul.LiveHidingPayloadExamples.concrete_payload_lengths' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.LiveHidingPayloadExamples.concrete_payload_lengths

/--
info: 'Minerva.Experiments.RunKoszul.LiveHidingPayloadExamples.completion_control' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.LiveHidingPayloadExamples.completion_control

/--
info: 'Minerva.Experiments.RunKoszul.LiveHidingPayloadExamples.savedRecord_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.LiveHidingPayloadExamples.savedRecord_length

/--
info: 'Minerva.Experiments.RunKoszul.LiveHidingPayloadExamples.emptyRecord_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.LiveHidingPayloadExamples.emptyRecord_length

/--
info: 'Minerva.Experiments.RunKoszul.LiveHidingPayloadExamples.savedRecord_value' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.LiveHidingPayloadExamples.savedRecord_value

/--
info: 'Minerva.Experiments.RunKoszul.LiveHidingPayloadExamples.extension_projects' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.LiveHidingPayloadExamples.extension_projects

/--
info: 'Minerva.Experiments.RunKoszul.LiveHidingPayloadExamples.savedRecord_in_extension' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.LiveHidingPayloadExamples.savedRecord_in_extension

/--
info: 'Minerva.Experiments.RunKoszul.LiveHidingPayloadExamples.emptyRecord_in_extension' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.LiveHidingPayloadExamples.emptyRecord_in_extension

/--
info: 'Minerva.Experiments.RunKoszul.LiveHidingPayloadExamples.changed_bit_excluded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.LiveHidingPayloadExamples.changed_bit_excluded
