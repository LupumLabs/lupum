import MinervaOrder.RestrictedEvidencePresentation
import MinervaOrder.RestrictedEvidenceExamples

namespace MinervaOrder.RestrictedEvidence.PresentationExamples

open CategoryTheory FunctorToTypesSlice Examples

def unitEvidence : merging.Elements ⥤ Type := (Functor.const _).obj Unit

def producer : Computation unitEvidence where
  app _ := {()}
  transport := by
    intro s t f b h
    exact h

def target : producer.supportContext.obj 1 := ⟨(), ⟨(), Finset.mem_singleton_self ()⟩⟩

def contexts : FinitePresentation Bool {d : merging.obj 0 // merging.map step d = target.1} where
  occurrences := [false, true]
  decode b := ⟨b, rfl⟩
  cover := by
    rintro ⟨b, h⟩
    exact ⟨b, by cases b <;> simp, rfl⟩

def seeds (c : Bool) : FinitePresentation Unit (producer.support.obj ⟨0, (contexts.decode c).1⟩) where
  occurrences := [()]
  decode _ := ⟨(), Finset.mem_singleton_self ()⟩
  cover := by
    rintro ⟨⟨⟩, h⟩
    exact ⟨(), by simp, rfl⟩

def predecessors := producer.presentSupportPredecessors step target contexts seeds
  (fun _ => true) (fun _ => by constructor <;> intro h <;> rfl)

/-- Both origins remain available after their current support points merge. -/
theorem merged_support_origins :
    predecessors.occurrences.map (fun c => (predecessors.decode c).1.1) = [false, true] := rfl

theorem merged_current_points :
    predecessors.occurrences.map (fun c => producer.supportContext.map step
      (predecessors.decode c).1) = [target, target] := rfl

/-- An origin-indexed continuation receives both predecessors, despite one current point. -/
def continued : FinitePresentation {_c : (Σ _ : Bool, Unit) // true = true} Bool :=
  predecessors.map (fun point => point.1.1) (fun b =>
    ⟨⟨⟨b, ⟨(), Finset.mem_singleton_self ()⟩⟩, rfl⟩, rfl⟩)

theorem distinct_continuation_results :
    continued.occurrences.map continued.decode = [false, true] := rfl

theorem first_origin_is_incomplete :
    ¬∀ b : Bool, ∃ c ∈ continued.occurrences.take 1, continued.decode c = b := by
  intro cover
  obtain ⟨c, hc, hb⟩ := cover true
  simp [continued, predecessors, Computation.presentSupportPredecessors,
    Computation.presentSupportCandidates, contexts, seeds, FinitePresentation.map,
    FinitePresentation.filter, FinitePresentation.sigma] at hc
  subst c
  cases hb

def duplicateUnit : FinitePresentation Bool Unit where
  occurrences := [false, true]
  decode _ := ()
  cover := by rintro ⟨⟩; exact ⟨false, by simp, rfl⟩

theorem duplicate_occurrences_survive_mapping :
    (duplicateUnit.map id Function.surjective_id).occurrences = [false, true] ∧
      duplicateUnit.occurrences.map duplicateUnit.decode = [(), ()] := ⟨rfl, rfl⟩

def empty : FinitePresentation Empty Empty where
  occurrences := []
  decode := id
  cover a := a.elim

def boolEvidence : merging.Elements ⥤ Type := (Functor.const _).obj Bool

def both : Computation boolEvidence where
  app _ := (show Finset Bool from {false, true})
  transport := by intro s t f b h; exact h

def falseTarget : both.supportContext.obj 1 := ⟨(), ⟨false, by
  change false ∈ ({false, true} : Finset Bool)
  simp⟩⟩

def bothSeeds (c : Bool) : FinitePresentation Bool (both.support.obj ⟨0, (contexts.decode c).1⟩) where
  occurrences := [false, true]
  decode b := ⟨b, by change b ∈ ({false, true} : Finset Bool); cases b <;> simp⟩
  cover := by rintro ⟨b, h⟩; exact ⟨b, by cases b <;> simp, rfl⟩

def matchingPredecessors := both.presentSupportPredecessors step falseTarget contexts bothSeeds
  (fun c => !c.2) (by
    rintro ⟨c, b⟩
    cases b
    · constructor <;> intro h <;> rfl
    · constructor
      · intro h; cases h
      · intro h
        have bad : true = false := congrArg (fun point => point.2.1) h
        cases bad)

theorem matching_keeps_exact_witness_at_both_origins :
    matchingPredecessors.occurrences.map
      (fun c => ((matchingPredecessors.decode c).1.1, (matchingPredecessors.decode c).1.2.1)) =
      [(false, false), (true, false)] := rfl

def bools : FinitePresentation Bool Bool where
  occurrences := [false, true]
  decode := id
  cover b := ⟨b, by cases b <;> simp, rfl⟩

def dependentPayload : Bool → Type
  | false => Unit
  | true => Bool

def dependentSeeds : (c : Bool) → FinitePresentation (dependentPayload c) (dependentPayload c)
  | false => ⟨[()], id, fun ⟨⟩ => ⟨(), by simp, rfl⟩⟩
  | true => bools

def dependentPairs : FinitePresentation (Σ b, dependentPayload b) (Σ b, dependentPayload b) :=
  bools.sigma (β := dependentPayload) dependentSeeds

theorem dependent_pairs_retain_their_fibres :
    dependentPairs.occurrences.map dependentPairs.decode =
      [⟨false, ()⟩, ⟨true, false⟩, ⟨true, true⟩] := rfl

def optionalPayload : Bool → Type
  | false => Empty
  | true => Unit

def optionalSeeds : (c : Bool) → FinitePresentation (optionalPayload c) (optionalPayload c)
  | false => empty
  | true => ⟨[()], id, fun ⟨⟩ => ⟨(), by simp, rfl⟩⟩

theorem empty_child_contributes_no_occurrences :
    let p := bools.sigma (β := optionalPayload) optionalSeeds
    p.occurrences.map p.decode = [⟨true, ()⟩] := rfl

theorem rejected_filter_is_empty :
    (bools.filter (fun _ => False) (fun _ => false) (fun _ => by simp)).occurrences = [] := rfl

end MinervaOrder.RestrictedEvidence.PresentationExamples

/-- info: 'MinervaOrder.RestrictedEvidence.PresentationExamples.unitEvidence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RestrictedEvidence.PresentationExamples.unitEvidence

/-- info: 'MinervaOrder.RestrictedEvidence.PresentationExamples.producer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RestrictedEvidence.PresentationExamples.producer

/-- info: 'MinervaOrder.RestrictedEvidence.PresentationExamples.target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RestrictedEvidence.PresentationExamples.target

/-- info: 'MinervaOrder.RestrictedEvidence.PresentationExamples.contexts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RestrictedEvidence.PresentationExamples.contexts

/-- info: 'MinervaOrder.RestrictedEvidence.PresentationExamples.seeds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RestrictedEvidence.PresentationExamples.seeds

/-- info: 'MinervaOrder.RestrictedEvidence.PresentationExamples.predecessors' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RestrictedEvidence.PresentationExamples.predecessors

/-- info: 'MinervaOrder.RestrictedEvidence.PresentationExamples.merged_support_origins' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RestrictedEvidence.PresentationExamples.merged_support_origins

/-- info: 'MinervaOrder.RestrictedEvidence.PresentationExamples.merged_current_points' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RestrictedEvidence.PresentationExamples.merged_current_points

/-- info: 'MinervaOrder.RestrictedEvidence.PresentationExamples.continued' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RestrictedEvidence.PresentationExamples.continued

/-- info: 'MinervaOrder.RestrictedEvidence.PresentationExamples.distinct_continuation_results' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RestrictedEvidence.PresentationExamples.distinct_continuation_results

/-- info: 'MinervaOrder.RestrictedEvidence.PresentationExamples.first_origin_is_incomplete' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RestrictedEvidence.PresentationExamples.first_origin_is_incomplete

/-- info: 'MinervaOrder.RestrictedEvidence.PresentationExamples.duplicateUnit' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.RestrictedEvidence.PresentationExamples.duplicateUnit

/-- info: 'MinervaOrder.RestrictedEvidence.PresentationExamples.duplicate_occurrences_survive_mapping' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.RestrictedEvidence.PresentationExamples.duplicate_occurrences_survive_mapping

/-- info: 'MinervaOrder.RestrictedEvidence.PresentationExamples.empty' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.RestrictedEvidence.PresentationExamples.empty

/-- info: 'MinervaOrder.RestrictedEvidence.PresentationExamples.boolEvidence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RestrictedEvidence.PresentationExamples.boolEvidence

/-- info: 'MinervaOrder.RestrictedEvidence.PresentationExamples.both' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RestrictedEvidence.PresentationExamples.both

/-- info: 'MinervaOrder.RestrictedEvidence.PresentationExamples.falseTarget' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RestrictedEvidence.PresentationExamples.falseTarget

/-- info: 'MinervaOrder.RestrictedEvidence.PresentationExamples.bothSeeds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RestrictedEvidence.PresentationExamples.bothSeeds

/-- info: 'MinervaOrder.RestrictedEvidence.PresentationExamples.matchingPredecessors' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RestrictedEvidence.PresentationExamples.matchingPredecessors

/-- info: 'MinervaOrder.RestrictedEvidence.PresentationExamples.matching_keeps_exact_witness_at_both_origins' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RestrictedEvidence.PresentationExamples.matching_keeps_exact_witness_at_both_origins

/-- info: 'MinervaOrder.RestrictedEvidence.PresentationExamples.bools' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.RestrictedEvidence.PresentationExamples.bools

/-- info: 'MinervaOrder.RestrictedEvidence.PresentationExamples.dependentPayload' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.RestrictedEvidence.PresentationExamples.dependentPayload

/-- info: 'MinervaOrder.RestrictedEvidence.PresentationExamples.dependentSeeds' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.RestrictedEvidence.PresentationExamples.dependentSeeds

/-- info: 'MinervaOrder.RestrictedEvidence.PresentationExamples.dependentPairs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RestrictedEvidence.PresentationExamples.dependentPairs

/-- info: 'MinervaOrder.RestrictedEvidence.PresentationExamples.dependent_pairs_retain_their_fibres' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RestrictedEvidence.PresentationExamples.dependent_pairs_retain_their_fibres

/-- info: 'MinervaOrder.RestrictedEvidence.PresentationExamples.optionalPayload' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.RestrictedEvidence.PresentationExamples.optionalPayload

/-- info: 'MinervaOrder.RestrictedEvidence.PresentationExamples.optionalSeeds' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.RestrictedEvidence.PresentationExamples.optionalSeeds

/-- info: 'MinervaOrder.RestrictedEvidence.PresentationExamples.empty_child_contributes_no_occurrences' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RestrictedEvidence.PresentationExamples.empty_child_contributes_no_occurrences

/-- info: 'MinervaOrder.RestrictedEvidence.PresentationExamples.rejected_filter_is_empty' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RestrictedEvidence.PresentationExamples.rejected_filter_is_empty
