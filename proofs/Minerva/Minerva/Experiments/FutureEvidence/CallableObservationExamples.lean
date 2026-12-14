import Minerva.Experiments.FutureEvidence.CallableObservation

/-!
# Finite dependent coverage controls

The false argument receives a Boolean, while the true argument receives an element of
`Fin 3`. These fibres let a first reply control whether a later query can occur and
keep the answer to that later query separately typed.
-/

namespace Minerva.Experiments.FutureEvidence.CallableObservationExamples

open CallableObservation

abbrev Mixed : Bool → Type
  | false => Bool
  | true => Fin 3

def mixed (gate : Bool) (payload : Fin 3) : Profile Mixed
  | false => gate
  | true => payload

def baseProfiles : Set (Profile Mixed) := {mixed false 0}

def conditional : Client Mixed (Fin 3) :=
  .ask false (fun
    | false => .done 0
    | true => .ask true .done)

theorem conditional_runs :
    run conditional (mixed false 0) = ([⟨false, false⟩], 0) ∧
      run conditional (mixed true 1) = ([⟨false, true⟩, ⟨true, 1⟩], 1) :=
  ⟨rfl, rfl⟩

theorem conditional_forward_only :
    BoundedOn conditional 1 baseProfiles ∧
      Covers 1 baseProfiles Set.univ ∧
      run conditional '' baseProfiles ⊆ run conditional '' Set.univ ∧
      ¬ BoundedOn conditional 1 Set.univ := by
  have bound : BoundedOn conditional 1 baseProfiles := by
    intro f hf
    have same : f = mixed false 0 := Set.mem_singleton_iff.mp hf
    subst f
    exact Nat.le_refl 1
  have cover : Covers 1 baseProfiles Set.univ := covers_of_subset (Set.subset_univ _)
  refine ⟨bound, cover, observations_subset bound cover, fun all => ?_⟩
  have tooMany := all (mixed true 1) (Set.mem_univ _)
  exact (by decide : ¬ 2 ≤ 1) tooMany

/-- The third query is guarded by disagreement between two reads of the same cell. -/
def repeated : Client Mixed Bool :=
  .ask false (fun first =>
    .ask false (fun second =>
      if first = second then .done false else .ask true (fun _ => .done true)))

theorem repeated_run (f : Profile Mixed) :
    run repeated f = ([⟨false, f false⟩, ⟨false, f false⟩], false) := by
  simp [repeated, run]

theorem repeated_length (f : Profile Mixed) : (run repeated f).1.length = 2 := by
  rw [repeated_run]
  rfl

theorem repeated_certificate (f : Profile Mixed) :
    Certificate (fun g => (run repeated g).2) Set.univ f [] := by
  intro g _ _
  simp only [repeated_run]

theorem repeated_returns_subset_at_zero {F G : Set (Profile Mixed)} (cover : Covers 0 F G) :
    returns repeated F ⊆ returns repeated G :=
  behavior_image_subset_of_certificates (fun f _ => ⟨[], Nat.le_refl 0, repeated_certificate f⟩)
    (Set.subset_univ _) (Set.subset_univ _) cover

theorem repeated_observations_subset_at_one {F G : Set (Profile Mixed)} (cover : Covers 1 F G) :
    run repeated '' F ⊆ run repeated '' G := by
  rintro _ ⟨f, hf, rfl⟩
  obtain ⟨g, hg, agree⟩ := cover f hf [false] (Nat.le_refl 1)
  exact ⟨g, hg, by rw [repeated_run, repeated_run, agree false List.mem_cons_self]⟩

theorem repeated_observations_counterexample :
    let target : Set (Profile Mixed) := {mixed true 0}
    Covers 0 baseProfiles target ∧ ¬ (run repeated '' baseProfiles ⊆ run repeated '' target) := by
  let target : Set (Profile Mixed) := {mixed true 0}
  have cover : Covers 0 baseProfiles target :=
    (covers_zero_iff _ _).mpr (fun _ => ⟨mixed true 0, Set.mem_singleton _⟩)
  refine ⟨cover, fun included => ?_⟩
  have fromSource : run repeated (mixed false 0) ∈ run repeated '' baseProfiles :=
    ⟨mixed false 0, Set.mem_singleton _, rfl⟩
  obtain ⟨g, hg, same⟩ := included fromSource
  have chosen : g = mixed true 0 := Set.mem_singleton_iff.mp hg
  subst g
  rw [repeated_run, repeated_run] at same
  simp [mixed] at same

theorem zero_call_selection :
    let client : Client Mixed Bool := .done true
    returns client ∅ = ∅ ∧ returns client baseProfiles = {true} ∧
      Covers 0 (∅ : Set (Profile Mixed)) baseProfiles ∧ ¬ Covers 0 baseProfiles ∅ := by
  let client : Client Mixed Bool := .done true
  refine ⟨?_, ?_, fun _ member => member.elim, ?_⟩
  · apply Set.eq_empty_iff_forall_notMem.mpr
    rintro _ ⟨_, member, _⟩
    exact member
  · ext value
    constructor
    · rintro ⟨f, _, rfl⟩
      exact Set.mem_singleton _
    · intro member
      rw [Set.mem_singleton_iff] at member
      subst value
      exact ⟨mixed false 0, Set.mem_singleton _, rfl⟩
  · intro cover
    obtain ⟨_, member, _⟩ := cover (mixed false 0) (Set.mem_singleton _) [] (Nat.le_refl 0)
    exact member

end Minerva.Experiments.FutureEvidence.CallableObservationExamples

/-- info: 'Minerva.Experiments.FutureEvidence.CallableObservationExamples.Mixed' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CallableObservationExamples.Mixed

/-- info: 'Minerva.Experiments.FutureEvidence.CallableObservationExamples.mixed' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CallableObservationExamples.mixed

/-- info: 'Minerva.Experiments.FutureEvidence.CallableObservationExamples.baseProfiles' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CallableObservationExamples.baseProfiles

/-- info: 'Minerva.Experiments.FutureEvidence.CallableObservationExamples.conditional' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CallableObservationExamples.conditional

/-- info: 'Minerva.Experiments.FutureEvidence.CallableObservationExamples.conditional_runs' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CallableObservationExamples.conditional_runs

/-- info: 'Minerva.Experiments.FutureEvidence.CallableObservationExamples.conditional_forward_only' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CallableObservationExamples.conditional_forward_only

/-- info: 'Minerva.Experiments.FutureEvidence.CallableObservationExamples.repeated' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CallableObservationExamples.repeated

/-- info: 'Minerva.Experiments.FutureEvidence.CallableObservationExamples.repeated_run' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CallableObservationExamples.repeated_run

/-- info: 'Minerva.Experiments.FutureEvidence.CallableObservationExamples.repeated_length' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CallableObservationExamples.repeated_length

/-- info: 'Minerva.Experiments.FutureEvidence.CallableObservationExamples.repeated_certificate' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CallableObservationExamples.repeated_certificate

/-- info: 'Minerva.Experiments.FutureEvidence.CallableObservationExamples.repeated_returns_subset_at_zero' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CallableObservationExamples.repeated_returns_subset_at_zero

/-- info: 'Minerva.Experiments.FutureEvidence.CallableObservationExamples.repeated_observations_subset_at_one' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CallableObservationExamples.repeated_observations_subset_at_one

/-- info: 'Minerva.Experiments.FutureEvidence.CallableObservationExamples.repeated_observations_counterexample' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CallableObservationExamples.repeated_observations_counterexample

/-- info: 'Minerva.Experiments.FutureEvidence.CallableObservationExamples.zero_call_selection' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CallableObservationExamples.zero_call_selection
