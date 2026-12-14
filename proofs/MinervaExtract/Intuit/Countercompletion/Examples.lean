import Intuit.Countercompletion.Construction

namespace Intuit.CountercompletionExamples

open Aeneas Aeneas.Std Result intuit Countercompletion

private def empty {α : Type} : Slice α := ⟨[], by simp⟩

private def identity : Slice Std.Usize := ⟨[0#usize], by scalar_tac⟩

private def noSteps (closed : Bool) : rows.Rows := ⟨⟨[⟨0#usize, closed⟩], by scalar_tac⟩, empty⟩

private def duplicates (closed : Bool) : rows.Rows :=
  ⟨⟨[⟨3#usize, closed⟩], by scalar_tac⟩, ⟨[none, some 0#usize, some 0#usize], by scalar_tac⟩⟩

private def point (R : rows.Rows) : presentation.Presentation :=
  ⟨⟨R, ⟨1#usize, ⟨[true], by scalar_tac⟩⟩⟩, 0#usize, empty⟩

private def limits (work : Std.Usize) : error.Limits := ⟨1#usize, 0#usize, 0#usize, 3#usize, work⟩

private theorem noSteps_valid (closed : Bool) : Intuit.Rows.Valid (noSteps closed) := by
  simp [Intuit.Rows.Valid, Intuit.Rows.PrefixAt, Intuit.Rows.TargetAt,
    Intuit.Rows.header, Intuit.Rows.boundary, noSteps, empty]

private theorem duplicates_valid (closed : Bool) : Intuit.Rows.Valid (duplicates closed) := by
  simp [Intuit.Rows.Valid, Intuit.Rows.PrefixAt, Intuit.Rows.TargetAt,
    Intuit.Rows.header, Intuit.Rows.boundary, duplicates]
  intro slot inside target entry
  have positions : slot = 0 ∨ slot = 1 ∨ slot = 2 := by omega
  rcases positions with rfl | rfl | rfl <;> simp_all
  all_goals subst target; rfl

private theorem point_valid (R : rows.Rows) (valid : Intuit.Rows.Valid R)
    (one : R.prefixes.val.length = 1) : Presentation.Valid (point R) := by
  refine ⟨valid, ⟨rfl, ?_, ?_, ?_, ?_⟩, ?_⟩
  · apply UScalar.eq_of_val_eq
    change 1 = R.prefixes.val.length
    exact one.symm
  · simp [point, one]
  · simp [point, one]
  · intro source target
    have first : source.val = 0 := by
      have bound : source.val < R.prefixes.val.length := source.isLt
      omega
    have second : target.val = 0 := by
      have bound : target.val < R.prefixes.val.length := target.isLt
      omega
    have same : target = source := Fin.ext (second.trans first.symm)
    subst target
    have diagonal := MinervaOrder.Intuitionistic.Finite.Reachability.stage_refl
      (MinervaOrder.Intuitionistic.Finite.Reachability.edges (Intuit.Rows.semantic R valid))
      R.prefixes.val.length source
    simpa only [point, first, Nat.zero_mul, Nat.add_zero, List.getD_cons_zero] using diagonal.symm
  · simp [Presentation.rawModel, point, empty, Intuit.Model.Valid, Intuit.Frame.Valid,
      Intuit.Frame.TransitiveAt, Intuit.Frame.access, Intuit.Model.PersistentAt]

private theorem empty_admissible (closed : Bool) :
    Countercompletion.Valid ⟨point (noSteps closed), point (noSteps false), identity⟩ := by
  apply (valid_iff_checks _ (point_valid _ (noSteps_valid closed) rfl)
    (point_valid _ (noSteps_valid false) rfl) rfl rfl).mpr
  simp [EmbeddingAt, DistinctAt, WorldAt, AtomsAt, Recorded, RecordedAt, ClosedIf, Closed,
    ClosedAt, mapped, identity, point, noSteps, Intuit.Rows.header, Intuit.Rows.boundary]

theorem one_world_exact_budget (closed : Bool) :
    completion.Completion.new (point (noSteps closed)) (point (noSteps false)) identity (limits 2#usize) =
      ok (.Ok ⟨point (noSteps closed), point (noSteps false), identity⟩) := by
  apply (new_eq_ok_iff _ _ _ (point_valid _ (noSteps_valid closed) rfl)
    (point_valid _ (noSteps_valid false) rfl) _ _).mpr
  refine ⟨rfl, ?_, ?_, empty_admissible closed, ?_⟩
  · simp [WithinLimits, point, noSteps, empty, limits]
  · simp [WithinLimits, point, noSteps, empty, limits]
  · cases closed <;> decide

theorem one_world_short_budget (closed : Bool) :
    ¬∃ C, completion.Completion.new (point (noSteps closed)) (point (noSteps false)) identity (limits 1#usize) =
      ok (.Ok C) := by
  rintro ⟨C, constructed⟩
  obtain ⟨rfl, ready⟩ := (new_eq_ok_iff _ _ _ (point_valid _ (noSteps_valid closed) rfl)
    (point_valid _ (noSteps_valid false) rfl) _ _).mp constructed
  have required : work ⟨point (noSteps closed), point (noSteps false), identity⟩ = 2 := by
    cases closed <;> rfl
  have enough := ready.2.2.2
  rw [required] at enough
  change 2 ≤ 1 at enough
  omega

theorem duplicate_work_retains_disabled_slots :
    recordedWork ⟨point (duplicates false), point (duplicates false), identity⟩ 0 = 9 ∧
      closedWork ⟨point (duplicates true), point (duplicates false), identity⟩ 0 = 9 ∧
      work ⟨point (duplicates false), point (duplicates false), identity⟩ = 11 ∧
      work ⟨point (duplicates true), point (duplicates false), identity⟩ = 20 := ⟨rfl, rfl, rfl, rfl⟩

private theorem duplicated_admissible (closed : Bool) :
    Countercompletion.Valid ⟨point (duplicates closed), point (duplicates false), identity⟩ := by
  apply (valid_iff_checks _ (point_valid _ (duplicates_valid closed) rfl)
    (point_valid _ (duplicates_valid false) rfl) rfl rfl).mpr
  constructor
  · simp [EmbeddingAt, DistinctAt, mapped, identity, point]
  · intro world inside
    have sameWorld : world = 0 := by change world < 1 at inside; omega
    subst world
    refine ⟨by simp [AtomsAt, point], ?_, ?_⟩
    · intro slot _ upper target entry
      change slot < 3 at upper
      have sameTarget : target = 0#usize := by
        have positions : slot = 0 ∨ slot = 1 ∨ slot = 2 := by omega
        rcases positions with rfl | rfl | rfl <;> simp_all [point, duplicates]
      subst target
      exact ⟨1, by change 0 ≤ 1; omega, by change 1 < 3; omega, rfl⟩
    · intro _ slot _ upper target entry
      change slot < 3 at upper
      have sameTarget : target = 0#usize := by
        have positions : slot = 0 ∨ slot = 1 ∨ slot = 2 := by omega
        rcases positions with rfl | rfl | rfl <;> simp_all [point, duplicates]
      subst target
      exact ⟨1, by change 0 ≤ 1; omega, by change 1 < 3; omega, 0#usize, rfl, rfl⟩

theorem duplicated_constructor_exact_budget (closed : Bool) :
    completion.Completion.new (point (duplicates closed)) (point (duplicates false)) identity
      (limits (if closed then 20#usize else 11#usize)) =
      ok (.Ok ⟨point (duplicates closed), point (duplicates false), identity⟩) := by
  apply (new_eq_ok_iff _ _ _ (point_valid _ (duplicates_valid closed) rfl)
    (point_valid _ (duplicates_valid false) rfl) _ _).mpr
  refine ⟨rfl, ?_, ?_, duplicated_admissible closed, ?_⟩
  · simp [WithinLimits, point, duplicates, empty, limits]
  · simp [WithinLimits, point, duplicates, empty, limits]
  · cases closed <;> decide

theorem closed_row_rejects_extra_self_edge :
    ¬∃ C, completion.Completion.new (point (noSteps true)) (point (duplicates false)) identity
      (limits 20#usize) = ok (.Ok C) := by
  rintro ⟨C, constructed⟩
  obtain ⟨rfl, ready⟩ := (new_eq_ok_iff _ _ _ (point_valid _ (noSteps_valid true) rfl)
    (point_valid _ (duplicates_valid false) rfl) _ _).mp constructed
  have closed := (ready.2.2.1.worlds 0 (by decide)).2.2 rfl 1 (by decide) (by decide) 0#usize rfl
  simp [MappedMember, point, noSteps, Intuit.Rows.header, Intuit.Rows.boundary] at closed

theorem open_row_allows_extra_self_edge :
    completion.Completion.new (point (noSteps false)) (point (duplicates false)) identity (limits 2#usize) =
      ok (.Ok ⟨point (noSteps false), point (duplicates false), identity⟩) := by
  have observed := point_valid _ (noSteps_valid false) rfl
  have proposed := point_valid _ (duplicates_valid false) rfl
  apply (new_eq_ok_iff _ _ _ observed proposed _ _).mpr
  refine ⟨rfl, ?_, ?_, ?_, by decide⟩
  · simp [WithinLimits, point, noSteps, empty, limits]
  · simp [WithinLimits, point, duplicates, empty, limits]
  · apply (valid_iff_checks _ observed proposed rfl rfl).mpr
    simp [EmbeddingAt, DistinctAt, WorldAt, AtomsAt, Recorded, RecordedAt, ClosedIf,
      mapped, identity, point, noSteps, Intuit.Rows.header, Intuit.Rows.boundary]

theorem observed_limit_precedes_candidate_checks (candidate : presentation.Presentation)
    (embedding : Slice Std.Usize) :
    completion.Completion.new (point (noSteps false)) candidate embedding
      ⟨0#usize, 0#usize, 0#usize, 0#usize, 0#usize⟩ = ok (.Err (.Refused (.Budget .Worlds))) := rfl

theorem empty_embedding_rejects_before_work :
    completion.Completion.new (point (noSteps false)) (point (noSteps false)) empty (limits 0#usize) =
      ok (.Err (.Rejected (.EmbeddingLength 1#usize 0#usize))) := rfl

theorem alias_cannot_construct (observation candidate : presentation.Presentation)
    (observed : Presentation.Valid observation) (proposed : Presentation.Valid candidate)
    (limits : error.Limits) (raw : Slice Std.Usize) (duplicated : raw.val = [0#usize, 0#usize]) :
    ¬∃ C, completion.Completion.new observation candidate raw limits = ok (.Ok C) := by
  rintro ⟨C, constructed⟩
  obtain ⟨rfl, ready⟩ := (new_eq_ok_iff _ _ _ observed proposed _ _).mp constructed
  have different := (ready.2.2.1.toShape.embedding_valid 1 (by simp [duplicated])).2 0 (by omega)
  exact different (by simp [duplicated])

theorem outside_target_cannot_construct (observation candidate : presentation.Presentation)
    (observed : Presentation.Valid observation) (proposed : Presentation.Valid candidate)
    (limits : error.Limits) (raw : Slice Std.Usize) (world : ℕ) (inside : world < raw.val.length)
    (outside : candidate.reachability.frame.worlds.val ≤ (raw.val.getD world 0#usize).val) :
    ¬∃ C, completion.Completion.new observation candidate raw limits = ok (.Ok C) := by
  rintro ⟨C, constructed⟩
  obtain ⟨rfl, ready⟩ := (new_eq_ok_iff _ _ _ observed proposed _ _).mp constructed
  exact Nat.not_lt_of_ge outside (ready.2.2.1.toShape.embedding_valid world inside).1

-- Constructor evidence cannot certify a substituted return value.
example (observation candidate : presentation.Presentation) (raw : Slice Std.Usize)
    (_observed : Presentation.Valid observation) (_proposed : Presentation.Valid candidate)
    (limits : error.Limits) (C _other : completion.Completion)
    (_constructed : completion.Completion.new observation candidate raw limits = ok (.Ok C)) : True := by
  fail_if_success
    have wrong := valid_of_new observation candidate raw _observed _proposed limits _other _constructed
  trivial

end Intuit.CountercompletionExamples

/-- info: 'Intuit.CountercompletionExamples.one_world_exact_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.CountercompletionExamples.one_world_exact_budget

/-- info: 'Intuit.CountercompletionExamples.one_world_short_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.CountercompletionExamples.one_world_short_budget

/-- info: 'Intuit.CountercompletionExamples.duplicate_work_retains_disabled_slots' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Intuit.CountercompletionExamples.duplicate_work_retains_disabled_slots

/-- info: 'Intuit.CountercompletionExamples.duplicated_constructor_exact_budget' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Intuit.CountercompletionExamples.duplicated_constructor_exact_budget

/-- info: 'Intuit.CountercompletionExamples.closed_row_rejects_extra_self_edge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Intuit.CountercompletionExamples.closed_row_rejects_extra_self_edge

/-- info: 'Intuit.CountercompletionExamples.open_row_allows_extra_self_edge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Intuit.CountercompletionExamples.open_row_allows_extra_self_edge

/-- info: 'Intuit.CountercompletionExamples.observed_limit_precedes_candidate_checks' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Intuit.CountercompletionExamples.observed_limit_precedes_candidate_checks

/-- info: 'Intuit.CountercompletionExamples.empty_embedding_rejects_before_work' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Intuit.CountercompletionExamples.empty_embedding_rejects_before_work

/-- info: 'Intuit.CountercompletionExamples.alias_cannot_construct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.CountercompletionExamples.alias_cannot_construct

/-- info: 'Intuit.CountercompletionExamples.outside_target_cannot_construct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Intuit.CountercompletionExamples.outside_target_cannot_construct
