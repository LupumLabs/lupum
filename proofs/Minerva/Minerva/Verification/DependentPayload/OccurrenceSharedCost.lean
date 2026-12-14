import DependentPayload.OccurrenceShared.Funs

/-! The generated meter counts explicit source operations, including refusal.
These equations say nothing about CPU instructions or allocator behavior. -/

namespace Minerva.Verification.DependentPayload.OccurrenceShared.Cost

open Aeneas Aeneas.Std Result WP dependent_occurrence_shared

def total (work : Work) : Nat :=
  work.metadata.val + work.table_reads.val + work.nodes.val + work.input_tags.val +
    work.tag_writes.val + work.route_cases.val + work.key_tags.val + work.field_reads.val +
    work.packet_ops.val + work.frame_writes.val

def counter (work : Work) : Charge → Usize
  | .Metadata => work.metadata
  | .Table => work.table_reads
  | .Node => work.nodes
  | .Input => work.input_tags
  | .TagWrite => work.tag_writes
  | .RouteCase => work.route_cases
  | .KeyTag => work.key_tags
  | .Field => work.field_reads
  | .Packet => work.packet_ops
  | .Frame => work.frame_writes

def chargedWork (work : Work) (charge : Charge) (spent count : Usize) : Work :=
  match charge with
  | .Metadata => { work with spent, metadata := count }
  | .Table => { work with spent, table_reads := count }
  | .Node => { work with spent, nodes := count }
  | .Input => { work with spent, input_tags := count }
  | .TagWrite => { work with spent, tag_writes := count }
  | .RouteCase => { work with spent, route_cases := count }
  | .KeyTag => { work with spent, key_tags := count }
  | .Field => { work with spent, field_reads := count }
  | .Packet => { work with spent, packet_ops := count }
  | .Frame => { work with spent, frame_writes := count }

def Valid (meter : Meter) : Prop :=
  meter.work.spent.val = total meter.work ∧
    meter.work.spent.val + meter.remaining.val ≤ Usize.max

theorem initial_valid (work : Work) (remaining : Usize)
    (initialized : dependent_occurrence_shared.empty_work = ok work) : Valid ⟨work, remaining⟩ := by
  simp only [dependent_occurrence_shared.empty_work, Result.ok.injEq] at initialized
  subst work
  constructor
  · rfl
  · change 0 + remaining.val ≤ Usize.max
    scalar_tac

theorem counter_le_total (work : Work) (charge : Charge) :
    (counter work charge).val ≤ total work := by
  cases charge <;> simp only [counter, total] <;> omega

theorem chargedWork_total (work : Work) (charge : Charge) (spent count : Usize)
    (increment : count.val = (counter work charge).val + 1) :
    total (chargedWork work charge spent count) = total work + 1 := by
  cases charge <;> simp only [counter] at increment <;>
    simp only [chargedWork, total] <;> omega

theorem tick_resource (meter : Meter) (charge : Charge) (empty : meter.remaining = 0#usize) :
    dependent_occurrence_shared.tick meter charge = ok (.Err .Resource, meter) := by
  simp [dependent_occurrence_shared.tick, empty]

theorem tick_success (meter : Meter) (charge : Charge) (valid : Valid meter)
    (funded : 0 < meter.remaining.val) :
    ∃ next, dependent_occurrence_shared.tick meter charge = ok (.Ok (), next) ∧
      Valid next ∧ next.work.spent.val = meter.work.spent.val + 1 ∧
      next.remaining.val + 1 = meter.remaining.val := by
  have bound := counter_le_total meter.work charge
  have spentBound : meter.work.spent.val + 1 ≤ Usize.max := by
    have := valid.2
    omega
  have counterBound : (counter meter.work charge).val + 1 ≤ Usize.max := by
    have := valid.1
    omega
  obtain ⟨remaining, sub, remainingVal⟩ := spec_imp_exists
    (Usize.sub_spec (x := meter.remaining) (y := 1#usize) (by scalar_tac))
  obtain ⟨spent, addSpent, spentVal⟩ := spec_imp_exists
    (Usize.add_spec (x := meter.work.spent) (y := 1#usize) (by simpa using spentBound))
  obtain ⟨count, addCount, countVal⟩ := spec_imp_exists
    (Usize.add_spec (x := counter meter.work charge) (y := 1#usize) (by simpa using counterBound))
  have notEmpty : meter.remaining ≠ 0#usize := by scalar_tac
  have rest : remaining.val + 1 = meter.remaining.val := by
    have : remaining.val = meter.remaining.val - 1 := by simpa using remainingVal.1
    omega
  have spentEq : spent.val = meter.work.spent.val + 1 := by simpa using spentVal
  have countEq : count.val = (counter meter.work charge).val + 1 := by simpa using countVal
  have spentField : (chargedWork meter.work charge spent count).spent = spent := by cases charge <;> rfl
  refine ⟨⟨chargedWork meter.work charge spent count, remaining⟩, ?_, ?_, ?_, rest⟩
  · cases charge <;>
      simp_all [dependent_occurrence_shared.tick, chargedWork, counter]
  · constructor
    · change (chargedWork meter.work charge spent count).spent.val = total (chargedWork meter.work charge spent count)
      rw [spentField, chargedWork_total meter.work charge spent count countEq]
      exact spentEq.trans (congrArg (· + 1) valid.1)
    · have := valid.2
      change (chargedWork meter.work charge spent count).spent.val + remaining.val ≤ Usize.max
      rw [spentField]
      omega
  · change (chargedWork meter.work charge spent count).spent.val = meter.work.spent.val + 1
    cases charge <;> exact spentEq

theorem tick_total (meter : Meter) (charge : Charge) (valid : Valid meter) :
    ∃ result next, dependent_occurrence_shared.tick meter charge = ok (result, next) ∧
      Valid next ∧ next.remaining.val ≤ meter.remaining.val := by
  by_cases empty : meter.remaining = 0#usize
  · exact ⟨.Err .Resource, meter, tick_resource meter charge empty, valid, Nat.le_refl _⟩
  · obtain ⟨next, equation, nextValid, _, remaining⟩ := tick_success meter charge valid (by scalar_tac)
    exact ⟨.Ok (), next, equation, nextValid, by omega⟩

theorem tick_conserves (meter : Meter) (charge : Charge) (valid : Valid meter) :
    ∃ result next, dependent_occurrence_shared.tick meter charge = ok (result, next) ∧
      Valid next ∧ next.work.spent.val + next.remaining.val =
        meter.work.spent.val + meter.remaining.val := by
  by_cases empty : meter.remaining = 0#usize
  · exact ⟨.Err .Resource, meter, tick_resource meter charge empty, valid, rfl⟩
  · obtain ⟨next, equation, nextValid, spent, remaining⟩ := tick_success meter charge valid (by scalar_tac)
    exact ⟨.Ok (), next, equation, nextValid, by omega⟩

theorem tick_accounted (meter : Meter) (charge : Charge) (valid : Valid meter) :
    ∃ result next, dependent_occurrence_shared.tick meter charge = ok (result, next) ∧
      Valid next ∧ next.remaining.val ≤ meter.remaining.val ∧
      next.work.spent.val + next.remaining.val = meter.work.spent.val + meter.remaining.val ∧
      (∀ error, result = .Err error → error = .Resource) := by
  by_cases empty : meter.remaining = 0#usize
  · exact ⟨.Err .Resource, meter, tick_resource meter charge empty, valid,
      Nat.le_refl _, rfl, by intro error same; cases same; rfl⟩
  · obtain ⟨next, equation, nextValid, spent, remaining⟩ := tick_success meter charge valid (by scalar_tac)
    exact ⟨.Ok (), next, equation, nextValid, by omega, by omega,
      by intro error impossible; cases impossible⟩

end Minerva.Verification.DependentPayload.OccurrenceShared.Cost

/- Exact public declaration axiom guards. -/

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Cost.total' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Cost.total

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Cost.counter' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Cost.counter

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Cost.chargedWork' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Cost.chargedWork

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Cost.Valid' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Cost.Valid

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Cost.initial_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Cost.initial_valid

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Cost.counter_le_total' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Cost.counter_le_total

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Cost.chargedWork_total' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Cost.chargedWork_total

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Cost.tick_resource' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Cost.tick_resource

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Cost.tick_success' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Cost.tick_success

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Cost.tick_total' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Cost.tick_total

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Cost.tick_conserves' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Cost.tick_conserves

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Cost.tick_accounted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Cost.tick_accounted
