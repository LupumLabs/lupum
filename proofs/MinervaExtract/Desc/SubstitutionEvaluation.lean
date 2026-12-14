import Desc.Substitution
import Desc.StoreEvaluation

open Aeneas Aeneas.Std Result ControlFlow Error WP
open affectio

namespace Desc

/-- Interpretation requires a pure coordinate in the supplied environment. -/
def coordinateValue (env : Slice Bool) (term : desc.Term)
    (h : coordinateFits env.val.length term = true) : Bool := by
  cases term with
  | Constant bit => exact bit
  | Axis axis => exact env.val[axis.val]'(by simpa [coordinateFits] using h)
  | Last | Witness | Allowance => simp [coordinateFits] at h

def Substitution.environment {source target : Std.Usize} {sigma : Slice desc.Term}
    (hs : Substitution source target sigma) (env : Slice Bool)
    (hlen : env.val.length = source.val) : Slice Bool :=
  ⟨sigma.val.pmap (coordinateValue env)
    (fun term hm => by simpa [hlen] using hs.coordinates term hm),
    by simpa using sigma.property⟩

theorem Substitution.environment_length {source target : Std.Usize} {sigma : Slice desc.Term}
    (hs : Substitution source target sigma) (env : Slice Bool)
    (hlen : env.val.length = source.val) :
    (hs.environment env hlen).val.length = target.val := by
  simpa [Substitution.environment] using hs.arity

theorem coordinate_read (env : Slice Bool) (term : desc.Term)
    (h : coordinateFits env.val.length term = true) (prior : desc.Packet) (state : desc.State) :
    desc.read term env prior state = ok (coordinateValue env term h) := by
  cases term with
  | Constant bit => rfl
  | Axis axis =>
    obtain ⟨_, hr, rfl⟩ := spec_imp_exists
      (Slice.index_usize_spec env axis (by simpa [coordinateFits] using h))
    exact hr
  | Last | Witness | Allowance => simp [coordinateFits] at h

theorem coordinate_evaluate (env : Slice Bool) (term : desc.Term)
    (h : coordinateFits env.val.length term = true) (prior : Option desc.Packet) (state : desc.State) :
    desc.Term.evaluate term env prior state = ok (.Ok (coordinateValue env term h)) := by
  cases term with
  | Constant bit => rfl
  | Axis axis =>
    have hi : axis.val < env.val.length := by simpa [coordinateFits] using h
    simp only [desc.Term.evaluate, slice_get, List.getElem?_eq_getElem hi, bind_tc_ok, coordinateValue]
  | Last | Witness | Allowance => simp [coordinateFits] at h

/-- Public term evaluation retains missing-prior and stale-view refusals. -/
theorem term_evaluate_reindex {source target : Std.Usize} {sigma : Slice desc.Term}
    (hs : Substitution source target sigma) (env : Slice Bool)
    (hlen : env.val.length = source.val) (term : desc.Term) (ht : ScopedTerm target.val term)
    (prior : Option desc.Packet) (state : desc.State) :
    (do let mapped ← desc.Term.reindex term sigma
        desc.Term.evaluate mapped env prior state) =
      desc.Term.evaluate term (hs.environment env hlen) prior state := by
  rw [term_reindex, bind_tc_ok]
  cases term with
  | Axis axis =>
    have hi : axis.val < sigma.val.length := by simpa [hs.arity, ScopedTerm] using ht
    have he : axis.val < (hs.environment env hlen).val.length := by
      simpa [hs.environment_length, ScopedTerm] using ht
    have hc : coordinateFits env.val.length sigma.val[axis.val] = true := by
      simpa [hlen] using hs.coordinates _ (List.getElem_mem hi)
    simp only [reindexTerm, List.getElem?_eq_getElem hi, Option.getD_some]
    rw [coordinate_evaluate env _ hc prior state]
    simp only [desc.Term.evaluate, slice_get, bind_tc_ok]
    rw [List.getElem?_eq_getElem he]
    simp only [Substitution.environment, List.getElem_pmap]
  | Constant | Last | Witness | Allowance => rfl

theorem read_reindex {source target : Std.Usize} {sigma : Slice desc.Term}
    (hs : Substitution source target sigma) (env : Slice Bool)
    (hlen : env.val.length = source.val) (term : desc.Term) (ht : ScopedTerm target.val term)
    (prior : desc.Packet) (state : desc.State) :
    desc.read (reindexTerm sigma term) env prior state =
      desc.read term (hs.environment env hlen) prior state := by
  cases term with
  | Axis axis =>
    have hi : axis.val < sigma.val.length := by simpa [hs.arity, ScopedTerm] using ht
    have he : axis.val < (hs.environment env hlen).val.length := by
      simpa [hs.environment_length, ScopedTerm] using ht
    have hc : coordinateFits env.val.length sigma.val[axis.val] = true := by
      simpa [hlen] using hs.coordinates _ (List.getElem_mem hi)
    simp only [reindexTerm, List.getElem?_eq_getElem hi, Option.getD_some,
      coordinate_read env _ hc prior state]
    obtain ⟨_, hr, rfl⟩ := spec_imp_exists (Slice.index_usize_spec (hs.environment env hlen) axis he)
    rw [desc.read, hr]
    simp only [Substitution.environment, List.getElem_pmap]
  | Constant | Last | Witness | Allowance => rfl

theorem primitive_reindex {source target : Std.Usize} {sigma : Slice desc.Term}
    (hs : Substitution source target sigma) (env : Slice Bool)
    (hlen : env.val.length = source.val) (step : desc.Step) (ht : ScopedTerm target.val step.term)
    (prior : desc.Packet) (state : desc.State) :
    desc.primitive (reindexStep sigma step) env prior state =
      desc.primitive step (hs.environment env hlen) prior state := by
  simp only [desc.primitive, reindexStep]
  rw [read_reindex hs env hlen step.term ht]

theorem primitive_trace_reindex {source target : Std.Usize} {sigma : Slice desc.Term}
    (hs : Substitution source target sigma) (env : Slice Bool)
    (hlen : env.val.length = source.val) (step : desc.Step) (ht : ScopedTerm target.val step.term)
    (prior : desc.Packet) (state : desc.State) (result : desc.StepResult) :
    PrimitiveTrace (reindexStep sigma step) env prior state result ↔
      PrimitiveTrace step (hs.environment env hlen) prior state result := by
  unfold PrimitiveTrace
  rw [show (reindexStep sigma step).term = reindexTerm sigma step.term from rfl,
    read_reindex hs env hlen step.term ht]
  rfl

theorem ExecutionPrefix.reindex {program mapped : desc.Program} {source : Std.Usize}
    {sigma : Slice desc.Term} (hs : Substitution source program.arity sigma)
    (hp : Scoped program) (hm : Reindexed source sigma program mapped)
    (env : Slice Bool) (hlen : env.val.length = source.val)
    {initial state : desc.State} {index : Nat} {prior : desc.Packet}
    {history : List desc.Packet} {trace : List desc.Event} {stopped : Option desc.Outcome}
    (h : ExecutionPrefix program (hs.environment env hlen) initial index state prior history trace stopped) :
    ExecutionPrefix mapped env initial index state prior history trace stopped := by
  have hlength : mapped.steps.val.length = program.steps.val.length := by simp [hm.2]
  induction h with
  | start => exact .start
  | @returned index before prior history trace packet after previous hi step ih =>
    apply ih.returned (by omega)
    simpa only [hm.2, List.getElem_map] using
      (primitive_trace_reindex hs env hlen _ (hp _ (List.getElem_mem hi)) prior before _).mpr step
  | @stopped index before prior history trace outcome previous hi step ih =>
    apply ih.stopped (by omega)
    simpa only [hm.2, List.getElem_map] using
      (primitive_trace_reindex hs env hlen _ (hp _ (List.getElem_mem hi)) prior before _).mpr step

theorem RunProvenance.reindex {program mapped : desc.Program} {source : Std.Usize}
    {sigma : Slice desc.Term} (hs : Substitution source program.arity sigma)
    (hp : Scoped program) (hm : Reindexed source sigma program mapped)
    (env : Slice Bool) (hlen : env.val.length = source.val)
    {initial : desc.State} {outcome : desc.Outcome}
    (h : RunProvenance program (hs.environment env hlen) initial outcome) :
    RunProvenance mapped env initial outcome := by
  obtain ⟨index, state, prior, stopped, hpath, hfinish⟩ := h
  refine ⟨index, state, prior, stopped, hpath.reindex hs hp hm env hlen, ?_⟩
  cases stopped <;> simpa [hm.2] using hfinish

theorem RunState.reindex {program mapped : desc.Program} {source : Std.Usize}
    {sigma : Slice desc.Term} (hs : Substitution source program.arity sigma)
    (hp : Scoped program) (hm : Reindexed source sigma program mapped)
    (env : Slice Bool) (hlen : env.val.length = source.val)
    {initial after : desc.State} {outcome : desc.Outcome}
    (h : RunState program (hs.environment env hlen) initial outcome after) :
    RunState mapped env initial outcome after := by
  obtain ⟨index, state, prior, stopped, hpath, hfinish, ht⟩ := h
  refine ⟨index, state, prior, stopped, hpath.reindex hs hp hm env hlen, ?_, ht⟩
  cases stopped <;> simpa [hm.2] using hfinish

theorem run_loop_reindex {program mapped : desc.Program} {source : Std.Usize}
    {sigma : Slice desc.Term} (hs : Substitution source program.arity sigma)
    (hp : Scoped program) (hm : Reindexed source sigma program mapped)
    (env : Slice Bool) (hlen : env.val.length = source.val) :
    desc.run_admitted_loop mapped env =
      desc.run_admitted_loop program (hs.environment env hlen) := by
  funext key epoch bits allowance live value view witness history trace index stopped
  unfold desc.run_admitted_loop
  congr 1
  funext q
  rcases q with ⟨key, epoch, bits, allowance, live, value, view, witness, history, trace, index, stopped⟩
  have hlength : mapped.steps.val.length = program.steps.val.length := by simp [hm.2]
  have hlen_steps : alloc.vec.Vec.len mapped.steps = alloc.vec.Vec.len program.steps :=
    UScalar.eq_of_val_eq (by simpa using hlength)
  simp only [desc.run_admitted_loop.body, hlen_steps]
  by_cases hlt : index.val < program.steps.val.length
  · have hn : index < alloc.vec.Vec.len program.steps := by simpa using hlt
    simp only [if_pos hn]
    cases stopped with
    | some outcome => rfl
    | none =>
      simp only [show core.option.Option.is_none (none : Option desc.Outcome) = true from rfl,
        if_true, vec_index _ _ hlt, vec_index mapped.steps index (by omega), bind_tc_ok,
        state_clone]
      have hstep : mapped.steps.val[index.val] = reindexStep sigma program.steps.val[index.val] := by
        simp only [hm.2, List.getElem_map]
        rfl
      simp only [hstep]
      erw [primitive_reindex hs env hlen _ (hp _ (List.getElem_mem hlt))]
  · have hn : ¬ index < alloc.vec.Vec.len program.steps := by simpa using hlt
    simp only [if_neg hn]

/-- Equality of generated results retains failures and divergence as well as returned outcomes. -/
theorem run_reindex {program mapped : desc.Program} {source : Std.Usize}
    {sigma : Slice desc.Term} (hs : Substitution source program.arity sigma)
    (hp : Scoped program) (hm : Reindexed source sigma program mapped)
    (env : Slice Bool) (hlen : env.val.length = source.val) (state : desc.State) :
    desc.run_admitted mapped env state =
      desc.run_admitted program (hs.environment env hlen) state := by
  simp only [desc.run_admitted, run_loop_reindex hs hp hm env hlen]

/-- A fitting source environment preserves the complete outcome, including closed-state refusal. -/
theorem evaluate_reindex {program mapped : desc.Program} {source : Std.Usize}
    {sigma : Slice desc.Term} (hs : Substitution source program.arity sigma)
    (hp : Scoped program) (hm : Reindexed source sigma program mapped)
    (env : Slice Bool) (hlen : env.val.length = source.val) (state : desc.State) :
    desc.evaluate mapped env state =
      desc.evaluate program (hs.environment env hlen) state := by
  have hslen : Slice.len env = mapped.arity :=
    UScalar.eq_of_val_eq (by simpa [hm.1] using hlen)
  have htlen : Slice.len (hs.environment env hlen) = program.arity :=
    UScalar.eq_of_val_eq (by simpa using hs.environment_length env hlen)
  simp only [desc.evaluate, hslen, htlen, bne_self_eq_false, Bool.false_eq_true, if_false,
    run_reindex hs hp hm env hlen]

/-- Substitution preserves the entire store call, including lease changes and private fault state. -/
theorem store_run_reindex {program mapped : desc.Program} {source : Std.Usize}
    {sigma : Slice desc.Term} (hs : Substitution source program.arity sigma)
    (hp : Scoped program) (hm : Reindexed source sigma program mapped)
    (env : Slice Bool) (hlen : env.val.length = source.val)
    (store : desc.Store) (handle : desc.Handle) :
    desc.Store.run store mapped handle env =
      desc.Store.run store program handle (hs.environment env hlen) := by
  have hslen : Slice.len env = mapped.arity :=
    UScalar.eq_of_val_eq (by simpa [hm.1] using hlen)
  have htlen : Slice.len (hs.environment env hlen) = program.arity :=
    UScalar.eq_of_val_eq (by simpa using hs.environment_length env hlen)
  simp only [desc.Store.run, hslen, htlen, bne_self_eq_false, Bool.false_eq_true, if_false,
    run_reindex hs hp hm env hlen]

theorem reindex_room {program mapped : desc.Program} {source : Std.Usize}
    {sigma : Slice desc.Term} (hm : Reindexed source sigma program mapped) (state : desc.State) :
    EvaluationRoom mapped state ↔ EvaluationRoom program state := by
  have hlength : mapped.steps.val.length = program.steps.val.length := by simp [hm.2]
  constructor <;> rintro ⟨hp, ht⟩ <;> exact ⟨by simpa [hlength] using hp, by simpa [hlength] using ht⟩

theorem reindex_store_room {program mapped : desc.Program} {source : Std.Usize}
    {sigma : Slice desc.Term} (hm : Reindexed source sigma program mapped)
    (store : desc.Store) (state : desc.State) :
    StoreRunRoom store mapped state ↔ StoreRunRoom store program state := by
  have hlength : mapped.steps.val.length = program.steps.val.length := by simp [hm.2]
  constructor <;> rintro ⟨hp, ht⟩ <;> exact ⟨by simpa [hlength] using hp, by simpa [hlength] using ht⟩

/-- Actual successful admission and reindexing commute with the actual evaluator. -/
theorem admitted_reindex_evaluate {arity source : Std.Usize} {steps : alloc.vec.Vec desc.Step}
    {program : desc.Program} (ha : desc.Program.new arity steps = ok (.Ok program))
    {sigma : Slice desc.Term} (hs : Substitution source program.arity sigma)
    (env : Slice Bool) (hlen : env.val.length = source.val) :
    ∃ mapped, desc.Program.reindex program source sigma = ok (.Ok mapped) ∧
      desc.Program.new mapped.arity mapped.steps = ok (.Ok mapped) ∧ ∀ state,
        desc.evaluate mapped env state = desc.evaluate program (hs.environment env hlen) state := by
  obtain ⟨mapped, hr, hm⟩ := reindex_ok hs
  have hp := admitted_scoped ha
  exact ⟨mapped, hr, reindex_admitted ha hs hm, evaluate_reindex hs hp hm env hlen⟩

theorem admitted_reindex_store {arity source : Std.Usize} {steps : alloc.vec.Vec desc.Step}
    {program : desc.Program} (ha : desc.Program.new arity steps = ok (.Ok program))
    {sigma : Slice desc.Term} (hs : Substitution source program.arity sigma)
    (env : Slice Bool) (hlen : env.val.length = source.val) :
    ∃ mapped, desc.Program.reindex program source sigma = ok (.Ok mapped) ∧
      ∀ store handle, desc.Store.run store mapped handle env =
        desc.Store.run store program handle (hs.environment env hlen) := by
  obtain ⟨mapped, hr, hm⟩ := reindex_ok hs
  exact ⟨mapped, hr, store_run_reindex hs (admitted_scoped ha) hm env hlen⟩

end Desc

/-- info: 'Desc.coordinateValue' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.coordinateValue

/-- info: 'Desc.Substitution.environment' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Substitution.environment

/-- info: 'Desc.Substitution.environment_length' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Substitution.environment_length

/-- info: 'Desc.coordinate_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.coordinate_read

/-- info: 'Desc.coordinate_evaluate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.coordinate_evaluate

/-- info: 'Desc.term_evaluate_reindex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.term_evaluate_reindex

/-- info: 'Desc.read_reindex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.read_reindex

/-- info: 'Desc.primitive_reindex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.primitive_reindex

/-- info: 'Desc.primitive_trace_reindex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.primitive_trace_reindex

/-- info: 'Desc.ExecutionPrefix.reindex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.ExecutionPrefix.reindex

/-- info: 'Desc.RunProvenance.reindex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.RunProvenance.reindex

/-- info: 'Desc.RunState.reindex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.RunState.reindex

/-- info: 'Desc.run_loop_reindex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.run_loop_reindex

/-- info: 'Desc.run_reindex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.run_reindex

/-- info: 'Desc.evaluate_reindex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.evaluate_reindex

/-- info: 'Desc.store_run_reindex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.store_run_reindex

/-- info: 'Desc.reindex_room' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.reindex_room

/-- info: 'Desc.reindex_store_room' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.reindex_store_room

/-- info: 'Desc.admitted_reindex_evaluate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.admitted_reindex_evaluate

/-- info: 'Desc.admitted_reindex_store' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.admitted_reindex_store
