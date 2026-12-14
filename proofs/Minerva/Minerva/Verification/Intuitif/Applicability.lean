import Minerva.Verification.Intuitif.Continuation

/-!
Historical evaluation and current classification have different contacts.
Exact canonical query equality transports classification after an eligible
actual false observation. It supplies no new evaluator invocation, reservation,
catalog admission, selected witness, or authority to observe.
-/

namespace Minerva.Verification.Intuitif.Applicability

open Aeneas Aeneas.Std Result WP intuitif_capture
open Continuation

def Classifies (query : intuit.query.Query) (truth : intuit.evaluate.Truth) : Prop :=
  ∃ model : Intuit.Model.Valid query.model, ∃ checked : Intuit.Query.Valid query,
    Intuit.ForcesTruth (Intuit.Model.semantic query.model model).semantic
      ⟨⟨query.world.val, checked.subject.world⟩⟩
      (Intuit.Evaluation.rootFormula checked.subject) truth

structure Applicable (origin : intuit.evaluate.Judgement) (current : intuit.query.Query) : Prop where
  query : origin.query = current
  classifies : Classifies current origin.truth

/-- These are actual existing generated constructor calls, with no evaluation. -/
def ConstructionContact (snapshot : continuation.Snapshot) (before after : Slice Bool)
    (limits : intuit.error.Limits) (subject : intuit.frontier.FrontierQuery) : Prop :=
  ∃ rows reachability presentation formula,
    intuit.rows.Rows.new (Array.to_slice snapshot.prefixes) (Array.to_slice snapshot.entries) limits =
      ok (.Ok rows) ∧
    intuit.reachability.Rows.reachability rows before limits = ok (.Ok reachability, after) ∧
    intuit.presentation.Reachability.with_valuation reachability 2#usize
      (Array.to_slice snapshot.values) limits = ok (.Ok presentation) ∧
    intuit.formula.Formula.new 2#usize (Array.to_slice snapshot.nodes) limits = ok (.Ok formula) ∧
    intuit.frontier.Presentation.frontier_query presentation formula 0#usize = ok (.Ok subject)

theorem eligible_false_valuation (state : runtime.State) (action : runtime.Observation)
    (eligible : Eligible state action) : valuation (updateState state action false) = valuation state := by
  cases action <;> simp_all [Eligible, Runtime.recorded, updateState, valuation]

theorem construction_binding (snapshot : continuation.Snapshot) (valid : SnapshotValid snapshot)
    (before after : Slice Bool) (limits : intuit.error.Limits) (subject : intuit.frontier.FrontierQuery)
    (contact : ConstructionContact snapshot before after limits subject) :
    QueryBinding snapshot subject ∧ Intuit.Preserves before after 0 1 := by
  obtain ⟨rows, reachability, presentation, formula, rowsRun, reachRun, presentationRun,
    formulaRun, queryRun⟩ := contact
  have rowsChecked := (Intuit.Rows.new_eq_ok_iff _ _ _ _).mp rowsRun
  have rowsValid : Intuit.Rows.Valid rows := rowsChecked.1 ▸ rowsChecked.2.2.2.1
  have rowsLength : rows.prefixes.val.length = 1 := by
    rw [rowsChecked.1, valid.prefixes]
    simp [Array.to_slice, continuation.PREFIXES, Array.make]
  obtain ⟨pair, actual, reachChecked⟩ :=
    Intuit.Reachability.Construction.construct rows rowsValid before limits
  cases Result.ok.inj (actual.symm.trans reachRun)
  have built := reachChecked.2.2.2
  obtain ⟨reachRowsValid, selfBuilt⟩ := Intuit.Presentation.built_self built
  obtain ⟨answer, actual, presentationChecked⟩ := Intuit.Presentation.construct
    reachability reachRowsValid selfBuilt 2#usize (Array.to_slice snapshot.values) limits
  cases Result.ok.inj (actual.symm.trans presentationRun)
  have formulaChecked := (Intuit.Formula.new_eq_ok_iff _ _ _ _).mp formulaRun
  have nodesValid : Intuit.Formula.Valid formula.atoms.val formula.nodes := by
    simpa only [formulaChecked.1] using formulaChecked.2.2.2.2.1
  have nonempty : formula.nodes.val.length ≠ 0 := by
    simpa only [formulaChecked.1] using formulaChecked.2.2.2.1
  have queryChecked := Intuit.Frontier.Query.valid_of_construction presentation presentationChecked.2.1
    formula nodesValid nonempty 0#usize subject queryRun
  have queryValid := queryChecked.2.2
  have worlds : subject.query.model.frame.worlds = 1#usize := by
    rw [queryChecked.2.1.1, presentationChecked.1, built.worlds]
    scalar_tac
  refine ⟨⟨queryValid, ?_, ?_, queryChecked.2.1.2.2.1, ?_, ?_, ?_, worlds, ?_, ?_, ?_⟩, ?_⟩
  · rw [queryChecked.2.1.1, presentationChecked.1]
  · rw [queryChecked.2.1.2.1, formulaChecked.1]
  · rw [queryChecked.2.1.2.2.2, formulaChecked.1, valid.nodes,
      presentationChecked.1, built.worlds]
    simp only [rowsLength, Array.to_slice, continuation.NODES, Array.make,
      List.length_cons, List.length_nil, Slice.len]
    scalar_tac
  · rw [queryChecked.1, presentationChecked.1, built.rows, rowsChecked.1]
  · rw [queryChecked.1, presentationChecked.1, built.rows, rowsChecked.1]
  · exact one_world_access _ (queryValid.model.symm ▸ queryValid.observation.model).1 worlds
  · rw [queryChecked.2.1.1, presentationChecked.1]
  · rw [queryChecked.2.1.2.1, formulaChecked.1]
  · simpa only [rowsLength] using reachChecked.1

/-- Equality covers complete frame, vocabulary, valuation, program, world and cells. -/
theorem query_equal (oldSnapshot currentSnapshot : continuation.Snapshot)
    (oldValid : SnapshotValid oldSnapshot) (currentValid : SnapshotValid currentSnapshot)
    (old current : intuit.frontier.FrontierQuery)
    (oldBound : QueryBinding oldSnapshot old) (currentBound : QueryBinding currentSnapshot current)
    (values : oldSnapshot.values = currentSnapshot.values) : old.query = current.query := by
  have access : old.query.model.frame.access = current.query.model.frame.access :=
    Subtype.ext (oldBound.access.trans currentBound.access.symm)
  have valuations : old.query.model.values = current.query.model.values := by
    rw [oldBound.values, currentBound.values, values]
  have nodes : old.query.formula.nodes = current.query.formula.nodes := by
    rw [oldBound.nodes, currentBound.nodes, oldValid.nodes, currentValid.nodes]
  have worlds := oldBound.worlds.trans currentBound.worlds.symm
  have atoms := oldBound.atoms.trans currentBound.atoms.symm
  have formulaAtoms := oldBound.formulaAtoms.trans currentBound.formulaAtoms.symm
  have world := oldBound.world.trans currentBound.world.symm
  have cells : old.query.cells = current.query.cells := by
    have oldCells := oldBound.cells
    have currentCells := currentBound.cells
    scalar_tac
  cases old with
  | mk oldObservation oldQuery =>
    cases current with
    | mk currentObservation currentQuery =>
      cases oldQuery with
      | mk oldModel oldFormula oldWorld oldCells =>
        cases currentQuery with
        | mk currentModel currentFormula currentWorld currentCells =>
          cases oldModel with
          | mk oldFrame oldAtoms oldValues =>
            cases currentModel with
            | mk currentFrame currentAtoms currentValues =>
              cases oldFrame with
              | mk oldWorlds oldAccess =>
                cases currentFrame with
                | mk currentWorlds currentAccess =>
                  cases oldFormula with
                  | mk oldFormulaAtoms oldNodes =>
                    cases currentFormula with
                    | mk currentFormulaAtoms currentNodes =>
                      simp only [] at access valuations nodes worlds atoms formulaAtoms world cells
                      simp_all

theorem contact_classifies (snapshot : continuation.Snapshot) (closure before after : Slice Bool)
    (limits : intuit.error.Limits) (origin : intuit.evaluate.Judgement)
    (contact : EvaluationContact snapshot closure before after limits origin) :
    Classifies origin.query origin.truth := by
  obtain ⟨subject, bound, query, evaluated, outcome, storage⟩ := contact
  rw [query]
  exact ⟨bound.valid.model.symm ▸ bound.valid.observation.model, bound.valid.query, outcome.2.2.2.2⟩

theorem applicable_of_equal (snapshot : continuation.Snapshot) (closure before after : Slice Bool)
    (limits : intuit.error.Limits) (origin : intuit.evaluate.Judgement) (current : intuit.query.Query)
    (contact : EvaluationContact snapshot closure before after limits origin)
    (equal : origin.query = current) : Applicable origin current :=
  ⟨equal, equal ▸ contact_classifies snapshot closure before after limits origin contact⟩

/-- The origin contact remains an actual old invocation; the current subject is constructed only. -/
theorem observed_false_applicable (pending : continuation.Pending) (valid : PendingValid pending)
    (originClosure originBefore originAfter : Slice Bool) (originLimits : intuit.error.Limits)
    (origin : EvaluationContact pending.snapshot originClosure originBefore originAfter originLimits pending.judgement)
    (output updated : Slice Bool) (returned : continuation.Continuation)
    (receipt : runtime.Receipt) (history : continuation.History)
    (observed : pending_observe pending output = ok (.Observed returned receipt history, updated))
    (negative : receipt.value = false)
    (snapshot : continuation.Snapshot) (snap : continuation_snapshot returned = ok snapshot)
    (before after : Slice Bool) (limits : intuit.error.Limits) (current : intuit.frontier.FrontierQuery)
    (constructed : ConstructionContact snapshot before after limits current) :
    Applicable pending.judgement current.query ∧ QueryBinding snapshot current ∧
      ObservationFacts pending output (.Observed returned receipt history) updated ∧
      snapshot.state = returned.owner.state ∧
      EvaluationContact pending.snapshot originClosure originBefore originAfter originLimits pending.judgement ∧
      history.judgement = pending.judgement ∧ history.judgement.work = pending.judgement.work ∧
      history.after = returned.owner.state ∧ runtime_validate receipt returned.owner.state = ok true ∧
      remaining returned.owner.state + 1 = remaining pending.retained.owner.state ∧
      Intuit.Preserves before after 0 1 := by
  obtain ⟨snapshotValid, snapshotState⟩ := snapshot_checked returned snapshot snap
  obtain ⟨currentBound, frame⟩ := construction_binding snapshot snapshotValid before after limits current constructed
  have facts := observe_checked pending output updated _ observed
  have state := facts.2.2.2.1
  have historySame := facts.2.2.2.2.2.2
  have values : pending.snapshot.values = snapshot.values := by
    rw [valid.snapshot.values, snapshotValid.values, valid.state, snapshotState, state, negative]
    exact (eligible_false_valuation _ _ valid.eligible).symm
  have equal : pending.judgement.query = current.query :=
    valid.query.trans (query_equal pending.snapshot snapshot valid.snapshot snapshotValid
      pending.selection.catalog.subject current valid.bound currentBound values)
  refine ⟨applicable_of_equal pending.snapshot originClosure originBefore originAfter originLimits
    pending.judgement current.query origin equal, currentBound, facts, snapshotState, origin, ?_, ?_, ?_,
    facts.2.2.2.2.2.1, observed_decrease pending output updated returned receipt history valid.eligible observed, frame⟩
  all_goals rw [historySame]

end Minerva.Verification.Intuitif.Applicability

/-- info: 'Minerva.Verification.Intuitif.Applicability.Classifies' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.Applicability.Classifies

/-- info: 'Minerva.Verification.Intuitif.Applicability.Applicable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.Applicability.Applicable

/-- info: 'Minerva.Verification.Intuitif.Applicability.ConstructionContact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.Applicability.ConstructionContact

/-- info: 'Minerva.Verification.Intuitif.Applicability.eligible_false_valuation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.Applicability.eligible_false_valuation

/-- info: 'Minerva.Verification.Intuitif.Applicability.construction_binding' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.Applicability.construction_binding

/-- info: 'Minerva.Verification.Intuitif.Applicability.query_equal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.Applicability.query_equal

/-- info: 'Minerva.Verification.Intuitif.Applicability.contact_classifies' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.Applicability.contact_classifies

/-- info: 'Minerva.Verification.Intuitif.Applicability.applicable_of_equal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.Applicability.applicable_of_equal

/-- info: 'Minerva.Verification.Intuitif.Applicability.observed_false_applicable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.Applicability.observed_false_applicable
