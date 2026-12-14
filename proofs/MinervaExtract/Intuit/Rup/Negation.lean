import Intuit.Rup.Assign
import Intuit.Rup.Segments

/-! Candidate seeding preserves models, matches the list semantics, and bounds all charged work. -/

namespace Intuit.Rup

open Aeneas Aeneas.Std Result ControlFlow WP intuit MinervaOrder.Intuitionistic.Finite

def Falsifies (clause : List CNF.Rup.Lit) (values : ℕ → Bool) : Prop :=
  ∀ literal ∈ clause, literal.value values = false

def KeepsModels (count : ℕ) (before after : Assignments) (clause : List CNF.Rup.Lit) : Prop :=
  ∀ values, CNF.Rup.Compatible (assignment count before) values → Falsifies clause values →
    CNF.Rup.Compatible (assignment count after) values

def negatedState : rup.replay.Negated → rup.replay.State
  | .Conflict state | .Consistent state => state

def NegationOutcome (count : ℕ) (base : CNF.Rup.Partial) (before : Assignments)
    (clause : List CNF.Rup.Lit) (work : ℕ) (after : Assignments) (trail : Slice Std.Usize) :
    core.result.Result rup.replay.Negated error.Refusal → Prop
  | .Err refusal => refusal = workRefusal ∧ work < 2 * clause.length
  | .Ok result => (negatedState result).budget.remaining.val ≤ work ∧
      Trail count base (negatedState result).used.val after trail ∧
      work ≤ (negatedState result).budget.remaining.val + 2 * clause.length ∧
      match result with
      | .Conflict _ =>
          (¬∃ values, CNF.Rup.Compatible (assignment count before) values ∧ Falsifies clause values) ∧
            CNF.Rup.negate (assignment count before) clause = none
      | .Consistent _ => KeepsModels count before after clause ∧
          CNF.Rup.negate (assignment count before) clause = some (assignment count after)

theorem opposite_true (literal : cnf.Literal) (values : ℕ → Bool)
    (falsity : (Cnf.decode literal).value values = false) :
    (Cnf.decode (opposite literal)).value values = true := by
  cases literal <;> simpa [Cnf.decode, opposite, CNF.Literal.value] using falsity

theorem negate_run (count : ℕ) (base : CNF.Rup.Partial) (literals : Slice cnf.Literal)
    (start stop : Std.Usize) (initial : rup.replay.State) (storage : Assignments) (trail : Slice Std.Usize)
    (ordered : start.val ≤ stop.val) (capacity : stop.val ≤ literals.val.length)
    (variablesBound : ∀ literal ∈ literals.val, (indexOf literal).val < count)
    (valid : Trail count base initial.used.val storage trail) :
    ∃ result afterStorage afterTrail,
      rup.replay.negate literals start stop initial storage trail = ok (result, afterStorage, afterTrail) ∧
      Frame none storage afterStorage count ∧ Frame 0#usize trail afterTrail count ∧
      NegationOutcome count base storage (segment literals start.val stop.val) initial.budget.remaining.val
        afterStorage afterTrail result := by
  unfold rup.replay.negate rup.replay.negate_loop
  have width := segment_length literals start.val stop.val capacity
  let inv := fun state : rup.replay.State × Assignments × Slice Std.Usize × Std.Usize =>
    start.val ≤ state.2.2.2.val ∧ state.2.2.2.val ≤ stop.val ∧
    state.1.budget.remaining.val ≤ initial.budget.remaining.val ∧
    initial.budget.remaining.val ≤ state.1.budget.remaining.val + 2 * (state.2.2.2.val - start.val) ∧
    Trail count base state.1.used.val state.2.1 state.2.2.1 ∧
    Frame none storage state.2.1 count ∧ Frame 0#usize trail state.2.2.1 count ∧
    KeepsModels count storage state.2.1 (segment literals start.val stop.val) ∧
    CNF.Rup.negate (assignment count storage) (segment literals start.val stop.val) =
      CNF.Rup.negate (assignment count state.2.1) (segment literals state.2.2.2.val stop.val)
  suffices run : ∃ output,
      loop (fun (state, storage, trail, position) => rup.replay.negate_loop.body literals stop state storage trail position)
        (initial, storage, trail, start) = ok output ∧
      Frame none storage output.2.1 count ∧ Frame 0#usize trail output.2.2 count ∧
      NegationOutcome count base storage (segment literals start.val stop.val) initial.budget.remaining.val
        output.2.1 output.2.2 output.1 by
    obtain ⟨⟨result, afterStorage, afterTrail⟩, run, outcome⟩ := run
    exact ⟨result, afterStorage, afterTrail, run, outcome⟩
  apply spec_imp_exists
  apply loop.spec_decr_nat (inv := inv) (measure := fun state => stop.val - state.2.2.2.val)
  · rintro ⟨state, current, currentTrail, position⟩ ⟨lower, upper, bounded, spentBound, live, framed, trailFrame, models, trace⟩
    dsimp at lower upper bounded spentBound live framed trailFrame models trace ⊢
    rw [rup.replay.negate_loop.body]
    by_cases inside : position < stop
    · simp only [inside, ite_true]
      have within : position.val < stop.val := inside
      have literalBound : position.val < literals.val.length := by omega
      let literal := literals.val.getD position.val (.Positive 0#usize)
      have member : literal ∈ literals.val := by
        dsimp only [literal]
        simpa only [List.getD, List.getElem?_eq_getElem literalBound, Option.getD_some] using List.getElem_mem literalBound
      have active : (indexOf (opposite literal)).val < count := by
        rw [opposite_variable]
        exact variablesBound literal member
      have storageBound : (indexOf (opposite literal)).val < current.val.length := by have := live.assignments; omega
      rw [segment_cons literals position.val stop.val within capacity, CNF.Rup.negate, ←opposite_decode] at trace
      change CNF.Rup.negate (assignment count storage) (segment literals start.val stop.val) =
        (CNF.Rup.assign (assignment count current) (Cnf.decode (opposite literal))).bind
          (fun next => CNF.Rup.negate next (segment literals (position.val + 1) stop.val)) at trace
      have interpreted := literal_partial count current (opposite literal) active
      have trueOpposite (values : ℕ → Bool) (falseClause : Falsifies (segment literals start.val stop.val) values) :
          (Cnf.decode (opposite literal)).value values = true :=
        opposite_true literal values (falseClause (Cnf.decode literal) (segment_member literals start.val stop.val position.val lower within capacity))
      obtain ⟨result, charged, cost⟩ := spend state.budget
      rw [charged]
      simp only [bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]
      cases result with
      | Err refusal =>
        simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          core.convert.FromSame.from, bind_tc_ok, spec_ok]
        exact ⟨framed, trailFrame, cost.1, by omega⟩
      | Ok rest =>
        simp only [slice_index literals position (.Positive 0#usize) literalBound, bind_tc_ok,
          opposite_run, variable_run]
        change (do
          let stored ← Slice.index_usize current (indexOf (opposite literal))
          match stored with
          | none => do
            let (result, nextStorage, nextTrail) ← rup.replay.assign_unset { state with budget := rest } (opposite literal) current currentTrail
            let branch ← core.result.Result.Insts.CoreOpsTry.branch result
            match branch with
            | core.ops.control_flow.ControlFlow.Continue nextState => do
              let next ← position + 1#usize
              ok (cont (nextState, nextStorage, nextTrail, next))
            | core.ops.control_flow.ControlFlow.Break refusal => do
              let error ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual rup.replay.Negated
                (core.convert.FromSame error.Refusal) refusal
              ok (done (error, nextStorage, nextTrail))
          | some value => do
            let bit ← rup.replay.polarity (opposite literal)
            if value != bit then ok (done (core.result.Result.Ok (rup.replay.Negated.Conflict { state with budget := rest }), current, currentTrail))
            else do
              let next ← position + 1#usize
              ok (cont ({ state with budget := rest }, current, currentTrail, next))) ⦃ _ ⦄
        rw [slice_index current (indexOf (opposite literal)) none storageBound]
        simp only [bind_tc_ok]
        obtain ⟨next, advanced, nextSpec⟩ := spec_imp_exists
          (Std.Usize.add_spec (x := position) (y := 1#usize) (by scalar_tac))
        have nextPosition : next.val = position.val + 1 := by simpa using nextSpec
        cases stored : current.val.getD (indexOf (opposite literal)).val none with
        | none =>
          have unknown : CNF.Rup.partialValue (assignment count current) (Cnf.decode (opposite literal)) = none := by
            simpa only [stored, Option.map_none] using interpreted
          simp only [CNF.Rup.assign, unknown, Option.bind_some] at trace
          obtain ⟨result, nextStorage, nextTrail, assigned, storageFrame, entriesFrame, outcome⟩ :=
            assign_trail { state with budget := rest } (opposite literal) current currentTrail live active stored
          rw [assigned]
          simp only [bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]
          cases result with
          | Err refusal =>
            change (ok (done (core.result.Result.Err refusal, nextStorage, nextTrail))) ⦃ _ ⦄
            simp only [spec_ok]
            exact ⟨frame_trans framed storageFrame, frame_trans trailFrame entriesFrame, outcome.1, by
              have refusedWork : rest.remaining.val = 0 := outcome.2
              omega⟩
          | Ok nextState =>
            change (do let next ← position + 1#usize; ok (cont (nextState, nextStorage, nextTrail, next))) ⦃ _ ⦄
            rw [advanced]
            simp only [bind_tc_ok, spec_ok]
            dsimp only [inv, Prod.fst, Prod.snd]
            have nextCost : nextState.budget.remaining.val + 1 = rest.remaining.val := outcome.1
            refine ⟨⟨by omega, by omega, by omega, by omega, outcome.2.1,
              frame_trans framed storageFrame, frame_trans trailFrame entriesFrame, ?_, ?_⟩, by omega⟩
            · intro values agrees falseClause
              rw [outcome.2.2]
              exact CNF.Rup.force_compatible _ values _ (models values agrees falseClause) (trueOpposite values falseClause)
            · rw [nextPosition, outcome.2.2]
              exact trace
        | some value =>
          simp only [polarity_run, bind_tc_ok]
          by_cases same : value = polarity (opposite literal)
          · simp only [same, bne_self_eq_false, Bool.false_eq_true, ite_false, advanced, bind_tc_ok, spec_ok]
            dsimp only [inv, Prod.fst, Prod.snd]
            have trueValue : CNF.Rup.partialValue (assignment count current) (Cnf.decode (opposite literal)) = some true := by
              simpa only [stored, Option.map_some, same, beq_self_eq_true] using interpreted
            simp only [CNF.Rup.assign, trueValue, Option.bind_some] at trace
            exact ⟨⟨by omega, by omega, by omega, by omega, live, framed, trailFrame, models,
              by simpa only [nextPosition] using trace⟩, by omega⟩
          · have different : (value != polarity (opposite literal)) = true := by simpa using same
            simp only [different, ite_true, spec_ok]
            dsimp only [NegationOutcome, negatedState]
            have falseValue : CNF.Rup.partialValue (assignment count current) (Cnf.decode (opposite literal)) = some false := by
              simpa only [stored, Option.map_some, beq_eq_false_iff_ne.mpr same] using interpreted
            refine ⟨framed, trailFrame, by omega, live, by omega, ?_, ?_⟩
            · rintro ⟨values, agrees, falseClause⟩
              have impossible := CNF.Rup.partial_value _ values (models values agrees falseClause) _ false falseValue
              rw [trueOpposite values falseClause] at impossible
              contradiction
            · simpa only [CNF.Rup.assign, falseValue, Option.bind_none] using trace
    · simp only [inside, ite_false, spec_ok]
      have complete : position.val = stop.val := by change ¬position.val < stop.val at inside; omega
      exact ⟨framed, trailFrame, bounded, live, by
        change initial.budget.remaining.val ≤ state.budget.remaining.val + 2 * (segment literals start.val stop.val).length
        rw [width]
        omega, models,
        by simpa only [complete, segment_empty, CNF.Rup.negate] using trace⟩
  · dsimp only [inv, Prod.fst, Prod.snd]
    exact ⟨le_rfl, ordered, le_rfl, by omega, valid, frame_refl .., frame_refl .., fun _ agrees _ => agrees, rfl⟩

theorem negate_sufficient {count : ℕ} {base : CNF.Rup.Partial} {before after : Assignments}
    {clause : List CNF.Rup.Lit} {work : ℕ} {trail : Slice Std.Usize}
    {result : core.result.Result rup.replay.Negated error.Refusal}
    (outcome : NegationOutcome count base before clause work after trail result)
    (sufficient : 2 * clause.length ≤ work) : ∃ state, result = .Ok state := by
  cases result with
  | Err _ => exact False.elim (not_lt_of_ge sufficient outcome.2)
  | Ok state => exact ⟨state, rfl⟩

end Intuit.Rup

/-- info: 'Intuit.Rup.opposite_true' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Intuit.Rup.opposite_true

/-- info: 'Intuit.Rup.negate_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Rup.negate_run

/-- info: 'Intuit.Rup.negate_sufficient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Rup.negate_sufficient
