import Intuit.Countercompletion

namespace Intuit.Countercompletion

open Aeneas Aeneas.Std Result ControlFlow WP intuit Validation

def DistinctAt (C : completion.Completion) (world : ℕ) : Prop :=
  ∀ previous, previous < world →
    C.embedding.val.getD previous 0#usize ≠ C.embedding.val.getD world 0#usize

def EmbeddingAt (C : completion.Completion) (world : ℕ) : Prop :=
  mapped C world < C.candidate.reachability.frame.worlds.val ∧ DistinctAt C world

private def distinctTest (C : completion.Completion) (world previous : Std.Usize)
    (budget : error.Budget) : Result (core.result.Result error.Budget error.Error) := do
  let before ← Slice.index_usize C.embedding previous
  let current ← Slice.index_usize C.embedding world
  if before = current then ok (.Err (.Rejected (.EmbeddingAlias previous world)))
  else ok (.Ok budget)

private theorem distinct_checked (C : completion.Completion) (world previous : Std.Usize)
    (inside : world.val < C.embedding.val.length) (earlier : previous.val < world.val)
    (budget : error.Budget) :
    ∃ r, distinctTest C world previous budget = ok r ∧
      Outcome (C.embedding.val.getD previous.val 0#usize ≠ C.embedding.val.getD world.val 0#usize)
        budget.remaining.val 0 id r := by
  rw [distinctTest, slice_index C.embedding previous 0#usize (by omega)]
  simp only [bind_tc_ok]
  rw [slice_index C.embedding world 0#usize inside]
  simp only [bind_tc_ok]
  split
  · rename_i same
    exact ⟨_, rfl, Or.inr ⟨⟨_, rfl⟩, fun different => different same⟩⟩
  · rename_i different
    exact ⟨_, rfl, budget, rfl, by simp, different⟩

theorem check_distinct (C : completion.Completion) (world : Std.Usize)
    (inside : world.val < C.embedding.val.length) (budget : error.Budget) :
    ∃ r, completion.Completion.check_distinct C world budget = ok r ∧
      Outcome (DistinctAt C world.val) budget.remaining.val world.val id r := by
  unfold completion.Completion.check_distinct completion.Completion.check_distinct_loop
  simpa only [Nat.mul_one, DistinctAt] using scan world 1
    (fun previous => C.embedding.val.getD previous 0#usize ≠ C.embedding.val.getD world.val 0#usize)
    (fun previous => charge (distinctTest C world previous)) id _
    (by
      intro remaining previous
      simp only [completion.Completion.check_distinct_loop.body, charge, distinctTest]
      split
      · cases spent : error.Budget.spend remaining with
        | fail _ => simp
        | div => simp
        | ok result =>
          cases result with
          | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
              error.Error.Insts.CoreConvertFromRefusal.from]
          | Ok rest =>
            simp only [bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch, bind_assoc]
            congr 1
            funext before
            congr 1
            funext current
            split <;> simp [core.convert.IntoFrom.into, error.Error.Insts.CoreConvertFromRejection.from]
      · rfl)
    (fun previous earlier remaining => charged _ 0 _
      (distinct_checked C world previous inside earlier) remaining) budget

private def embeddingTest (C : completion.Completion) (world : Std.Usize)
    (budget : error.Budget) : Result (core.result.Result error.Budget error.Error) := do
  let target ← Slice.index_usize C.embedding world
  if target ≥ C.candidate.reachability.frame.worlds then
    ok (.Err (.Rejected (.EmbeddingTarget world target)))
  else completion.Completion.check_distinct C world budget

private theorem embedding_checked (C : completion.Completion) (world : Std.Usize)
    (inside : world.val < C.embedding.val.length) (budget : error.Budget) :
    ∃ r, embeddingTest C world budget = ok r ∧
      Outcome (EmbeddingAt C world.val) budget.remaining.val world.val id r := by
  rw [embeddingTest, slice_index C.embedding world 0#usize inside]
  simp only [bind_tc_ok]
  split
  · rename_i outside
    exact ⟨_, rfl, Or.inr ⟨⟨_, rfl⟩, fun valid => Nat.not_lt_of_ge outside valid.1⟩⟩
  · rename_i insideTarget
    obtain ⟨r, returned, outcome⟩ := check_distinct C world inside budget
    refine ⟨r, returned, ?_⟩
    cases r with
    | Err e =>
      rcases outcome with short | ⟨rejected, invalid⟩
      · exact Or.inl short
      · exact Or.inr ⟨rejected, fun valid => invalid valid.2⟩
    | Ok rest =>
      obtain ⟨remaining, same, cost, distinct⟩ := outcome
      exact ⟨remaining, same, cost, Nat.lt_of_not_ge insideTarget, distinct⟩

def embeddingWork (count : ℕ) : ℕ := prefixCost (fun world => world + 1) count

theorem check_embedding (C : completion.Completion) (budget : error.Budget) :
    ∃ r, completion.Completion.check_embedding C budget = ok r ∧
      Outcome (∀ world, world < C.embedding.val.length → EmbeddingAt C world)
        budget.remaining.val (embeddingWork C.embedding.val.length) id r := by
  unfold completion.Completion.check_embedding completion.Completion.check_embedding_loop
  simpa only [embeddingWork, show (0#usize).val = 0 from rfl, prefixCost, Nat.sub_zero,
    Nat.zero_le, true_implies, Slice.len_val] using
    scan_from 0#usize (Slice.len C.embedding) (Nat.zero_le _) (fun world => world + 1)
      (EmbeddingAt C) (fun world => charge (embeddingTest C world)) id
      (fun (remaining, world) => completion.Completion.check_embedding_loop.body
        C.observation.reachability.rows.prefixes C.observation.reachability.rows.entries
        C.observation.reachability.frame.worlds C.observation.reachability.frame.access
        C.observation.atoms C.observation.values C.candidate.reachability.rows.prefixes
        C.candidate.reachability.rows.entries C.candidate.reachability.frame.worlds
        C.candidate.reachability.frame.access C.candidate.atoms C.candidate.values
        C.embedding remaining world)
      (by
        intro remaining world
        simp only [completion.Completion.check_embedding_loop.body, charge, embeddingTest,
          presentation.Presentation.model, reachability.Reachability.impl.frame,
          model.Model.impl.frame, frame.Frame.impl.worlds, bind_tc_ok]
        split
        · cases spent : error.Budget.spend remaining with
          | fail _ => simp
          | div => simp
          | ok result =>
            cases result with
            | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch,
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
                error.Error.Insts.CoreConvertFromRefusal.from]
            | Ok rest =>
              simp only [bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch, bind_assoc]
              congr 1
              funext target
              split
              · simp [core.convert.IntoFrom.into, error.Error.Insts.CoreConvertFromRejection.from]
              · congr 1
                funext result
                cases result <;> simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
                  core.convert.FromSame.from]
        · rfl)
      (fun world _ inside remaining => charged _ _ _ (embedding_checked C world inside) remaining) budget

theorem embeddingWork_closed (count : ℕ) : embeddingWork count = count * (count + 1) / 2 := by
  have twice : 2 * embeddingWork count = count * (count + 1) := by
    induction count with
    | zero => rfl
    | succ n ih =>
      change 2 * (embeddingWork n + (n + 1)) = (n + 1) * (n + 1 + 1)
      nlinarith
  omega

theorem shape_of_embedding (C : completion.Completion)
    (observation : Presentation.Valid C.observation) (candidate : Presentation.Valid C.candidate)
    (vocabulary : C.observation.atoms = C.candidate.atoms)
    (size : C.embedding.val.length = C.observation.reachability.frame.worlds.val)
    (valid : ∀ world, world < C.embedding.val.length → EmbeddingAt C world) : Shape C := by
  refine ⟨observation, candidate, vocabulary, size, fun world => (valid world.val (by omega)).1, ?_⟩
  intro first second same
  apply Fin.ext
  have firstInside : first.val < C.embedding.val.length := by rw [size]; exact first.isLt
  have secondInside : second.val < C.embedding.val.length := by rw [size]; exact second.isLt
  have raw := UScalar.eq_of_val_eq same
  rcases lt_trichotomy first.val second.val with before | equal | after
  · exact False.elim ((valid second.val secondInside).2 first.val before raw)
  · exact equal
  · exact False.elim ((valid first.val firstInside).2 second.val after raw.symm)

theorem Shape.observed_world {C : completion.Completion} (shape : Shape C)
    (world : Std.Usize) (inside : world.val < C.embedding.val.length) :
    world.val < C.observation.reachability.frame.worlds.val := by
  rwa [shape.size] at inside

theorem Shape.candidate_world {C : completion.Completion} (shape : Shape C)
    (world : Std.Usize) (inside : world.val < C.embedding.val.length) :
    mapped C world.val < C.candidate.reachability.frame.worlds.val :=
  shape.bounded ⟨world.val, shape.observed_world world inside⟩

theorem Shape.row_size {C : completion.Completion} (shape : Shape C) :
    C.embedding.val.length = C.observation.reachability.rows.prefixes.val.length := by
  rw [shape.size, shape.observation.built.worlds]
  rfl

theorem Shape.observed_row {C : completion.Completion} (shape : Shape C)
    (world : Std.Usize) (inside : world.val < C.embedding.val.length) :
    world.val < C.observation.reachability.rows.prefixes.val.length := by
  rwa [shape.row_size] at inside

theorem Shape.candidate_row {C : completion.Completion} (shape : Shape C)
    (world : Std.Usize) (inside : world.val < C.embedding.val.length) :
    mapped C world.val < C.candidate.reachability.rows.prefixes.val.length := by
  have bound := shape.candidate_world world inside
  rw [shape.candidate.built.worlds] at bound
  exact bound

end Intuit.Countercompletion

/-- info: 'Intuit.Countercompletion.DistinctAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Countercompletion.DistinctAt

/-- info: 'Intuit.Countercompletion.EmbeddingAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Countercompletion.EmbeddingAt

/-- info: 'Intuit.Countercompletion.check_distinct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Countercompletion.check_distinct

/-- info: 'Intuit.Countercompletion.embeddingWork' does not depend on any axioms -/
#guard_msgs in
#print axioms Intuit.Countercompletion.embeddingWork

/-- info: 'Intuit.Countercompletion.check_embedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Countercompletion.check_embedding

/-- info: 'Intuit.Countercompletion.embeddingWork_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Countercompletion.embeddingWork_closed

/-- info: 'Intuit.Countercompletion.shape_of_embedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Countercompletion.shape_of_embedding

/-- info: 'Intuit.Countercompletion.Shape.observed_world' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Countercompletion.Shape.observed_world

/-- info: 'Intuit.Countercompletion.Shape.candidate_world' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Countercompletion.Shape.candidate_world

/-- info: 'Intuit.Countercompletion.Shape.row_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Countercompletion.Shape.row_size

/-- info: 'Intuit.Countercompletion.Shape.observed_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Countercompletion.Shape.observed_row

/-- info: 'Intuit.Countercompletion.Shape.candidate_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Countercompletion.Shape.candidate_row
