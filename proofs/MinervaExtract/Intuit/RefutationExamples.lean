import Intuit.Refutation

namespace Intuit.RefutationExamples

open Aeneas Aeneas.Std Result intuit

theorem neither_separates_claims :
    completion.query.Claim.holds .Forced .Neither = ok false ∧
      completion.query.Claim.holds .NotForced .Neither = ok true ∧
      completion.query.Claim.holds .NegationForced .Neither = ok false := ⟨rfl, rfl, rfl⟩

theorem forced_separates_claims :
    completion.query.Claim.holds .Forced .Forced = ok true ∧
      completion.query.Claim.holds .NotForced .Forced = ok false ∧
      completion.query.Claim.holds .NegationForced .Forced = ok false := ⟨rfl, rfl, rfl⟩

theorem negation_separates_claims :
    completion.query.Claim.holds .Forced .NegationForced = ok false ∧
      completion.query.Claim.holds .NotForced .NegationForced = ok true ∧
      completion.query.Claim.holds .NegationForced .NegationForced = ok true := ⟨rfl, rfl, rfl⟩

theorem neither_refutes_two_claims (Q : completion.query.CompletionQuery)
    (scratch updated : Slice Bool) (limits : error.Limits) (judgement : evaluate.Judgement)
    (evaluated : evaluate.Query.evaluate Q.query scratch limits = ok (.Ok judgement, updated))
    (truth : judgement.truth = .Neither) :
    completion.query.CompletionQuery.refute Q .Forced scratch limits =
        ok (.Ok (some ⟨Q, .Forced, judgement⟩), updated) ∧
      completion.query.CompletionQuery.refute Q .NotForced scratch limits = ok (.Ok none, updated) ∧
      completion.query.CompletionQuery.refute Q .NegationForced scratch limits =
        ok (.Ok (some ⟨Q, .NegationForced, judgement⟩), updated) := by
  simp [Refutation.refute_eq, evaluated, Refutation.finish, truth, Refutation.holds]

theorem refusal_retains_partial_scratch (Q : completion.query.CompletionQuery)
    (request : completion.query.Claim) (scratch updated : Slice Bool) (limits : error.Limits)
    (refusal : error.Refusal)
    (evaluated : evaluate.Query.evaluate Q.query scratch limits = ok (.Err refusal, updated)) :
    completion.query.CompletionQuery.refute Q request scratch limits = ok (.Err refusal, updated) := by
  simp [Refutation.refute_eq, evaluated, Refutation.finish]

theorem insufficient_work_cannot_refute (Q : completion.query.CompletionQuery)
    (valid : Intuit.Model.Valid Q.query.model) (checked : Query.Valid Q.query)
    (request : completion.query.Claim) (scratch : Slice Bool) (limits : error.Limits)
    (short : limits.work.val < Evaluation.work Q.query valid checked) :
    ¬∃ counter updated, completion.query.CompletionQuery.refute Q request scratch limits =
      ok (.Ok (some counter), updated) := by
  rw [Refutation.refutes_iff Q valid checked request scratch limits]
  exact fun accepted => Nat.not_le_of_gt short accepted.1.2

theorem nonidentity_embedding_retains_both_worlds (C : completion.Completion)
    (F : formula.Formula) (Q : completion.query.CompletionQuery)
    (embedding : C.embedding.val = [1#usize, 0#usize])
    (constructed : completion.query.Completion.query C F 0#usize = ok (.Ok Q)) :
    Q.world = 0#usize ∧ Q.query.world = 1#usize := by
  obtain ⟨⟨_, point, _, matched⟩, _⟩ := (CompletionQuery.query_eq_ok_iff C F 0#usize Q).mp constructed
  exact ⟨point, by simpa [embedding] using matched.2.2.1⟩

theorem outside_embedding_cannot_construct (C : completion.Completion) (F : formula.Formula)
    (point : Std.Usize) (outside : C.embedding.val.length ≤ point.val) :
    ¬∃ Q, completion.query.Completion.query C F point = ok (.Ok Q) := by
  rintro ⟨Q, constructed⟩
  obtain ⟨_, inside, _⟩ := (CompletionQuery.query_eq_ok_iff C F point Q).mp constructed
  omega

theorem incompatible_vocabulary_cannot_construct (C : completion.Completion) (F : formula.Formula)
    (point : Std.Usize) (different : F.atoms ≠ C.candidate.atoms) :
    ¬∃ Q, completion.query.Completion.query C F point = ok (.Ok Q) := by
  rintro ⟨Q, constructed⟩
  obtain ⟨_, _, vocabulary, _⟩ := (CompletionQuery.query_eq_ok_iff C F point Q).mp constructed
  exact different vocabulary

theorem returned_claim_cannot_change (Q : completion.query.CompletionQuery)
    (request other : completion.query.Claim) (different : request ≠ other)
    (scratch updated : Slice Bool) (limits : error.Limits) (counter : completion.query.Refutation)
    (execution : completion.query.CompletionQuery.refute Q request scratch limits =
      ok (.Ok (some counter), updated)) : counter.claim ≠ other := by
  rw [(Refutation.returned_evaluation Q request scratch updated limits counter execution).2.2.1]
  exact different

theorem outside_candidate_cannot_construct (C : completion.Completion) (F : formula.Formula)
    (point : Std.Usize) (inside : point.val < C.embedding.val.length)
    (outside : C.candidate.reachability.frame.worlds.val ≤ C.embedding.val[point.val].val) :
    ¬∃ Q, completion.query.Completion.query C F point = ok (.Ok Q) := by
  rintro ⟨Q, constructed⟩
  obtain ⟨_, _, _, bounded, _⟩ := (CompletionQuery.query_eq_ok_iff C F point Q).mp constructed
  exact Nat.not_lt_of_ge outside bounded

theorem product_overflow_cannot_construct (C : completion.Completion) (F : formula.Formula)
    (point : Std.Usize)
    (overflow : core.num.Usize.MAX.val < F.nodes.val.length * C.candidate.reachability.frame.worlds.val) :
    ¬∃ Q, completion.query.Completion.query C F point = ok (.Ok Q) := by
  rintro ⟨Q, constructed⟩
  obtain ⟨_, _, _, _, bounded⟩ := (CompletionQuery.query_eq_ok_iff C F point Q).mp constructed
  exact Nat.not_le_of_gt overflow bounded

theorem short_storage_preserves_all_scratch (Q : completion.query.CompletionQuery)
    (request : completion.query.Claim) (scratch : Slice Bool) (limits : error.Limits)
    (short : scratch.val.length < Q.query.cells.val) :
    ∃ refusal, completion.query.CompletionQuery.refute Q request scratch limits = ok (.Err refusal, scratch) := by
  obtain ⟨refusal, evaluated⟩ := Evaluation.preflight_refuse Q.query scratch limits
    (fun capacity => Nat.not_le_of_gt short capacity.storage)
  exact ⟨refusal, refusal_retains_partial_scratch Q request scratch scratch limits refusal evaluated⟩

-- Successful construction cannot certify a query made from another completion.
example (C _other : completion.Completion) (F : formula.Formula) (point : Std.Usize)
    (Q : completion.query.CompletionQuery)
    (_nodes : Intuit.Formula.Valid F.atoms.val F.nodes) (_nonempty : F.nodes.val.length ≠ 0)
    (_constructed : completion.query.Completion.query C F point = ok (.Ok Q)) : True := by
  fail_if_success
    have wrong := CompletionQuery.valid_of_query _other F point _nodes _nonempty Q _constructed
  trivial

end Intuit.RefutationExamples

/-- info: 'Intuit.RefutationExamples.neither_separates_claims' does not depend on any axioms -/
#guard_msgs in
#print axioms Intuit.RefutationExamples.neither_separates_claims

/-- info: 'Intuit.RefutationExamples.forced_separates_claims' does not depend on any axioms -/
#guard_msgs in
#print axioms Intuit.RefutationExamples.forced_separates_claims

/-- info: 'Intuit.RefutationExamples.negation_separates_claims' does not depend on any axioms -/
#guard_msgs in
#print axioms Intuit.RefutationExamples.negation_separates_claims

/-- info: 'Intuit.RefutationExamples.neither_refutes_two_claims' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.RefutationExamples.neither_refutes_two_claims

/-- info: 'Intuit.RefutationExamples.refusal_retains_partial_scratch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.RefutationExamples.refusal_retains_partial_scratch

/-- info: 'Intuit.RefutationExamples.insufficient_work_cannot_refute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.RefutationExamples.insufficient_work_cannot_refute

/-- info: 'Intuit.RefutationExamples.nonidentity_embedding_retains_both_worlds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Intuit.RefutationExamples.nonidentity_embedding_retains_both_worlds

/-- info: 'Intuit.RefutationExamples.outside_embedding_cannot_construct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Intuit.RefutationExamples.outside_embedding_cannot_construct

/-- info: 'Intuit.RefutationExamples.incompatible_vocabulary_cannot_construct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Intuit.RefutationExamples.incompatible_vocabulary_cannot_construct

/-- info: 'Intuit.RefutationExamples.returned_claim_cannot_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.RefutationExamples.returned_claim_cannot_change

/-- info: 'Intuit.RefutationExamples.outside_candidate_cannot_construct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Intuit.RefutationExamples.outside_candidate_cannot_construct

/-- info: 'Intuit.RefutationExamples.product_overflow_cannot_construct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.RefutationExamples.product_overflow_cannot_construct

/-- info: 'Intuit.RefutationExamples.short_storage_preserves_all_scratch' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Intuit.RefutationExamples.short_storage_preserves_all_scratch
