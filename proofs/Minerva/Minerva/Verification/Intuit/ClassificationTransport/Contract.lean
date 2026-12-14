import Minerva.Verification.Intuit.ClassificationTransport.Lifts
import Minerva.Verification.Intuit.ClassificationTransport.Preflight
import Minerva.Verification.Intuit.ClassificationTransport.Semantics

/-! Actual transport outcomes retain the historical answer and separately paid map work. -/

namespace Minerva.Verification.Intuit.ClassificationTransport

open Aeneas Aeneas.Std Result WP intuit

structure Success (historical : evaluate.Judgement) (destination : model.Model) (point : Std.Usize)
    (table : Slice Std.Usize) (allowance : error.Limits)
    (result : transport.TransportedClassification) : Prop where
  origin : result.origin = historical
  query : query.Model.query destination historical.query.formula point = ok (.Ok result.target)
  mapping : result.mapping = table
  accepted : Accepted historical.query.model destination table historical.query.world point
  work : result.work.val = work historical.query.model destination
  bound : result.work.val ≤ allowance.work.val
  targetValid : Intuit.Model.Valid result.target.model
  currentValid : Intuit.Query.Valid result.target

def Failure (origin : query.Query) (target : model.Model) (world : Std.Usize)
    (mapping : Slice Std.Usize) (limits : error.Limits) : transport.TransportError → Prop
  | .Rejected rejection =>
      (∃ reason, rejection = .Query reason ∧
        query.Model.query target origin.formula world = ok (.Err (.Rejected reason))) ∨
      ∃ current, query.Model.query target origin.formula world = ok (.Ok current) ∧
        (preflightFailure origin target mapping limits = some (.Rejected rejection) ∨
          Capacity origin target mapping limits ∧
            ¬Accepted origin.model target mapping origin.world world)
  | .Refused refusal =>
      (query.Model.query target origin.formula world = ok (.Err (.Refused refusal)) ∧
        core.num.Usize.MAX.val < origin.formula.nodes.val.length * target.frame.worlds.val) ∨
      ∃ current, query.Model.query target origin.formula world = ok (.Ok current) ∧
        ((preflightFailure origin target mapping limits = some (.Refused refusal) ∧
            mapping.val.length = origin.model.frame.worlds.val ∧
            ¬Capacity origin target mapping limits) ∨
          Capacity origin target mapping limits ∧ refusal = Intuit.workRefusal ∧
            limits.work.val < work origin.model target)

def PublicOutcome (origin : evaluate.Judgement) (target : model.Model) (world : Std.Usize)
    (mapping : Slice Std.Usize) (limits : error.Limits) :
    core.result.Result transport.TransportedClassification transport.TransportError → Prop
  | .Err failure => Failure origin.query target world mapping limits failure ∧
      ¬Ready origin.query target world mapping limits
  | .Ok result => Success origin target world mapping limits result ∧
      Ready origin.query target world mapping limits

private theorem query_refused (origin : query.Query) (target : model.Model) (world : Std.Usize)
    (refusal : error.Refusal)
    (called : query.Model.query target origin.formula world = ok (.Err (.Refused refusal))) :
    core.num.Usize.MAX.val < origin.formula.nodes.val.length * target.frame.worlds.val := by
  rw [query.Model.query] at called
  split at called
  · cases called
  split at called
  · cases called
  obtain ⟨result, actual, post⟩ := Intuit.product (Slice.len origin.formula.nodes)
    target.frame.worlds core.num.Usize.MAX
  dsimp only at called
  rw [actual] at called
  simp only [bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch] at called
  cases result with
  | Err failure => simpa only [Slice.len_val] using post
  | Ok cells => cases called

private theorem preflight_refused (origin : query.Query) (target : model.Model)
    (mapping : Slice Std.Usize) (limits : error.Limits) (refusal : error.Refusal)
    (called : preflightFailure origin target mapping limits = some (.Refused refusal)) :
    mapping.val.length = origin.model.frame.worlds.val ∧ ¬Capacity origin target mapping limits := by
  constructor
  · by_contra different
    have unequal : (Slice.len mapping != origin.model.frame.worlds) = true := by
      rw [bne_iff_ne]
      intro same
      exact different (congrArg (fun n : Std.Usize => n.val) same)
    simp only [preflightFailure, unequal, ite_true] at called
    cases called
  · intro capacity
    rw [(preflightFailure_none_iff _ _ _ _).mpr capacity] at called
    cases called

private theorem target_checked (origin : query.Query) (checked : Intuit.Query.Valid origin)
    (target : model.Model) (valid : Intuit.Model.Valid target) (world : Std.Usize)
    (current : query.Query) (called : query.Model.query target origin.formula world = ok (.Ok current)) :
    Intuit.Model.Valid current.model ∧ Intuit.Query.Valid current := by
  obtain ⟨binding, _⟩ := (Intuit.Query.new_eq_ok_iff _ _ _ _).mp called
  have nodes : Intuit.Formula.Valid origin.formula.atoms.val origin.formula.nodes := by
    simpa only [checked.subject.vocabulary] using checked.subject.nodes
  exact ⟨binding.1 ▸ valid,
    Intuit.Query.valid_of_query _ _ _ nodes checked.subject.nonempty _ called⟩

theorem run (origin : evaluate.Judgement) (target : model.Model) (world : Std.Usize)
    (mapping : Slice Std.Usize) (limits : error.Limits)
    (sourceValid : Intuit.Model.Valid origin.query.model)
    (sourceChecked : Intuit.Query.Valid origin.query) (targetValid : Intuit.Model.Valid target) :
    ∃ result, transport.Judgement.check_transport origin target world mapping limits = ok result ∧
      PublicOutcome origin target world mapping limits result := by
  rw [transport.Judgement.check_transport]
  simp only [evaluate.Judgement.impl.query, query.Query.impl.formula, bind_tc_ok]
  obtain ⟨queryResult, queryRun, queryPost⟩ := Intuit.Query.construct target origin.query.formula world
  rw [queryRun]
  simp only [bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]
  cases queryResult with
  | Err failure =>
    cases failure with
    | Rejected rejection =>
      simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        transport.TransportError.Insts.CoreConvertFromError.from, bind_tc_ok]
      exact ⟨_, rfl, Or.inl ⟨rejection, rfl, queryRun⟩, fun ready => queryPost ready.1⟩
    | Refused refusal =>
      simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        transport.TransportError.Insts.CoreConvertFromError.from, bind_tc_ok]
      exact ⟨_, rfl, Or.inl ⟨queryRun, query_refused _ _ _ _ queryRun⟩,
        fun ready => queryPost ready.1⟩
  | Ok current =>
    obtain ⟨currentModel, currentChecked⟩ := target_checked origin.query sourceChecked target targetValid world current queryRun
    rw [preflight]
    cases capacityRun : preflightFailure origin.query target mapping limits with
    | some failure =>
      simp only [bind_tc_ok,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        core.convert.FromSame.from]
      refine ⟨_, rfl, ?_, ?_⟩
      · cases failure with
        | Rejected rejection => exact Or.inr ⟨current, queryRun, Or.inl capacityRun⟩
        | Refused refusal => exact Or.inr ⟨current, queryRun, Or.inl
            ⟨capacityRun, preflight_refused _ _ _ _ _ capacityRun⟩⟩
      · intro ready
        have accepted := (preflightFailure_none_iff _ _ _ _).mpr ready.2.1
        rw [capacityRun] at accepted
        cases accepted
    | none =>
      simp only [bind_tc_ok, query.Query.impl.model]
      have capacity := (preflightFailure_none_iff _ _ _ _).mp capacityRun
      let map : transport.ModelMap := ⟨origin.query.model, target, mapping⟩
      obtain ⟨rangeResult, rangeRun, rangePost⟩ := ranges_checked map capacity.length ⟨limits.work⟩
      rw [rangeRun]
      cases rangeResult with
      | Err failure =>
        simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          core.convert.FromSame.from, bind_tc_ok]
        rcases rangePost with ⟨same, short⟩ | ⟨⟨rejection, same⟩, invalid⟩
        · have minimum : origin.query.model.frame.worlds.val ≤ work origin.query.model target := by
            dsimp [work]
            omega
          dsimp only [map] at short
          have shortFull : limits.work.val < work origin.query.model target := by omega
          refine ⟨_, rfl, ?_, fun ready => (Nat.not_le_of_gt shortFull) ready.2.2.2⟩
          rw [same]
          exact Or.inr ⟨current, queryRun, Or.inr ⟨capacity, rfl, shortFull⟩⟩
        · refine ⟨_, rfl, ?_, fun ready => invalid ready.2.2.1.ranges⟩
          rw [same]
          exact Or.inr ⟨current, queryRun, Or.inr ⟨capacity, fun accepted => invalid accepted.ranges⟩⟩
      | Ok rest =>
        obtain ⟨remaining, same, rangePaid, ranges⟩ := rangePost
        change rest = remaining at same
        subst remaining
        simp only [query.Query.impl.world, bind_tc_ok]
        have pointInside : origin.query.world.val < mapping.val.length := by
          rw [capacity.length]
          exact sourceChecked.subject.world
        rw [Intuit.slice_index mapping origin.query.world 0#usize pointInside]
        simp only [bind_tc_ok]
        by_cases aligned : image mapping origin.query.world.val = world
        · simp only [aligned, bne_self_eq_false, Bool.false_eq_true, ite_false]
          have vocabulary : origin.query.model.atoms = target.atoms :=
            sourceChecked.subject.vocabulary.symm.trans queryPost.2.1
          have mapValid : MapValid map := ⟨sourceValid, targetValid, vocabulary, capacity.length, ranges⟩
          obtain ⟨propertyResult, propertyRun, propertyPost⟩ := properties_checked map mapValid rest
          rw [propertyRun]
          have totalCost : origin.query.model.frame.worlds.val +
              (map.source.frame.worlds.val * (map.source.atoms.val +
                (map.source.frame.worlds.val + map.target.frame.worlds.val * (map.source.frame.worlds.val + 1)) + 1)) =
              work origin.query.model target := by
            dsimp [map, work]
            ring
          dsimp only [map] at totalCost
          cases propertyResult with
          | Err failure =>
            simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
              core.convert.FromSame.from, bind_tc_ok]
            rcases propertyPost with ⟨same, short⟩ | ⟨⟨rejection, same⟩, invalid⟩
            · have shortFull : limits.work.val < work origin.query.model target := by
                dsimp only [map] at rangePaid short
                omega
              refine ⟨_, rfl, ?_, fun ready => (Nat.not_le_of_gt shortFull) ready.2.2.2⟩
              rw [same]
              exact Or.inr ⟨current, queryRun, Or.inr ⟨capacity, rfl, shortFull⟩⟩
            · refine ⟨_, rfl, ?_, fun ready => invalid ready.2.2.1.properties⟩
              rw [same]
              exact Or.inr ⟨current, queryRun, Or.inr
                ⟨capacity, fun accepted => invalid accepted.properties⟩⟩
          | Ok final =>
            simp only [bind_tc_ok]
            obtain ⟨remaining, same, propertyPaid, properties⟩ := propertyPost
            change final = remaining at same
            subst remaining
            have paid : final.remaining.val + work origin.query.model target = limits.work.val := by
              dsimp only [map] at rangePaid propertyPaid
              omega
            obtain ⟨used, subtracted, usedValue⟩ := spec_imp_exists
              (Std.Usize.sub_spec (x := limits.work) (y := final.remaining) (by scalar_tac))
            rw [subtracted]
            simp only [bind_tc_ok]
            have usedCost : used.val = work origin.query.model target := by
              have := usedValue.1
              omega
            have enough : work origin.query.model target ≤ limits.work.val := by omega
            have accepted : Accepted origin.query.model target mapping origin.query.world world :=
              ⟨vocabulary, capacity.length, ranges, aligned, properties⟩
            exact ⟨_, rfl, ⟨rfl, queryRun, rfl, accepted, usedCost,
              usedCost ▸ enough, currentModel, currentChecked⟩, queryPost.2, capacity, accepted, enough⟩
        · have different : (image mapping origin.query.world.val != world) = true := by
            rw [bne_iff_ne]
            exact aligned
          simp only [different, ite_true]
          exact ⟨_, rfl, Or.inr ⟨current, queryRun, Or.inr
            ⟨capacity, fun accepted => aligned accepted.root⟩⟩,
            fun ready => aligned ready.2.2.1.root⟩

theorem failure_call (origin : evaluate.Judgement) (target : model.Model) (world : Std.Usize)
    (mapping : Slice Std.Usize) (limits : error.Limits) (failure : transport.TransportError)
    (sourceValid : Intuit.Model.Valid origin.query.model)
    (sourceChecked : Intuit.Query.Valid origin.query) (targetValid : Intuit.Model.Valid target)
    (called : transport.Judgement.check_transport origin target world mapping limits = ok (.Err failure)) :
    Failure origin.query target world mapping limits failure ∧
      ¬Ready origin.query target world mapping limits := by
  obtain ⟨answer, actual, post⟩ := run origin target world mapping limits sourceValid sourceChecked targetValid
  cases Result.ok.inj (actual.symm.trans called)
  exact post

theorem accepted_call (origin : evaluate.Judgement) (target : model.Model) (world : Std.Usize)
    (mapping : Slice Std.Usize) (limits : error.Limits) (result : transport.TransportedClassification)
    (sourceValid : Intuit.Model.Valid origin.query.model)
    (sourceChecked : Intuit.Query.Valid origin.query) (targetValid : Intuit.Model.Valid target)
    (called : transport.Judgement.check_transport origin target world mapping limits = ok (.Ok result)) :
    Success origin target world mapping limits result := by
  obtain ⟨answer, actual, post⟩ := run origin target world mapping limits sourceValid sourceChecked targetValid
  cases Result.ok.inj (actual.symm.trans called)
  exact post.1

theorem accepts_iff (origin : evaluate.Judgement) (target : model.Model) (world : Std.Usize)
    (mapping : Slice Std.Usize) (limits : error.Limits)
    (sourceValid : Intuit.Model.Valid origin.query.model)
    (sourceChecked : Intuit.Query.Valid origin.query) (targetValid : Intuit.Model.Valid target) :
    (∃ result, transport.Judgement.check_transport origin target world mapping limits = ok (.Ok result)) ↔
      Ready origin.query target world mapping limits := by
  obtain ⟨answer, actual, post⟩ := run origin target world mapping limits sourceValid sourceChecked targetValid
  rw [actual]
  cases answer with
  | Err failure =>
    constructor
    · rintro ⟨result, equal⟩
      cases equal
    · intro ready
      exact False.elim (post.2 ready)
  | Ok result => exact ⟨fun _ => post.2, fun _ => ⟨result, rfl⟩⟩

theorem classifies (origin : evaluate.Judgement) (target : model.Model) (world : Std.Usize)
    (mapping : Slice Std.Usize) (limits : error.Limits) (result : transport.TransportedClassification)
    (targetValid : Intuit.Model.Valid target)
    (called : transport.Judgement.check_transport origin target world mapping limits = ok (.Ok result))
    (historical : Classifies origin.query origin.truth) : Classifies result.target origin.truth := by
  have sourceFacts := historical
  obtain ⟨sourceValid, sourceChecked, _⟩ := sourceFacts
  have success := accepted_call origin target world mapping limits result sourceValid sourceChecked targetValid called
  have binding := ((Intuit.Query.new_eq_ok_iff _ _ _ _).mp success.query).1
  apply classifies_of_accepted origin.query result.target origin.truth historical success.targetValid
    success.currentValid binding.2.1 mapping
  rw [binding.1, binding.2.2.1]
  exact success.accepted

theorem evaluated (subject : query.Query) (valid : Intuit.Model.Valid subject.model)
    (checked : Intuit.Query.Valid subject) (scratch updated : Slice Bool) (limits : error.Limits)
    (origin : evaluate.Judgement)
    (called : evaluate.Query.evaluate subject scratch limits = ok (.Ok origin, updated)) :
    origin.query = subject ∧ origin.work.val = Intuit.Evaluation.work subject valid checked ∧
      Classifies origin.query origin.truth := by
  obtain ⟨pair, actual, post⟩ := Intuit.Evaluation.evaluate subject valid checked scratch limits
  cases Result.ok.inj (actual.symm.trans called)
  have queryEqual := post.2.2.2.1
  have workEqual := post.2.2.2.2.1
  refine ⟨queryEqual, workEqual, ?_⟩
  rw [queryEqual]
  exact ⟨valid, checked, post.2.2.2.2.2.2⟩

theorem evaluated_transport (subject : query.Query) (valid : Intuit.Model.Valid subject.model)
    (checked : Intuit.Query.Valid subject) (scratch updated : Slice Bool) (evaluationLimits : error.Limits)
    (origin : evaluate.Judgement)
    (evaluatedCall : evaluate.Query.evaluate subject scratch evaluationLimits = ok (.Ok origin, updated))
    (target : model.Model) (targetValid : Intuit.Model.Valid target) (world : Std.Usize)
    (mapping : Slice Std.Usize) (transportLimits : error.Limits) (result : transport.TransportedClassification)
    (transportCall : transport.Judgement.check_transport origin target world mapping transportLimits = ok (.Ok result)) :
    result.origin = origin ∧ result.origin.query = subject ∧
      result.origin.work.val = Intuit.Evaluation.work subject valid checked ∧
      result.work.val = work subject.model target ∧ Classifies result.target origin.truth := by
  obtain ⟨queryEqual, workEqual, historical⟩ := evaluated subject valid checked scratch updated evaluationLimits origin evaluatedCall
  have sourceValid : Intuit.Model.Valid origin.query.model := queryEqual ▸ valid
  have sourceChecked : Intuit.Query.Valid origin.query := queryEqual ▸ checked
  have success := accepted_call origin target world mapping transportLimits result sourceValid sourceChecked targetValid transportCall
  refine ⟨success.origin, ?_, ?_, ?_, classifies origin target world mapping transportLimits result targetValid transportCall historical⟩
  · rw [success.origin]
    exact queryEqual
  · rw [success.origin]
    exact workEqual
  · rw [success.work, queryEqual]

end Minerva.Verification.Intuit.ClassificationTransport

/-- info: 'Minerva.Verification.Intuit.ClassificationTransport.Success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.ClassificationTransport.Success

/-- info: 'Minerva.Verification.Intuit.ClassificationTransport.Failure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.ClassificationTransport.Failure

/-- info: 'Minerva.Verification.Intuit.ClassificationTransport.PublicOutcome' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.ClassificationTransport.PublicOutcome

/-- info: 'Minerva.Verification.Intuit.ClassificationTransport.run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.ClassificationTransport.run

/-- info: 'Minerva.Verification.Intuit.ClassificationTransport.failure_call' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.ClassificationTransport.failure_call

/-- info: 'Minerva.Verification.Intuit.ClassificationTransport.accepted_call' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.ClassificationTransport.accepted_call

/-- info: 'Minerva.Verification.Intuit.ClassificationTransport.accepts_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.ClassificationTransport.accepts_iff

/-- info: 'Minerva.Verification.Intuit.ClassificationTransport.classifies' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.ClassificationTransport.classifies

/-- info: 'Minerva.Verification.Intuit.ClassificationTransport.evaluated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.ClassificationTransport.evaluated

/-- info: 'Minerva.Verification.Intuit.ClassificationTransport.evaluated_transport' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.ClassificationTransport.evaluated_transport
