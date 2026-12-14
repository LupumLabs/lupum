import Vav.OwnedContinuation

/-!
Whole-source substitution retains the exact consumer and maps the producer syntax.
Outcome classification separates record refusal, unsupported producers, and the
outer Aeneas failure/divergence cases. It does not assert upstream termination.
-/

open Aeneas Aeneas.Std Result WP vav_core

namespace Vav.OwnedContinuation

open Indexed SubstitutionExecution

def producerTerm {arity : Nat} (argument : owned.Pure)
    (scope : Owned.PureScoped arity argument) : Indexed.Term arity :=
  match argument with
  | .Constant bit => .lit bit
  | .Parameter index => .param ⟨index.val, scope⟩

def mapArgument (argument : owned.Pure) (replacements : Slice term.Term) : Option owned.Pure :=
  match argument with
  | .Constant bit => some (.Constant bit)
  | .Parameter index =>
    match replacements.val[index.val]? with
    | none => none
    | some replacement =>
      match replacement.body with
      | .Literal bit => some (.Constant bit)
      | .Parameter slot => some (.Parameter (UScalar.cast .U8 slot))
      | .Choose _ _ _ => none

theorem substitute_record_refusal (source : owned.continuation.Program) (parameters : Usize)
    (replacements : Slice term.Term) (error : record.SubstitutionError)
    (refused : substitute_record source.template parameters replacements = ok (.Err error)) :
    substitute_owned_record source parameters replacements = ok (.Err (.Record error)) := by
  change record.Program.substitute source.template parameters replacements = _ at refused
  simp [substitute_owned_record, owned.continuation.Program.substitute, refused]

theorem substitute_parameter_arity_refused (source : owned.continuation.Program) (parameters : Usize)
    (replacements : Slice term.Term) (exceeded : 7 < parameters.val) :
    substitute_owned_record source parameters replacements =
      ok (.Err (.Record (.Condition .ParameterArity))) := by
  apply substitute_record_refusal
  have bound : parameters > 7#usize := by scalar_tac
  simp [substitute_record, record.Program.substitute, assignment.Quotation.declaration,
    encoding.Quotation.checked_bytes, assignment.Declaration.substitute,
    encoding.CheckedBytes.impl.term, substitution.substitute, substitution.check_context, bound,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]

theorem substitute_eq (source : owned.continuation.Program) {arity : Nat}
    (scope : Owned.PureScoped arity source.argument)
    (parameters : Usize) (replacements : Slice term.Term)
    (count : replacements.val.length = arity) (template : record.Program)
    (substituted : substitute_record source.template parameters replacements = ok (.Ok template)) :
    substitute_owned_record source parameters replacements = ok
      (match mapArgument source.argument replacements with
       | none => .Err .Producer
       | some argument => .Ok { source with argument, template }) := by
  change record.Program.substitute source.template parameters replacements = _ at substituted
  cases argument : source.argument with
  | Constant bit =>
    simp [substitute_owned_record, owned.continuation.Program.substitute, substituted,
      argument, mapArgument]
  | Parameter index =>
    have bound : index.val < replacements.val.length := by
      simpa [argument, Owned.PureScoped, count] using scope
    obtain ⟨replacement, fetched, value⟩ := spec_imp_exists
      (Slice.index_usize_spec replacements (core.convert.num.FromUsizeU8.from index)
        (by simpa using bound))
    have entry : replacements.val[index.val]? = some replacement := by
      simp [value, List.getElem?_eq_getElem bound]
    simp only [substitute_owned_record, owned.continuation.Program.substitute, substituted,
      bind_tc_ok, argument, lift, fetched, mapArgument, entry]
    cases body : replacement.body <;>
      simp [term.Term.as_literal, term.Term.as_parameter, body]

theorem substitute_result (source : owned.continuation.Program) {arity : Nat}
    (scope : Owned.PureScoped arity source.argument)
    (parameters : Usize) (replacements : Slice term.Term)
    (count : replacements.val.length = arity) :
    substitute_owned_record source parameters replacements = (do
      let result ← substitute_record source.template parameters replacements
      match result with
      | .Err error => ok (.Err (.Record error))
      | .Ok template =>
        ok (match mapArgument source.argument replacements with
          | none => .Err .Producer
          | some argument => .Ok { source with argument, template })) := by
  cases computed : substitute_record source.template parameters replacements with
  | fail error =>
    change record.Program.substitute source.template parameters replacements = _ at computed
    simp [substitute_owned_record, owned.continuation.Program.substitute, computed]
  | div =>
    change record.Program.substitute source.template parameters replacements = _ at computed
    simp [substitute_owned_record, owned.continuation.Program.substitute, computed]
  | ok result =>
    cases result with
    | Err error => exact substitute_record_refusal source parameters replacements error computed
    | Ok template => exact substitute_eq source scope parameters replacements count template computed

section Outcomes

variable (source : owned.continuation.Program) {arity : Nat}
    (scope : Owned.PureScoped arity source.argument)
    (parameters : Usize) (replacements : Slice term.Term)
    (count : replacements.val.length = arity)

include scope count

theorem substitute_accepted_iff (mapped : owned.continuation.Program) :
    substitute_owned_record source parameters replacements = ok (.Ok mapped) ↔
      ∃ template argument,
        substitute_record source.template parameters replacements = ok (.Ok template) ∧
        mapArgument source.argument replacements = some argument ∧
        mapped = { source with argument, template } := by
  rw [substitute_result source scope parameters replacements count]
  cases computed : substitute_record source.template parameters replacements with
  | fail error => simp
  | div => simp
  | ok result =>
    cases result with
    | Err error => simp
    | Ok template =>
      cases selected : mapArgument source.argument replacements <;> simp [eq_comm]

theorem substitute_record_error_iff (error : record.SubstitutionError) :
    substitute_owned_record source parameters replacements = ok (.Err (.Record error)) ↔
      substitute_record source.template parameters replacements = ok (.Err error) := by
  rw [substitute_result source scope parameters replacements count]
  cases computed : substitute_record source.template parameters replacements with
  | fail failure => simp
  | div => simp
  | ok result =>
    cases result with
    | Err error => simp
    | Ok template => cases selected : mapArgument source.argument replacements <;> simp

theorem substitute_producer_error_iff :
    substitute_owned_record source parameters replacements = ok (.Err .Producer) ↔
      (∃ template, substitute_record source.template parameters replacements = ok (.Ok template)) ∧
      mapArgument source.argument replacements = none := by
  rw [substitute_result source scope parameters replacements count]
  cases computed : substitute_record source.template parameters replacements with
  | fail error => simp
  | div => simp
  | ok result =>
    cases result with
    | Err error => simp
    | Ok template => cases selected : mapArgument source.argument replacements <;> simp

theorem substitute_failure_iff (error : Error) :
    substitute_owned_record source parameters replacements = fail error ↔
      substitute_record source.template parameters replacements = fail error := by
  rw [substitute_result source scope parameters replacements count]
  cases computed : substitute_record source.template parameters replacements with
  | fail failure => simp
  | div => simp
  | ok result =>
    cases result with
    | Err error => simp
    | Ok template => cases selected : mapArgument source.argument replacements <;> simp

theorem substitute_divergence_iff :
    substitute_owned_record source parameters replacements = div ↔
      substitute_record source.template parameters replacements = div := by
  rw [substitute_result source scope parameters replacements count]
  cases computed : substitute_record source.template parameters replacements with
  | fail error => simp
  | div => simp
  | ok result =>
    cases result with
    | Err error => simp
    | Ok template => cases selected : mapArgument source.argument replacements <;> simp

end Outcomes

theorem mapped_scoped {source target : Nat} (targetBound : target ≤ 7)
    (σ : Indexed.Substitution source target) (replacements : Slice term.Term)
    (entries : Replacements σ replacements) (argument : owned.Pure)
    (scope : Owned.PureScoped source argument) (mapped : owned.Pure)
    (selected : mapArgument argument replacements = some mapped) :
    Owned.PureScoped target mapped := by
  cases argument with
  | Constant bit => simp [mapArgument] at selected; subst mapped; trivial
  | Parameter index =>
    let slot : Fin source := ⟨index.val, scope⟩
    obtain ⟨replacement, fetched, _, encoded⟩ := entries.entry slot
    simp only [mapArgument, show index.val = slot.val from rfl, fetched] at selected
    have inScope := encoded.inScope
    cases body : replacement.body with
    | Literal bit => simp [body] at selected; subst mapped; trivial
    | Parameter position =>
      have bound : position.val < target := by simpa [body, targetScoped] using inScope
      simp only [body, Option.some.injEq] at selected
      subst mapped
      change (UScalar.cast .U8 position).val < target
      scalar_tac
    | Choose => simp [body] at selected

theorem mapped_term {source target : Nat} (targetBound : target ≤ 7)
    (σ : Indexed.Substitution source target) (replacements : Slice term.Term)
    (entries : Replacements σ replacements) (argument : owned.Pure)
    (scope : Owned.PureScoped source argument) (mapped : owned.Pure)
    (selected : mapArgument argument replacements = some mapped) :
    producerTerm mapped (mapped_scoped targetBound σ replacements entries argument scope mapped selected) =
      (producerTerm argument scope).substitute σ := by
  cases argument with
  | Constant bit => simp [mapArgument] at selected; subst mapped; rfl
  | Parameter index =>
    let slot : Fin source := ⟨index.val, scope⟩
    obtain ⟨replacement, fetched, _, encoded⟩ := entries.entry slot
    simp only [mapArgument, show index.val = slot.val from rfl, fetched] at selected
    have inScope := encoded.inScope
    cases body : replacement.body with
    | Literal bit =>
      simp only [body, Option.some.injEq] at selected
      subst mapped
      exact (encoded.unique (by simpa [body, producerTerm] using (Encodes.literal (arity := target) bit))).symm
    | Parameter position =>
      have bound : position.val < target := by simpa [body, targetScoped] using inScope
      simp only [body, Option.some.injEq] at selected
      subst mapped
      have same := encoded.unique (by simpa [body] using (Encodes.parameter position bound))
      change Indexed.Term.param _ = σ slot
      rw [same]
      simp only [Indexed.Term.param.injEq, Fin.ext_iff]
      scalar_tac
    | Choose => simp [body] at selected

theorem first_interprets (source : owned.continuation.Captured) {arity : Nat}
    (scope : Owned.PureScoped arity source.program.argument)
    (values : Env arity) (agree : Evaluation.Captures values (alloc.vec.Vec.deref source.captures)) :
    first_captured_record source = ok
      (source.program.first, Indexed.eval (producerTerm source.program.argument scope) values) := by
  rcases source with ⟨⟨operation, argument, template, consumer, tail⟩, captures⟩
  cases argument with
  | Constant bit => rfl
  | Parameter index =>
    have bound : index.val < arity := scope
    let slot : Fin arity := ⟨index.val, bound⟩
    have count : captures.val.length = arity := agree.count
    have inBounds : index.val < captures.val.length := by rw [count]; exact bound
    obtain ⟨bit, fetched, value⟩ := spec_imp_exists
      (alloc.vec.Vec.index_usize_spec captures (core.convert.num.FromUsizeU8.from index)
        (by simpa using inBounds))
    have lookup : bit = Indexed.lookup slot values := by
      have entry := agree.entry slot
      change captures.val[index.val]? = some (Indexed.lookup slot values) at entry
      simpa [value, List.getElem?_eq_getElem inBounds] using entry
    simp [first_captured_record, owned.continuation.Captured.first, producerTerm,
      Indexed.eval, fetched, lookup, slot, lift]

theorem substitute_first {arity : Nat} (source : owned.continuation.Program)
    (scope : Owned.PureScoped arity source.argument)
    (parameters : Usize) (targetBound : parameters.val ≤ 7)
    (σ : Indexed.Substitution arity parameters.val) (replacements : Slice term.Term)
    (entries : Replacements σ replacements) (template : record.Program)
    (substituted : substitute_record source.template parameters replacements = ok (.Ok template))
    (argument : owned.Pure) (selected : mapArgument source.argument replacements = some argument)
    (values : Env parameters.val) (captures originalCaptures : alloc.vec.Vec Bool)
    (agree : Evaluation.Captures values (alloc.vec.Vec.deref captures))
    (originalAgree : Evaluation.Captures (σ.inputs values) (alloc.vec.Vec.deref originalCaptures)) :
    substitute_owned_record source parameters replacements =
      ok (.Ok { source with argument, template }) ∧
    first_captured_record ⟨{ source with argument, template }, captures⟩ =
      first_captured_record ⟨source, originalCaptures⟩ := by
  refine ⟨by rw [substitute_eq source scope parameters replacements entries.count template substituted, selected], ?_⟩
  have mappedScope := mapped_scoped targetBound σ replacements entries source.argument scope argument selected
  rw [first_interprets _ mappedScope values agree, first_interprets _ scope _ originalAgree]
  rw [mapped_term targetBound σ replacements entries source.argument scope argument selected,
    Indexed.eval_substitute]

end Vav.OwnedContinuation

/-- info: 'Vav.OwnedContinuation.producerTerm' does not depend on any axioms -/
#guard_msgs in
#print axioms Vav.OwnedContinuation.producerTerm

/-- info: 'Vav.OwnedContinuation.mapArgument' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Vav.OwnedContinuation.mapArgument

/-- info: 'Vav.OwnedContinuation.substitute_record_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.OwnedContinuation.substitute_record_refusal

/-- info: 'Vav.OwnedContinuation.substitute_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.OwnedContinuation.substitute_eq

/-- info: 'Vav.OwnedContinuation.mapped_scoped' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Vav.OwnedContinuation.mapped_scoped

/-- info: 'Vav.OwnedContinuation.mapped_term' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Vav.OwnedContinuation.mapped_term

/-- info: 'Vav.OwnedContinuation.first_interprets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.OwnedContinuation.first_interprets

/-- info: 'Vav.OwnedContinuation.substitute_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.OwnedContinuation.substitute_first

/-- info: 'Vav.OwnedContinuation.substitute_parameter_arity_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.OwnedContinuation.substitute_parameter_arity_refused

/-- info: 'Vav.OwnedContinuation.substitute_result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.OwnedContinuation.substitute_result

/-- info: 'Vav.OwnedContinuation.substitute_accepted_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.OwnedContinuation.substitute_accepted_iff

/-- info: 'Vav.OwnedContinuation.substitute_record_error_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.OwnedContinuation.substitute_record_error_iff

/-- info: 'Vav.OwnedContinuation.substitute_producer_error_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.OwnedContinuation.substitute_producer_error_iff

/-- info: 'Vav.OwnedContinuation.substitute_failure_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.OwnedContinuation.substitute_failure_iff

/-- info: 'Vav.OwnedContinuation.substitute_divergence_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.OwnedContinuation.substitute_divergence_iff
