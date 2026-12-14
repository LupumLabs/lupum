import Minerva.Verification.PetriCallFrameTypedSubstitution

/-!
# Total evaluation of checked observations

Realizations retain complete generated values. A typed substitution constructs
its source realization from its destination; matching types alone never equate
two independently supplied environments. These are reusable observations, not
native execution capabilities.
-/

namespace Minerva.Verification.PetriCallFrame

open _root_.Petri.CallFrame

abbrev TypedDatum (type : ValueType) := { datum : Datum // typeOf datum = type }

structure Realization (context : ValueContext) where
  inputs : Inputs
  results : List Datum
  typed : contextOf inputs results = context

def Realization.ofValues (inputs : Inputs) (results : List Datum) :
    Realization (contextOf inputs results) := ⟨inputs, results, rfl⟩

def Realization.append {context : ValueContext} (environment : Realization context) (returned : Datum) :
    Realization { context with results := context.results ++ [typeOf returned] } where
  inputs := environment.inputs
  results := environment.results ++ [returned]
  typed := by
    have inputs := congrArg ValueContext.inputs environment.typed
    have results := congrArg ValueContext.results environment.typed
    exact congrArg₂ ValueContext.mk inputs (by simpa only [contextOf, List.map_append,
      List.map_cons, List.map_nil] using congrArg (· ++ [typeOf returned]) results)

@[ext] theorem Realization.ext {context : ValueContext} {left right : Realization context}
    (inputs : left.inputs = right.inputs) (results : left.results = right.results) :
    left = right := by
  cases left
  cases right
  cases inputs
  cases results
  rfl

def TypedValue.evaluate {context : ValueContext} {type : ValueType}
    (value : TypedValue context type) (environment : Realization context) : TypedDatum type :=
  have checked : (decode environment.inputs environment.results value.val).map typeOf = some type := by
    rw [← infer_exact, environment.typed]
    exact value.property
  match actual : decode environment.inputs environment.results value.val with
  | some datum => ⟨datum, by simpa only [actual, Option.map_some, Option.some.injEq] using checked⟩
  | none => False.elim (by simp only [actual, Option.map_none, reduceCtorEq] at checked)

theorem TypedValue.decode_evaluate {context : ValueContext} {type : ValueType}
    (value : TypedValue context type) (environment : Realization context) :
    decode environment.inputs environment.results value.val = some (value.evaluate environment).val := by
  have checked : (decode environment.inputs environment.results value.val).map typeOf = some type := by
    rw [← infer_exact, environment.typed]
    exact value.property
  unfold evaluate
  split <;> simp_all

theorem TypedValue.evaluate_eq {context : ValueContext} {type : ValueType}
    (value : TypedValue context type) (environment : Realization context) (datum : Datum)
    (actual : decode environment.inputs environment.results value.val = some datum) :
    (value.evaluate environment).val = datum :=
  Option.some.inj ((value.decode_evaluate environment).symm.trans actual)

namespace ResultSubstitution.Typed

variable {source target : Nat} {substitution : ResultSubstitution source target}
  {before after : ValueContext}

def entry (typed : substitution.Typed before after) (index : Fin source) :
    TypedValue after (before.results[index.val]'(by have := typed.source_length; omega)) :=
  ⟨(substitution.entry index).val, by
    have inside : index.val < before.results.length := by have := typed.source_length; omega
    exact (typed.entries index).trans (List.getElem?_eq_getElem inside)⟩

def pullback (typed : substitution.Typed before after) (environment : Realization after) :
    Realization before where
  inputs := environment.inputs
  results := List.ofFn (fun index : Fin source => ((typed.entry index).evaluate environment).val)
  typed := by
    have inputs := congrArg ValueContext.inputs environment.typed
    have results :
        (List.ofFn (fun index : Fin source => ((typed.entry index).evaluate environment).val)).map
          typeOf = before.results := by
      apply List.ext_getElem
      · simp [typed.source_length]
      · intro index left right
        simp only [List.getElem_map, List.getElem_ofFn]
        exact ((typed.entry ⟨index, by simpa using left⟩).evaluate environment).property
    exact congrArg₂ ValueContext.mk (inputs.trans typed.inputs.symm) results

theorem pullback_corresponds (typed : substitution.Typed before after)
    (environment : Realization after) :
    substitution.Corresponds environment.inputs (typed.pullback environment).results
      environment.results := by
  refine ⟨by simp [pullback], ?_, ?_⟩
  · have equation := congrArg (fun context => context.results.length) environment.typed
    simpa only [contextOf, List.length_map, typed.target_length] using equation
  · intro index
    simpa only [entry, pullback, List.getElem?_ofFn, dif_pos index.isLt] using
      (typed.entry index).decode_evaluate environment

end ResultSubstitution.Typed

theorem TypedValue.evaluate_substitute {source target : Nat}
    {substitution : ResultSubstitution source target} {before after : ValueContext}
    (typed : substitution.Typed before after) {type : ValueType}
    (value : TypedValue before type) (environment : Realization after) :
    (value.substitute typed).evaluate environment = value.evaluate (typed.pullback environment) := by
  apply Subtype.ext
  apply Option.some.inj
  rw [← TypedValue.decode_evaluate, ← TypedValue.decode_evaluate]
  exact decode_substitute substitution (typed.pullback_corresponds environment) value.val

namespace ResultSubstitution.Typed

theorem pullback_unique {source target : Nat} {substitution : ResultSubstitution source target}
    {before after : ValueContext} (typed : substitution.Typed before after)
    (environment : Realization after) (original : Realization before)
    (inputs : original.inputs = environment.inputs)
    (agree : substitution.Corresponds environment.inputs original.results environment.results) :
    typed.pullback environment = original := by
  apply Realization.ext inputs.symm
  apply List.ext_getElem?
  intro index
  by_cases inside : index < source
  · exact ((typed.pullback_corresponds environment).entries ⟨index, inside⟩).symm.trans
      (agree.entries ⟨index, inside⟩)
  · rw [List.getElem?_eq_none (by simp only [pullback, List.length_ofFn]; omega),
      List.getElem?_eq_none (by have := agree.source_length; omega)]

theorem pullback_identity {context : ValueContext} (environment : Realization context) :
    (identity context).pullback environment = environment := by
  refine pullback_unique (identity context) environment environment rfl ?_
  have length := congrArg (fun context => context.results.length) environment.typed
  simp only [contextOf, List.length_map] at length
  rw [← length]
  exact ResultSubstitution.Corresponds.identity environment.inputs environment.results

theorem pullback_comp {first middle last : Nat}
    {left : ResultSubstitution first middle} {right : ResultSubstitution middle last}
    {before between after : ValueContext}
    (leftTyped : left.Typed before between) (rightTyped : right.Typed between after)
    (environment : Realization after) :
    (leftTyped.comp rightTyped).pullback environment =
      leftTyped.pullback (rightTyped.pullback environment) := by
  refine pullback_unique (leftTyped.comp rightTyped) environment
    (leftTyped.pullback (rightTyped.pullback environment)) rfl ?_
  exact (leftTyped.pullback_corresponds (rightTyped.pullback environment)).comp
    (rightTyped.pullback_corresponds environment)

theorem pullback_lift {source target : Nat} {substitution : ResultSubstitution source target}
    {before after : ValueContext} (typed : substitution.Typed before after)
    (environment : Realization after) (returned : Datum) :
    (typed.lift (typeOf returned)).pullback (environment.append returned) =
      (typed.pullback environment).append returned := by
  refine pullback_unique (typed.lift (typeOf returned)) (environment.append returned)
    ((typed.pullback environment).append returned) rfl ?_
  exact (typed.pullback_corresponds environment).lift returned

theorem callMeaning_pullback {source target : Nat} {substitution : ResultSubstitution source target}
    {before after : ValueContext} (typed : substitution.Typed before after)
    (environment : Realization after) (call : Call) :
    callMeaning environment.inputs environment.results (substitution.call call) =
      callMeaning (typed.pullback environment).inputs (typed.pullback environment).results call :=
  callMeaning_substitute substitution (typed.pullback_corresponds environment) call

theorem calls_pullback {source target : Nat} {substitution : ResultSubstitution source target}
    {before after : ValueContext} (typed : substitution.Typed before after)
    (environment : Realization after) (calls : List Call) (values : List Datum) :
    Calls environment.inputs environment.results (substitution.calls calls) values ↔
      Calls (typed.pullback environment).inputs (typed.pullback environment).results calls values :=
  calls_substitute substitution (typed.pullback_corresponds environment) calls values

end ResultSubstitution.Typed

end Minerva.Verification.PetriCallFrame

/-- info: 'Minerva.Verification.PetriCallFrame.Realization.ext' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCallFrame.Realization.ext

/-- info: 'Minerva.Verification.PetriCallFrame.TypedValue.decode_evaluate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCallFrame.TypedValue.decode_evaluate

/-- info: 'Minerva.Verification.PetriCallFrame.TypedValue.evaluate_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCallFrame.TypedValue.evaluate_eq

/-- info: 'Minerva.Verification.PetriCallFrame.ResultSubstitution.Typed.pullback_corresponds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCallFrame.ResultSubstitution.Typed.pullback_corresponds

/-- info: 'Minerva.Verification.PetriCallFrame.TypedValue.evaluate_substitute' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCallFrame.TypedValue.evaluate_substitute

/-- info: 'Minerva.Verification.PetriCallFrame.ResultSubstitution.Typed.pullback_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCallFrame.ResultSubstitution.Typed.pullback_unique

/-- info: 'Minerva.Verification.PetriCallFrame.ResultSubstitution.Typed.pullback_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCallFrame.ResultSubstitution.Typed.pullback_identity

/-- info: 'Minerva.Verification.PetriCallFrame.ResultSubstitution.Typed.pullback_comp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCallFrame.ResultSubstitution.Typed.pullback_comp

/-- info: 'Minerva.Verification.PetriCallFrame.ResultSubstitution.Typed.pullback_lift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCallFrame.ResultSubstitution.Typed.pullback_lift

/-- info: 'Minerva.Verification.PetriCallFrame.ResultSubstitution.Typed.callMeaning_pullback' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCallFrame.ResultSubstitution.Typed.callMeaning_pullback

/-- info: 'Minerva.Verification.PetriCallFrame.ResultSubstitution.Typed.calls_pullback' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCallFrame.ResultSubstitution.Typed.calls_pullback
