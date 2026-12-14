import Desc.Vave.Readout
import Desc.SourceSubstitution
import Desc.Client.Proofs

open Aeneas Aeneas.Std Result WP affectio vav_core

namespace Desc.Vave

open Source

def inputs {program : owned.Program} (values : Slice Bool)
    (length : values.val.length = program.arity.val) : Inputs program :=
  fun index => values.val[index.val]'(by omega)

def compileBody {arity : Nat} (operation : owned.Operation) (values : Fin arity → Bool)
    (body : owned.Body) (scope : Vav.Owned.BodyScoped arity body) : vave.Continuation :=
  match body with
  | .Pure argument => .Pure (primitive operation (pureValue values argument scope))
  | .CursorParity => .CursorParity (primitive operation false) (primitive operation true)

def continuation {source : owned.Source} (checked : Checked source)
    (values : Inputs checked.program) : vave.Continuation :=
  compileBody checked.program.«then» values checked.program.body checked.scope.2.2

def prepare {source : owned.Source} (checked : Checked source)
    (values : Inputs checked.program) : vave.Prepared :=
  ⟨(first checked values).program, continuation checked values⟩

theorem primitive_eq (operation : owned.Operation) (bit : Bool) :
    vave.primitive operation bit = ok (primitive operation bit) := by
  have same : vave.primitive operation bit = (do
      let result ← desc_client.primitive (kind operation) bit
      match result with
      | .Ok program => ok program
      | .Err _ => fail .panic) := by cases operation <;> rfl
  rw [same, Client.primitive_eq]
  rfl

theorem pure_eq {program : owned.Program} (values : Slice Bool)
    (length : values.val.length = program.arity.val) (argument : owned.Pure)
    (scope : Vav.Owned.PureScoped program.arity.val argument) :
    vave.pure argument values = ok (pureValue (inputs values length) argument scope) := by
  cases argument with
  | Constant bit => rfl
  | Parameter index =>
    simp only [vave.pure, lift, bind_tc_ok]
    obtain ⟨bit, hb, same⟩ := spec_imp_exists
      (Slice.index_usize_spec values (core.convert.num.FromUsizeU8.from index)
        (by simpa [length, Vav.Owned.PureScoped] using scope))
    simpa [same, pureValue, inputs] using hb

theorem prepare_eq {source : owned.Source} (checked : Checked source) (values : Slice Bool)
    (length : values.val.length = checked.program.arity.val) :
    vave.Prepared.new checked.program values = ok (.Ok (prepare checked (inputs values length))) := by
  rcases checked with ⟨⟨arity, operation, argument, nextOperation, body⟩, admitted⟩
  let checked : Checked source := ⟨⟨arity, operation, argument, nextOperation, body⟩, admitted⟩
  change vave.Prepared.new checked.program values = ok (.Ok (prepare checked (inputs values length)))
  simp only [vave.Prepared.new, vav.owned.Program.arity, owned.Program.impl.arity,
    vav.owned.Program.first, owned.Program.impl.first,
    vav.owned.Program.«then», owned.Program.impl.«then», bind_tc_ok,
    lift]
  have same : Slice.len values = core.convert.num.FromUsizeU8.from checked.program.arity :=
    UScalar.eq_of_val_eq (by simpa using length)
  simp only [same, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  simp only [uncurry]
  rw [pure_eq values length checked.program.argument checked.scope.2.1, bind_tc_ok,
    primitive_eq, bind_tc_ok]
  cases body with
  | Pure nextArgument =>
    have argScope : Vav.Owned.PureScoped checked.program.arity.val nextArgument := checked.scope.2.2
    simp [checked, pure_eq values length nextArgument argScope, primitive_eq, prepare, first,
      request, continuation, compileBody]
  | CursorParity => simp [checked, primitive_eq, prepare, first, request, continuation, compileBody]

theorem compileBody_select {arity : Nat} (operation : owned.Operation)
    (values : Fin arity → Bool) (body : owned.Body) (scope : Vav.Owned.BodyScoped arity body)
    (endpoint : vave.Endpoint) :
    vave.Continuation.select (compileBody operation values body scope) endpoint =
      ok (primitive operation (bodyValue values body scope endpoint.state.prefix.val.length)) := by
  cases body with
  | Pure argument => rfl
  | CursorParity =>
    simp only [compileBody, vave.Continuation.select, cursor_readout, bind_tc_ok,
      cursorReadout, bodyValue]
    split <;> simp_all

theorem select_eq {source : owned.Source} (checked : Checked source)
    (values : Inputs checked.program) (endpoint : vave.Endpoint) (outcome : desc.Outcome) :
    vave.Continuation.select (continuation checked values) endpoint =
      ok ((next checked values outcome endpoint.state).program) :=
  compileBody_select checked.program.«then» values checked.program.body checked.scope.2.2 endpoint

theorem prepare_refused (program : owned.Program) (values : Slice Bool)
    (length : values.val.length ≠ program.arity.val) :
    vave.Prepared.new program values = ok (.Err ()) := by
  simp [vave.Prepared.new, vav.owned.Program.arity, owned.Program.impl.arity, lift, length]

theorem prepare_total {source : owned.Source} (checked : Checked source) (values : Slice Bool) :
    ∃ result, vave.Prepared.new checked.program values = ok result := by
  by_cases length : values.val.length = checked.program.arity.val
  · exact ⟨_, prepare_eq checked values length⟩
  · exact ⟨_, prepare_refused checked.program values length⟩

theorem compileBody_substitution {source target : Std.U8} {sigma : Slice owned.Pure}
    (substitution : Vav.Owned.Substitution source target sigma)
    (operation : owned.Operation) (values : Fin source.val → Bool) (body : owned.Body)
    (scope : Vav.Owned.BodyScoped target.val body)
    (mappedScope : Vav.Owned.BodyScoped source.val (Vav.Owned.mapBody sigma body)) :
    compileBody operation values (Vav.Owned.mapBody sigma body) mappedScope =
      compileBody operation (inputImage substitution values) body scope := by
  cases body with
  | Pure argument =>
    change vave.Continuation.Pure (primitive operation
      (pureValue values (Vav.Owned.mapPure sigma argument) mappedScope)) = _
    rw [pureValue_substitution substitution values argument scope]
    rfl
  | CursorParity => rfl

theorem prepare_pullback {rawSource : owned.Source} (checked : Checked rawSource) {source : Std.U8}
    {sigma : Slice owned.Pure} (substitution : Vav.Owned.Substitution source checked.program.arity sigma)
    (values : Fin source.val → Bool) :
    prepare (pullback checked substitution) values = prepare checked (inputImage substitution values) := by
  unfold prepare
  rw [first_pullback]
  congr 1
  exact compileBody_substitution substitution checked.program.«then» values
    checked.program.body checked.scope.2.2 (pullback checked substitution).scope.2.2

/-- Equality includes the enriched interrupted endpoint and every outer result. -/
theorem run_pullback {rawSource : owned.Source} (checked : Checked rawSource) {source : Std.U8}
    {sigma : Slice owned.Pure} (substitution : Vav.Owned.Substitution source checked.program.arity sigma)
    (values : Fin source.val → Bool) (store : desc.Store) (owner : desc.Handle) :
    vave.Prepared.run (prepare (pullback checked substitution) values) store owner =
      vave.Prepared.run (prepare checked (inputImage substitution values)) store owner := by
  rw [prepare_pullback]

end Desc.Vave

/-- info: 'Desc.Vave.inputs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.inputs

/-- info: 'Desc.Vave.compileBody' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.compileBody

/-- info: 'Desc.Vave.continuation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.continuation

/-- info: 'Desc.Vave.prepare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.prepare

/-- info: 'Desc.Vave.primitive_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.primitive_eq

/-- info: 'Desc.Vave.pure_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.pure_eq

/-- info: 'Desc.Vave.prepare_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.prepare_eq

/-- info: 'Desc.Vave.compileBody_select' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.compileBody_select

/-- info: 'Desc.Vave.select_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.select_eq

/-- info: 'Desc.Vave.prepare_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.prepare_refused

/-- info: 'Desc.Vave.prepare_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.prepare_total

/-- info: 'Desc.Vave.compileBody_substitution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.compileBody_substitution

/-- info: 'Desc.Vave.prepare_pullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.prepare_pullback

/-- info: 'Desc.Vave.run_pullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.run_pullback
