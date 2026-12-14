import Vav.Owned
import Desc.Dependent

open Aeneas Aeneas.Std Result ControlFlow WP
open affectio vav_core
open MinervaExtract.ResultModel

namespace Desc.Source

/-- Rust admission supplies the entire source binding, not just an arity. -/
structure Checked (source : owned.Source) where
  program : owned.Program
  admitted : owned.Program.admit source = ok (.Ok program)

theorem Checked.scope {source : owned.Source} (checked : Checked source) :
    Vav.Owned.Scoped checked.program := (Vav.Owned.admit_sound _ _ checked.admitted).2

theorem Checked.binding {source : owned.Source} (checked : Checked source) :
    source = Vav.Owned.quote checked.program := (Vav.Owned.admit_sound _ _ checked.admitted).1

abbrev Inputs (program : owned.Program) := Fin program.arity.val → Bool

def pureValue {arity : Nat} (inputs : Fin arity → Bool) (argument : owned.Pure)
    (scope : Vav.Owned.PureScoped arity argument) : Bool :=
  match argument with
  | .Constant bit => bit
  | .Parameter index => inputs ⟨index.val, scope⟩

def bodyValue {arity : Nat} (inputs : Fin arity → Bool) (body : owned.Body)
    (scope : Vav.Owned.BodyScoped arity body) (prefixLength : Nat) : Bool :=
  match body with
  | .Pure argument => pureValue inputs argument scope
  | .CursorParity => prefixLength % 2 == 1

def kind : owned.Operation → desc.Kind
  | .Append => .Append
  | .RefuseAfterAppend => .RefuseAfterAppend
  | .FaultAfterAppend => .FaultAfterAppend

def primitive (operation : owned.Operation) (bit : Bool) : desc.Program :=
  { arity := 0#usize,
    steps := ⟨[{ kind := kind operation, term := .Constant bit, tag := false }], by scalar_tac⟩ }

theorem primitive_admitted (operation : owned.Operation) (bit : Bool) :
    desc.Program.new (primitive operation bit).arity (primitive operation bit).steps =
      ok (.Ok (primitive operation bit)) := by
  unfold desc.Program.new desc.Program.new_loop
  rw [loop.eq_1]
  dsimp only
  rw [new_body _ _ _ (by simp [primitive])]
  simp only [primitive, scopeError]
  have hi : 0#usize + 1#usize = ok 1#usize := by
    obtain ⟨value, hv, he⟩ := spec_imp_exists
      (Usize.add_spec (x := 0#usize) (y := 1#usize) (by scalar_tac))
    have eq : value = 1#usize := UScalar.eq_of_val_eq (by simpa using he)
    simpa [eq] using hv
  rw [hi, bind_tc_ok]
  dsimp only
  rw [loop.eq_1]
  simp [desc.Program.new_loop.body]

def request (operation : owned.Operation) (bit : Bool) : Request :=
  { program := primitive operation bit, env := Slice.new Bool,
    admitted := primitive_admitted operation bit, environment := rfl }

def first {source : owned.Source} (checked : Checked source) (inputs : Inputs checked.program) : Request :=
  request checked.program.first (pureValue inputs checked.program.argument checked.scope.2.1)

/-- The first returned state supplies the dependent coordinate at the second call. -/
def next {source : owned.Source} (checked : Checked source) (inputs : Inputs checked.program)
    (_outcome : desc.Outcome) (state : desc.State) : Request :=
  request checked.program.«then»
    (bodyValue inputs checked.program.body checked.scope.2.2 state.prefix.val.length)

def run {source : owned.Source} (checked : Checked source) (inputs : Inputs checked.program)
    (before : desc.Store) (owner : desc.Handle) : RunComputation :=
  thenRun (desc.Store.run before (first checked inputs).program owner (first checked inputs).env)
    (runNext (next checked inputs))

/-- Capacity is required at the actual first return, not at an advertised endpoint. -/
structure Ready {source : owned.Source} (checked : Checked source) (inputs : Inputs checked.program)
    (before : desc.Store) (origin : Claim) (frame : List Claim) : Prop where
  owns : Owns before (origin :: frame)
  firstRoom : StoreRunRoom before (first checked inputs).program origin.state
  nextRoom : ∀ outcome renewed after (packet : Returned outcome renewed),
    desc.Store.run before (first checked inputs).program origin.handle (first checked inputs).env =
      ok (.Ok (outcome, renewed), after) →
    RunPost (first checked inputs).program (first checked inputs).env origin frame before after outcome renewed →
    outcome.tag = .Ok →
    StoreRunRoom after (next checked inputs outcome packet.claim.state).program packet.claim.state

theorem source_sequence {source : owned.Source} {checked : Checked source}
    {inputs : Inputs checked.program} {before : desc.Store} {origin : Claim} {frame : List Claim}
    (ready : Ready checked inputs before origin frame) :
    RunSequence (first checked inputs).program (first checked inputs).env origin frame before
      (next checked inputs) (run checked inputs before origin.handle) :=
  ready.owns.sequence (first checked inputs) ready.firstRoom (next checked inputs) ready.nextRoom

open RunResult DependentResult

/-- The result's bound is the actual returned support, with an exact terminal cursor. -/
structure Cursor (success : Success) where
  index : Fin (success.claim.state.prefix.val.length + 1)
  terminal : index.val = success.claim.state.prefix.val.length

def cursor (success : Success) : Cursor success :=
  ⟨⟨success.claim.state.prefix.val.length, Nat.lt_succ_self _⟩, rfl⟩

theorem continuation_uses_actual_support {source : owned.Source} (checked : Checked source)
    (inputs : Inputs checked.program) (outcome : desc.Outcome) (state : desc.State)
    (dependent : checked.program.body = .CursorParity) :
    (next checked inputs outcome state).program =
      primitive checked.program.«then» (state.prefix.val.length % 2 == 1) := by
  simp only [next, request]
  congr 1
  unfold bodyValue
  split <;> simp_all

theorem first_stop {source : owned.Source} (checked : Checked source)
    (inputs : Inputs checked.program) (before after : desc.Store) (owner : desc.Handle)
    (outcome : desc.Outcome) (renewed : Option desc.Handle)
    (call : desc.Store.run before (first checked inputs).program owner (first checked inputs).env =
      ok (.Ok (outcome, renewed), after)) (stopped : outcome.tag = .Refusal ∨ outcome.tag = .Fault) :
    run checked inputs before owner = ok (.Ok (outcome, renewed), after) := by
  unfold run
  rw [call, thenRun_stopped _ _ _ stopped]

end Desc.Source

/-- info: 'Desc.Source.Checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Source.Checked

/-- info: 'Desc.Source.Checked.scope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Source.Checked.scope

/-- info: 'Desc.Source.Checked.binding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Source.Checked.binding

/-- info: 'Desc.Source.Inputs' does not depend on any axioms -/
#guard_msgs in
#print axioms Desc.Source.Inputs

/-- info: 'Desc.Source.pureValue' does not depend on any axioms -/
#guard_msgs in
#print axioms Desc.Source.pureValue

/-- info: 'Desc.Source.bodyValue' does not depend on any axioms -/
#guard_msgs in
#print axioms Desc.Source.bodyValue

/-- info: 'Desc.Source.kind' does not depend on any axioms -/
#guard_msgs in
#print axioms Desc.Source.kind

/-- info: 'Desc.Source.primitive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Source.primitive

/-- info: 'Desc.Source.primitive_admitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Source.primitive_admitted

/-- info: 'Desc.Source.request' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Source.request

/-- info: 'Desc.Source.first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Source.first

/-- info: 'Desc.Source.next' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Source.next

/-- info: 'Desc.Source.run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Source.run

/-- info: 'Desc.Source.Ready' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Source.Ready

/-- info: 'Desc.Source.source_sequence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Source.source_sequence

/-- info: 'Desc.Source.Cursor' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Source.Cursor

/-- info: 'Desc.Source.cursor' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Source.cursor

/-- info: 'Desc.Source.continuation_uses_actual_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Source.continuation_uses_actual_support

/-- info: 'Desc.Source.first_stop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Source.first_stop
