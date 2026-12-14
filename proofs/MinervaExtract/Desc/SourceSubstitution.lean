import Desc.SourceDependent
import Vav.OwnedSubstitution

open Aeneas Aeneas.Std Result affectio vav_core
open MinervaExtract.ResultModel

namespace Desc.Source

open Vav.Owned

private theorem pureValue_congr {arity : Nat} (inputs : Fin arity → Bool)
    {left right : owned.Pure} (same : left = right)
    (hl : PureScoped arity left) (hr : PureScoped arity right) :
    pureValue inputs left hl = pureValue inputs right hr := by
  cases same
  rfl

def inputImage {source target : Std.U8} {sigma : Slice owned.Pure}
    (substitution : Vav.Owned.Substitution source target sigma)
    (inputs : Fin source.val → Bool) : Fin target.val → Bool :=
  fun index => pureValue inputs (sigma.val[index.val]'(by simp [substitution.arity]))
    (substitution.coordinates _ (List.getElem_mem _))

theorem pureValue_substitution {source target : Std.U8} {sigma : Slice owned.Pure}
    (substitution : Vav.Owned.Substitution source target sigma)
    (inputs : Fin source.val → Bool) (term : owned.Pure) (scope : PureScoped target.val term) :
    pureValue inputs (mapPure sigma term) (mapPure_scoped substitution scope) =
      pureValue (inputImage substitution inputs) term scope := by
  cases term with
  | Constant bit => rfl
  | Parameter index =>
    have hi : index.val < sigma.val.length := by simpa [substitution.arity, PureScoped] using scope
    have mapped : mapPure sigma (.Parameter index) = sigma.val[index.val] := by
      simp [mapPure, List.getElem?_eq_getElem hi]
    exact pureValue_congr inputs mapped _ _

theorem bodyValue_substitution {source target : Std.U8} {sigma : Slice owned.Pure}
    (substitution : Vav.Owned.Substitution source target sigma)
    (inputs : Fin source.val → Bool) (body : owned.Body) (scope : BodyScoped target.val body)
    (mappedScope : BodyScoped source.val (mapBody sigma body)) (actualCursor : Nat) :
    bodyValue inputs (mapBody sigma body) mappedScope actualCursor =
      bodyValue (inputImage substitution inputs) body scope actualCursor := by
  cases body with
  | Pure term => exact pureValue_substitution substitution inputs term scope
  | CursorParity => rfl

/-- The pullback retains the actual generated source admission and reindexing subject. -/
def pullback {rawSource : owned.Source} (checked : Checked rawSource) {source : Std.U8}
    {sigma : Slice owned.Pure} (substitution : Vav.Owned.Substitution source checked.program.arity sigma) :
    Checked (quote (mapProgram source sigma checked.program)) :=
  { program := mapProgram source sigma checked.program,
    admitted := admit_quote _ (mapProgram_scoped substitution checked.scope) }

theorem pullback_generated {rawSource : owned.Source} (checked : Checked rawSource) {source : Std.U8}
    {sigma : Slice owned.Pure} (substitution : Vav.Owned.Substitution source checked.program.arity sigma) :
    owned.Program.reindex checked.program source sigma = ok (.Ok (pullback checked substitution).program) :=
  (reindex_iff checked.scope).mpr ⟨substitution, rfl⟩

theorem first_pullback {rawSource : owned.Source} (checked : Checked rawSource) {source : Std.U8}
    {sigma : Slice owned.Pure} (substitution : Vav.Owned.Substitution source checked.program.arity sigma)
    (inputs : Fin source.val → Bool) :
    first (pullback checked substitution) inputs = first checked (inputImage substitution inputs) := by
  simp only [first, pullback, mapProgram]
  rw [pureValue_substitution substitution inputs checked.program.argument checked.scope.2.1]

/-- The same returned state supplies the continuation index on both paths. -/
theorem next_pullback {rawSource : owned.Source} (checked : Checked rawSource) {source : Std.U8}
    {sigma : Slice owned.Pure} (substitution : Vav.Owned.Substitution source checked.program.arity sigma)
    (inputs : Fin source.val → Bool) (outcome : desc.Outcome) (state : desc.State) :
    next (pullback checked substitution) inputs outcome state =
      next checked (inputImage substitution inputs) outcome state := by
  simp only [next, pullback, mapProgram]
  rw [bodyValue_substitution substitution inputs checked.program.body checked.scope.2.2]

/-- Equality includes startup refusals, protocol stops, outer failures and divergence. -/
theorem run_pullback {rawSource : owned.Source} (checked : Checked rawSource) {source : Std.U8}
    {sigma : Slice owned.Pure} (substitution : Vav.Owned.Substitution source checked.program.arity sigma)
    (inputs : Fin source.val → Bool) (before : desc.Store) (owner : desc.Handle) :
    run (pullback checked substitution) inputs before owner =
      run checked (inputImage substitution inputs) before owner := by
  simp only [run, first_pullback checked substitution inputs]
  have same : next (pullback checked substitution) inputs = next checked (inputImage substitution inputs) := by
    funext outcome state
    exact next_pullback checked substitution inputs outcome state
  rw [same]

theorem Ready.pullback {rawSource : owned.Source} {checked : Checked rawSource} {source : Std.U8}
    {sigma : Slice owned.Pure} (substitution : Vav.Owned.Substitution source checked.program.arity sigma)
    {inputs : Fin source.val → Bool} {before : desc.Store} {origin : Claim} {frame : List Claim}
    (ready : Ready checked (inputImage substitution inputs) before origin frame) :
    Ready (pullback checked substitution) inputs before origin frame where
  owns := ready.owns
  firstRoom := by simpa only [first_pullback] using ready.firstRoom
  nextRoom := by
    intro outcome renewed after packet call post success
    rw [next_pullback]
    exact ready.nextRoom outcome renewed after packet
      (by simpa only [first_pullback] using call)
      (by simpa only [first_pullback] using post) success

end Desc.Source

namespace Desc.SourceDependent

open Desc.Source Desc.RunResult Vav.Owned

theorem selected_pullback {rawSource : owned.Source} (checked : Checked rawSource) {source : Std.U8}
    {sigma : Slice owned.Pure} (substitution : Vav.Owned.Substitution source checked.program.arity sigma)
    (inputs : Fin source.val → Bool) (packet : Sigma Cursor) :
    selected (pullback checked substitution) inputs packet =
      selected checked (inputImage substitution inputs) packet := by
  rw [selected_eq_next, selected_eq_next, next_pullback]

theorem execute_pullback_erases {rawSource : owned.Source} {checked : Checked rawSource} {source : Std.U8}
    {sigma : Slice owned.Pure} (substitution : Vav.Owned.Substitution source checked.program.arity sigma)
    {inputs : Fin source.val → Bool} {before : desc.Store} {origin : Claim} {frame : List Claim}
    (ready : Ready checked (inputImage substitution inputs) before origin frame) :
    restore (State.mapValue Sigma.fst (execute (ready.pullback substitution))) =
      restore (State.mapValue Sigma.fst (execute ready)) := by
  rw [execute_erases, execute_erases, run_pullback]

/-- Only this terminal-cursor family is recovered from the complete returned state. -/
theorem terminal_cursor_reconstruct (result : Computation (Sigma Cursor)) :
    State.mapValue (fun success => (⟨success, cursor success⟩ : Sigma Cursor))
      (State.mapValue Sigma.fst result) = result := by
  cases result with
  | fail _ => rfl
  | div => rfl
  | ok pair =>
    rcases pair with ⟨result, after⟩
    cases result with
    | Err stop => rfl
    | Ok packet =>
      rcases packet with ⟨success, index, terminal⟩
      have same : (cursor success).index = index :=
        Fin.ext terminal.symm
      have witness : cursor success = (⟨index, terminal⟩ : Cursor success) := by
        cases index
        simp_all [cursor]
      change (ok (.Ok ⟨success, cursor success⟩, after) : Computation (Sigma Cursor)) = _
      rw [witness]

/-- Equality retains the dependent cursor, its actual owner, and every stop branch. -/
theorem execute_pullback {rawSource : owned.Source} {checked : Checked rawSource} {source : Std.U8}
    {sigma : Slice owned.Pure} (substitution : Vav.Owned.Substitution source checked.program.arity sigma)
    {inputs : Fin source.val → Bool} {before : desc.Store} {origin : Claim} {frame : List Claim}
    (ready : Ready checked (inputImage substitution inputs) before origin frame) :
    execute (ready.pullback substitution) = execute ready := by
  have same := congrArg normalize (execute_pullback_erases substitution ready)
  simp only [normalize_restore] at same
  have reconstructed := congrArg
    (State.mapValue (fun success => (⟨success, cursor success⟩ : Sigma Cursor))) same
  simpa only [terminal_cursor_reconstruct] using reconstructed

end Desc.SourceDependent

/-- info: 'Desc.Source.inputImage' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Source.inputImage

/-- info: 'Desc.Source.pureValue_substitution' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Source.pureValue_substitution

/-- info: 'Desc.Source.bodyValue_substitution' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Source.bodyValue_substitution

/-- info: 'Desc.Source.pullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Source.pullback

/-- info: 'Desc.Source.pullback_generated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Source.pullback_generated

/-- info: 'Desc.Source.first_pullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Source.first_pullback

/-- info: 'Desc.Source.next_pullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Source.next_pullback

/-- info: 'Desc.Source.run_pullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Source.run_pullback

/-- info: 'Desc.Source.Ready.pullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Source.Ready.pullback

/-- info: 'Desc.SourceDependent.selected_pullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.SourceDependent.selected_pullback

/-- info: 'Desc.SourceDependent.execute_pullback_erases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.SourceDependent.execute_pullback_erases

/-- info: 'Desc.SourceDependent.terminal_cursor_reconstruct' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.SourceDependent.terminal_cursor_reconstruct

/-- info: 'Desc.SourceDependent.execute_pullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.SourceDependent.execute_pullback
