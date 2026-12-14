import Minerva.Verification.CubeOwnedSubstitution

/-!
Two successive owned pullbacks share the Boolean input effect of the actual generated
cube composite. This gives a comparison of alternative executions at one supplied
entry store and owner, including the actual continuation cursor and protocol stops.

A correspondence with `Vave.Sequence.Readout` would require a binding from the
same admitted source and input array to a compiled `owned.sequence.Captured`
and its prepared plan. It would need to match the actual requests, cursor support,
returned owner and store of the two executions. Under the sequence invocation
law, a preparation pause retains the residual and store, so the comparison also
needs an observation relation for that pause and resume.
-/

namespace Minerva.Verification.CubeRouteContact

open Aeneas Aeneas.Std Result affectus affectio vav_core AffectusProof
open CubeOwnedSubstitution (widen)
open MinervaExtract.ResultModel

/-- The checked source obtained by reindexing along this actual admitted cube map. -/
abbrev pullback {rawSource : owned.Source} (checked : Desc.Source.Checked rawSource)
    {source : U8} (map : AdmittedCube (widen source) (widen checked.program.arity))
    (bound : source.val ≤ 8) :=
  Desc.Source.pullback checked (CubeOwnedSubstitution.table_substitution map bound)

/-- The second generated reindexing receives the first generated reindexing's actual program. -/
theorem reindex_then {rawSource : owned.Source} (checked : Desc.Source.Checked rawSource)
    {source middle : U8}
    (first : AdmittedCube (widen source) (widen middle))
    (second : AdmittedCube (widen middle) (widen checked.program.arity))
    (sourceBound : source.val ≤ 8) (middleBound : middle.val ≤ 8) :
    (do
      let intermediate ← owned.Program.reindex checked.program middle (CubeOwnedSubstitution.table second)
      match intermediate with
      | .Ok program => owned.Program.reindex program source (CubeOwnedSubstitution.table first)
      | .Err reason => ok (.Err reason)) =
      ok (.Ok (pullback (pullback checked second middleBound) first sourceBound).program) := by
  rw [Desc.Source.pullback_generated checked (CubeOwnedSubstitution.table_substitution second middleBound),
    bind_tc_ok]
  exact Desc.Source.pullback_generated (pullback checked second middleBound)
    (CubeOwnedSubstitution.table_substitution first sourceBound)

private theorem applied_then {source middle target : Usize}
    (first : AdmittedCube source middle) (second : AdmittedCube middle target)
    (composite : AdmittedCube source target)
    (returned : cube.CubeMap.then first.val second.val = ok composite.val)
    (values : Array Bool source) :
    CubeSubstitution.applied second (CubeSubstitution.applied first values) =
      CubeSubstitution.applied composite values := by
  have generated : cube.CubeMap.then first.val second.val =
      ok (encodeCube (fun axis => composeCoordinate (decodeCube first) (decodeCube second axis))).val := by
    simpa only [encode_decode_cube] using then_correct (decodeCube first) (decodeCube second)
  have same : composite = _ := Subtype.ext (Result.ok.inj (returned.symm.trans generated))
  rw [same]
  unfold CubeSubstitution.applied
  apply congrArg (tabulate target)
  funext axis
  rw [decode_encode_cube]
  cases decodeCube second axis <;> simp [composeCoordinate, evalCoordinate, AffectusProof.read, tabulate]

/-- Both requests use the same substituted inputs, and the continuation retains its supplied
outcome, state and dependent cursor. -/
theorem stages_then {rawSource : owned.Source} (checked : Desc.Source.Checked rawSource)
    {source middle : U8}
    (first : AdmittedCube (widen source) (widen middle))
    (second : AdmittedCube (widen middle) (widen checked.program.arity))
    (composite : AdmittedCube (widen source) (widen checked.program.arity))
    (returned : cube.CubeMap.then first.val second.val = ok composite.val)
    (sourceBound : source.val ≤ 8) (middleBound : middle.val ≤ 8)
    (values : Array Bool (widen source)) :
    let mapped := pullback (pullback checked second middleBound) first sourceBound
    let target := read (CubeSubstitution.applied composite values)
    Desc.Source.first mapped (read values) = Desc.Source.first checked target ∧
      Desc.Source.next mapped (read values) = Desc.Source.next checked target ∧
      Desc.SourceDependent.selected mapped (read values) = Desc.SourceDependent.selected checked target := by
  have outer := CubeOwnedSubstitution.stages_pullback
    (pullback checked second middleBound) first sourceBound values
  have inner := CubeOwnedSubstitution.stages_pullback checked second middleBound
    (CubeSubstitution.applied first values)
  rw [applied_then first second composite returned values] at inner
  exact ⟨outer.1.trans inner.1,
    funext fun outcome => funext fun state => (outer.2.1 outcome state).trans (inner.2.1 outcome state),
    funext fun packet => (outer.2.2 packet).trans (inner.2.2 packet)⟩

/-- One supplied handle enters this invocation. The raw dispatcher continues only with the
first call's actual result, renewed handle and store. -/
theorem run_then {rawSource : owned.Source} (checked : Desc.Source.Checked rawSource)
    {source middle : U8}
    (first : AdmittedCube (widen source) (widen middle))
    (second : AdmittedCube (widen middle) (widen checked.program.arity))
    (composite : AdmittedCube (widen source) (widen checked.program.arity))
    (returned : cube.CubeMap.then first.val second.val = ok composite.val)
    (sourceBound : source.val ≤ 8) (middleBound : middle.val ≤ 8)
    (values : Array Bool (widen source)) (before : desc.Store) (owner : desc.Handle) :
    Desc.Source.run (pullback (pullback checked second middleBound) first sourceBound)
        (read values) before owner =
      (do let target ← cube.CubeMap.apply composite.val values
          Desc.Source.run checked (read target) before owner) := by
  have outer := CubeOwnedSubstitution.run_pullback
    (pullback checked second middleBound) first sourceBound values before owner
  rw [CubeSubstitution.apply_exact, bind_tc_ok] at outer
  have inner := CubeOwnedSubstitution.run_pullback checked second middleBound
    (CubeSubstitution.applied first values) before owner
  rw [CubeSubstitution.apply_exact, bind_tc_ok, applied_then first second composite returned values] at inner
  rw [CubeSubstitution.apply_exact, bind_tc_ok]
  exact outer.trans inner

section Routes

variable {rawSource : owned.Source} (checked : Desc.Source.Checked rawSource)
  {source leftMiddle rightMiddle : U8}
  (leftFirst : AdmittedCube (widen source) (widen leftMiddle))
  (leftSecond : AdmittedCube (widen leftMiddle) (widen checked.program.arity))
  (rightFirst : AdmittedCube (widen source) (widen rightMiddle))
  (rightSecond : AdmittedCube (widen rightMiddle) (widen checked.program.arity))
  (composite : AdmittedCube (widen source) (widen checked.program.arity))
  (leftReturned : cube.CubeMap.then leftFirst.val leftSecond.val = ok composite.val)
  (rightReturned : cube.CubeMap.then rightFirst.val rightSecond.val = ok composite.val)
  (sourceBound : source.val ≤ 8) (leftBound : leftMiddle.val ≤ 8) (rightBound : rightMiddle.val ≤ 8)
  (values : Array Bool (widen source))

include leftReturned rightReturned

/-- The two routes compare requests on the original array and the same returned arguments.
`runNext` also uses the same actual after-store and renewed handle. -/
theorem stages_equal :
    let left := pullback (pullback checked leftSecond leftBound) leftFirst sourceBound
    let right := pullback (pullback checked rightSecond rightBound) rightFirst sourceBound
    Desc.Source.first left (read values) = Desc.Source.first right (read values) ∧
      Desc.Source.next left (read values) = Desc.Source.next right (read values) ∧
      Desc.runNext (Desc.Source.next left (read values)) =
        Desc.runNext (Desc.Source.next right (read values)) ∧
      Desc.SourceDependent.selected left (read values) = Desc.SourceDependent.selected right (read values) := by
  have left := stages_then checked leftFirst leftSecond composite leftReturned sourceBound leftBound values
  have right := stages_then checked rightFirst rightSecond composite rightReturned sourceBound rightBound values
  have next := left.2.1.trans right.2.1.symm
  exact ⟨left.1.trans right.1.symm, next, congrArg Desc.runNext next,
    left.2.2.trans right.2.2.symm⟩

/-- Equality of the complete raw result retains every outcome, refusal, returned handle and store. -/
theorem run_equal (before : desc.Store) (owner : desc.Handle) :
    Desc.Source.run (pullback (pullback checked leftSecond leftBound) leftFirst sourceBound)
        (read values) before owner =
      Desc.Source.run (pullback (pullback checked rightSecond rightBound) rightFirst sourceBound)
        (read values) before owner :=
  (run_then checked leftFirst leftSecond composite leftReturned sourceBound leftBound values before owner).trans
    (run_then checked rightFirst rightSecond composite rightReturned sourceBound rightBound values before owner).symm

variable {before : desc.Store} {origin : Desc.Claim} {frame : List Desc.Claim}
    (leftReady : Desc.Source.Ready
      (pullback (pullback checked leftSecond leftBound) leftFirst sourceBound)
      (read values) before origin frame)
    (rightReady : Desc.Source.Ready
      (pullback (pullback checked rightSecond rightBound) rightFirst sourceBound)
      (read values) before origin frame)

/-- The actual first result supplies the same dependent packet and store to either continuation. -/
theorem producer_equal :
    Desc.SourceDependent.producer leftReady = Desc.SourceDependent.producer rightReady := by
  have requests := (stages_equal checked leftFirst leftSecond rightFirst rightSecond composite
    leftReturned rightReturned sourceBound leftBound rightBound values).1
  unfold Desc.SourceDependent.producer
  apply Desc.DependentResult.interpret_congr
  · rw [requests]
  · intros
    rfl

/-- With readiness supplied for each alternative invocation, equality includes the entire
dependent result and its terminal cursor. -/
theorem execute_equal :
    Desc.SourceDependent.execute leftReady = Desc.SourceDependent.execute rightReady := by
  have same := (Desc.SourceDependent.execute_erases leftReady).trans
    ((run_equal checked leftFirst leftSecond rightFirst rightSecond composite leftReturned rightReturned
      sourceBound leftBound rightBound values before origin.handle).trans
      (Desc.SourceDependent.execute_erases rightReady).symm)
  have normalized := congrArg Desc.RunResult.normalize same
  simp only [Desc.RunResult.normalize_restore] at normalized
  have cursors := congrArg
    (State.mapValue (fun success => (⟨success, Desc.Source.cursor success⟩ : Sigma Desc.Source.Cursor))) normalized
  simpa only [Desc.SourceDependent.terminal_cursor_reconstruct] using cursors

end Routes

end Minerva.Verification.CubeRouteContact

/-- info: 'Minerva.Verification.CubeRouteContact.pullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.CubeRouteContact.pullback

/-- info: 'Minerva.Verification.CubeRouteContact.reindex_then' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.CubeRouteContact.reindex_then

/-- info: 'Minerva.Verification.CubeRouteContact.stages_then' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.CubeRouteContact.stages_then

/-- info: 'Minerva.Verification.CubeRouteContact.run_then' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.CubeRouteContact.run_then

/-- info: 'Minerva.Verification.CubeRouteContact.stages_equal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.CubeRouteContact.stages_equal

/-- info: 'Minerva.Verification.CubeRouteContact.run_equal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.CubeRouteContact.run_equal

/-- info: 'Minerva.Verification.CubeRouteContact.producer_equal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.CubeRouteContact.producer_equal

/-- info: 'Minerva.Verification.CubeRouteContact.execute_equal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.CubeRouteContact.execute_equal
