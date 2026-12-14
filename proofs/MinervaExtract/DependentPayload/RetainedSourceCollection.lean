import DependentPayload.RetainedSource
import DependentPayload.CollectionRewrite

/-! The earlier collector fragment embeds without changing guards, refusals, or work. -/

namespace DependentPayload.RetainedSource

open Aeneas Aeneas.Std Result
open dependent_payload.collection dependent_payload.continuation
open MinervaExtract.ResultModel.State Vav.Sequential Vav.Indexed

def embedCollection {arity : Nat} (capacity : Usize) :
    Collection.Rewrite.Program arity → Command arity .start .collected
  | .collect input => .atom (.collect input capacity)
  | .branch g p q => .branch g (embedCollection capacity p) (embedCollection capacity q)

theorem embedCollection_substitute {source target : Nat} (capacity : Usize)
    (σ : Substitution source target) (p : Collection.Rewrite.Program source) :
    embedCollection capacity (p.substitute σ) = (embedCollection capacity p).substitute σ := by
  induction p with
  | collect => rfl
  | branch g p q ihp ihq =>
    simp only [Collection.Rewrite.Program.substitute, embedCollection, Program.substitute, ihp, ihq]

theorem embedCollection_step {arity : Nat} (capacity : Usize)
    {p q : Collection.Rewrite.Program arity} (step : Collection.Rewrite.Step p q) :
    Step (embedCollection capacity p) (embedCollection capacity q) := by
  induction step with
  | yes => exact .yes _ _
  | no => exact .no _ _
  | same => exact .same _ _
  | condition _ _ h => exact .guard _ _ h
  | left _ _ _ ih => exact .branch_left _ _ ih
  | right _ _ _ ih => exact .branch_right _ _ ih

theorem collect_erases (input : Input) (capacity remaining : Usize) :
    Chronological.map Subtype.val id (collect input capacity remaining) =
      Chronological.map id dependent_payload.continuation.Error.Collection
        (dependent_payload.collection.collect input capacity remaining) := by
  rw [Collection.collect_exact]
  unfold collect
  split <;> simp_all [Chronological.map]

theorem embedCollection_execute {arity : Nat} (env : Env arity)
    (p : Collection.Rewrite.Program arity) (capacity remaining : Usize) :
    Chronological.map Subtype.val id (execute env (embedCollection capacity p) () remaining) =
      Chronological.map id dependent_payload.continuation.Error.Collection
        (Collection.Rewrite.run p env capacity remaining) := by
  induction p with
  | collect input => exact collect_erases input capacity remaining
  | branch g p q ihp ihq =>
    simp only [embedCollection, execute, Source.execute, Collection.Rewrite.run] at *
    split <;> assumption

end DependentPayload.RetainedSource

/-- info: 'DependentPayload.RetainedSource.embedCollection' does not depend on any axioms -/
#guard_msgs in
#print axioms DependentPayload.RetainedSource.embedCollection

/-- info: 'DependentPayload.RetainedSource.embedCollection_substitute' depends on axioms: [propext] -/
#guard_msgs in
#print axioms DependentPayload.RetainedSource.embedCollection_substitute

/-- info: 'DependentPayload.RetainedSource.embedCollection_step' does not depend on any axioms -/
#guard_msgs in
#print axioms DependentPayload.RetainedSource.embedCollection_step

/-- info: 'DependentPayload.RetainedSource.collect_erases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.RetainedSource.collect_erases

/-- info: 'DependentPayload.RetainedSource.embedCollection_execute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.RetainedSource.embedCollection_execute
