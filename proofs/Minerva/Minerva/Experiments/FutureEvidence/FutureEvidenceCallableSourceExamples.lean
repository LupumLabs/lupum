import Minerva.Experiments.FutureEvidence.FutureEvidenceCallableSourceGraph
import Minerva.Experiments.FutureEvidence.FutureEvidenceSolvedProfileExamples

/-!
# Aliased source names and equal current tables remain distinct cases
-/

namespace MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.SourceExamples

open CategoryTheory Endpoint Unrestricted.Callable
open Examples
open scoped Classical

def graph : Graph (Fin 5) 1 2 5 :=
  .snoc (.snoc (.snoc (.snoc (.snoc .empty (.input 0))
    (.app (.inter (.const {2}) (.const {3})) 0))
    (.app (.inter (.const {2}) (.const {4})) 0))
    (.call 2 0)) (.call 4 0)

def bySourceId : Environment (Fin 5) 1 2 := ⟨fun _ => true, fun _ => ∅, fun _ bit => bit⟩

theorem source_values_alias :
    (sourceGraph.programs bounds layout 2).decode = (sourceGraph.programs bounds layout 3).decode := by
  rw [sourceGraph.partition]
  rfl

theorem source_values_distinct :
    (sourceGraph.programs bounds layout 2).decode ≠ (sourceGraph.programs bounds layout 4).decode := by
  intro same
  exact (by decide : sourceClasses 2 ≠ sourceClasses 4)
    ((sourceGraph.partition bounds layout 2 4).mp same)

theorem source_ids_miss_alias : graph.eval bySourceId 1 = false := by decide

theorem compiled_alias : (graph.mapCallables sourceClasses).eval profile.environment 1 = true := by decide

theorem compiled_distinct : (graph.mapCallables sourceClasses).eval profile.environment 2 = false := by decide

theorem equal_call_observations :
    (graph.mapCallables sourceClasses).eval profile.environment 3 = true ∧
      (graph.mapCallables sourceClasses).eval profile.environment 4 = true := by decide

theorem native_alias :
    decide (PUnit.unit ∈
      (Unit.graphNative (profile.dataEvidence ∅) (profile.nativeRows bounds layout)
        (graph.mapCallables (fun i => (sourceGraph.programs bounds layout i).decode)) 1).app (𝟙 ∅)) = true :=
  (congrFun (sourceGraph.source_current bounds layout graph) 1).trans compiled_alias

theorem native_distinct :
    decide (PUnit.unit ∈
      (Unit.graphNative (profile.dataEvidence ∅) (profile.nativeRows bounds layout)
        (graph.mapCallables (fun i => (sourceGraph.programs bounds layout i).decode)) 2).app (𝟙 ∅)) = false :=
  (congrFun (sourceGraph.source_current bounds layout graph) 2).trans compiled_distinct

theorem same_application_count : (graph.mapCallables sourceClasses).appCount = 2 := by
  rw [Graph.appCount_mapCallables]
  rfl

end MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.SourceExamples

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.SourceExamples.graph' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.SourceExamples.graph

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.SourceExamples.bySourceId' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.SourceExamples.bySourceId

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.SourceExamples.source_ids_miss_alias' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.SourceExamples.source_ids_miss_alias

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.SourceExamples.compiled_alias' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.SourceExamples.compiled_alias

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.SourceExamples.compiled_distinct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.SourceExamples.compiled_distinct

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.SourceExamples.equal_call_observations' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.SourceExamples.equal_call_observations

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.SourceExamples.native_alias' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.SourceExamples.native_alias

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.SourceExamples.native_distinct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.SourceExamples.native_distinct

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.SourceExamples.same_application_count' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.SourceExamples.same_application_count

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.SourceExamples.source_values_alias' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.SourceExamples.source_values_alias

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.SourceExamples.source_values_distinct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.SourceExamples.source_values_distinct
