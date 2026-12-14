import Minerva.Experiments.FutureEvidence.FutureEvidenceSolvedProfile
import Minerva.Experiments.FutureEvidence.FutureEvidenceCallablePairBindings
import Minerva.Experiments.FutureEvidence.FutureEvidenceCallableBindingsGraph
import Minerva.Experiments.FutureEvidence.FutureEvidenceCoefficientSearchBudget
import Mathlib.Tactic.FinCases

/-!
# Solved profiles preserve identities with equal current tables
-/

namespace MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Examples

open CategoryTheory Endpoint Unrestricted.Callable CallablePair
open scoped Classical

def leftRef : Ref 4 := ⟨0, 1⟩
def rightRef : Ref 4 := ⟨2, 3⟩

def identityAnchor : CallablePair 0 0 := ⟨.empty, .const none, fun _ _ => Bool.false_le _⟩

def system : System 0 4 1 where
  equations := [leftRef.normalization, rightRef.normalization] ++
    leftRef.composeEquations leftRef rightRef ++ leftRef.joinEquations leftRef rightRef ++
    rightRef.meetEquations leftRef rightRef ++ rightRef.anchorEquations identityAnchor ++
    leftRef.equalities leftRef
  negative _ := leftRef.equalities rightRef
  current := leftRef.observations .identity ++ rightRef.observations .identity

def left : Admitted system := ⟨leftRef, by simp [system]⟩
def right : Admitted system := ⟨rightRef, by simp [system]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem system_solved : system.solve.isSome = true := by decide

def bounds : CommonBounds system := system.solve.get system_solved

theorem actual_bounds_returned : system.solve = some bounds := (Option.some_get system_solved).symm

def layout : Layout Nat 0 1 ∅ where
  names := ⟨Sum.elim Fin.elim0 Fin.val, by
    intro i j same
    cases i with
    | inl i => exact Fin.elim0 i
    | inr i =>
      cases j with
      | inl j => exact Fin.elim0 j
      | inr j => exact congrArg Sum.inr (Fin.ext same)⟩
  outside _ := by simp

def profile : Profile system 2 1 2 where
  callables := Fin.cases left (fun _ => right)
  tables _ := .identity
  observations i observation member := by
    fin_cases i
    · exact List.mem_append_left _ member
    · exact List.mem_append_right _ member
  separate i j before := by
    fin_cases i <;> fin_cases j <;> simp_all
    rfl
  data _ := true
  rows := Fin.cases {0} (fun _ => {1})

def graph : Graph (Fin 2) 1 2 4 :=
  .snoc (.snoc (.snoc (.snoc .empty (.input 0))
    (.app (.inter (.var 0) (.var 1)) 0))
    (.app (.union (.var 0) (.var 1)) 0)) (.union 1 2)

theorem equal_tables_distinct_values :
    Unit.current (profile.value bounds layout 0) = Unit.current (profile.value bounds layout 1) ∧
      profile.value bounds layout 0 ≠ profile.value bounds layout 1 := by
  constructor
  · exact (profile.value_table bounds layout 0).trans (profile.value_table bounds layout 1).symm
  · intro same
    exact (by decide : (0 : Fin 2) ≠ 1) ((profile.value_eq_iff bounds layout 0 1).mp same)

theorem symbolic_intersection_empty : graph.eval profile.environment 1 = false := by decide
theorem symbolic_union_active : graph.eval profile.environment 2 = true := by decide

theorem actual_intersection_empty :
    decide (PUnit.unit ∈ (profile.nativeGraph bounds layout graph 1).app (𝟙 ∅)) = false := by
  exact (congrFun (profile.nativeGraph_current bounds layout graph) 1).trans symbolic_intersection_empty

theorem actual_union_active :
    decide (PUnit.unit ∈ (profile.nativeGraph bounds layout graph 2).app (𝟙 ∅)) = true := by
  exact (congrFun (profile.nativeGraph_current bounds layout graph) 2).trans symbolic_union_active

theorem exact_mask :
    profile.value bounds layout 0 ∈ (profile.nativeRows bounds layout 0).app (𝟙 ∅) ∧
      profile.value bounds layout 0 ∉ (profile.nativeRows bounds layout 1).app (𝟙 ∅) := by
  rw [profile.nativeRows_mask, profile.nativeRows_mask]
  decide

theorem shared_graph_count : (graph.relabel (profile.embedding bounds layout)).appCount = 2 := by
  rw [Graph.appCount_relabel]
  rfl

theorem composition_bound_to_class :
    left.value bounds layout = (left.value bounds layout).substitute (fun _ => right.value bounds layout) := by
  apply left.value_compose left right bounds layout
  intro equation member
  simp only [system, List.mem_append]
  tauto

theorem union_bound_to_class :
    left.value bounds layout = Program.decode (.union (left.program bounds layout) (right.program bounds layout)) := by
  apply left.value_join left right bounds layout
  intro equation member
  simp only [system, List.mem_append]
  tauto

theorem intersection_bound_to_class :
    right.value bounds layout = Program.decode (.inter (left.program bounds layout) (right.program bounds layout)) := by
  apply right.value_meet left right bounds layout
  intro equation member
  simp only [system, List.mem_append]
  tauto

theorem static_anchor_bound_to_class : right.value bounds layout = identityAnchor.value layout.staticOnly := by
  apply right.value_anchor bounds layout identityAnchor
  intro equation member
  simp only [system, List.mem_append]
  tauto

def classOf : Fin 3 → Fin 2 := Fin.cases 0 (Fin.cases 0 (fun _ => 1))

def named : Fin 3 → Admitted system := Fin.cases left (Fin.cases left (fun _ => right))

theorem names_bound (i : Fin 3) :
    (named i).value bounds layout = profile.value bounds layout (classOf i) := by
  fin_cases i <;> rfl

theorem name_partition (i j : Fin 3) :
    (named i).value bounds layout = (named j).value bounds layout ↔ classOf i = classOf j :=
  profile.partition_of_bindings bounds layout (fun n => (named n).value bounds layout)
    classOf names_bound i j

def sourceClasses : Fin 5 → Fin 2 :=
  Fin.lastCases 1 (Fin.lastCases 0 (Fin.lastCases 0 (Fin.lastCases 0 (Fin.lastCases 1 Fin.elim0))))

def sourceGraph : CallableGraph profile sourceClasses := by
  refine .snoc (.snoc (.snoc (.snoc (.snoc .empty 1 (.anchor identityAnchor) ?_)
    0 (.reference left) ?_) 0 (.compose 1 0) ?_) 0 (.join 2 0) ?_) 1 (.meet 3 0) ?_
  all_goals
    intro equation member
    simp only [CallableNode.equations, profile] at member
    simp only [system, List.mem_append]
    tauto

theorem source_programs_bound (i : Fin 5) :
    (sourceGraph.programs bounds layout i).decode = profile.value bounds layout (sourceClasses i) :=
  sourceGraph.decode_programs bounds layout i

theorem derived_program_alias :
    (sourceGraph.programs bounds layout 2).decode = (sourceGraph.programs bounds layout 3).decode := by
  apply (sourceGraph.partition bounds layout 2 3).mpr
  rfl

theorem derived_program_mask (i : Fin 5) (row : Fin 2) :
    (sourceGraph.programs bounds layout i).decode ∈ (profile.nativeRows bounds layout row).app (𝟙 ∅) ↔
      sourceClasses i ∈ profile.rows row := sourceGraph.mask bounds layout i row

end MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Examples

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Examples.identityAnchor' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Examples.identityAnchor

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Examples.left' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Examples.left

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Examples.right' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Examples.right

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Examples.system_solved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Examples.system_solved

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Examples.bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Examples.bounds

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Examples.actual_bounds_returned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Examples.actual_bounds_returned

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Examples.layout' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Examples.layout

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Examples.profile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Examples.profile

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Examples.graph' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Examples.graph

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Examples.equal_tables_distinct_values' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Examples.equal_tables_distinct_values

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Examples.symbolic_intersection_empty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Examples.symbolic_intersection_empty

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Examples.symbolic_union_active' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Examples.symbolic_union_active

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Examples.actual_intersection_empty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Examples.actual_intersection_empty

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Examples.actual_union_active' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Examples.actual_union_active

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Examples.exact_mask' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Examples.exact_mask

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Examples.shared_graph_count' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Examples.shared_graph_count

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Examples.composition_bound_to_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Examples.composition_bound_to_class

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Examples.union_bound_to_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Examples.union_bound_to_class

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Examples.intersection_bound_to_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Examples.intersection_bound_to_class

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Examples.static_anchor_bound_to_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Examples.static_anchor_bound_to_class

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Examples.classOf' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Examples.classOf

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Examples.named' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Examples.named

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Examples.names_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Examples.names_bound

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Examples.name_partition' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Examples.name_partition

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Examples.sourceClasses' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Examples.sourceClasses

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Examples.sourceGraph' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Examples.sourceGraph

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Examples.source_programs_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Examples.source_programs_bound

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Examples.derived_program_alias' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Examples.derived_program_alias

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Examples.derived_program_mask' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Examples.derived_program_mask
