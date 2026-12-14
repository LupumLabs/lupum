import Minerva.Experiments.FutureEvidence.FutureEvidenceEndpointRelabeling
import Minerva.Experiments.FutureEvidence.FutureEvidenceCallableEvidence
import Minerva.Experiments.FutureEvidence.FutureEvidenceCallablePairConstraints

/-!
# Solved coefficient records realize endpoint identity profiles

Class values come from one supplied coefficient solution. Disequality clauses
separate whole values; table observations and finite class rows then determine
the actual native graph's current components.
-/

namespace MinervaOrder.FutureEvidence.Polynomial.Coefficients

open CategoryTheory Endpoint Unrestricted.Callable
open scoped Classical

universe u

variable {Atom : Type u} [DecidableEq Atom] {root target : Finset Atom}
variable {static arity clauses count inputs masks size : Nat}

structure Profile (system : System static arity clauses) (count inputs masks : Nat) where
  callables : Fin count → CallablePair.Admitted system
  tables : Fin count → CallablePair.Table
  observations : ∀ i observation, observation ∈ (callables i).ref.observations (tables i) →
    observation ∈ system.current
  separate : ∀ i j, i < j → ∃ clause,
    system.negative clause = (callables i).ref.equalities (callables j).ref
  data : Fin inputs → Bool
  rows : Fin masks → Finset (Fin count)

namespace Profile

variable {system : System static arity clauses}

def environment (profile : Profile system count inputs masks) : Environment (Fin count) inputs masks :=
  ⟨profile.data, profile.rows, fun i => (profile.tables i).apply⟩

noncomputable def value (profile : Profile system count inputs masks) (bounds : CommonBounds system)
    (layout : Layout Atom static clauses root) (i : Fin count) : Unit.Unary Atom root :=
  (profile.callables i).value bounds layout

theorem value_injective (profile : Profile system count inputs masks) (bounds : CommonBounds system)
    (layout : Layout Atom static clauses root) : Function.Injective (profile.value bounds layout) := by
  intro i j same
  by_contra different
  rcases lt_or_gt_of_ne different with before | after
  · obtain ⟨clause, clause_eq⟩ := profile.separate i j before
    exact (profile.callables i).value_ne (profile.callables j) bounds layout clause clause_eq same
  · obtain ⟨clause, clause_eq⟩ := profile.separate j i after
    exact (profile.callables j).value_ne (profile.callables i) bounds layout clause clause_eq same.symm

noncomputable def embedding (profile : Profile system count inputs masks) (bounds : CommonBounds system)
    (layout : Layout Atom static clauses root) : Fin count ↪ Unit.Unary Atom root :=
  ⟨profile.value bounds layout, profile.value_injective bounds layout⟩

theorem value_eq_iff (profile : Profile system count inputs masks) (bounds : CommonBounds system)
    (layout : Layout Atom static clauses root) (i j : Fin count) :
    profile.value bounds layout i = profile.value bounds layout j ↔ i = j :=
  (profile.value_injective bounds layout).eq_iff

theorem value_table (profile : Profile system count inputs masks) (bounds : CommonBounds system)
    (layout : Layout Atom static clauses root) (i : Fin count) :
    Unit.current (profile.value bounds layout i) = (profile.tables i).apply :=
  (profile.callables i).current_table bounds layout (profile.tables i) (profile.observations i)

theorem top_class_unique (profile : Profile system count inputs masks) (bounds : CommonBounds system)
    (layout : Layout Atom static clauses root) (i j : Fin count)
    (left : profile.tables i = .top) (right : profile.tables j = .top) : i = j := by
  apply profile.value_injective bounds layout
  have top_value (index : Fin count) (table : profile.tables index = .top) :
      profile.value bounds layout index = Unit.top root := by
    apply Unit.top_unique
    rw [profile.value_table bounds layout index, table]
    rfl
  exact (top_value i left).trans (top_value j right).symm

noncomputable def dataEvidence (profile : Profile system count inputs masks) (root : Finset Atom)
    (i : Fin inputs) : Behavior (unitDisplay Atom) root := Unit.bitInput root (profile.data i) 0

omit [DecidableEq Atom] in
theorem dataEvidence_current (profile : Profile system count inputs masks) (root : Finset Atom)
    (i : Fin inputs) :
    decide (PUnit.unit ∈ (profile.dataEvidence root i).app (𝟙 root)) = profile.data i := by
  exact (decide_eq_decide.mpr Iff.rfl).trans
    (probe_current (B := unitDisplay Atom) (root := root) PUnit.unit (fun _ : Fin 1 => profile.data i) 0)

noncomputable def nativeRows (profile : Profile system count inputs masks) (bounds : CommonBounds system)
    (layout : Layout Atom static clauses root) (row : Fin masks) :
    Behavior (Unrestricted.Callable.diagram (unitDisplay Atom) 1) root :=
  Behavior.immediateRow ((profile.rows row).map (profile.embedding bounds layout))

theorem nativeRows_current (profile : Profile system count inputs masks) (bounds : CommonBounds system)
    (layout : Layout Atom static clauses root) (row : Fin masks) :
    (profile.nativeRows bounds layout row).app (𝟙 root) =
      (profile.rows row).map (profile.embedding bounds layout) :=
  Behavior.immediateRow_current _

theorem nativeRows_mask (profile : Profile system count inputs masks) (bounds : CommonBounds system)
    (layout : Layout Atom static clauses root) (row : Fin masks) (i : Fin count) :
    profile.value bounds layout i ∈ (profile.nativeRows bounds layout row).app (𝟙 root) ↔
      i ∈ profile.rows row := by
  rw [nativeRows_current]
  exact Finset.mem_map' (profile.embedding bounds layout)

theorem nativeRows_future (profile : Profile system count inputs masks) (bounds : CommonBounds system)
    (layout : Layout Atom static clauses root) (row : Fin masks) (f : root ⟶ target) :
    (profile.nativeRows bounds layout row).app f =
      ((profile.rows row).map (profile.embedding bounds layout)).image (fun value => value.restrict f) := rfl

theorem environment_relabels (profile : Profile system count inputs masks) (bounds : CommonBounds system)
    (layout : Layout Atom static clauses root) :
    profile.environment.Relabels (profile.embedding bounds layout)
      (Unit.rootEnvironment (profile.dataEvidence root) (profile.nativeRows bounds layout)) := by
  refine ⟨?_, ?_, ?_⟩
  · funext i
    exact profile.dataEvidence_current root i
  · exact profile.nativeRows_current bounds layout
  · intro i bit
    exact congrFun (profile.value_table bounds layout i) bit

noncomputable def nativeGraph (profile : Profile system count inputs masks) (bounds : CommonBounds system)
    (layout : Layout Atom static clauses root) (graph : Graph (Fin count) inputs masks size) :
    Fin size → Behavior (unitDisplay Atom) root :=
  Unit.graphNative (profile.dataEvidence root) (profile.nativeRows bounds layout)
    (graph.relabel (profile.embedding bounds layout))

theorem nativeGraph_current (profile : Profile system count inputs masks) (bounds : CommonBounds system)
    (layout : Layout Atom static clauses root) (graph : Graph (Fin count) inputs masks size) :
    (fun i => decide (PUnit.unit ∈ (profile.nativeGraph bounds layout graph i).app (𝟙 root))) =
      graph.eval profile.environment := by
  rw [nativeGraph, Unit.graphNative_current]
  exact graph.eval_relabel (profile.embedding bounds layout) _ _
    (profile.environment_relabels bounds layout)

theorem bound_reference (profile : Profile system count inputs masks) (bounds : CommonBounds system)
    (layout : Layout Atom static clauses root) (i : Fin count) (reference : CallablePair.Admitted system)
    (included : ∀ equation ∈ reference.ref.equalities (profile.callables i).ref,
      equation ∈ system.equations) :
    reference.value bounds layout = profile.value bounds layout i :=
  reference.value_eq (profile.callables i) bounds layout included

theorem partition_of_bindings {names : Nat} (profile : Profile system count inputs masks)
    (bounds : CommonBounds system) (layout : Layout Atom static clauses root)
    (values : Fin names → Unit.Unary Atom root) (classOf : Fin names → Fin count)
    (bound : ∀ name, values name = profile.value bounds layout (classOf name)) (i j : Fin names) :
    values i = values j ↔ classOf i = classOf j := by
  rw [bound i, bound j, value_eq_iff]

theorem mask_of_binding (profile : Profile system count inputs masks)
    (bounds : CommonBounds system) (layout : Layout Atom static clauses root)
    (value : Unit.Unary Atom root) (i : Fin count)
    (bound : value = profile.value bounds layout i) (row : Fin masks) :
    value ∈ (profile.nativeRows bounds layout row).app (𝟙 root) ↔ i ∈ profile.rows row := by
  rw [bound, nativeRows_mask]

end Profile
end MinervaOrder.FutureEvidence.Polynomial.Coefficients

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.environment' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.environment

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.value' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.value

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.value_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.value_injective

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.embedding' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.embedding

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.value_eq_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.value_eq_iff

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.value_table' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.value_table

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.top_class_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.top_class_unique

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.dataEvidence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.dataEvidence

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.dataEvidence_current' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.dataEvidence_current

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.nativeRows' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.nativeRows

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.nativeRows_current' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.nativeRows_current

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.nativeRows_mask' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.nativeRows_mask

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.nativeRows_future' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.nativeRows_future

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.environment_relabels' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.environment_relabels

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.nativeGraph' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.nativeGraph

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.nativeGraph_current' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.nativeGraph_current

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.bound_reference' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.bound_reference

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.partition_of_bindings' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.partition_of_bindings

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.mask_of_binding' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.mask_of_binding
