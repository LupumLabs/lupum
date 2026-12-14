import Minerva.Experiments.FutureEvidence.FutureEvidenceCallableCandidate
import Minerva.Experiments.FutureEvidence.FutureEvidenceCoefficientSearch

/-!
# Native source identities reflect into generated candidate constraints

The coefficient layout is supplied and covers every class. Whole callable
identities, pairwise separation, and current tables imply solver admission.
This does not enumerate classes or reify arbitrary native environments.
-/

namespace MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate

open CallablePair Seeds Unrestricted.Callable

universe u

variable {Atom : Type u} [DecidableEq Atom] {root : Finset Atom}
variable {static fresh count size : Nat}

def pairCoefficients (pairs : Fin count → CallablePair static fresh) :
    Fin (count + count) → Formula static fresh :=
  Fin.addCases (fun i => (pairs i).lower) (fun i => (pairs i).upper)

@[simp] theorem pairCoefficients_lower (pairs : Fin count → CallablePair static fresh) (i : Fin count) :
    pairCoefficients pairs (classRef i).lower = (pairs i).lower := by
  simp [pairCoefficients, classRef]

@[simp] theorem pairCoefficients_upper (pairs : Fin count → CallablePair static fresh) (i : Fin count) :
    pairCoefficients pairs (classRef i).upper = (pairs i).upper := by
  exact Fin.addCases_right i

theorem pairCoefficients_normalized (pairs : Fin count → CallablePair static fresh) (i : Fin count) :
    (classRef i).normalization.Holds (pairCoefficients pairs) := by
  intro fixed input
  change ((pairCoefficients pairs (classRef i).lower).eval fixed input &&
    (pairCoefficients pairs (classRef i).upper).eval fixed input) =
      (pairCoefficients pairs (classRef i).lower).eval fixed input
  simp only [pairCoefficients_lower, pairCoefficients_upper]
  have normal := (pairs i).normalized fixed input
  cases lower : (pairs i).lower.eval fixed input <;>
    cases upper : (pairs i).upper.eval fixed input <;> simp_all [Bool.le_iff_imp]

theorem pairCoefficients_realize (pairs : Fin count → CallablePair static fresh) (i : Fin count) :
    (classRef i).realize (pairCoefficients pairs) (pairCoefficients_normalized pairs i) = pairs i := by
  cases pair : pairs i
  simp [Ref.realize, pair]

def Node.pair (pairs : Fin count → CallablePair static fresh)
    (previous : Fin size → Fin count) : Node static count size → CallablePair static fresh
  | .classValue index => pairs index
  | .anchor value => ofStatic value
  | .join left right => (pairs (previous left)).join (pairs (previous right))
  | .meet left right => (pairs (previous left)).meet (pairs (previous right))
  | .compose outer inner => (pairs (previous outer)).compose (pairs (previous inner))

theorem Node.equations_iff (node : Node static count size)
    (pairs : Fin count → CallablePair static fresh) (previous : Fin size → Fin count)
    (assigned : Fin count) :
    (∀ equation ∈ node.equations previous assigned, equation.Holds (pairCoefficients pairs)) ↔
      (pairs assigned).lower.Equivalent (node.pair pairs previous).lower ∧
        (pairs assigned).upper.Equivalent (node.pair pairs previous).upper := by
  have empty (input : Fin 0 → Bool) : input = Fin.elim0 := Subsingleton.elim _ _
  cases node <;>
    simp [Node.equations, Node.pair, Ref.equalities, Ref.equationsFor,
      Ref.anchorEquations, Ref.joinEquations, Ref.meetEquations, Ref.composeEquations,
      Equation.Holds, Formula.Equivalent, Formula.eval, Expr.truth,
      CallablePair.join, CallablePair.meet, CallablePair.compose, ofStatic,
      Expr.truth_substitute, empty]

theorem Node.equations_iff_value (node : Node static count size)
    (pairs : Fin count → CallablePair static fresh) (previous : Fin size → Fin count)
    (assigned : Fin count) (layout : Layout Atom static fresh root) :
    (∀ equation ∈ node.equations previous assigned, equation.Holds (pairCoefficients pairs)) ↔
      (pairs assigned).value layout = (node.pair pairs previous).value layout := by
  rw [CallablePair.value_eq_iff, node.equations_iff]

theorem Node.decode_pair (node : Node static count size)
    (pairs : Fin count → CallablePair static fresh) (previous : Fin size → Fin count)
    (layout : Layout Atom static fresh root) :
    (node.program (fun i => (pairs i).program layout) layout.staticOnly
      (fun i => (pairs (previous i)).program layout)).decode =
      (node.pair pairs previous).value layout := by
  cases node with
  | classValue index => rfl
  | anchor value => exact (ofStatic_value value layout).symm
  | join left right => exact (value_join _ _ layout).symm
  | meet left right => exact (value_meet _ _ layout).symm
  | compose outer inner => exact (decode_composed_program _ _ layout).symm

theorem Node.program_decode_congr (node : Node static count size)
    (values : Fin count → Program (unitDisplay Atom) 1 root)
    (layout : Layout Atom static 0 root)
    (previous replacement : Fin size → Program (unitDisplay Atom) 1 root)
    (same : ∀ i, (previous i).decode = (replacement i).decode) :
    (node.program values layout previous).decode = (node.program values layout replacement).decode := by
  cases node with
  | classValue index => rfl
  | anchor value => rfl
  | join left right =>
    apply Subtype.ext
    have hl := congrArg Subtype.val (same left)
    have hr := congrArg Subtype.val (same right)
    funext target f input
    exact congrArg₂ Behavior.union (congrFun (congrFun (congrFun hl target) f) input)
      (congrFun (congrFun (congrFun hr target) f) input)
  | meet left right =>
    apply Subtype.ext
    have hl := congrArg Subtype.val (same left)
    have hr := congrArg Subtype.val (same right)
    funext target f input
    exact congrArg₂ nativeMeet (congrFun (congrFun (congrFun hl target) f) input)
      (congrFun (congrFun (congrFun hr target) f) input)
  | compose outer inner =>
    change Program.decode ((previous outer).substitute (fun _ => previous inner)) =
      Program.decode ((replacement outer).substitute (fun _ => replacement inner))
    rw [Program.decode_substitute, Program.decode_substitute, same outer, same inner]

theorem Graph.equations_iff_decode {classes : Fin size → Fin count}
    (graph : Graph static count classes) (pairs : Fin count → CallablePair static fresh)
    (layout : Layout Atom static fresh root) :
    (∀ equation ∈ graph.equations, equation.Holds (pairCoefficients pairs)) ↔
      ∀ i, (graph.programs (fun c => (pairs c).program layout) layout.staticOnly i).decode =
        (pairs (classes i)).value layout := by
  induction graph with
  | empty => simp [Graph.equations]
  | @snoc size classes previous assigned node ih =>
    constructor
    · intro realized
      have earlier := ih.mp (fun equation member => realized equation (List.mem_append_left _ member))
      have bound := (node.equations_iff_value pairs classes assigned layout).mp
        (fun equation member => realized equation (List.mem_append_right _ member))
      intro i
      refine Fin.lastCases ?_ ?_ i
      · simp only [Graph.programs, Fin.lastCases_last]
        exact (node.program_decode_congr _ _ _ _ earlier).trans
          ((node.decode_pair pairs classes layout).trans bound.symm)
      · intro index
        simpa only [Graph.programs, Fin.lastCases_castSucc] using earlier index
    · intro realized
      have earlier : ∀ i, (previous.programs (fun c => (pairs c).program layout) layout.staticOnly i).decode =
          (pairs (classes i)).value layout := by
        intro i
        simpa only [Graph.programs, Fin.lastCases_castSucc] using realized i.castSucc
      have last := realized (Fin.last size)
      simp only [Graph.programs, Fin.lastCases_last] at last
      have bound := (node.equations_iff_value pairs classes assigned layout).mpr
        (last.symm.trans ((node.program_decode_congr _ _ _ _ earlier).trans
          (node.decode_pair pairs classes layout)))
      intro equation member
      rcases List.mem_append.mp member with earlierMember | current
      · exact ih.mpr earlier equation earlierMember
      · exact bound equation current

theorem pairCoefficients_observations (pairs : Fin count → CallablePair static fresh)
    (i : Fin count) (expected : Table) :
    (∀ observation ∈ (classRef i).observations expected,
      (pairCoefficients pairs observation.1).eval (fun _ => false) (fun _ => false) = observation.2) ↔
      (pairs i).table = expected := by
  have normal := (pairs i).normalized (fun _ => false) (fun _ => false)
  cases lower : (pairs i).lower.eval (fun _ => false) (fun _ => false) <;>
    cases upper : (pairs i).upper.eval (fun _ => false) (fun _ => false) <;>
    cases expected <;>
    simp_all [Ref.observations, table, Bool.le_iff_imp]

theorem pairCoefficients_distinct (pairs : Fin count → CallablePair static fresh)
    (layout : Layout Atom static fresh root) :
    (∀ i j, i < j → ∃ equation ∈ (classRef i).equalities (classRef j),
      ¬ equation.Holds (pairCoefficients pairs)) ↔
      Function.Injective (fun i => (pairs i).value layout) := by
  have separated (i j : Fin count) :
      (pairs i).value layout ≠ (pairs j).value layout ↔
        ∃ equation ∈ (classRef i).equalities (classRef j),
          ¬ equation.Holds (pairCoefficients pairs) := by
    simpa only [pairCoefficients_realize] using
      (classRef i).value_ne_iff (classRef j) (pairCoefficients pairs)
        (pairCoefficients_normalized pairs i) (pairCoefficients_normalized pairs j) layout
  constructor
  · intro distinct i j same
    by_contra different
    rcases lt_or_gt_of_ne different with before | after
    · exact (separated i j).mpr (distinct i j before) same
    · exact (separated j i).mpr (distinct j i after) same.symm
  · intro injective i j before
    apply (separated i j).mp
    intro same
    exact (ne_of_lt before) (injective same)

theorem Graph.realizes_iff {inputs masks : Nat} (candidate : Candidate count inputs masks)
    {classes : Fin size → Fin count} (graph : Graph static count classes)
    (pairs : Fin count → CallablePair static fresh) (layout : Layout Atom static fresh root) :
    (candidate.system graph.equations).Realizes (pairCoefficients pairs) ↔
      (∀ i, (graph.programs (fun c => (pairs c).program layout) layout.staticOnly i).decode =
        (pairs (classes i)).value layout) ∧
      Function.Injective (fun i => (pairs i).value layout) ∧
      ∀ i, (pairs i).table = candidate.tables i := by
  rw [candidate.realizes_iff]
  constructor
  · intro realized
    exact ⟨(graph.equations_iff_decode pairs layout).mp realized.bindings,
      (pairCoefficients_distinct pairs layout).mp realized.distinct,
      fun i => (pairCoefficients_observations pairs i (candidate.tables i)).mp (realized.observed i)⟩
  · rintro ⟨bindings, distinct, tables⟩
    exact ⟨pairCoefficients_normalized pairs,
      (graph.equations_iff_decode pairs layout).mpr bindings,
      (pairCoefficients_distinct pairs layout).mpr distinct,
      fun i => (pairCoefficients_observations pairs i (candidate.tables i)).mpr (tables i)⟩

theorem Graph.solve_of_native {inputs masks : Nat} (candidate : Candidate count inputs masks)
    {classes : Fin size → Fin count} (graph : Graph static count classes)
    (pairs : Fin count → CallablePair static fresh) (layout : Layout Atom static fresh root)
    (bindings : ∀ i, (graph.programs (fun c => (pairs c).program layout) layout.staticOnly i).decode =
      (pairs (classes i)).value layout)
    (distinct : Function.Injective (fun i => (pairs i).value layout))
    (tables : ∀ i, (pairs i).table = candidate.tables i) :
    (candidate.system graph.equations).solve.isSome = true := by
  apply (System.solve_isSome _).mpr
  exact ⟨fresh, pairCoefficients pairs, (graph.realizes_iff candidate pairs layout).mpr
    ⟨bindings, distinct, tables⟩⟩

theorem Graph.solve_iff_native {inputs masks : Nat} (candidate : Candidate count inputs masks)
    {classes : Fin size → Fin count} (graph : Graph static count classes)
    (layout : Layout Atom static (distinctPairs count).length root) :
    (candidate.system graph.equations).solve.isSome = true ↔
      ∃ pairs : Fin count → CallablePair static (distinctPairs count).length,
        (∀ i, (graph.programs (fun c => (pairs c).program layout) layout.staticOnly i).decode =
          (pairs (classes i)).value layout) ∧
        Function.Injective (fun i => (pairs i).value layout) ∧
        ∀ i, (pairs i).table = candidate.tables i := by
  constructor
  · intro solved
    let bounds := (candidate.system graph.equations).solve.get solved
    let profile := candidate.profile graph.equations
    refine ⟨fun i => (profile.callables i).pair bounds, ?_, ?_, ?_⟩
    · exact graph.decode_programs candidate bounds layout
    · exact profile.value_injective bounds layout
    · intro i
      exact (profile.callables i).ref.table_realize bounds.code
        (bounds.realizes.equations _ (profile.callables i).normalization) (candidate.tables i)
        (fun observation member => bounds.realizes.current observation
          (candidate.observation_mem graph.equations i observation member))
  · rintro ⟨pairs, bindings, distinct, tables⟩
    exact graph.solve_of_native candidate pairs layout bindings distinct tables

theorem Graph.native_impossible_of_none {inputs masks : Nat}
    (candidate : Candidate count inputs masks) {classes : Fin size → Fin count}
    (graph : Graph static count classes)
    (rejected : (candidate.system graph.equations).solve = none)
    (pairs : Fin count → CallablePair static fresh) (layout : Layout Atom static fresh root) :
    ¬ ((∀ i, (graph.programs (fun c => (pairs c).program layout) layout.staticOnly i).decode =
        (pairs (classes i)).value layout) ∧
      Function.Injective (fun i => (pairs i).value layout) ∧
      ∀ i, (pairs i).table = candidate.tables i) := by
  rintro ⟨bindings, distinct, tables⟩
  have solved := graph.solve_of_native candidate pairs layout bindings distinct tables
  rw [rejected] at solved
  cases solved

end MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.pairCoefficients' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.pairCoefficients

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.pairCoefficients_lower' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.pairCoefficients_lower

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.pairCoefficients_upper' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.pairCoefficients_upper

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.pairCoefficients_normalized' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.pairCoefficients_normalized

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.pairCoefficients_realize' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.pairCoefficients_realize

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.Node.pair' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.Node.pair

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.Node.equations_iff' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.Node.equations_iff

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.Node.equations_iff_value' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.Node.equations_iff_value

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.Node.decode_pair' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.Node.decode_pair

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.Node.program_decode_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.Node.program_decode_congr

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.Graph.equations_iff_decode' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.Graph.equations_iff_decode

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.pairCoefficients_observations' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.pairCoefficients_observations

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.pairCoefficients_distinct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.pairCoefficients_distinct

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.Graph.realizes_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.Graph.realizes_iff

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.Graph.solve_of_native' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.Graph.solve_of_native

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.Graph.solve_iff_native' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.Graph.solve_iff_native

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.Graph.native_impossible_of_none' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.Graph.native_impossible_of_none
