import MinervaOrder.OpenReplacement

/-!
# Replacement evidence that depends on the world

The residual matches different states under equality and distinction. No fixed
equivalence can witness the roots at every world, even for this six-state graph.
-/

namespace MinervaOrder.OpenReplacement.Examples

open NameConstraints Spine

inductive State | P | Q | S | B | C | Z
  deriving DecidableEq, Repr

inductive Letter | a | b | c
  deriving DecidableEq, Repr

open State Letter

def equal : Guard Bool := [[.equal false true]]
def distinct : Guard Bool := [[.distinct false true]]

def graph : Graph Bool State Letter where
  outgoing
    | P => [⟨equal ++ distinct, .visible a, S⟩]
    | Q => [⟨equal, .visible a, B⟩, ⟨distinct, .visible a, C⟩]
    | S => [⟨equal, .visible b, Z⟩, ⟨distinct, .visible c, Z⟩]
    | B => [⟨[[]], .visible b, Z⟩]
    | C => [⟨[[]], .visible c, Z⟩]
    | Z => []

def family : Candidate Bool State where
  relation
    | P, Q | Q, P => [[]]
    | S, B | B, S => equal
    | S, C | C, S => distinct
    | s, t => if s = t then [[]] else []

def observe : Observation State Unit Unit := ⟨fun _ => (), fun _ => ()⟩

private theorem incompatible (W : World Bool) : ¬(W.same false true ∧ W.apart false true) :=
  fun h => W.apart_not_same h.2 h.1

private def block (residual : State) : State → State
  | P | Q => P
  | S => residual
  | s => s

private theorem classified (W : World Bool) :
    ∃ k : State → State, ∀ s t, family.Related W s t ↔ k s = k t := by
  by_cases he : W.same false true
  · have hd : ¬W.apart false true := fun hd => incompatible W ⟨he, hd⟩
    refine ⟨block B, ?_⟩
    intro s t
    cases s <;> cases t <;>
      simp [Candidate.Related, family, Guard.Forces, Clause.Forces, Atom.Forces,
        equal, distinct, block, he, hd]
  · by_cases hd : W.apart false true
    · refine ⟨block C, ?_⟩
      intro s t
      cases s <;> cases t <;>
        simp [Candidate.Related, family, Guard.Forces, Clause.Forces, Atom.Forces,
          equal, distinct, block, he, hd]
    · refine ⟨block S, ?_⟩
      intro s t
      cases s <;> cases t <;>
        simp [Candidate.Related, family, Guard.Forces, Clause.Forces, Atom.Forces,
          equal, distinct, block, he, hd]

private theorem family_equivalence (W : World Bool) : Equivalence (family.Related W) := by
  obtain ⟨k, hk⟩ := classified W
  exact ⟨fun s => (hk s s).mpr rfl,
    fun h => (hk _ _).mpr ((hk _ _).mp h).symm,
    fun h h' => (hk _ _).mpr (((hk _ _).mp h).trans ((hk _ _).mp h'))⟩

theorem family_valid : Valid graph observe family := by
  constructor
  · intro s W _
    exact (family_equivalence W).refl s
  · intro s t W
    exact (family_equivalence W).symm
  · intro s t u W h
    have hs := (Guard.forces_and W _ _).mp h
    exact (family_equivalence W).trans hs.1 hs.2
  · intro s t W _
    exact (forces_colorGuard observe W s t).mpr ⟨rfl, rfl⟩
  · intro s t e he W hw
    have h := incompatible W
    cases s <;> cases t <;> simp only [graph, List.mem_cons, List.not_mem_nil,
      or_false] at he <;>
      rcases he with rfl | rfl <;>
      simp_all [matchGuard, graph, family, Guard.Forces, Clause.Forces, Atom.Forces,
        Guard.and, Action.equalGuard, equal, distinct]

theorem family_accepted : Accepted graph observe family [[]] P Q :=
  ⟨family_valid, ⟨World.discrete Bool, Guard.forces_true _⟩,
    fun W _ => Guard.forces_true W⟩

def equalWorld : World Bool := World.realized (fun _ : Bool => ())
def distinctWorld : World Bool := World.realized (fun x : Bool => x)

private theorem equal_p_step : (graph.system equalWorld).step P (.visible a) S := by
  simp [Graph.system, graph, equalWorld, World.realized, Guard.Forces, Clause.Forces,
    Atom.Forces, Action.interpret, Action.map, equal, distinct]

private theorem distinct_p_step : (graph.system distinctWorld).step P (.visible a) S := by
  simp [Graph.system, graph, distinctWorld, World.realized, Guard.Forces, Clause.Forces,
    Atom.Forces, Action.interpret, Action.map, equal, distinct]

private theorem equal_q_target (t : State)
    (h : (graph.system equalWorld).step Q (.visible a) t) : t = B := by
  have ht : B = t := by
    simpa [Graph.system, graph, equalWorld, World.realized, Guard.Forces, Clause.Forces,
      Atom.Forces, Action.interpret, Action.map, equal, distinct] using h
  exact ht.symm

private theorem distinct_q_target (t : State)
    (h : (graph.system distinctWorld).step Q (.visible a) t) : t = C := by
  have ht : C = t := by
    simpa [Graph.system, graph, distinctWorld, World.realized, Guard.Forces, Clause.Forces,
      Atom.Forces, Action.interpret, Action.map, equal, distinct] using h
  exact ht.symm

theorem no_fixed_equivalence : ¬∃ R : State → State → Prop,
    Equivalence R ∧ R P Q ∧ ∀ W, Bisimulation (graph.system W) (graph.system W) R := by
  rintro ⟨R, eqv, roots, valid⟩
  obtain ⟨u, hu, hsu⟩ := (valid equalWorld).1 roots equal_p_step
  obtain rfl := equal_q_target u hu
  obtain ⟨v, hv, hsv⟩ := (valid distinctWorld).1 roots distinct_p_step
  obtain rfl := distinct_q_target v hv
  have hbc := eqv.trans (eqv.symm hsu) hsv
  have hb : (graph.system equalWorld).step B (.visible b) Z := by
    simp [Graph.system, graph, Guard.Forces, Clause.Forces, Action.interpret, Action.map]
  obtain ⟨t, ht, _⟩ := (valid equalWorld).1 hbc hb
  simp [Graph.system, graph, Guard.Forces, Clause.Forces, Action.interpret, Action.map] at ht

theorem wrong_roots_rejected : ¬Accepted graph observe family [[]] B C := by
  intro h
  have hr := h.roots equalWorld (Guard.forces_true _)
  simp [family, Guard.Forces] at hr

theorem empty_assumption_rejected : ¬Accepted graph observe family [] P Q := by
  rintro ⟨_, ⟨W, h⟩, _⟩
  exact Guard.not_forces_false W h

def missingDerivative : Candidate Bool State where
  relation s t := if (s = S ∧ t = B) ∨ (s = B ∧ t = S) then [] else family.relation s t

theorem missing_derivative_rejected : ¬Valid graph observe missingDerivative := by
  intro h
  have roots : missingDerivative.Related equalWorld P Q := by
    simp [Candidate.Related, missingDerivative, family, Guard.Forces, Clause.Forces]
  obtain ⟨t, ht, hr⟩ := h.simulation equalWorld roots equal_p_step
  obtain rfl := equal_q_target t ht
  simp [Candidate.Related, missingDerivative, Guard.Forces] at hr

def asymmetric : Candidate Bool State where
  relation s t := if s = Q ∧ t = P then [] else family.relation s t

theorem missing_symmetry_rejected : ¬Valid graph observe asymmetric := by
  intro h
  have roots : asymmetric.Related equalWorld P Q := by
    simp [Candidate.Related, asymmetric, family, Guard.Forces, Clause.Forces]
  have hr := h.symmetric P Q equalWorld roots
  simp [asymmetric, Guard.Forces] at hr

def changedObservation : Observation State Bool Unit :=
  ⟨fun s => decide (s = P), fun _ => ()⟩

theorem changed_observer_rejected : ¬Valid graph changedObservation family := by
  intro h
  have hr := h.colors P Q equalWorld (Guard.forces_true _)
  have hc := (forces_colorGuard changedObservation equalWorld P Q).mp hr
  simp [changedObservation] at hc

def changedResult : Observation State Unit Bool := ⟨fun _ => (), fun s => decide (s = P)⟩

theorem changed_result_rejected : ¬Valid graph changedResult family := by
  intro h
  have hr := h.colors P Q equalWorld (Guard.forces_true _)
  have hc := (forces_colorGuard changedResult equalWorld P Q).mp hr
  simp [changedResult] at hc

def missingBranch : Graph Bool State Letter where
  outgoing s := if s = Q then [] else graph.outgoing s

theorem missing_branch_rejected : ¬Valid missingBranch observe family := by
  intro h
  have hp : (missingBranch.system equalWorld).step P (.visible a) S := by
    simpa only [Graph.system, missingBranch, reduceCtorEq, if_false] using equal_p_step
  have roots : family.Related equalWorld P Q := Guard.forces_true _
  obtain ⟨t, ht, _⟩ := h.simulation equalWorld roots hp
  simp [Graph.system, missingBranch] at ht

theorem identification_transports_family :
    Accepted (graph.map (fun _ => ())) observe (family.map (fun _ => ())) [[]] P Q := by
  exact family_accepted.map (fun _ => ()) ⟨World.discrete Unit, Guard.forces_true _⟩

theorem identification_refuses_distinction :
    ¬Accepted (graph.map (fun _ => ())) observe (family.map (fun _ => ()))
      (Guard.map (fun _ => ()) distinct) P Q := by
  rintro ⟨_, ⟨W, hw⟩, _⟩
  have hself : W.apart () () := by
    simpa [Guard.Forces, Clause.Forces, Atom.Forces, Guard.map, Atom.map, distinct] using hw
  exact W.apart_irrefl () hself

theorem payload_correlation_preserved :
    ¬Guard.Forces distinctWorld
      (Action.equalGuard (.output false false : Action Bool Letter) (.output false true)) ∧
    Guard.Forces equalWorld
      (Action.equalGuard (.output false false : Action Bool Letter) (.output false true)) := by
  simp [Action.equalGuard, Guard.Forces, Clause.Forces, Atom.Forces,
    equalWorld, distinctWorld, World.realized]

#guard_msgs (drop info) in
#check_failure (family_accepted : Accepted missingBranch observe family [[]] P Q)

#guard_msgs (drop info) in
#check_failure (family_accepted : Accepted graph observe family [[]] B C)

end MinervaOrder.OpenReplacement.Examples

/-- info: 'MinervaOrder.OpenReplacement.Examples.changed_result_rejected' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OpenReplacement.Examples.changed_result_rejected

/-- info: 'MinervaOrder.OpenReplacement.Examples.family_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OpenReplacement.Examples.family_valid

/-- info: 'MinervaOrder.OpenReplacement.Examples.family_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OpenReplacement.Examples.family_accepted

/-- info: 'MinervaOrder.OpenReplacement.Examples.no_fixed_equivalence' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OpenReplacement.Examples.no_fixed_equivalence

/-- info: 'MinervaOrder.OpenReplacement.Examples.wrong_roots_rejected' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OpenReplacement.Examples.wrong_roots_rejected

/-- info: 'MinervaOrder.OpenReplacement.Examples.empty_assumption_rejected' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OpenReplacement.Examples.empty_assumption_rejected

/-- info: 'MinervaOrder.OpenReplacement.Examples.missing_derivative_rejected' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OpenReplacement.Examples.missing_derivative_rejected

/-- info: 'MinervaOrder.OpenReplacement.Examples.missing_symmetry_rejected' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OpenReplacement.Examples.missing_symmetry_rejected

/-- info: 'MinervaOrder.OpenReplacement.Examples.changed_observer_rejected' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OpenReplacement.Examples.changed_observer_rejected

/-- info: 'MinervaOrder.OpenReplacement.Examples.missing_branch_rejected' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OpenReplacement.Examples.missing_branch_rejected

/-- info: 'MinervaOrder.OpenReplacement.Examples.identification_transports_family' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OpenReplacement.Examples.identification_transports_family

/-- info: 'MinervaOrder.OpenReplacement.Examples.identification_refuses_distinction' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OpenReplacement.Examples.identification_refuses_distinction

/-- info: 'MinervaOrder.OpenReplacement.Examples.payload_correlation_preserved' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OpenReplacement.Examples.payload_correlation_preserved
