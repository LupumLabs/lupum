import MinervaOrder.IntuitionisticBoundaryCircuitRows

/-! The three defect regions detect a local-law failure, an inclusion failure, and an excluded profile. -/

namespace MinervaOrder.Intuitionistic.Finite.BoundaryCircuit

open BoundaryAssignment

variable {a n k : ℕ} {F : Frame n}
variable (P : Presentation F) (M : Model F (Fin a)) (code : Program (Fin a) k)
  (root : Fin k) (world : Fin n) (request : RootClaim) (D : List (Signature a code))
  (assignment : Assignment P code)

theorem profile_bit (w : Fin n) (i : code.Implications) :
    (profile P M code assignment w).2 i =
      rows P M code assignment (code.implicationAt i).position w := rfl

theorem profile_atoms (w : Fin n) :
    (profile P M code assignment w).1 = fun atom => M.value atom w := rfl

/-! ## Local laws -/

theorem value_nonlocal (u : Fin (code.impCount * n)) (o : ℕ) (ho : o < 4) :
    value P M code root world request D assignment (nonlocalBase n k code.impCount u + o) =
      (nonlocalGate code u ⟨o, ho⟩).eval (atoms P code assignment)
        (value P M code root world request D assignment) := by
  have := value_gate P M code root world request D assignment (.inr (.inr (.inl (u, ⟨o, ho⟩))))
  rwa [pos_nonlocal] at this

/-- The implication named by one block violates its local law at the block's world. -/
def NonlocalViolation (u : Fin (code.impCount * n)) : Prop :=
  rows P M code assignment
      (code.implicationAt (code.impEquiv.symm (finProdFinEquiv.symm u).1)).position
      (finProdFinEquiv.symm u).2 = true ∧
    rows P M code assignment
      (code.implicationAt (code.impEquiv.symm (finProdFinEquiv.symm u).1)).antecedent
      (finProdFinEquiv.symm u).2 = true ∧
    rows P M code assignment
      (code.implicationAt (code.impEquiv.symm (finProdFinEquiv.symm u).1)).consequent
      (finProdFinEquiv.symm u).2 = false

theorem nonlocal_slot (u : Fin (code.impCount * n)) :
    value P M code root world request D assignment (nonlocalBase n k code.impCount u + 2) = true ↔
      NonlocalViolation P M code assignment u := by
  rw [value_nonlocal P M code root world request D assignment u 2 (by omega)]
  simp only [nonlocalGate, Nat.reduceEqDiff, ↓reduceIte, Gate.eval]
  rw [value_nonlocal P M code root world request D assignment u 0 (by omega),
    value_nonlocal P M code root world request D assignment u 1 (by omega)]
  simp only [nonlocalGate, Nat.one_ne_zero, ↓reduceIte, Gate.eval, value_valuePos,
    value_zero, NonlocalViolation, Bool.or_false, Bool.and_eq_true, Bool.not_eq_eq_eq_not,
    Bool.not_true]
  tauto

theorem nonlocal_chain : ∀ (u : ℕ) (hu : u < code.impCount * n),
    (value P M code root world request D assignment
        (nonlocalBase n k code.impCount ⟨u, hu⟩ + 3) = true ↔
      ∃ (u' : ℕ) (hu' : u' < code.impCount * n), u' ≤ u ∧
        NonlocalViolation P M code assignment ⟨u', hu'⟩) := by
  intro u
  induction u with
  | zero =>
    intro hu
    rw [value_nonlocal P M code root world request D assignment ⟨0, hu⟩ 3 (by omega)]
    simp only [nonlocalGate, Nat.reduceEqDiff, ↓reduceIte, Gate.eval, prevNonlocal, value_zero,
      Bool.false_or]
    rw [nonlocal_slot]
    constructor
    · intro violation
      exact ⟨0, hu, le_rfl, violation⟩
    · rintro ⟨u', hu', le, violation⟩
      have zero : u' = 0 := by omega
      subst zero
      exact violation
  | succ u ihu =>
    intro hu
    rw [value_nonlocal P M code root world request D assignment ⟨u + 1, hu⟩ 3 (by omega)]
    simp only [nonlocalGate, Nat.reduceEqDiff, ↓reduceIte, Gate.eval, prevNonlocal,
      Nat.add_one_ne_zero, Nat.add_sub_cancel]
    have previous : 2 + reconSize n k + u * 4 + 3 = nonlocalBase n k code.impCount ⟨u, by omega⟩ + 3 := rfl
    rw [previous, Bool.or_eq_true, ihu (by omega), nonlocal_slot]
    constructor
    · rintro (⟨u', hu', le, violation⟩ | violation)
      · exact ⟨u', hu', by omega, violation⟩
      · exact ⟨u + 1, hu, le_rfl, violation⟩
    · rintro ⟨u', hu', le, violation⟩
      rcases Nat.lt_or_ge u' (u + 1) with lt | ge
      · exact Or.inl ⟨u', hu', by omega, violation⟩
      · have same : u' = u + 1 := by omega
        subst same
        exact Or.inr violation

theorem nonlocal_result :
    value P M code root world request D assignment (nonlocalResult n k code.impCount) = true ↔
      ∃ u, NonlocalViolation P M code assignment u := by
  by_cases empty : code.impCount * n = 0
  · simp only [nonlocalResult, prevNonlocal, empty, ↓reduceIte, value_zero, Bool.false_eq_true,
      false_iff, not_exists]
    intro u
    exact absurd u.isLt (by omega)
  · have last : nonlocalResult n k code.impCount =
        nonlocalBase n k code.impCount ⟨code.impCount * n - 1, by omega⟩ + 3 := by
      simp only [nonlocalResult, prevNonlocal, empty, ↓reduceIte]
      try rfl
    rw [last, nonlocal_chain]
    constructor
    · rintro ⟨u', hu', _, violation⟩
      exact ⟨⟨u', hu'⟩, violation⟩
    · rintro ⟨u, violation⟩
      exact ⟨u.val, u.isLt, by omega, violation⟩

theorem nonlocal_iff :
    (∃ u, NonlocalViolation P M code assignment u) ↔
      ∃ w, ¬Signature.Local code (profile P M code assignment w) := by
  constructor
  · rintro ⟨u, position, antecedent, consequent⟩
    refine ⟨(finProdFinEquiv.symm u).2, ?_⟩
    rw [Signature.local_iff_implications]
    intro law
    have := law (code.impEquiv.symm (finProdFinEquiv.symm u).1) position
      (by rw [profile_values]; exact antecedent)
    rw [profile_values] at this
    exact Bool.false_ne_true (consequent.symm.trans this)
  · rintro ⟨w, nonlocal⟩
    rw [Signature.local_iff_implications] at nonlocal
    push Not at nonlocal
    obtain ⟨i, bit, antecedent, consequent⟩ := nonlocal
    refine ⟨finProdFinEquiv (code.impEquiv i, w), ?_⟩
    simp only [NonlocalViolation, Equiv.symm_apply_apply]
    rw [profile_values] at antecedent consequent
    exact ⟨bit, antecedent, Bool.eq_false_iff.mpr consequent⟩

/-! ## Inclusion along accessibility -/

theorem value_edge (e : Fin (n * n * code.impCount)) (o : ℕ) (ho : o < 3) :
    value P M code root world request D assignment (edgeBase n k code.impCount e + o) =
      (edgeGate (F := F) code e ⟨o, ho⟩).eval (atoms P code assignment)
        (value P M code root world request D assignment) := by
  have := value_gate P M code root world request D assignment (.inr (.inr (.inr (.inl (e, ⟨o, ho⟩)))))
  rwa [pos_edge] at this

/-- The implication named by one block is true at the source and false at the accessible target. -/
def EdgeViolation (e : Fin (n * n * code.impCount)) : Prop :=
  F.access (finProdFinEquiv.symm (finProdFinEquiv.symm e).1).1
      (finProdFinEquiv.symm (finProdFinEquiv.symm e).1).2 = true ∧
    rows P M code assignment (code.implicationAt (code.impEquiv.symm (finProdFinEquiv.symm e).2)).position
      (finProdFinEquiv.symm (finProdFinEquiv.symm e).1).1 = true ∧
    rows P M code assignment (code.implicationAt (code.impEquiv.symm (finProdFinEquiv.symm e).2)).position
      (finProdFinEquiv.symm (finProdFinEquiv.symm e).1).2 = false

theorem edge_slot (e : Fin (n * n * code.impCount)) :
    value P M code root world request D assignment (edgeBase n k code.impCount e + 1) = true ↔
      EdgeViolation P M code assignment e := by
  rw [value_edge P M code root world request D assignment e 1 (by omega)]
  simp only [edgeGate, Nat.one_ne_zero, ↓reduceIte, EdgeViolation]
  cases access : F.access (finProdFinEquiv.symm (finProdFinEquiv.symm e).1).1
      (finProdFinEquiv.symm (finProdFinEquiv.symm e).1).2 with
  | false => simp [Gate.eval]
  | true =>
    simp only [↓reduceIte, Gate.eval]
    rw [value_edge P M code root world request D assignment e 0 (by omega)]
    simp only [edgeGate, ↓reduceIte, access, Gate.eval, value_valuePos, value_zero, Bool.or_false,
      Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, true_and]

theorem edge_chain : ∀ (e : ℕ) (he : e < n * n * code.impCount),
    (value P M code root world request D assignment
        (edgeBase n k code.impCount ⟨e, he⟩ + 2) = true ↔
      ∃ (e' : ℕ) (he' : e' < n * n * code.impCount), e' ≤ e ∧
        EdgeViolation P M code assignment ⟨e', he'⟩) := by
  intro e
  induction e with
  | zero =>
    intro he
    rw [value_edge P M code root world request D assignment ⟨0, he⟩ 2 (by omega)]
    simp only [edgeGate, Nat.reduceEqDiff, ↓reduceIte, Gate.eval, prevEdge, value_zero,
      Bool.false_or]
    rw [edge_slot]
    constructor
    · intro violation
      exact ⟨0, he, le_rfl, violation⟩
    · rintro ⟨e', he', le, violation⟩
      have zero : e' = 0 := by omega
      subst zero
      exact violation
  | succ e ihe =>
    intro he
    rw [value_edge P M code root world request D assignment ⟨e + 1, he⟩ 2 (by omega)]
    simp only [edgeGate, Nat.reduceEqDiff, ↓reduceIte, Gate.eval, prevEdge, Nat.add_one_ne_zero,
      Nat.add_sub_cancel]
    have previous : 2 + reconSize n k + nonlocalSize n code.impCount + e * 3 + 2 =
        edgeBase n k code.impCount ⟨e, by omega⟩ + 2 := rfl
    rw [previous, Bool.or_eq_true, ihe (by omega), edge_slot]
    constructor
    · rintro (⟨e', he', le, violation⟩ | violation)
      · exact ⟨e', he', by omega, violation⟩
      · exact ⟨e + 1, he, le_rfl, violation⟩
    · rintro ⟨e', he', le, violation⟩
      rcases Nat.lt_or_ge e' (e + 1) with lt | ge
      · exact Or.inl ⟨e', he', by omega, violation⟩
      · have same : e' = e + 1 := by omega
        subst same
        exact Or.inr violation

theorem edge_result :
    value P M code root world request D assignment (edgeResult n k code.impCount) = true ↔
      ∃ e, EdgeViolation P M code assignment e := by
  by_cases empty : n * n * code.impCount = 0
  · simp only [edgeResult, prevEdge, empty, ↓reduceIte, value_zero, Bool.false_eq_true, false_iff,
      not_exists]
    intro e
    exact absurd e.isLt (by omega)
  · have last : edgeResult n k code.impCount =
        edgeBase n k code.impCount ⟨n * n * code.impCount - 1, by omega⟩ + 2 := by
      simp only [edgeResult, prevEdge, empty, ↓reduceIte]
      try rfl
    rw [last, edge_chain]
    constructor
    · rintro ⟨e', he', _, violation⟩
      exact ⟨⟨e', he'⟩, violation⟩
    · rintro ⟨e, violation⟩
      exact ⟨e.val, e.isLt, by omega, violation⟩

theorem edge_iff :
    (∃ e, EdgeViolation P M code assignment e) ↔
      ∃ w v, F.access w v = true ∧
        ¬Signature.Includes code (profile P M code assignment w) (profile P M code assignment v) := by
  constructor
  · rintro ⟨e, access, source, target⟩
    refine ⟨_, _, access, ?_⟩
    rw [Signature.includes_iff_coordinates]
    rintro ⟨_, bits⟩
    have := bits _ source
    exact Bool.false_ne_true (target.symm.trans this)
  · rintro ⟨w, v, access, excluded⟩
    rw [Signature.includes_iff_coordinates] at excluded
    push Not at excluded
    have atoms : ∀ atom, (profile P M code assignment w).1 atom = true →
        (profile P M code assignment v).1 atom = true :=
      fun atom truth => M.persistent atom access truth
    obtain ⟨i, source, target⟩ := excluded atoms
    refine ⟨finProdFinEquiv (finProdFinEquiv (w, v), code.impEquiv i), ?_⟩
    simp only [EdgeViolation, Equiv.symm_apply_apply]
    exact ⟨access, source, Bool.eq_false_iff.mpr target⟩

/-! ## Membership in the excluded list -/

theorem value_member (u : Fin (n * D.length)) (s : MemberSlot code.impCount) :
    value P M code root world request D assignment
        (memberBase n k code.impCount D.length u + memberPos s) =
      (memberGate M code D u s).eval (atoms P code assignment)
        (value P M code root world request D assignment) := by
  have := value_gate P M code root world request D assignment (.inr (.inr (.inr (.inr (.inl (u, s))))))
  rwa [pos_member] at this

/-- The block's world has exactly the block's excluded profile. -/
def MemberHit (u : Fin (n * D.length)) : Prop :=
  profile P M code assignment (finProdFinEquiv.symm u).1 = D.get (finProdFinEquiv.symm u).2

theorem member_seed (u : Fin (n * D.length)) :
    value P M code root world request D assignment (memberBase n k code.impCount D.length u + 0) = true ↔
      (fun atom => M.value atom (finProdFinEquiv.symm u).1) = (D.get (finProdFinEquiv.symm u).2).1 := by
  have := value_member P M code root world request D assignment u (.inl (.inl 0))
  simp only [memberPos] at this
  rw [this]
  simp only [memberGate]
  split_ifs with same
  · simp only [Gate.eval, true_iff]
    exact same
  · simp only [Gate.eval, Bool.false_eq_true, false_iff]
    exact same

theorem member_lit (u : Fin (n * D.length)) (t : Fin code.impCount) :
    value P M code root world request D assignment
        (memberBase n k code.impCount D.length u + memberPos (.inl (.inr (t, ⟨0, by omega⟩)))) = true ↔
      rows P M code assignment (code.implicationAt (code.impEquiv.symm t)).position
          (finProdFinEquiv.symm u).1 =
        (D.get (finProdFinEquiv.symm u).2).2 (code.impEquiv.symm t) := by
  rw [value_member]
  simp only [memberGate, ↓reduceIte]
  cases bit : (D.get (finProdFinEquiv.symm u).2).2 (code.impEquiv.symm t) with
  | true => simp [Gate.eval, value_valuePos]
  | false => simp [Gate.eval, value_valuePos, value_zero]

theorem member_and (u : Fin (n * D.length)) (t : Fin code.impCount) :
    value P M code root world request D assignment
        (memberBase n k code.impCount D.length u + memberPos (.inl (.inr (t, ⟨1, by omega⟩)))) =
      (value P M code root world request D assignment (memberBase n k code.impCount D.length u + t.val * 2) &&
        value P M code root world request D assignment
          (memberBase n k code.impCount D.length u + memberPos (.inl (.inr (t, ⟨0, by omega⟩))))) := by
  rw [value_member]
  simp only [memberGate, Nat.one_ne_zero, ↓reduceIte, Gate.eval]

theorem member_chain (u : Fin (n * D.length)) : ∀ (t : ℕ) (ht : t < code.impCount),
    (value P M code root world request D assignment
        (memberBase n k code.impCount D.length u + memberPos (.inl (.inr (⟨t, ht⟩, ⟨1, by omega⟩)))) = true ↔
      ((fun atom => M.value atom (finProdFinEquiv.symm u).1) = (D.get (finProdFinEquiv.symm u).2).1 ∧
        ∀ (t' : ℕ) (ht' : t' < code.impCount), t' ≤ t →
          rows P M code assignment (code.implicationAt (code.impEquiv.symm ⟨t', ht'⟩)).position
              (finProdFinEquiv.symm u).1 =
            (D.get (finProdFinEquiv.symm u).2).2 (code.impEquiv.symm ⟨t', ht'⟩))) := by
  intro t
  induction t with
  | zero =>
    intro ht
    rw [member_and, Bool.and_eq_true, member_lit]
    have previous : memberBase n k code.impCount D.length u + (⟨0, ht⟩ : Fin code.impCount).val * 2 =
        memberBase n k code.impCount D.length u + 0 := by simp
    rw [previous, member_seed]
    constructor
    · rintro ⟨seed, lit⟩
      refine ⟨seed, fun t' ht' le => ?_⟩
      have zero : t' = 0 := by omega
      subst zero
      exact lit
    · rintro ⟨seed, all⟩
      exact ⟨seed, all 0 ht le_rfl⟩
  | succ t iht =>
    intro ht
    rw [member_and, Bool.and_eq_true, member_lit]
    have previous : memberBase n k code.impCount D.length u + (⟨t + 1, ht⟩ : Fin code.impCount).val * 2 =
        memberBase n k code.impCount D.length u + memberPos (.inl (.inr ((⟨t, by omega⟩ : Fin code.impCount), ⟨1, by omega⟩))) := by
      simp only [memberPos]
      omega
    rw [previous, iht (by omega)]
    constructor
    · rintro ⟨⟨seed, all⟩, lit⟩
      refine ⟨seed, fun t' ht' le => ?_⟩
      rcases Nat.lt_or_ge t' (t + 1) with lt | ge
      · exact all t' ht' (by omega)
      · have same : t' = t + 1 := by omega
        subst same
        exact lit
    · rintro ⟨seed, all⟩
      exact ⟨⟨seed, fun t' ht' le => all t' ht' (by omega)⟩, all (t + 1) ht le_rfl⟩

theorem profile_eq_iff (w : Fin n) (t : Signature a code) :
    profile P M code assignment w = t ↔
      (fun atom => M.value atom w) = t.1 ∧
        ∀ i, rows P M code assignment (code.implicationAt i).position w = t.2 i := by
  rw [Prod.ext_iff, profile_atoms, funext_iff, funext_iff]
  rfl

theorem member_block (u : Fin (n * D.length)) :
    value P M code root world request D assignment
        (memberBase n k code.impCount D.length u + code.impCount * 2) = true ↔
      MemberHit P M code D assignment u := by
  rw [MemberHit, profile_eq_iff]
  by_cases empty : code.impCount = 0
  · have noImplications : IsEmpty code.Implications := by
      rw [← Fintype.card_eq_zero_iff, Program.card_implications]
      exact empty
    have zero : code.impCount * 2 = 0 := by rw [empty]
    rw [zero, member_seed]
    simp only [noImplications.forall_iff, and_true]
  · have last : memberBase n k code.impCount D.length u + code.impCount * 2 =
        memberBase n k code.impCount D.length u +
          memberPos (.inl (.inr ((⟨code.impCount - 1, by omega⟩ : Fin code.impCount), ⟨1, by omega⟩))) := by
      simp only [memberPos]
      omega
    rw [last, member_chain]
    constructor
    · rintro ⟨seed, all⟩
      refine ⟨seed, fun i => ?_⟩
      have := all (code.impEquiv i).val (code.impEquiv i).isLt (by omega)
      simpa using this
    · rintro ⟨seed, all⟩
      exact ⟨seed, fun t' ht' _ => all _⟩

theorem member_or (u : Fin (n * D.length)) :
    value P M code root world request D assignment
        (memberBase n k code.impCount D.length u + (1 + code.impCount * 2)) =
      (value P M code root world request D assignment (prevMember n k code.impCount u.val) ||
        value P M code root world request D assignment
          (memberBase n k code.impCount D.length u + code.impCount * 2)) := by
  have := value_member P M code root world request D assignment u (.inr 0)
  simp only [memberPos] at this
  rw [this]
  simp only [memberGate, Gate.eval]

theorem member_chain_blocks : ∀ (u : ℕ) (hu : u < n * D.length),
    (value P M code root world request D assignment
        (memberBase n k code.impCount D.length ⟨u, hu⟩ + (1 + code.impCount * 2)) = true ↔
      ∃ (u' : ℕ) (hu' : u' < n * D.length), u' ≤ u ∧ MemberHit P M code D assignment ⟨u', hu'⟩) := by
  intro u
  induction u with
  | zero =>
    intro hu
    rw [member_or, Bool.or_eq_true, member_block]
    simp only [prevMember, ↓reduceIte, value_zero, Bool.false_eq_true, false_or]
    constructor
    · intro hit
      exact ⟨0, hu, le_rfl, hit⟩
    · rintro ⟨u', hu', le, hit⟩
      have zero : u' = 0 := by omega
      subst zero
      exact hit
  | succ u ihu =>
    intro hu
    rw [member_or, Bool.or_eq_true, member_block]
    have previous : prevMember n k code.impCount (⟨u + 1, hu⟩ : Fin (n * D.length)).val =
        memberBase n k code.impCount D.length ⟨u, by omega⟩ + (1 + code.impCount * 2) := by
      simp only [prevMember, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, memberBase]
      try omega
    rw [previous, ihu (by omega)]
    constructor
    · rintro (⟨u', hu', le, hit⟩ | hit)
      · exact ⟨u', hu', by omega, hit⟩
      · exact ⟨u + 1, hu, le_rfl, hit⟩
    · rintro ⟨u', hu', le, hit⟩
      rcases Nat.lt_or_ge u' (u + 1) with lt | ge
      · exact Or.inl ⟨u', hu', by omega, hit⟩
      · have same : u' = u + 1 := by omega
        subst same
        exact Or.inr hit

theorem member_result :
    value P M code root world request D assignment (memberResult n k code.impCount D.length) = true ↔
      ∃ u, MemberHit P M code D assignment u := by
  by_cases empty : n * D.length = 0
  · simp only [memberResult, prevMember, empty, ↓reduceIte, value_zero, Bool.false_eq_true, false_iff,
      not_exists]
    intro u
    exact absurd u.isLt (by omega)
  · have last : memberResult n k code.impCount D.length =
        memberBase n k code.impCount D.length ⟨n * D.length - 1, by omega⟩ + (1 + code.impCount * 2) := by
      simp only [memberResult, prevMember, empty, ↓reduceIte]
      try rfl
    rw [last, member_chain_blocks]
    constructor
    · rintro ⟨u', hu', _, hit⟩
      exact ⟨⟨u', hu'⟩, hit⟩
    · rintro ⟨u, hit⟩
      exact ⟨u.val, u.isLt, by omega, hit⟩

theorem member_iff :
    (∃ u, MemberHit P M code D assignment u) ↔ ∃ w, profile P M code assignment w ∈ D := by
  constructor
  · rintro ⟨u, hit⟩
    exact ⟨_, hit ▸ List.get_mem D _⟩
  · rintro ⟨w, member⟩
    obtain ⟨r, same⟩ := List.mem_iff_get.mp member
    exact ⟨finProdFinEquiv (w, r), by
      simp only [MemberHit, Equiv.symm_apply_apply]
      exact same.symm⟩

end MinervaOrder.Intuitionistic.Finite.BoundaryCircuit

/-- info: 'MinervaOrder.Intuitionistic.Finite.BoundaryCircuit.nonlocal_result' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.BoundaryCircuit.nonlocal_result
/-- info: 'MinervaOrder.Intuitionistic.Finite.BoundaryCircuit.nonlocal_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.BoundaryCircuit.nonlocal_iff
/-- info: 'MinervaOrder.Intuitionistic.Finite.BoundaryCircuit.edge_result' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.BoundaryCircuit.edge_result
/-- info: 'MinervaOrder.Intuitionistic.Finite.BoundaryCircuit.edge_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.BoundaryCircuit.edge_iff
/-- info: 'MinervaOrder.Intuitionistic.Finite.BoundaryCircuit.member_result' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.BoundaryCircuit.member_result
/-- info: 'MinervaOrder.Intuitionistic.Finite.BoundaryCircuit.member_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.BoundaryCircuit.member_iff

/-- info: 'MinervaOrder.Intuitionistic.Finite.BoundaryCircuit.edge_chain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.BoundaryCircuit.edge_chain
/-- info: 'MinervaOrder.Intuitionistic.Finite.BoundaryCircuit.edge_slot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.BoundaryCircuit.edge_slot
/-- info: 'MinervaOrder.Intuitionistic.Finite.BoundaryCircuit.member_and' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.BoundaryCircuit.member_and
/-- info: 'MinervaOrder.Intuitionistic.Finite.BoundaryCircuit.member_block' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.BoundaryCircuit.member_block
/-- info: 'MinervaOrder.Intuitionistic.Finite.BoundaryCircuit.member_chain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.BoundaryCircuit.member_chain
/-- info: 'MinervaOrder.Intuitionistic.Finite.BoundaryCircuit.member_chain_blocks' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.BoundaryCircuit.member_chain_blocks
/-- info: 'MinervaOrder.Intuitionistic.Finite.BoundaryCircuit.member_lit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.BoundaryCircuit.member_lit
/-- info: 'MinervaOrder.Intuitionistic.Finite.BoundaryCircuit.member_or' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.BoundaryCircuit.member_or
/-- info: 'MinervaOrder.Intuitionistic.Finite.BoundaryCircuit.member_seed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.BoundaryCircuit.member_seed
/-- info: 'MinervaOrder.Intuitionistic.Finite.BoundaryCircuit.nonlocal_chain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.BoundaryCircuit.nonlocal_chain
/-- info: 'MinervaOrder.Intuitionistic.Finite.BoundaryCircuit.nonlocal_slot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.BoundaryCircuit.nonlocal_slot
/-- info: 'MinervaOrder.Intuitionistic.Finite.BoundaryCircuit.profile_atoms' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.BoundaryCircuit.profile_atoms
/-- info: 'MinervaOrder.Intuitionistic.Finite.BoundaryCircuit.profile_bit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.BoundaryCircuit.profile_bit
/-- info: 'MinervaOrder.Intuitionistic.Finite.BoundaryCircuit.profile_eq_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.BoundaryCircuit.profile_eq_iff
/-- info: 'MinervaOrder.Intuitionistic.Finite.BoundaryCircuit.value_edge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.BoundaryCircuit.value_edge
/-- info: 'MinervaOrder.Intuitionistic.Finite.BoundaryCircuit.value_member' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.BoundaryCircuit.value_member
/-- info: 'MinervaOrder.Intuitionistic.Finite.BoundaryCircuit.value_nonlocal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.BoundaryCircuit.value_nonlocal
