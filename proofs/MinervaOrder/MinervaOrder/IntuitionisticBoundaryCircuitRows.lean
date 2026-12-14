import MinervaOrder.IntuitionisticBoundaryCircuit

/-! The reconstruction region of the circuit computes every reconstructed row. -/

namespace MinervaOrder.Intuitionistic.Finite.BoundaryCircuit

open BoundaryAssignment

variable {a n k : ℕ} {F : Frame n}
variable (P : Presentation F) (M : Model F (Fin a)) (code : Program (Fin a) k)
  (root : Fin k) (world : Fin n) (request : RootClaim) (D : List (Signature a code))
  (assignment : Assignment P code)

/-- The word of one assignment, read at every natural index. -/
noncomputable def atoms : ℕ → Bool := Gate.extend (word P code assignment)

/-- Positional circuit values under one assignment. -/
noncomputable def value (p : ℕ) : Bool :=
  Gates.value (atoms P code assignment) (gates P M code root world request D) p

theorem value_gate (idx : Idx n k code.impCount D.length) :
    value P M code root world request D assignment (pos idx) =
      (gate P M code root world request D idx).eval (atoms P code assignment)
        (value P M code root world request D assignment) := by
  unfold value
  have hp : pos idx < (gates P M code root world request D).length := by
    rw [length_gates]
    exact pos_lt_size idx
  rw [Gates.value_fix _ _ _ hp
    (by rw [gates_pos]; exact gate_bounded P M code root world request D idx), gates_pos]

theorem value_zero : value P M code root world request D assignment 0 = false := by
  have := value_gate P M code root world request D assignment (.inl 0)
  rw [pos_const] at this
  simpa [gate, Gate.eval] using this

theorem value_one : value P M code root world request D assignment 1 = true := by
  have := value_gate P M code root world request D assignment (.inl 1)
  rw [pos_const] at this
  simpa [gate, Gate.eval] using this

theorem value_recon (j : Fin k) (w : Fin n) (s : ChainSlot n) :
    value P M code root world request D assignment (reconBase n j w + chainPos s) =
      (reconGate P M code j w s).eval (atoms P code assignment)
        (value P M code root world request D assignment) := by
  have := value_gate P M code root world request D assignment (.inr (.inl (j, (w, s))))
  rwa [pos_recon] at this

/-- The value slot of a block: the last chain slot. -/
def lastSlot (n : ℕ) (positive : 0 < n) : ChainSlot n :=
  .inr (⟨n - 1, by omega⟩, ⟨3, by omega⟩)

theorem chainPos_lastSlot (positive : 0 < n) : chainPos (lastSlot n positive) = n * 4 := by
  simp only [chainPos, lastSlot]
  omega

theorem valuePos_eq (j : Fin k) (w : Fin n) (positive : 0 < n) :
    valuePos n j w = reconBase n j w + chainPos (lastSlot n positive) := by
  rw [chainPos_lastSlot]

/-- The boundary bit read by the circuit is the reconstructed pending input. -/
theorem atoms_atomIndex (v : Fin n) (pending : (P.rows v).closed = false) (j : Fin k)
    (i : code.Implications) (position : (code.implicationAt i).position = j) :
    atoms P code assignment (atomIndex P code v j) = inputs P M code assignment j v := by
  have member : j ∈ code.impPositions := position ▸ code.position_mem_impPositions i
  have lt := atomIndex_lt P code v j pending member
  have same : (⟨atomIndex P code v j, lt⟩ : Fin (width P code)) = atomEquiv P code (⟨v, pending⟩, i) := by
    apply Fin.ext
    rw [atomEquiv_val]
    simp only [atomIndex, Program.impOrdinal, position]
  unfold atoms
  rw [Gate.extend_lt _ _ lt, same, word_apply]
  unfold inputs
  rw [← position]
  have decoded := congrFun (code.encode_decode (fun atom => M.value atom v) (bits P code assignment v)) i
  simp only [Program.encode] at decoded
  rw [decoded]
  simp [bits, pending]

theorem rows_instruction (j : Fin k) (w : Fin n) :
    rows P M code assignment j w =
      (code.instruction j).reconstruct P M
        (fun l => rows P M code assignment (Fin.castLE j.isLt.le l))
        (inputs P M code assignment j) w :=
  code.reconstruct_instruction P M (inputs P M code assignment) j w

/-- The obligation one closed implication imposes at one reachable world. -/
def TermProp (j : Fin k) (w : Fin n) (l r : Fin j) (v : Fin n) : Prop :=
  (F.access w v = true → rows P M code assignment (Fin.castLE j.isLt.le l) v = true →
    rows P M code assignment (Fin.castLE j.isLt.le r) v = true) ∧
  (F.access w v = true → (P.rows v).closed = false → inputs P M code assignment j v = true)

theorem value_valuePos (j : Fin k) (w : Fin n) :
    value P M code root world request D assignment (valuePos n j w) = rows P M code assignment j w := by
  have positive : 0 < n := Fin.pos w
  suffices ∀ m, ∀ j : Fin k, j.val = m → ∀ w : Fin n,
      value P M code root world request D assignment (valuePos n j w) = rows P M code assignment j w from
    this j.val j rfl w
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro j hj w
  have earlier : ∀ l : Fin j, ∀ v : Fin n,
      value P M code root world request D assignment (valuePos n (Fin.castLE j.isLt.le l) v) =
        rows P M code assignment (Fin.castLE j.isLt.le l) v :=
    fun l v => ih l.val (by omega) _ rfl v
  rw [valuePos_eq j w positive, value_recon, rows_instruction]
  cases inst : code.instruction j with
  | atom x =>
    simp only [reconGate, inst, chainPos_lastSlot, ↓reduceIte, Instruction.reconstruct]
    cases M.value x w <;> rfl
  | bot => simp [reconGate, inst, chainPos_lastSlot, Instruction.reconstruct, Gate.eval]
  | top => simp [reconGate, inst, Instruction.reconstruct, Gate.eval]
  | and l r =>
    simp only [reconGate, inst, chainPos_lastSlot, ↓reduceIte, Instruction.reconstruct, Gate.eval]
    rw [earlier l w, earlier r w]
  | or l r =>
    simp only [reconGate, inst, chainPos_lastSlot, ↓reduceIte, Instruction.reconstruct, Gate.eval]
    rw [earlier l w, earlier r w]
  | imp l r =>
    obtain ⟨i, position⟩ := code.instruction_imp_position j l r inst
    simp only [Instruction.reconstruct]
    cases closed : (P.rows w).closed with
    | false =>
      simp only [reconGate, inst, closed, Bool.false_eq_true, ↓reduceIte, chainPos_lastSlot,
        Gate.eval, Presentation.boundaryImp]
      exact atoms_atomIndex P M code assignment w closed j i position
    | true =>
      simp only [reconGate, inst, closed, ↓reduceIte]
      have slot : ∀ (v : Fin n) (o : Fin 4),
          value P M code root world request D assignment (reconBase n j w + chainPos (.inr (v, o))) =
            (chainGate P code j w l r (.inr (v, o))).eval (atoms P code assignment)
              (value P M code root world request D assignment) := by
        intro v o
        have := value_recon P M code root world request D assignment j w (.inr (v, o))
        simp only [reconGate, inst, closed, ↓reduceIte] at this
        exact this
      have seed : value P M code root world request D assignment (reconBase n j w + 0) = true := by
        have := value_recon P M code root world request D assignment j w (.inl 0)
        simp only [reconGate, inst, closed, ↓reduceIte, chainPos, chainGate, Gate.eval] at this
        exact this
      have slot3 : ∀ v : Fin n,
          value P M code root world request D assignment (reconBase n j w + chainPos (.inr (v, ⟨3, by omega⟩))) =
            (value P M code root world request D assignment (reconBase n j w + chainPos (.inr (v, ⟨2, by omega⟩))) &&
              value P M code root world request D assignment (reconBase n j w + chainPos (.inr (v, ⟨1, by omega⟩)))) := by
        intro v
        rw [slot]
        simp only [chainGate, Nat.reduceEqDiff, ↓reduceIte, Gate.eval]
      have slot2 : ∀ v : Fin n,
          value P M code root world request D assignment (reconBase n j w + chainPos (.inr (v, ⟨2, by omega⟩))) =
            (value P M code root world request D assignment (reconBase n j w + v.val * 4) &&
              value P M code root world request D assignment (reconBase n j w + chainPos (.inr (v, ⟨0, by omega⟩)))) := by
        intro v
        rw [slot]
        simp only [chainGate, Nat.reduceEqDiff, ↓reduceIte, Gate.eval]
      have slot0 : ∀ v : Fin n,
          value P M code root world request D assignment (reconBase n j w + chainPos (.inr (v, ⟨0, by omega⟩))) = true ↔
            (F.access w v = true → rows P M code assignment (Fin.castLE j.isLt.le l) v = true →
              rows P M code assignment (Fin.castLE j.isLt.le r) v = true) := by
        intro v
        rw [slot]
        simp only [chainGate, ↓reduceIte]
        cases access : F.access w v with
        | false => simp [Gate.eval]
        | true =>
          simp only [↓reduceIte, Gate.eval, earlier, Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, true_implies]
          cases rows P M code assignment (Fin.castLE j.isLt.le l) v <;> simp
      have slot1 : ∀ v : Fin n,
          value P M code root world request D assignment (reconBase n j w + chainPos (.inr (v, ⟨1, by omega⟩))) = true ↔
            (F.access w v = true → (P.rows v).closed = false → inputs P M code assignment j v = true) := by
        intro v
        rw [slot]
        simp only [chainGate, Nat.one_ne_zero, ↓reduceIte]
        cases access : F.access w v with
        | false => simp [Gate.eval]
        | true =>
          cases pending : (P.rows v).closed with
          | true => simp [Gate.eval]
          | false =>
            simp only [Bool.not_false, Bool.and_true, ↓reduceIte, Gate.eval,
              atoms_atomIndex P M code assignment v pending j i position, true_implies]
      have chain : ∀ (v : ℕ) (hv : v < n),
          (value P M code root world request D assignment
              (reconBase n j w + chainPos (.inr (⟨v, hv⟩, ⟨3, by omega⟩))) = true ↔
            ∀ (v' : ℕ) (hv' : v' < n), v' ≤ v → TermProp P M code assignment j w l r ⟨v', hv'⟩) := by
        intro v
        induction v with
        | zero =>
          intro hv
          rw [slot3, Bool.and_eq_true, slot2, Bool.and_eq_true, slot0, slot1]
          have prev : reconBase n j w + (⟨0, hv⟩ : Fin n).val * 4 = reconBase n j w + 0 := by simp
          rw [prev, seed]
          constructor
          · rintro ⟨⟨_, t⟩, g⟩ v' hv' le
            have zero : v' = 0 := by omega
            subst zero
            exact ⟨t, g⟩
          · intro all
            exact ⟨⟨rfl, (all 0 hv le_rfl).1⟩, (all 0 hv le_rfl).2⟩
        | succ v ihv =>
          intro hv
          rw [slot3, Bool.and_eq_true, slot2, Bool.and_eq_true, slot0, slot1]
          have prev : reconBase n j w + (⟨v + 1, hv⟩ : Fin n).val * 4 =
              reconBase n j w + chainPos (.inr ((⟨v, by omega⟩ : Fin n), ⟨3, by omega⟩)) := by
            simp only [chainPos]
            omega
          rw [prev, ihv (by omega)]
          constructor
          · rintro ⟨⟨all, t⟩, g⟩ v' hv' le
            rcases Nat.lt_or_ge v' (v + 1) with lt | ge
            · exact all v' hv' (by omega)
            · have same : v' = v + 1 := by omega
              subst same
              exact ⟨t, g⟩
          · intro all
            exact ⟨⟨fun v' hv' le => all v' hv' (by omega), (all (v + 1) hv le_rfl).1⟩,
              (all (v + 1) hv le_rfl).2⟩
      apply Bool.eq_iff_iff.mpr
      rw [show (chainGate P code j w l r (lastSlot n positive)).eval (atoms P code assignment)
          (value P M code root world request D assignment) =
          value P M code root world request D assignment
            (reconBase n j w + chainPos (.inr (⟨n - 1, by omega⟩, ⟨3, by omega⟩))) from
          (slot ⟨n - 1, by omega⟩ ⟨3, by omega⟩).symm, chain (n - 1) (by omega)]
      simp only [Presentation.boundaryImp, closed, ↓reduceIte, Bool.and_eq_true, futureImp_iff,
        List.all_eq_true, List.mem_finRange, forall_const]
      constructor
      · intro all
        constructor
        · intro v access truth
          exact (all v.val v.isLt (by omega)).1 access truth
        · intro v
          cases access : F.access w v with
          | false => simp
          | true =>
            cases pending : (P.rows v).closed with
            | true => simp
            | false => simpa using (all v.val v.isLt (by omega)).2 access pending
      · rintro ⟨future, bits⟩ v' hv' _
        refine ⟨future ⟨v', hv'⟩, fun access pending => ?_⟩
        have := bits ⟨v', hv'⟩
        simpa [access, pending] using this

end MinervaOrder.Intuitionistic.Finite.BoundaryCircuit

/-- info: 'MinervaOrder.Intuitionistic.Finite.BoundaryCircuit.value_gate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.BoundaryCircuit.value_gate
/-- info: 'MinervaOrder.Intuitionistic.Finite.BoundaryCircuit.atoms_atomIndex' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.BoundaryCircuit.atoms_atomIndex
/-- info: 'MinervaOrder.Intuitionistic.Finite.BoundaryCircuit.value_valuePos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.BoundaryCircuit.value_valuePos

/-- info: 'MinervaOrder.Intuitionistic.Finite.BoundaryCircuit.chainPos_lastSlot' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.BoundaryCircuit.chainPos_lastSlot
/-- info: 'MinervaOrder.Intuitionistic.Finite.BoundaryCircuit.rows_instruction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.BoundaryCircuit.rows_instruction
/-- info: 'MinervaOrder.Intuitionistic.Finite.BoundaryCircuit.valuePos_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.BoundaryCircuit.valuePos_eq
/-- info: 'MinervaOrder.Intuitionistic.Finite.BoundaryCircuit.value_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.BoundaryCircuit.value_one
/-- info: 'MinervaOrder.Intuitionistic.Finite.BoundaryCircuit.value_recon' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.BoundaryCircuit.value_recon
/-- info: 'MinervaOrder.Intuitionistic.Finite.BoundaryCircuit.value_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.BoundaryCircuit.value_zero
