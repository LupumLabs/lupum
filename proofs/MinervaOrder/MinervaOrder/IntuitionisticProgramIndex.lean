import MinervaOrder.IntuitionisticBoundaryAssignments

/-! Positional instruction access, the reconstruction fixpoint, and implication ordinals. -/

namespace MinervaOrder.Intuitionistic.Finite

universe u

variable {Atom : Type u} {k : ℕ}

namespace Program

def instruction : {k : ℕ} → (code : Program Atom k) → (j : Fin k) → Instruction Atom j
  | _, .nil, j => Fin.elim0 j
  | _, .snoc prior node, j =>
    Fin.lastCases (motive := fun j => Instruction Atom j) node (fun j => prior.instruction j) j

theorem instruction_last (prior : Program Atom k) (node : Instruction Atom k) :
    (Program.snoc prior node).instruction (Fin.last k) = node := by
  simp only [instruction, Fin.lastCases_last]

theorem instruction_castSucc (prior : Program Atom k) (node : Instruction Atom k) (j : Fin k) :
    (Program.snoc prior node).instruction j.castSucc = prior.instruction j := by
  simp only [instruction, Fin.lastCases_castSucc]

variable {n : ℕ} {F : Frame n}

theorem reconstruct_castSucc (P : Presentation F) (M : Model F Atom) (prior : Program Atom k)
    (node : Instruction Atom k) (pending : Fin (k + 1) → Fin n → Bool) (j : Fin k) (w : Fin n) :
    (Program.snoc prior node).reconstruct P M pending j.castSucc w =
      prior.reconstruct P M (fun i => pending i.castSucc) j w := by
  simp only [reconstruct, Fin.lastCases_castSucc]

theorem reconstruct_last (P : Presentation F) (M : Model F Atom) (prior : Program Atom k)
    (node : Instruction Atom k) (pending : Fin (k + 1) → Fin n → Bool) (w : Fin n) :
    (Program.snoc prior node).reconstruct P M pending (Fin.last k) w =
      node.reconstruct P M (prior.reconstruct P M (fun i => pending i.castSucc))
        (pending (Fin.last k)) w := by
  simp only [reconstruct, Fin.lastCases_last]

/-- Every reconstructed row is its instruction applied to the earlier reconstructed rows. -/
theorem reconstruct_instruction (P : Presentation F) (M : Model F Atom) (code : Program Atom k)
    (pending : Fin k → Fin n → Bool) (j : Fin k) (w : Fin n) :
    code.reconstruct P M pending j w =
      (code.instruction j).reconstruct P M
        (fun l => code.reconstruct P M pending (Fin.castLE j.isLt.le l)) (pending j) w := by
  induction code with
  | nil => exact Fin.elim0 j
  | @snoc k prior node ih =>
    induction j using Fin.lastCases with
    | last =>
      rw [reconstruct_last, instruction_last]
      congr 1
      funext l v
      exact (reconstruct_castSucc P M prior node pending l v).symm
    | cast j =>
      rw [reconstruct_castSucc, ih, instruction_castSucc]
      congr 1
      funext l v
      exact (reconstruct_castSucc P M prior node pending _ v).symm

/-- An implication instruction at `j` is the position of some explicit implication. -/
theorem instruction_imp_position (code : Program Atom k) (j : Fin k) (left right : Fin j)
    (same : code.instruction j = .imp left right) :
    ∃ i : code.Implications, (code.implicationAt i).position = j := by
  induction code with
  | nil => exact Fin.elim0 j
  | @snoc k prior node ih =>
    induction j using Fin.lastCases with
    | last =>
      rw [instruction_last] at same
      subst same
      exact ⟨Sum.inr (), rfl⟩
    | cast j =>
      rw [instruction_castSucc] at same
      obtain ⟨i, position⟩ := ih j left right same
      exact ⟨Sum.inl i, by simp [implicationAt, ImplicationAt.castSucc, position]⟩

/-- Positions of every explicit implication, as a finite set of nodes. -/
def impPositions (code : Program Atom k) : Finset (Fin k) :=
  Finset.univ.image fun i => (code.implicationAt i).position

theorem card_impPositions (code : Program Atom k) : (code.impPositions).card = code.impCount := by
  rw [impPositions, Finset.card_image_of_injective _ (code.implication_position_injective),
    Finset.card_univ, card_implications]

theorem position_mem_impPositions (code : Program Atom k) (i : code.Implications) :
    (code.implicationAt i).position ∈ code.impPositions :=
  Finset.mem_image_of_mem _ (Finset.mem_univ i)

/-- Number of explicit implications strictly before a node. -/
def impOrdinalAt (code : Program Atom k) (j : Fin k) : ℕ :=
  (code.impPositions.filter fun p => p < j).card

def impOrdinal (code : Program Atom k) (i : code.Implications) : ℕ :=
  code.impOrdinalAt (code.implicationAt i).position

theorem impOrdinal_lt (code : Program Atom k) (i : code.Implications) :
    code.impOrdinal i < code.impCount := by
  rw [impOrdinal, impOrdinalAt, ← card_impPositions]
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
  exact ⟨_, position_mem_impPositions code i, by simp⟩

theorem impOrdinalAt_strictMono (code : Program Atom k) {j j' : Fin k} (lt : j < j')
    (member : j ∈ code.impPositions) : code.impOrdinalAt j < code.impOrdinalAt j' := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨j, Finset.mem_filter.mpr ⟨member, lt⟩, by simp⟩
  · intro p hp
    rw [Finset.mem_filter] at hp ⊢
    exact ⟨hp.1, lt_trans hp.2 lt⟩

theorem impOrdinal_injective (code : Program Atom k) : Function.Injective code.impOrdinal := by
  intro i i' same
  by_contra different
  have positions : (code.implicationAt i).position ≠ (code.implicationAt i').position :=
    fun equal => different (code.implication_position_injective equal)
  rcases lt_or_gt_of_ne positions with lt | gt
  · exact absurd same (ne_of_lt (impOrdinalAt_strictMono code lt (position_mem_impPositions code i)))
  · exact absurd same (ne_of_gt (impOrdinalAt_strictMono code gt (position_mem_impPositions code i')))

/-- Explicit implications numbered by their order of position. -/
noncomputable def impEquiv (code : Program Atom k) : code.Implications ≃ Fin code.impCount :=
  Equiv.ofBijective (fun i => ⟨code.impOrdinal i, code.impOrdinal_lt i⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun i i' same => code.impOrdinal_injective (congrArg Fin.val same),
        by rw [card_implications, Fintype.card_fin]⟩)

theorem impEquiv_val (code : Program Atom k) (i : code.Implications) :
    (code.impEquiv i).val = code.impOrdinal i := rfl

end Program

end MinervaOrder.Intuitionistic.Finite

/-- info: 'MinervaOrder.Intuitionistic.Finite.Program.reconstruct_instruction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Program.reconstruct_instruction
/-- info: 'MinervaOrder.Intuitionistic.Finite.Program.instruction_imp_position' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Program.instruction_imp_position
/-- info: 'MinervaOrder.Intuitionistic.Finite.Program.card_impPositions' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Program.card_impPositions
/-- info: 'MinervaOrder.Intuitionistic.Finite.Program.impOrdinal_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Program.impOrdinal_lt
/-- info: 'MinervaOrder.Intuitionistic.Finite.Program.impOrdinal_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Program.impOrdinal_injective

/-- info: 'MinervaOrder.Intuitionistic.Finite.Program.impEquiv_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Program.impEquiv_val
/-- info: 'MinervaOrder.Intuitionistic.Finite.Program.impOrdinalAt_strictMono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Program.impOrdinalAt_strictMono
/-- info: 'MinervaOrder.Intuitionistic.Finite.Program.instruction_castSucc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Program.instruction_castSucc
/-- info: 'MinervaOrder.Intuitionistic.Finite.Program.instruction_last' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Program.instruction_last
/-- info: 'MinervaOrder.Intuitionistic.Finite.Program.position_mem_impPositions' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Program.position_mem_impPositions
/-- info: 'MinervaOrder.Intuitionistic.Finite.Program.reconstruct_castSucc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Program.reconstruct_castSucc
/-- info: 'MinervaOrder.Intuitionistic.Finite.Program.reconstruct_last' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Program.reconstruct_last
