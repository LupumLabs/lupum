import MinervaOrder.IntuitionisticBoundaryCoverage
import Mathlib.Data.BitVec
import Mathlib.Data.Fintype.Sort
import Mathlib.Logic.Equiv.Fin.Basic

/-! Dense Boolean coordinates use increasing positions from the least significant bit. -/

namespace MinervaOrder.Intuitionistic.Finite.DenseBits

def pack : {n : ℕ} → (Fin n → Bool) → BitVec n
  | 0, _ => 0
  | n + 1, values => BitVec.cons (values (Fin.last n)) (pack (fun i => values i.castSucc))

def unpack {n : ℕ} (word : BitVec n) (i : Fin n) : Bool := word.getLsbD i.val

theorem unpack_pack {n : ℕ} (values : Fin n → Bool) : unpack (pack values) = values := by
  funext i
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    induction i using Fin.lastCases with
    | last =>
      change (BitVec.cons (values (Fin.last n)) (pack (fun i => values i.castSucc))).getLsbD n = _
      rw [BitVec.getLsbD_cons, if_pos rfl]
    | cast i =>
      change (BitVec.cons (values (Fin.last n)) (pack (fun j => values j.castSucc))).getLsbD i.val = _
      rw [BitVec.getLsbD_cons, if_neg (Nat.ne_of_lt i.isLt)]
      exact ih (fun j => values j.castSucc) i

theorem pack_unpack {n : ℕ} (word : BitVec n) : pack (unpack word) = word := by
  apply BitVec.eq_of_getLsbD_eq
  intro i bound
  exact congrFun (unpack_pack (unpack word)) ⟨i, bound⟩

def equivalence (n : ℕ) : (Fin n → Bool) ≃ Fin (2 ^ n) :=
  (⟨pack, unpack, unpack_pack, pack_unpack⟩ : (Fin n → Bool) ≃ BitVec n).trans
    BitVec.equivFin.toEquiv

theorem coordinate {n : ℕ} (index : Fin (2 ^ n)) (i : Fin n) :
    (equivalence n).symm index i = index.val.testBit i.val := rfl

theorem bitand_iff {n : ℕ} (source target : Fin (2 ^ n)) :
    source.val &&& target.val = source.val ↔
      ∀ i : Fin n, (equivalence n).symm source i = true → (equivalence n).symm target i = true := by
  change source.val &&& target.val = source.val ↔
    ∀ i : Fin n, source.val.testBit i.val = true → target.val.testBit i.val = true
  constructor
  · intro contained i present
    have same := congrArg (fun word : ℕ => word.testBit i.val) contained
    rw [Nat.testBit_and] at same
    exact (Bool.and_eq_true_iff.mp (same.trans present)).2
  · intro included
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases inside : i < n
    · cases present : source.val.testBit i with
      | false => simp only [Nat.testBit_and, present, Bool.false_and]
      | true => simp only [Nat.testBit_and, present, included ⟨i, inside⟩ present, Bool.and_self]
    · have absent : source.val.testBit i = false := Nat.testBit_lt_two_pow
        (lt_of_lt_of_le source.isLt (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : n ≤ i)))
      simp only [Nat.testBit_and, absent, Bool.false_and]

theorem complete (n : ℕ) : Function.Surjective (equivalence n).symm :=
  (equivalence n).symm.surjective

end MinervaOrder.Intuitionistic.Finite.DenseBits

/-- info: 'MinervaOrder.Intuitionistic.Finite.DenseBits.unpack_pack' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.DenseBits.unpack_pack
/-- info: 'MinervaOrder.Intuitionistic.Finite.DenseBits.pack_unpack' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.DenseBits.pack_unpack
/-- info: 'MinervaOrder.Intuitionistic.Finite.DenseBits.coordinate' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.DenseBits.coordinate
/-- info: 'MinervaOrder.Intuitionistic.Finite.DenseBits.complete' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.DenseBits.complete

namespace MinervaOrder.Intuitionistic.Finite.StorageNumbering

variable {a n k : ℕ} {F : Frame n}

def emptyOrder : Fin 0 ≃ Empty :=
  ⟨Fin.elim0, Empty.elim, fun i => Fin.elim0 i, fun e => nomatch e⟩

def unitOrder : Fin 1 ≃ Unit :=
  ⟨fun _ => (), fun _ => 0, fun i => (Fin.eq_zero i).symm, fun _ => rfl⟩

def instructionOrder {a k : ℕ} (node : Instruction (Fin a) k) : Fin node.impCount ≃ node.Implications :=
  match node with
  | .imp _ _ => unitOrder
  | .atom _ | .bot | .top | .and _ _ | .or _ _ => emptyOrder

def implicationOrder : {k : ℕ} → (code : Program (Fin a) k) → Fin code.impCount ≃ code.Implications
  | _, .nil => emptyOrder
  | _, .snoc prior node =>
    finSumFinEquiv.symm.trans (Equiv.sumCongr (implicationOrder prior) (instructionOrder node))

def pendingOrder (P : Presentation F) :
    Fin (Fintype.card (BoundaryAssignment.PendingWorld P)) ≃ BoundaryAssignment.PendingWorld P :=
  (monoEquivOfFin (BoundaryAssignment.PendingWorld P) rfl).toEquiv

def coordinates (code : Program (Fin a) k) : (Fin a ⊕ code.Implications) ≃ Fin (a + code.impCount) :=
  (Equiv.sumCongr (Equiv.refl (Fin a)) (implicationOrder code).symm).trans finSumFinEquiv

def signatureIndex (code : Program (Fin a) k) : Signature a code ≃ Fin (2 ^ (a + code.impCount)) :=
  (Equiv.sumArrowEquivProdArrow (Fin a) code.Implications Bool).symm.trans
    ((Equiv.arrowCongr (coordinates code) (Equiv.refl Bool)).trans
      (DenseBits.equivalence (a + code.impCount)))

def assignmentCoordinates (P : Presentation F) (code : Program (Fin a) k) :
    (BoundaryAssignment.PendingWorld P × code.Implications) ≃
      Fin (Fintype.card (BoundaryAssignment.PendingWorld P) * code.impCount) :=
  (Equiv.prodCongr (pendingOrder P).symm (implicationOrder code).symm).trans finProdFinEquiv

def assignmentIndex (P : Presentation F) (code : Program (Fin a) k) :
    BoundaryAssignment.Assignment P code ≃
      Fin (2 ^ (Fintype.card (BoundaryAssignment.PendingWorld P) * code.impCount)) :=
  (Equiv.curry (BoundaryAssignment.PendingWorld P) code.Implications Bool).symm.trans
    ((Equiv.arrowCongr (assignmentCoordinates P code) (Equiv.refl Bool)).trans
      (DenseBits.equivalence _))

theorem implication_prefix (prior : Program (Fin a) k) (node : Instruction (Fin a) k)
    (i : Fin prior.impCount) :
    implicationOrder (.snoc prior node) (Fin.castAdd node.impCount i) = Sum.inl (implicationOrder prior i) := by
  change Sum.map (implicationOrder prior) (instructionOrder node)
    (finSumFinEquiv.symm (Fin.castAdd node.impCount i)) = _
  rw [finSumFinEquiv_symm_apply_castAdd]
  rfl

theorem implication_suffix (prior : Program (Fin a) k) (node : Instruction (Fin a) k)
    (i : Fin node.impCount) :
    implicationOrder (.snoc prior node) (Fin.natAdd prior.impCount i) = Sum.inr (instructionOrder node i) := by
  change Sum.map (implicationOrder prior) (instructionOrder node)
    (finSumFinEquiv.symm (Fin.natAdd prior.impCount i)) = _
  rw [finSumFinEquiv_symm_apply_natAdd]
  rfl

theorem pending_order (P : Presentation F)
    (i j : Fin (Fintype.card (BoundaryAssignment.PendingWorld P))) :
    (pendingOrder P i).val ≤ (pendingOrder P j).val ↔ i ≤ j :=
  (monoEquivOfFin (BoundaryAssignment.PendingWorld P) rfl).le_iff_le

theorem signature_atom (code : Program (Fin a) k) (index : Fin (2 ^ (a + code.impCount)))
    (atom : Fin a) : ((signatureIndex code).symm index).1 atom = index.val.testBit atom.val := rfl

theorem signature_implication (code : Program (Fin a) k)
    (index : Fin (2 ^ (a + code.impCount))) (reason : code.Implications) :
    ((signatureIndex code).symm index).2 reason =
      index.val.testBit (a + ((implicationOrder code).symm reason).val) := rfl

theorem signature_includes_iff_bitand (code : Program (Fin a) k)
    (source target : Fin (2 ^ (a + code.impCount))) :
    Signature.Includes code ((signatureIndex code).symm source) ((signatureIndex code).symm target) ↔
      source.val &&& target.val = source.val := by
  rw [Signature.includes_iff_coordinates, DenseBits.bitand_iff]
  simp only [DenseBits.coordinate]
  constructor
  · rintro ⟨atoms, bits⟩ i present
    by_cases atom : i.val < a
    · exact atoms ⟨i.val, atom⟩ present
    · let j : Fin code.impCount := ⟨i.val - a, by omega⟩
      have offset : a + j.val = i.val := by dsimp [j]; omega
      have included := bits (implicationOrder code j)
      simp only [signature_implication, Equiv.symm_apply_apply, offset] at included
      exact included present
  · intro included
    constructor
    · intro atom present
      exact included (Fin.castAdd code.impCount atom) present
    · intro reason present
      exact included (Fin.natAdd a ((implicationOrder code).symm reason)) present

theorem signature_witness_iff (code : Program (Fin a) k)
    (source target : Fin (2 ^ (a + code.impCount))) (reason : code.Implications) :
    Signature.Witness code ((signatureIndex code).symm source) reason ((signatureIndex code).symm target) ↔
      source.val &&& target.val = source.val ∧
        Signature.values code ((signatureIndex code).symm target) (code.implicationAt reason).antecedent = true ∧
        Signature.values code ((signatureIndex code).symm target) (code.implicationAt reason).consequent = false := by
  rw [Signature.Witness, signature_includes_iff_bitand]

theorem assignment_coordinate (P : Presentation F) (code : Program (Fin a) k)
    (index : Fin (2 ^ (Fintype.card (BoundaryAssignment.PendingWorld P) * code.impCount)))
    (world : BoundaryAssignment.PendingWorld P) (reason : code.Implications) :
    (assignmentIndex P code).symm index world reason = index.val.testBit
      (((implicationOrder code).symm reason).val + code.impCount * ((pendingOrder P).symm world).val) := rfl

def cases (P : Presentation F) (code : Program (Fin a) k)
    (reason : Fin (2 ^ (Fintype.card (BoundaryAssignment.PendingWorld P) * code.impCount)) →
      BoundaryAssignment.CaseReason n) :
    BoundaryAssignment.Cases P code (2 ^ (Fintype.card (BoundaryAssignment.PendingWorld P) * code.impCount)) where
  assignment := (assignmentIndex P code).symm
  reason := reason

theorem covers (P : Presentation F) (code : Program (Fin a) k)
    (reason : Fin (2 ^ (Fintype.card (BoundaryAssignment.PendingWorld P) * code.impCount)) →
      BoundaryAssignment.CaseReason n) : (cases P code reason).Covers P code :=
  (assignmentIndex P code).symm.surjective

theorem distinct (P : Presentation F) (code : Program (Fin a) k) :
    Function.Injective (assignmentIndex P code).symm := (assignmentIndex P code).symm.injective

theorem sound (P : Presentation F) (M : Model F (Fin a)) (code : Program (Fin a) k)
    (world : Fin n) (root : Fin k) (request : BoundaryAssignment.RootClaim)
    (records : Signature.Exclusions code) (valid : Signature.ValidExclusions code records)
    (reason : Fin (2 ^ (Fintype.card (BoundaryAssignment.PendingWorld P) * code.impCount)) →
      BoundaryAssignment.CaseReason n)
    (checked : ∀ i, BoundaryAssignment.ValidCase P M code world root request records
      ((assignmentIndex P code).symm i) (reason i)) (C : Completion (P.exploration M)) :
    request.claim.Holds C.model ⟨C.embed world⟩ (code.formulas root) :=
  BoundaryAssignment.sound P M code world root request records (cases P code reason)
    ⟨valid, covers P code reason, checked⟩ C

end MinervaOrder.Intuitionistic.Finite.StorageNumbering

/-- info: 'MinervaOrder.Intuitionistic.Finite.StorageNumbering.covers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.StorageNumbering.covers
/-- info: 'MinervaOrder.Intuitionistic.Finite.StorageNumbering.distinct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.StorageNumbering.distinct
/-- info: 'MinervaOrder.Intuitionistic.Finite.StorageNumbering.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.StorageNumbering.sound

/-- info: 'MinervaOrder.Intuitionistic.Finite.StorageNumbering.implication_prefix' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.StorageNumbering.implication_prefix
/-- info: 'MinervaOrder.Intuitionistic.Finite.StorageNumbering.implication_suffix' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.StorageNumbering.implication_suffix

/-- info: 'MinervaOrder.Intuitionistic.Finite.StorageNumbering.pending_order' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.StorageNumbering.pending_order

/-- info: 'MinervaOrder.Intuitionistic.Finite.StorageNumbering.signature_atom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.StorageNumbering.signature_atom

/-- info: 'MinervaOrder.Intuitionistic.Finite.StorageNumbering.signature_implication' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.StorageNumbering.signature_implication

/-- info: 'MinervaOrder.Intuitionistic.Finite.StorageNumbering.assignment_coordinate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.StorageNumbering.assignment_coordinate

/-- info: 'MinervaOrder.Intuitionistic.Finite.DenseBits.bitand_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.DenseBits.bitand_iff

/-- info: 'MinervaOrder.Intuitionistic.Finite.StorageNumbering.signature_includes_iff_bitand' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.StorageNumbering.signature_includes_iff_bitand

/-- info: 'MinervaOrder.Intuitionistic.Finite.StorageNumbering.signature_witness_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.StorageNumbering.signature_witness_iff
