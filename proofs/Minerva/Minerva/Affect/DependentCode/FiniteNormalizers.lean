import Mathlib.Logic.Equiv.Fin.Basic

/-! Constructive finite-code normal forms, independent of native admission.

These are unbounded natural codes. No machine-width, allocation, resource
authority or generated-operation correspondence is asserted here.
-/

namespace Minerva.Affect.DependentCode.FiniteNormalizers

inductive Code where
  | fin (width : Nat)
  | sum (left right : Code)
  | product (left right : Code)
  deriving DecidableEq, Repr

def card : Code → Nat
  | .fin width => width
  | .sum left right => card left + card right
  | .product left right => card left * card right

def nodes : Code → Nat
  | .fin _ => 1
  | .sum left right | .product left right => 1 + nodes left + nodes right

/-- Structural depth includes the root. -/
def depth : Code → Nat
  | .fin _ => 1
  | .sum left right | .product left right => 1 + max (depth left) (depth right)

def El : Code → Type
  | .fin width => Fin width
  | .sum left right => El left ⊕ El right
  | .product left right => El left × El right

@[simp] theorem card_fin (width : Nat) : card (.fin width) = width := rfl
@[simp] theorem card_sum (left right : Code) :
    card (.sum left right) = card left + card right := rfl
@[simp] theorem card_product (left right : Code) :
    card (.product left right) = card left * card right := rfl

@[simp] theorem nodes_fin (width : Nat) : nodes (.fin width) = 1 := rfl
@[simp] theorem nodes_sum (left right : Code) :
    nodes (.sum left right) = 1 + nodes left + nodes right := rfl
@[simp] theorem nodes_product (left right : Code) :
    nodes (.product left right) = 1 + nodes left + nodes right := rfl

@[simp] theorem depth_fin (width : Nat) : depth (.fin width) = 1 := rfl
@[simp] theorem depth_sum (left right : Code) :
    depth (.sum left right) = 1 + max (depth left) (depth right) := rfl
@[simp] theorem depth_product (left right : Code) :
    depth (.product left right) = 1 + max (depth left) (depth right) := rfl

/-- Chosen structural equivalence with computable sum/product maps. -/
def equivalence : (code : Code) → El code ≃ Fin (card code)
  | .fin _ => Equiv.refl _
  | .sum left right =>
    (Equiv.sumCongr (equivalence left) (equivalence right)).trans finSumFinEquiv
  | .product left right =>
    (Equiv.prodCongr (equivalence left) (equivalence right)).trans finProdFinEquiv

def encode (code : Code) (value : El code) : Fin (card code) := equivalence code value

def decode (code : Code) (index : Fin (card code)) : El code :=
  (equivalence code).symm index

@[simp] theorem decode_encode (code : Code) (value : El code) :
    decode code (encode code value) = value :=
  (equivalence code).symm_apply_apply value

@[simp] theorem encode_decode (code : Code) (index : Fin (card code)) :
    encode code (decode code index) = index :=
  (equivalence code).apply_symm_apply index

@[simp] theorem encode_fin (width : Nat) (value : Fin width) :
    encode (.fin width) value = value := rfl

@[simp] theorem decode_fin (width : Nat) (index : Fin width) :
    decode (.fin width) index = index := rfl

theorem encode_sum_left_val (left right : Code) (value : El left) :
    (encode (.sum left right) (Sum.inl value)).val = (encode left value).val := rfl

theorem encode_sum_right_val (left right : Code) (value : El right) :
    (encode (.sum left right) (Sum.inr value)).val = card left + (encode right value).val := rfl

/-- The right factor is the radix: rank(i,j) = i * card(right) + j. -/
theorem encode_product_val (left right : Code) (first : El left) (second : El right) :
    (encode (.product left right) (first, second)).val =
      (encode left first).val * card right + (encode right second).val := by
  change (encode right second).val + card right * (encode left first).val = _
  ac_rfl

/-- Change representation through the same chosen finite ordinal. -/
def change {source target : Code} (same : card source = card target)
    (value : El source) : El target :=
  decode target (Fin.cast same (encode source value))

theorem change_proof_irrel {source target : Code}
    (first second : card source = card target) (value : El source) :
    change first value = change second value := rfl

@[simp] theorem change_id (code : Code) (value : El code) :
    change (rfl : card code = card code) value = value :=
  decode_encode code value

theorem change_comp {first middle last : Code}
    (left : card first = card middle) (right : card middle = card last)
    (value : El first) :
    change right (change left value) = change (left.trans right) value := by
  simp only [change, encode_decode]
  congr 1

@[simp] theorem change_symm {source target : Code}
    (same : card source = card target) (value : El source) :
    change same.symm (change same value) = value := by
  rw [change_comp]
  exact change_id source value

theorem empty_of_card_zero (code : Code) (zero : card code = 0) : IsEmpty (El code) :=
  ⟨fun value => Fin.elim0 (Fin.cast zero (encode code value))⟩

theorem fin_zero_empty : IsEmpty (El (.fin 0)) :=
  empty_of_card_zero (.fin 0) rfl

theorem product_zero_left_empty (code : Code) : IsEmpty (El (.product (.fin 0) code)) :=
  ⟨fun value => Fin.elim0 value.1⟩

theorem product_zero_right_empty (code : Code) : IsEmpty (El (.product code (.fin 0))) :=
  ⟨fun value => Fin.elim0 value.2⟩

end Minerva.Affect.DependentCode.FiniteNormalizers

/-- info: 'Minerva.Affect.DependentCode.FiniteNormalizers.Code' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.FiniteNormalizers.Code

/-- info: 'Minerva.Affect.DependentCode.FiniteNormalizers.card' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.FiniteNormalizers.card

/-- info: 'Minerva.Affect.DependentCode.FiniteNormalizers.nodes' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.FiniteNormalizers.nodes

/-- info: 'Minerva.Affect.DependentCode.FiniteNormalizers.depth' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.FiniteNormalizers.depth

/-- info: 'Minerva.Affect.DependentCode.FiniteNormalizers.El' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.FiniteNormalizers.El

/-- info: 'Minerva.Affect.DependentCode.FiniteNormalizers.card_fin' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.FiniteNormalizers.card_fin

/-- info: 'Minerva.Affect.DependentCode.FiniteNormalizers.card_sum' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.FiniteNormalizers.card_sum

/-- info: 'Minerva.Affect.DependentCode.FiniteNormalizers.card_product' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.FiniteNormalizers.card_product

/-- info: 'Minerva.Affect.DependentCode.FiniteNormalizers.nodes_fin' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.FiniteNormalizers.nodes_fin

/-- info: 'Minerva.Affect.DependentCode.FiniteNormalizers.nodes_sum' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.FiniteNormalizers.nodes_sum

/-- info: 'Minerva.Affect.DependentCode.FiniteNormalizers.nodes_product' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.FiniteNormalizers.nodes_product

/-- info: 'Minerva.Affect.DependentCode.FiniteNormalizers.depth_fin' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.FiniteNormalizers.depth_fin

/-- info: 'Minerva.Affect.DependentCode.FiniteNormalizers.depth_sum' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.FiniteNormalizers.depth_sum

/-- info: 'Minerva.Affect.DependentCode.FiniteNormalizers.depth_product' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.FiniteNormalizers.depth_product

/-- info: 'Minerva.Affect.DependentCode.FiniteNormalizers.equivalence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.FiniteNormalizers.equivalence

/-- info: 'Minerva.Affect.DependentCode.FiniteNormalizers.encode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.FiniteNormalizers.encode

/-- info: 'Minerva.Affect.DependentCode.FiniteNormalizers.decode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.FiniteNormalizers.decode

/-- info: 'Minerva.Affect.DependentCode.FiniteNormalizers.decode_encode' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.FiniteNormalizers.decode_encode

/-- info: 'Minerva.Affect.DependentCode.FiniteNormalizers.encode_decode' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.FiniteNormalizers.encode_decode

/-- info: 'Minerva.Affect.DependentCode.FiniteNormalizers.encode_fin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.FiniteNormalizers.encode_fin

/-- info: 'Minerva.Affect.DependentCode.FiniteNormalizers.decode_fin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.FiniteNormalizers.decode_fin

/-- info: 'Minerva.Affect.DependentCode.FiniteNormalizers.encode_sum_left_val' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.FiniteNormalizers.encode_sum_left_val

/-- info: 'Minerva.Affect.DependentCode.FiniteNormalizers.encode_sum_right_val' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.FiniteNormalizers.encode_sum_right_val

/-- info: 'Minerva.Affect.DependentCode.FiniteNormalizers.encode_product_val' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.FiniteNormalizers.encode_product_val

/-- info: 'Minerva.Affect.DependentCode.FiniteNormalizers.change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.FiniteNormalizers.change

/-- info: 'Minerva.Affect.DependentCode.FiniteNormalizers.change_proof_irrel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.FiniteNormalizers.change_proof_irrel

/-- info: 'Minerva.Affect.DependentCode.FiniteNormalizers.change_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.FiniteNormalizers.change_id

/-- info: 'Minerva.Affect.DependentCode.FiniteNormalizers.change_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.FiniteNormalizers.change_comp

/-- info: 'Minerva.Affect.DependentCode.FiniteNormalizers.change_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.FiniteNormalizers.change_symm

/-- info: 'Minerva.Affect.DependentCode.FiniteNormalizers.empty_of_card_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.FiniteNormalizers.empty_of_card_zero

/-- info: 'Minerva.Affect.DependentCode.FiniteNormalizers.fin_zero_empty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.FiniteNormalizers.fin_zero_empty

/-- info: 'Minerva.Affect.DependentCode.FiniteNormalizers.product_zero_left_empty' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.FiniteNormalizers.product_zero_left_empty

/-- info: 'Minerva.Affect.DependentCode.FiniteNormalizers.product_zero_right_empty' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.FiniteNormalizers.product_zero_right_empty
