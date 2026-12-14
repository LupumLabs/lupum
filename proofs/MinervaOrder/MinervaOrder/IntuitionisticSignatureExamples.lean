import MinervaOrder.IntuitionisticSignatureExclusions
import MinervaOrder.IntuitionisticPaletteExamples

namespace MinervaOrder.Intuitionistic.Finite.SignatureExamples

open Signature

theorem shared_cardinality :
    Fintype.card (Signature 3 PaletteExamples.shared) = 32 := by
  rw [cardinal]
  rfl

theorem shared_roundtrip (w : Fin 2) (i : Fin 8) :
    PaletteExamples.shared.decode (fun atom => PaletteExamples.future.atomValues atom w)
        (PaletteExamples.shared.encode (fun i => PaletteExamples.future.nodeValues i w)) i =
      PaletteExamples.future.nodeValues i w :=
  PaletteExamples.shared.decode_encode _ _
    ((PaletteExamples.shared.local_iff_pointwise _ _).mp PaletteExamples.future_supported.1 w) i

def repeated : Program (Fin 2) 4 := .snoc PaletteExamples.implication (.imp 0 1)

theorem explicit_occurrences : repeated.impCount = 2 ∧
    Fintype.card (Signature 2 repeated) = 16 := by
  rw [cardinal]
  exact ⟨rfl, rfl⟩

def repeatedKey (earlier later : Bool) : Signature 2 repeated :=
  ⟨fun _ => false, fun i => match i with
    | .inl _ => earlier
    | .inr _ => later⟩

theorem independent_occurrence_bits (earlier later : Bool) :
    values repeated (repeatedKey earlier later) 2 = earlier ∧
      values repeated (repeatedKey earlier later) 3 = later := ⟨rfl, rfl⟩

theorem repeated_inclusion_iff (leftEarlier leftLater rightEarlier rightLater : Bool) :
    Includes repeated (repeatedKey leftEarlier leftLater) (repeatedKey rightEarlier rightLater) ↔
      (leftEarlier = true → rightEarlier = true) ∧ (leftLater = true → rightLater = true) := by
  rw [includes_iff_coordinates]
  simp [repeatedKey, repeated, PaletteExamples.implication, Program.Implications, Instruction.Implications]

theorem repeated_local_iff (earlier later : Bool) :
    Local repeated ⟨fun atom => decide (atom = 0), fun i => match i with
      | .inl _ => earlier
      | .inr _ => later⟩ ↔ earlier = false ∧ later = false := by
  cases earlier <;> cases later <;> decide

def atomOnly (present : Bool) : Signature 1 (.nil : Program (Fin 1) 0) :=
  ⟨fun _ => present, Empty.elim⟩

theorem unused_atom_distinguishes :
    values .nil (atomOnly true) = values .nil (atomOnly false) ∧
      atomOnly true ≠ atomOnly false ∧ ¬Includes .nil (atomOnly true) (atomOnly false) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro equal
    have := congrArg (fun key => key.1 0) equal
    exact Bool.noConfusion this
  · intro included
    exact Bool.noConfusion (included.1 0 rfl)

theorem unused_atom_inclusion_iff (source target : Bool) :
    Includes .nil (atomOnly source) (atomOnly target) ↔ (source = true → target = true) := by
  rw [includes_iff_coordinates]
  simp [atomOnly, Program.Implications]

theorem unused_atom_is_local (present : Bool) : Local .nil (atomOnly present) := trivial

theorem empty_vocabulary :
    Fintype.card (Signature 0 (.nil : Program (Fin 0) 0)) = 1 := by
  rw [cardinal]
  rfl

def reflexive : Program (Fin 0) 2 := .snoc (.snoc .nil .top) (.imp 0 0)

def reflexiveReason : reflexive.Implications := .inr ()

def impossible : LocalType reflexive :=
  ⟨⟨Fin.elim0, fun _ => false⟩, by decide⟩

theorem impossible_has_no_witness (target : LocalType reflexive) :
    ¬Witness reflexive impossible.val reflexiveReason target.val := by
  intro witness
  exact Bool.false_ne_true (witness.2.2.symm.trans witness.2.1)

def emptyRecords : Exclusions reflexive := fun _ => none

theorem unexcluded_is_not_support : ValidExclusions reflexive emptyRecords ∧
    emptyRecords impossible = none ∧
      ∀ members, Supported reflexive members → impossible ∉ members := by
  refine ⟨fun _ => trivial, rfl, ?_⟩
  intro members supported present
  obtain ⟨target, _, witness⟩ := supported impossible present reflexiveReason rfl
  exact impossible_has_no_witness target witness

def baseRecords : Exclusions reflexive := fun source =>
  if source.val.2 reflexiveReason then none else some ⟨reflexiveReason, 1⟩

theorem base_exclusion_valid : ValidExclusions reflexive baseRecords := by
  intro source
  cases missing : source.val.2 reflexiveReason with
  | true => simp [baseRecords, missing]
  | false =>
    simp only [baseRecords, missing, Bool.false_eq_true, ↓reduceIte]
    refine ⟨trivial, ?_⟩
    intro target witness
    exact False.elim (Bool.false_ne_true (witness.2.2.symm.trans witness.2.1))

def implicationReason : PaletteExamples.implication.Implications := .inr ()

def implicationKey (p q bit : Bool) (lawful : bit = true → p = true → q = true) :
    LocalType PaletteExamples.implication :=
  ⟨⟨fun atom => if atom = 0 then p else q, fun _ => bit⟩, by
    cases p <;> cases q <;> cases bit <;>
      first | decide | exact False.elim (Bool.noConfusion (lawful rfl rfl))⟩

def waiting := implicationKey false false false (by decide)
def selfWitness := implicationKey true false false (by decide)

theorem witness_does_not_establish_local :
    let target : Signature 2 PaletteExamples.implication :=
      ⟨fun atom => decide (atom = 0), fun _ => true⟩
    Witness PaletteExamples.implication waiting.val implicationReason target ∧
      ¬Local PaletteExamples.implication target := by decide

theorem witness_does_not_require_false_source_bit :
    let key : Signature 2 PaletteExamples.implication :=
      ⟨fun atom => decide (atom = 0), fun _ => true⟩
    key.2 implicationReason = true ∧ Witness PaletteExamples.implication key implicationReason key := by decide

def omittedRecords : Exclusions PaletteExamples.implication := fun source =>
  if source.val.1 0 then none else some ⟨implicationReason, 1⟩

theorem omitted_witness_rejected : ¬ValidExclusions PaletteExamples.implication omittedRecords := by
  intro valid
  have witness : Witness PaletteExamples.implication waiting.val implicationReason selfWitness.val := by
    simp [Witness, Includes, values, waiting, selfWitness, implicationKey, PaletteExamples.implication,
      implicationReason, Program.implicationAt, Instruction.implicationAt, Program.decode,
      Instruction.localValue]
    decide
  have dependency := (valid waiting).2 selfWitness witness
  simp [omittedRecords, selfWitness, implicationKey] at dependency

def cyclicRecords : Exclusions PaletteExamples.implication := fun _ => some ⟨implicationReason, 1⟩

theorem self_dependency_rejected : ¬ValidExclusions PaletteExamples.implication cyclicRecords := by
  intro valid
  have witness : Witness PaletteExamples.implication selfWitness.val implicationReason selfWitness.val :=
    ⟨⟨fun _ => id, fun _ => id⟩, rfl, rfl⟩
  have dependency := (valid selfWitness).2 selfWitness witness
  exact Nat.lt_irrefl 1 dependency

theorem true_reason_rejected : ¬ValidExclusions PaletteExamples.implication cyclicRecords := by
  intro valid
  have falseBit := (valid (implicationKey false false true (by decide))).1
  exact Bool.noConfusion falseBit

def nested : Program (Fin 2) 4 :=
  .snoc (.snoc (.snoc (.snoc .nil (.atom 0)) (.atom 1)) (.imp 1 0)) (.imp 0 2)

def inner : nested.Implications := .inl (.inr ())
def outer : nested.Implications := .inr ()

def nestedRecords : Exclusions nested := fun source =>
  if source.val.1 0 && !source.val.2 inner then some ⟨inner, 1⟩
  else if !source.val.2 outer then some ⟨outer, 2⟩
  else none

theorem two_rank_exclusion_valid : ValidExclusions nested nestedRecords := by
  intro source
  by_cases first : (source.val.1 0 && !source.val.2 inner) = true
  · have bits : source.val.1 0 = true ∧ source.val.2 inner = false := by simpa using first
    simp only [nestedRecords, first, ↓reduceIte]
    refine ⟨bits.2, ?_⟩
    intro target witness
    have present := witness.1.1 0 bits.1
    have absent : target.val.1 0 = false := witness.2.2
    exact False.elim (Bool.false_ne_true (absent.symm.trans present))
  · by_cases second : (!source.val.2 outer) = true
    · simp only [nestedRecords, first, second, ↓reduceIte]
      refine ⟨by simpa using second, ?_⟩
      intro target witness
      have present : target.val.1 0 = true := witness.2.1
      have absent : target.val.2 inner = false := witness.2.2
      simp [present, absent]
    · simp [nestedRecords, first, second]

def nestedWaiting : LocalType nested := ⟨⟨fun _ => false, fun _ => false⟩, by decide⟩
def nestedTarget : LocalType nested := ⟨⟨fun atom => atom == 0, fun _ => false⟩, by decide⟩

theorem strict_rank_dependency :
    nestedRecords nestedWaiting = some ⟨outer, 2⟩ ∧
      nestedRecords nestedTarget = some ⟨inner, 1⟩ ∧
        Witness nested nestedWaiting.val outer nestedTarget.val := by
  refine ⟨rfl, rfl, ?_⟩
  unfold Witness Includes
  decide

def flattenedRecords : Exclusions nested := fun source =>
  (nestedRecords source).map fun entry => {entry with rank := 1}

theorem equal_rank_dependency_rejected : ¬ValidExclusions nested flattenedRecords := by
  intro valid
  have dependency := (valid nestedWaiting).2 nestedTarget strict_rank_dependency.2.2
  exact Nat.lt_irrefl 1 dependency

def infiniteModel : Intuitionistic.Model ℕ (Fin 2) where
  valuation atom := ⟨{w | atom = 0 ∧ 1 ≤ OrderDual.ofDual w}, by
    intro x y extension present
    exact ⟨present.1, le_trans present.2 extension⟩⟩

theorem infinite_strict_future :
    ∃ v : ℕ, 0 < v ∧ Witness PaletteExamples.implication
      (actual PaletteExamples.implication infiniteModel 0) implicationReason
      (actual PaletteExamples.implication infiniteModel v) := by
  have missing : (actual PaletteExamples.implication infiniteModel 0).2 implicationReason = false := by
    apply Bool.eq_false_iff.mpr
    intro present
    have forced := (actual_values_iff PaletteExamples.implication infiniteModel 0 2).mp
      ((implication_value PaletteExamples.implication _ implicationReason).trans present)
    change infiniteModel.Forces 0 (.imp (.atom 0) (.atom 1)) at forced
    have impossible := forced 1 (by decide) ⟨rfl, by decide⟩
    exact (by decide : (1 : Fin 2) ≠ 0) impossible.1
  obtain ⟨v, _, witness⟩ := actual_witness PaletteExamples.implication infiniteModel 0 implicationReason missing
  have antecedent : infiniteModel.Forces v (.atom 0) :=
    (actual_values_iff PaletteExamples.implication infiniteModel v 0).mp witness.2.1
  exact ⟨v, antecedent.2, witness⟩

theorem infinite_profiles_are_finite :
    ∃ n ≤ 8, ∃ keys : Fin n → LocalType PaletteExamples.implication,
      Function.Injective keys ∧ Set.range keys = actualProfiles PaletteExamples.implication infiniteModel ∧
        (palette PaletteExamples.implication keys).Supported PaletteExamples.implication :=
  actual_finite_palette PaletteExamples.implication infiniteModel

theorem infinite_profiles_survive (records : Exclusions PaletteExamples.implication)
    (valid : ValidExclusions PaletteExamples.implication records) (w : ℕ) :
    records (actualType PaletteExamples.implication infiniteModel w) = none :=
  no_actual_excluded PaletteExamples.implication infiniteModel records valid w

end MinervaOrder.Intuitionistic.Finite.SignatureExamples

/-- info: 'MinervaOrder.Intuitionistic.Finite.SignatureExamples.shared_cardinality' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.SignatureExamples.shared_cardinality

/-- info: 'MinervaOrder.Intuitionistic.Finite.SignatureExamples.shared_roundtrip' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.SignatureExamples.shared_roundtrip

/-- info: 'MinervaOrder.Intuitionistic.Finite.SignatureExamples.explicit_occurrences' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.SignatureExamples.explicit_occurrences

/-- info: 'MinervaOrder.Intuitionistic.Finite.SignatureExamples.independent_occurrence_bits' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.SignatureExamples.independent_occurrence_bits

/-- info: 'MinervaOrder.Intuitionistic.Finite.SignatureExamples.unused_atom_distinguishes' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.SignatureExamples.unused_atom_distinguishes

/-- info: 'MinervaOrder.Intuitionistic.Finite.SignatureExamples.empty_vocabulary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.SignatureExamples.empty_vocabulary

/-- info: 'MinervaOrder.Intuitionistic.Finite.SignatureExamples.impossible_has_no_witness' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.SignatureExamples.impossible_has_no_witness

/-- info: 'MinervaOrder.Intuitionistic.Finite.SignatureExamples.unexcluded_is_not_support' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.SignatureExamples.unexcluded_is_not_support

/-- info: 'MinervaOrder.Intuitionistic.Finite.SignatureExamples.base_exclusion_valid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.SignatureExamples.base_exclusion_valid

/-- info: 'MinervaOrder.Intuitionistic.Finite.SignatureExamples.omitted_witness_rejected' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.SignatureExamples.omitted_witness_rejected

/-- info: 'MinervaOrder.Intuitionistic.Finite.SignatureExamples.self_dependency_rejected' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.SignatureExamples.self_dependency_rejected

/-- info: 'MinervaOrder.Intuitionistic.Finite.SignatureExamples.true_reason_rejected' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.SignatureExamples.true_reason_rejected

/-- info: 'MinervaOrder.Intuitionistic.Finite.SignatureExamples.two_rank_exclusion_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.SignatureExamples.two_rank_exclusion_valid

/-- info: 'MinervaOrder.Intuitionistic.Finite.SignatureExamples.strict_rank_dependency' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.SignatureExamples.strict_rank_dependency

/-- info: 'MinervaOrder.Intuitionistic.Finite.SignatureExamples.equal_rank_dependency_rejected' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.SignatureExamples.equal_rank_dependency_rejected

/-- info: 'MinervaOrder.Intuitionistic.Finite.SignatureExamples.infinite_strict_future' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.SignatureExamples.infinite_strict_future

/-- info: 'MinervaOrder.Intuitionistic.Finite.SignatureExamples.infinite_profiles_are_finite' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.SignatureExamples.infinite_profiles_are_finite

/-- info: 'MinervaOrder.Intuitionistic.Finite.SignatureExamples.infinite_profiles_survive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.SignatureExamples.infinite_profiles_survive

/-- info: 'MinervaOrder.Intuitionistic.Finite.SignatureExamples.repeated_inclusion_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.SignatureExamples.repeated_inclusion_iff

/-- info: 'MinervaOrder.Intuitionistic.Finite.SignatureExamples.unused_atom_inclusion_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.SignatureExamples.unused_atom_inclusion_iff

/-- info: 'MinervaOrder.Intuitionistic.Finite.SignatureExamples.repeated_local_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.SignatureExamples.repeated_local_iff

/-- info: 'MinervaOrder.Intuitionistic.Finite.SignatureExamples.unused_atom_is_local' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.SignatureExamples.unused_atom_is_local

/-- info: 'MinervaOrder.Intuitionistic.Finite.SignatureExamples.witness_does_not_establish_local' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.SignatureExamples.witness_does_not_establish_local

/-- info: 'MinervaOrder.Intuitionistic.Finite.SignatureExamples.witness_does_not_require_false_source_bit' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.SignatureExamples.witness_does_not_require_false_source_bit
