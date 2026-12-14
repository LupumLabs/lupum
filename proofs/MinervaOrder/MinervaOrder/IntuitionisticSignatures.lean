import MinervaOrder.IntuitionisticPalette
import Mathlib.Data.Fintype.BigOperators

/-! Independent implication bits retain the original shared program positions. -/

namespace MinervaOrder.Intuitionistic.Finite

universe u

variable {Atom : Type u} {k : ℕ}

structure ImplicationAt (k : ℕ) where
  position : Fin k
  antecedent : Fin k
  consequent : Fin k

def ImplicationAt.castSucc (i : ImplicationAt k) : ImplicationAt (k + 1) :=
  ⟨i.position.castSucc, i.antecedent.castSucc, i.consequent.castSucc⟩

namespace Instruction

def Implications : Instruction Atom k → Type
  | .imp _ _ => Unit
  | _ => Empty

instance implicationsFintype (node : Instruction Atom k) : Fintype node.Implications := by
  cases node <;> dsimp [Implications] <;> infer_instance

instance implicationsDecidableEq (node : Instruction Atom k) : DecidableEq node.Implications := by
  cases node <;> dsimp [Implications] <;> infer_instance

def impCount : Instruction Atom k → ℕ
  | .imp _ _ => 1
  | _ => 0

theorem card_implications (node : Instruction Atom k) :
    Fintype.card node.Implications = node.impCount := by
  cases node <;> simp [Implications, impCount]

def implicationAt : (node : Instruction Atom k) → node.Implications → ImplicationAt (k + 1)
  | .imp a b, _ => ⟨Fin.last k, a.castSucc, b.castSucc⟩
  | .atom _, i | .bot, i | .top, i | .and _ _, i | .or _ _, i => nomatch i

def localValue (atoms : Atom → Bool) (prior : Fin k → Bool) :
    (node : Instruction Atom k) → (node.Implications → Bool) → Bool
  | .atom a, _ => atoms a
  | .bot, _ => false
  | .top, _ => true
  | .and a b, _ => prior a && prior b
  | .or a b, _ => prior a || prior b
  | .imp _ _, bits => bits ()

end Instruction

namespace Program

theorem local_iff_pointwise {W : Type*} (code : Program Atom k)
    (atoms : Atom → W → Bool) (rows : Fin k → W → Bool) :
    code.Local atoms rows ↔
      ∀ w, code.Local (fun a (_ : Unit) => atoms a w) (fun i (_ : Unit) => rows i w) := by
  induction code with
  | nil => simp [Local]
  | snoc prior node ih =>
    simp only [Local, ih]
    cases node <;> simp [Instruction.Local, forall_and]

def Implications : {k : ℕ} → Program Atom k → Type
  | _, .nil => Empty
  | _, .snoc prior node => prior.Implications ⊕ node.Implications

instance implicationsFintype : {k : ℕ} → (code : Program Atom k) → Fintype code.Implications
  | _, .nil => inferInstanceAs (Fintype Empty)
  | _, .snoc prior node =>
    letI := implicationsFintype prior
    inferInstanceAs (Fintype (prior.Implications ⊕ node.Implications))

instance implicationsDecidableEq : {k : ℕ} → (code : Program Atom k) → DecidableEq code.Implications
  | _, .nil => inferInstanceAs (DecidableEq Empty)
  | _, .snoc prior node =>
    letI := implicationsDecidableEq prior
    inferInstanceAs (DecidableEq (prior.Implications ⊕ node.Implications))

def impCount : {k : ℕ} → Program Atom k → ℕ
  | _, .nil => 0
  | _, .snoc prior node => prior.impCount + node.impCount

theorem card_implications (code : Program Atom k) :
    Fintype.card code.Implications = code.impCount := by
  induction code with
  | nil => simp [Implications, impCount]
  | snoc prior node ih =>
    change Fintype.card (prior.Implications ⊕ node.Implications) = prior.impCount + node.impCount
    rw [Fintype.card_sum, ih, Instruction.card_implications]

def implicationAt : {k : ℕ} → (code : Program Atom k) → code.Implications → ImplicationAt k
  | _, .nil, i => nomatch i
  | _, .snoc prior node, i =>
    match i with
    | Sum.inl i => (prior.implicationAt i).castSucc
    | Sum.inr i => node.implicationAt i

theorem implication_position_injective (code : Program Atom k) :
    Function.Injective (fun i => (code.implicationAt i).position) := by
  induction code with
  | nil => exact fun i => nomatch i
  | snoc prior node ih =>
    intro left right same
    cases left with
    | inl left =>
      cases right with
      | inl right => exact congrArg Sum.inl (ih (Fin.castSucc_inj.mp same))
      | inr right =>
        cases node with
        | imp a b => exact False.elim (Fin.castSucc_ne_last _ same)
        | _ => exact nomatch right
    | inr left =>
      cases node with
      | imp a b =>
        cases right with
        | inl right => exact False.elim (Fin.castSucc_ne_last _ same.symm)
        | inr right => cases left; cases right; rfl
      | _ => exact nomatch left

theorem witnesses_iff {W : Type*} (code : Program Atom k) (reach : W → W → Prop)
    (rows : Fin k → W → Bool) :
    code.Witnesses reach rows ↔ ∀ i : code.Implications, ∀ w,
      rows (code.implicationAt i).position w = false →
        ∃ v, reach w v ∧ rows (code.implicationAt i).antecedent v = true ∧
          rows (code.implicationAt i).consequent v = false := by
  induction code with
  | nil => simp [Witnesses, Implications]
  | snoc prior node ih =>
    simp only [Witnesses, ih, Implications, Sum.forall, implicationAt, ImplicationAt.castSucc]
    cases node <;> simp [Instruction.Witnesses, Instruction.Implications, Instruction.implicationAt]

theorem implication_formula (code : Program Atom k) (i : code.Implications) :
    code.formulas (code.implicationAt i).position =
      .imp (code.formulas (code.implicationAt i).antecedent)
        (code.formulas (code.implicationAt i).consequent) := by
  induction code with
  | nil => exact nomatch i
  | snoc prior node ih =>
    cases i with
    | inl i =>
      simpa only [implicationAt, ImplicationAt.castSucc, formulas, Fin.lastCases_castSucc] using ih i
    | inr i =>
      cases node with
      | imp a b => simp [implicationAt, Instruction.implicationAt, formulas, Instruction.formula]
      | _ => exact nomatch i

def decode (atoms : Atom → Bool) :
    {k : ℕ} → (code : Program Atom k) → (code.Implications → Bool) → Fin k → Bool
  | _, .nil, _ => Fin.elim0
  | _, .snoc prior node, bits =>
      let earlier := prior.decode atoms (fun i => bits (.inl i))
      Fin.lastCases (node.localValue atoms earlier (fun i => bits (.inr i))) earlier

theorem decode_mono (code : Program Atom k) (leftAtoms rightAtoms : Atom → Bool)
    (leftBits rightBits : code.Implications → Bool)
    (atoms : ∀ atom, leftAtoms atom = true → rightAtoms atom = true)
    (bits : ∀ i, leftBits i = true → rightBits i = true) :
    ∀ i, code.decode leftAtoms leftBits i = true → code.decode rightAtoms rightBits i = true := by
  induction code with
  | nil => intro i; exact nomatch i
  | snoc prior node ih =>
    have earlier := ih (fun i => leftBits (.inl i)) (fun i => rightBits (.inl i))
      (fun i => bits (.inl i))
    intro i
    induction i using Fin.lastCases with
    | cast i => simpa only [decode, Fin.lastCases_castSucc] using earlier i
    | last =>
      cases node <;> simp only [decode, Fin.lastCases_last, Instruction.localValue]
      · exact atoms _
      · exact id
      · exact id
      · intro present
        exact Bool.and_eq_true_iff.mpr ⟨earlier _ (Bool.and_eq_true_iff.mp present).1,
          earlier _ (Bool.and_eq_true_iff.mp present).2⟩
      · intro present
        rcases Bool.or_eq_true_iff.mp present with left | right
        · exact Bool.or_eq_true_iff.mpr (Or.inl (earlier _ left))
        · exact Bool.or_eq_true_iff.mpr (Or.inr (earlier _ right))
      · exact bits (.inr ())

theorem decode_local_iff (code : Program Atom k) (atoms : Atom → Bool)
    (bits : code.Implications → Bool) :
    code.Local (fun atom (_ : Unit) => atoms atom) (fun i (_ : Unit) => code.decode atoms bits i) ↔
      ∀ i : code.Implications, bits i = true →
        code.decode atoms bits (code.implicationAt i).antecedent = true →
        code.decode atoms bits (code.implicationAt i).consequent = true := by
  induction code with
  | nil => simp [Local, Implications]
  | snoc prior node ih =>
    simp only [Local, decode, Fin.lastCases_castSucc, Fin.lastCases_last,
      Implications, Sum.forall, implicationAt, ImplicationAt.castSucc]
    rw [ih]
    cases node <;> simp [Instruction.Local, Instruction.Implications, Instruction.localValue,
      Instruction.implicationAt, Fin.lastCases_castSucc]
    intro _
    exact ⟨fun law point => by cases point; exact law, fun law => law ()⟩

def encode (code : Program Atom k) (values : Fin k → Bool) (i : code.Implications) : Bool :=
  values (code.implicationAt i).position

theorem encode_decode (code : Program Atom k) (atoms : Atom → Bool) (bits : code.Implications → Bool) :
    code.encode (code.decode atoms bits) = bits := by
  funext i
  induction code with
  | nil => exact nomatch i
  | snoc prior node ih =>
    cases i with
    | inl i =>
      simpa only [encode, decode, implicationAt, ImplicationAt.castSucc, Fin.lastCases_castSucc] using
        ih (fun i => bits (.inl i)) i
    | inr i =>
      cases node with
      | imp a b =>
        cases i
        simp only [encode, decode, implicationAt, Instruction.implicationAt,
          Fin.lastCases_last, Instruction.localValue]
      | _ => exact nomatch i

theorem decode_encode (code : Program Atom k) (atoms : Atom → Bool) (values : Fin k → Bool)
    (localRules : code.Local (fun a (_ : Unit) => atoms a) (fun i (_ : Unit) => values i)) :
    ∀ i, code.decode atoms (code.encode values) i = values i := by
  induction code with
  | nil => exact fun i => Fin.elim0 i
  | snoc prior node ih =>
    have earlier : ∀ i, prior.decode atoms
        (fun j => values (prior.implicationAt j).position.castSucc) i = values i.castSucc :=
      ih (fun i => values i.castSucc) localRules.1
    intro i
    induction i using Fin.lastCases with
    | cast i =>
      simpa only [decode, encode, implicationAt, ImplicationAt.castSucc, Fin.lastCases_castSucc] using earlier i
    | last =>
      cases node with
      | atom a | bot | top =>
        simpa only [decode, Fin.lastCases_last, Instruction.localValue] using (localRules.2 ()).symm
      | and a b | or a b =>
        simpa only [decode, encode, implicationAt, ImplicationAt.castSucc, Instruction.localValue,
          Fin.lastCases_castSucc, Fin.lastCases_last, earlier] using (localRules.2 ()).symm
      | imp a b =>
        simp only [decode, Fin.lastCases_last, Instruction.localValue, encode,
          implicationAt, Instruction.implicationAt]

instance unitLocalDecidable : {k : ℕ} → (code : Program Atom k) → (atoms : Atom → Bool) →
    (values : Fin k → Bool) →
      Decidable (code.Local (fun a (_ : Unit) => atoms a) (fun i (_ : Unit) => values i))
  | _, .nil, _, _ => isTrue trivial
  | _, .snoc prior node, atoms, values => by
    letI := unitLocalDecidable prior atoms (fun i => values i.castSucc)
    cases node <;> dsimp [Local, Instruction.Local] <;> infer_instance

noncomputable def atomTruth {W : Type*} [Preorder W]
    (M : Intuitionistic.Model W Atom) (w : W) (a : Atom) : Bool := by
  classical
  exact decide (M.Forces w (.atom a))

noncomputable def truthRows {W : Type*} [Preorder W]
    (M : Intuitionistic.Model W Atom) (code : Program Atom k) (w : W) (i : Fin k) : Bool := by
  classical
  exact decide (M.Forces w (code.formulas i))

theorem truth_local {W : Type*} [Preorder W] (M : Intuitionistic.Model W Atom)
    (code : Program Atom k) (w : W) :
    code.Local (fun a (_ : Unit) => atomTruth M w a) (fun i (_ : Unit) => truthRows M code w i) := by
  classical
  induction code with
  | nil => trivial
  | snoc prior node ih =>
    simp only [Local, truthRows, formulas, Fin.lastCases_castSucc, Fin.lastCases_last]
    refine ⟨ih, ?_⟩
    cases node with
    | atom a => intro _; rfl
    | bot | top | and a b | or a b =>
      simp [Instruction.Local, Instruction.formula, Formula.top, Intuitionistic.Model.Forces]
    | imp a b =>
      intro _ truth antecedent
      have implication := of_decide_eq_true truth
      have antecedent := of_decide_eq_true antecedent
      simpa using implication w le_rfl antecedent

end Program

abbrev Signature (a : ℕ) (code : Program (Fin a) k) :=
  (Fin a → Bool) × (code.Implications → Bool)

namespace Signature

variable {a : ℕ} (code : Program (Fin a) k)

theorem cardinal : Fintype.card (Signature a code) = 2 ^ (a + code.impCount) := by
  simp [Signature, Fintype.card_prod, Program.card_implications, pow_add]

def values (key : Signature a code) : Fin k → Bool := code.decode key.1 key.2

def Local (key : Signature a code) : Prop :=
  code.Local (fun a (_ : Unit) => key.1 a) (fun i (_ : Unit) => values code key i)

theorem local_iff_implications (key : Signature a code) :
    Local code key ↔ ∀ i : code.Implications, key.2 i = true →
      values code key (code.implicationAt i).antecedent = true →
      values code key (code.implicationAt i).consequent = true :=
  code.decode_local_iff key.1 key.2

instance localDecidable (key : Signature a code) : Decidable (Local code key) :=
  Program.unitLocalDecidable code key.1 (values code key)

abbrev LocalType := {key : Signature a code // Local code key}

theorem local_card_bound : Fintype.card (LocalType code) ≤ 2 ^ (a + code.impCount) := by
  rw [← cardinal code]
  exact Fintype.card_le_of_injective Subtype.val Subtype.val_injective

theorem implication_value (key : Signature a code) (i : code.Implications) :
    values code key (code.implicationAt i).position = key.2 i :=
  congrFun (code.encode_decode key.1 key.2) i

theorem decoded_injective {left right : Signature a code} (atoms : left.1 = right.1)
    (rows : values code left = values code right) : left = right := by
  apply Prod.ext atoms
  rw [← code.encode_decode left.1 left.2, ← code.encode_decode right.1 right.2]
  exact congrArg code.encode rows

noncomputable def actual {W : Type*} [Preorder W] (M : Intuitionistic.Model W (Fin a))
    (w : W) : Signature a code :=
  ⟨Program.atomTruth M w, code.encode (Program.truthRows M code w)⟩

theorem actual_values {W : Type*} [Preorder W] (M : Intuitionistic.Model W (Fin a))
    (w : W) (i : Fin k) : values code (actual code M w) i = Program.truthRows M code w i :=
  code.decode_encode _ _ (code.truth_local M w) i

theorem actual_values_iff {W : Type*} [Preorder W] (M : Intuitionistic.Model W (Fin a))
    (w : W) (i : Fin k) :
    values code (actual code M w) i = true ↔ M.Forces w (code.formulas i) := by
  classical
  rw [actual_values]
  simp [Program.truthRows]

theorem actual_local {W : Type*} [Preorder W] (M : Intuitionistic.Model W (Fin a))
    (w : W) : Local code (actual code M w) := by
  unfold Local
  simp only [actual_values]
  exact code.truth_local M w

noncomputable def actualType {W : Type*} [Preorder W] (M : Intuitionistic.Model W (Fin a))
    (w : W) : LocalType code := ⟨actual code M w, actual_local code M w⟩

def Includes (source target : Signature a code) : Prop :=
  (∀ atom, source.1 atom = true → target.1 atom = true) ∧
    ∀ i, values code source i = true → values code target i = true

theorem includes_iff_coordinates (source target : Signature a code) :
    Includes code source target ↔
      (∀ atom, source.1 atom = true → target.1 atom = true) ∧
        ∀ i, source.2 i = true → target.2 i = true := by
  constructor
  · intro included
    refine ⟨included.1, fun i present => ?_⟩
    rw [← implication_value code target i]
    exact included.2 _ ((implication_value code source i).trans present)
  · rintro ⟨atoms, bits⟩
    exact ⟨atoms, code.decode_mono source.1 target.1 source.2 target.2 atoms bits⟩

instance includesDecidable (source target : Signature a code) :
    Decidable (Includes code source target) := by
  unfold Includes
  infer_instance

def Witness (source : Signature a code) (i : code.Implications) (target : Signature a code) : Prop :=
  Includes code source target ∧ values code target (code.implicationAt i).antecedent = true ∧
    values code target (code.implicationAt i).consequent = false

theorem witness_iff_coordinates (source : Signature a code) (i : code.Implications)
    (target : Signature a code) :
    Witness code source i target ↔
      ((∀ atom, source.1 atom = true → target.1 atom = true) ∧
        ∀ reason, source.2 reason = true → target.2 reason = true) ∧
      values code target (code.implicationAt i).antecedent = true ∧
        values code target (code.implicationAt i).consequent = false := by
  rw [Witness, includes_iff_coordinates]

instance witnessDecidable (source : Signature a code) (i : code.Implications)
    (target : Signature a code) : Decidable (Witness code source i target) := by
  unfold Witness
  infer_instance

theorem actual_includes {W : Type*} [Preorder W] (M : Intuitionistic.Model W (Fin a))
    {w v : W} (reachable : w ≤ v) : Includes code (actual code M w) (actual code M v) := by
  classical
  constructor
  · intro atom truth
    have forced : M.Forces w (.atom atom) := by simpa [actual, Program.atomTruth] using truth
    simpa [actual, Program.atomTruth] using M.forces_mono (.atom atom) reachable forced
  · intro i truth
    exact (actual_values_iff code M v i).mpr
      (M.forces_mono (code.formulas i) reachable ((actual_values_iff code M w i).mp truth))

theorem actual_witness {W : Type*} [Preorder W] (M : Intuitionistic.Model W (Fin a))
    (w : W) (i : code.Implications) (missing : (actual code M w).2 i = false) :
    ∃ v, w ≤ v ∧ Witness code (actual code M w) i (actual code M v) := by
  classical
  have absent : ¬M.Forces w (code.formulas (code.implicationAt i).position) := by
    intro truth
    have present : Program.truthRows M code w (code.implicationAt i).position = true := by
      simpa [Program.truthRows] using truth
    exact Bool.false_ne_true (missing.symm.trans present)
  rw [code.implication_formula i] at absent
  change ¬(∀ v, w ≤ v → M.Forces v (code.formulas (code.implicationAt i).antecedent) →
    M.Forces v (code.formulas (code.implicationAt i).consequent)) at absent
  push Not at absent
  obtain ⟨v, reachable, antecedent, consequent⟩ := absent
  refine ⟨v, reachable, actual_includes code M reachable,
    (actual_values_iff code M v _).mpr antecedent, ?_⟩
  exact Bool.eq_false_iff.mpr (fun truth => consequent ((actual_values_iff code M v _).mp truth))

end Signature

end MinervaOrder.Intuitionistic.Finite

/-- info: 'MinervaOrder.Intuitionistic.Finite.Instruction.card_implications' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Instruction.card_implications

/-- info: 'MinervaOrder.Intuitionistic.Finite.Program.local_iff_pointwise' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Program.local_iff_pointwise

/-- info: 'MinervaOrder.Intuitionistic.Finite.Program.card_implications' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Program.card_implications

/-- info: 'MinervaOrder.Intuitionistic.Finite.Program.implication_position_injective' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Program.implication_position_injective

/-- info: 'MinervaOrder.Intuitionistic.Finite.Program.witnesses_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Program.witnesses_iff

/-- info: 'MinervaOrder.Intuitionistic.Finite.Program.implication_formula' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Program.implication_formula

/-- info: 'MinervaOrder.Intuitionistic.Finite.Program.encode_decode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Program.encode_decode

/-- info: 'MinervaOrder.Intuitionistic.Finite.Program.decode_encode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Program.decode_encode

/-- info: 'MinervaOrder.Intuitionistic.Finite.Program.truth_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Program.truth_local

/-- info: 'MinervaOrder.Intuitionistic.Finite.Signature.cardinal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Signature.cardinal

/-- info: 'MinervaOrder.Intuitionistic.Finite.Signature.local_card_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Signature.local_card_bound

/-- info: 'MinervaOrder.Intuitionistic.Finite.Signature.implication_value' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Signature.implication_value

/-- info: 'MinervaOrder.Intuitionistic.Finite.Signature.decoded_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Signature.decoded_injective

/-- info: 'MinervaOrder.Intuitionistic.Finite.Signature.actual_values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Signature.actual_values

/-- info: 'MinervaOrder.Intuitionistic.Finite.Signature.actual_values_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Signature.actual_values_iff

/-- info: 'MinervaOrder.Intuitionistic.Finite.Signature.actual_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Signature.actual_local

/-- info: 'MinervaOrder.Intuitionistic.Finite.Signature.actual_includes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Signature.actual_includes

/-- info: 'MinervaOrder.Intuitionistic.Finite.Signature.actual_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Signature.actual_witness

/-- info: 'MinervaOrder.Intuitionistic.Finite.Program.decode_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Program.decode_mono

/-- info: 'MinervaOrder.Intuitionistic.Finite.Signature.includes_iff_coordinates' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Signature.includes_iff_coordinates

/-- info: 'MinervaOrder.Intuitionistic.Finite.Program.decode_local_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Program.decode_local_iff

/-- info: 'MinervaOrder.Intuitionistic.Finite.Signature.local_iff_implications' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Signature.local_iff_implications

/-- info: 'MinervaOrder.Intuitionistic.Finite.Signature.witness_iff_coordinates' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Signature.witness_iff_coordinates
