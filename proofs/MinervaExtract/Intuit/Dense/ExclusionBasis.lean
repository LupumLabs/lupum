import Intuit.Dense.ExclusionMeaning
import Intuit.Dense.LocalityScan

/-! A checked layout fixes the shared numbering used by every source and target row. -/

namespace Intuit.Dense.Exclusions

open Aeneas Aeneas.Std Result intuit
open MinervaOrder.Intuitionistic.Finite

structure Basis (layout : dense.DenseLayout) : Prop where
  checked : Frontier.Query.Valid layout.subject
  sized : Matches layout.subject layout

abbrev Basis.code {layout : dense.DenseLayout} (basis : Basis layout) :=
  BoundaryCoverage.program layout.subject basis.checked

theorem Basis.count {layout : dense.DenseLayout} (basis : Basis layout) :
    layout.signatures.val = 2 ^ (layout.subject.observation.atoms.val + basis.code.impCount) := by
  rw [basis.sized.signatures, ←signature_width layout.subject basis.checked]

def Basis.index {layout : dense.DenseLayout} (basis : Basis layout) (i : Fin layout.signatures.val) :
    Fin (2 ^ (layout.subject.observation.atoms.val + basis.code.impCount)) :=
  ⟨i.val, by rw [←basis.count]; exact i.isLt⟩

noncomputable def Basis.key {layout : dense.DenseLayout} (basis : Basis layout) (i : Fin layout.signatures.val) :
    Signature layout.subject.observation.atoms.val basis.code :=
  (StorageNumbering.signatureIndex basis.code).symm (basis.index i)

theorem Basis.key_surjective {layout : dense.DenseLayout} (basis : Basis layout) :
    Function.Surjective basis.key := by
  intro key
  let index := StorageNumbering.signatureIndex basis.code key
  refine ⟨⟨index.val, by rw [basis.count]; exact index.isLt⟩, ?_⟩
  exact (StorageNumbering.signatureIndex basis.code).symm_apply_apply key

structure TableMeaning {layout : dense.DenseLayout} (basis : Basis layout)
    (raw : Admission.Exclusions) where
  table : Table basis.code
  length : raw.val.length = layout.signatures.val
  represents : ∀ i : Fin layout.signatures.val,
    Admission.ExclusionRepresents layout.subject basis.checked (raw.val.getD i.val none) table[(basis.index i).val]

def TableMeaning.Slot {layout : dense.DenseLayout} {basis : Basis layout} {raw : Admission.Exclusions}
    (meaning : TableMeaning basis raw) (i : Fin layout.signatures.val) : Prop :=
  SlotLaw basis.code meaning.table (basis.index i)

theorem TableMeaning.slots_iff {layout : dense.DenseLayout} {basis : Basis layout} {raw : Admission.Exclusions}
    (meaning : TableMeaning basis raw) :
    (CertificateCheck.checkExclusions basis.code meaning.table).accepted = true ↔ ∀ i, meaning.Slot i := by
  rw [Exclusions.slots_iff]
  constructor
  · exact fun checked i => checked (basis.index i)
  · intro checked i
    exact checked ⟨i.val, by rw [basis.count]; exact i.isLt⟩

theorem precedes_run {layout : dense.DenseLayout} (basis : Basis layout)
    (entry : dense.certificate.DenseExclusion) (semantic : Signature.Exclusion basis.code)
    (rank : semantic.rank.val = entry.rank.val)
    (raw : Option dense.certificate.DenseExclusion) (predecessor : Option (Signature.Exclusion basis.code))
    (represents : Admission.ExclusionRepresents layout.subject basis.checked raw predecessor) :
    dense.exclusions.precedes entry raw = ok (CertificateCheck.precedes semantic predecessor) := by
  cases predecessor with
  | none => simp only [Admission.ExclusionRepresents] at represents; subst raw; rfl
  | some predecessor =>
    obtain ⟨source, rfl, ranked, _⟩ := represents
    simp only [dense.exclusions.precedes, CertificateCheck.precedes]
    congr 1
    simp only [UScalar.lt_equiv, rank, ranked]

theorem represented_operands {layout : dense.DenseLayout} (basis : Basis layout)
    (entry : dense.certificate.DenseExclusion) (semantic : Signature.Exclusion basis.code)
    (represents : Admission.ExclusionRepresents layout.subject basis.checked (some entry) (some semantic)) :
    semantic.rank.val = entry.rank.val ∧
      (basis.code.implicationAt semantic.reason).position.val = entry.implication.val ∧
      ∃ left right, layout.subject.query.formula.nodes.val.getD entry.implication.val .Bottom = .Imp left right ∧
        left.val = (basis.code.implicationAt semantic.reason).antecedent.val ∧
        right.val = (basis.code.implicationAt semantic.reason).consequent.val := by
  obtain ⟨source, equal, rank, position⟩ := represents
  cases equal
  obtain ⟨left, right, node, antecedent, consequent⟩ := program_operands layout.subject.query.formula.nodes
    (Frontier.Check.subject layout.subject basis.checked).nodes _ le_rfl semantic.reason
  exact ⟨rank, position, left, right, by simpa only [position] using node, antecedent.symm, consequent.symm⟩

def Spent (initial rest : error.Budget) (bound : ℕ) : Prop :=
  rest.remaining.val ≤ initial.remaining.val ∧ initial.remaining.val ≤ rest.remaining.val + bound

theorem spent_mono {initial rest : error.Budget} {left right : ℕ}
    (spent : Spent initial rest left) (bound : left ≤ right) : Spent initial rest right :=
  ⟨spent.1, by have := spent.2; omega⟩

theorem spent_trans {initial middle rest : error.Budget} {left right : ℕ}
    (first : Spent initial middle left) (second : Spent middle rest right) :
    Spent initial rest (left + right) := by
  rcases first with ⟨_, _⟩
  rcases second with ⟨_, _⟩
  constructor <;> omega

def Refused (nodes scratch : ℕ) (initial : error.Budget) (bound : ℕ) (refusal : error.Refusal) : Prop :=
  (refusal = workRefusal ∧ initial.remaining.val < bound) ∨
    (scratch < nodes ∧ ∃ required available, required.val = nodes ∧ available.val = scratch ∧
      refusal = .Storage required available)

theorem refused_mono {nodes scratch : ℕ} {initial : error.Budget} {left right : ℕ}
    {refusal : error.Refusal} (refused : Refused nodes scratch initial left refusal) (bound : left ≤ right) :
    Refused nodes scratch initial right refusal := by
  rcases refused with work | storage
  · exact Or.inl ⟨work.1, lt_of_lt_of_le work.2 bound⟩
  · exact Or.inr storage

theorem refused_after {nodes scratch : ℕ} {initial rest : error.Budget} {left right : ℕ}
    {refusal : error.Refusal} (spent : Spent initial rest left)
    (refused : Refused nodes scratch rest right refusal) : Refused nodes scratch initial (left + right) refusal := by
  rcases refused with ⟨equal, bound⟩ | storage
  · exact Or.inl ⟨equal, by have := spent.2; omega⟩
  · exact Or.inr storage

def Outcome (nodes : ℕ) (scratch : Slice Bool) (initial : error.Budget) (bound : ℕ) (law : Prop)
    (pair : core.result.Result (Bool × error.Budget) error.Refusal × Slice Bool) : Prop :=
  Preserves scratch pair.2 0 nodes ∧
    match pair.1 with
    | .Err refusal => Refused nodes scratch.val.length initial bound refusal
    | .Ok (flag, rest) => Spent initial rest bound ∧ (flag = true ↔ law)

end Intuit.Dense.Exclusions

/-- info: 'Intuit.Dense.Exclusions.Basis.count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Exclusions.Basis.count

/-- info: 'Intuit.Dense.Exclusions.Basis.key_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Exclusions.Basis.key_surjective

/-- info: 'Intuit.Dense.Exclusions.TableMeaning.slots_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Exclusions.TableMeaning.slots_iff

/-- info: 'Intuit.Dense.Exclusions.precedes_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Exclusions.precedes_run

/-- info: 'Intuit.Dense.Exclusions.represented_operands' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Exclusions.represented_operands

/-- info: 'Intuit.Dense.Exclusions.spent_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Exclusions.spent_mono

/-- info: 'Intuit.Dense.Exclusions.spent_trans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Exclusions.spent_trans

/-- info: 'Intuit.Dense.Exclusions.refused_mono' does not depend on any axioms -/
#guard_msgs in
#print axioms Intuit.Dense.Exclusions.refused_mono

/-- info: 'Intuit.Dense.Exclusions.refused_after' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Exclusions.refused_after

/-- info: 'Intuit.Dense.Exclusions.Basis.index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Exclusions.Basis.index

/-- info: 'Intuit.Dense.Exclusions.Basis.key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Exclusions.Basis.key
