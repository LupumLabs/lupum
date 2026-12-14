import Minerva.Verification.DeliveryAudit

/-! A summary for the *first* conflicting live assignment. The answer must
survive arbitrary later batches, even after a conflict was already found. -/

open Aeneas Aeneas.Std

noncomputable section

namespace Minerva.Verification.DotAgreement

open DotFunCausalMerge

local instance : LinearOrder Dot := dotOrder

inductive Cell (V : Type) where
  | empty
  | live (v : V)
  | conflict
  deriving DecidableEq

variable {V : Type}

def Cell.combine [DecidableEq V] : Cell V → Cell V → Cell V
  | .empty, b => b
  | a, .empty => a
  | .live v, .live w => if v = w then .live v else .conflict
  | _, _ => .conflict

/-- Which additional values are consistent with all observations here? -/
def Cell.allows (x : Cell V) (v : V) : Prop := x = .empty ∨ x = .live v

theorem Cell.combine_allows [DecidableEq V] (x y : Cell V) (v : V) :
    (x.combine y).allows v ↔ x.allows v ∧ y.allows v := by
  cases x <;> cases y <;> simp [combine, allows]
  split <;> simp_all
  rintro rfl
  exact Ne.symm ‹_ ≠ _›

theorem Cell.determine [Nontrivial V] {x y : Cell V} (same : ∀ v, x.allows v ↔ y.allows v) : x = y := by
  obtain ⟨a, b, ne⟩ := exists_pair_ne V
  have left := same a
  have right := same b
  cases x <;> cases y <;> simp_all [allows]

theorem Cell.consistent [Nonempty V] (x : Cell V) : x ≠ .conflict ↔ ∃ v, x.allows v := by
  cases x <;> simp [allows]

private theorem Cell.left [DecidableEq V] {x y : Cell V} (ok : x.combine y ≠ .conflict) :
    x ≠ .conflict := by
  rintro rfl
  cases y <;> exact ok rfl

private theorem Cell.right [DecidableEq V] {x y : Cell V} (ok : x.combine y ≠ .conflict) :
    y ≠ .conflict := by
  rintro rfl
  cases x <;> exact ok rfl

abbrev Book (V : Type) := Dot → Cell V

def combine [DecidableEq V] (a b : Book V) : Book V := fun d => (a d).combine (b d)

def ClearBefore (a : Book V) (d : Dot) : Prop := ∀ e, e < d → a e ≠ .conflict

def First (a : Book V) (d : Dot) : Prop := ClearBefore a d ∧ a d = .conflict

def trim (a : Book V) : Book V := by
  classical
  exact fun d => if ClearBefore a d then a d else .empty

private theorem dot_wf : WellFounded ((· < ·) : Dot → Dot → Prop) :=
  InvImage.wf key wellFounded_lt

theorem first_exists (a : Book V) : (∃ d, First a d) ↔ ∃ d, a d = .conflict := by
  constructor
  · rintro ⟨d, _, clash⟩
    exact ⟨d, clash⟩
  · intro any
    obtain ⟨d, here, least⟩ := dot_wf.has_min {e | a e = .conflict} any
    exact ⟨d, fun e lt clash => least e clash lt, here⟩

theorem first_unique {a : Book V} {d e : Dot} (hd : First a d) (he : First a e) : d = e :=
  le_antisymm (le_of_not_gt fun gt => hd.1 _ gt he.2) (le_of_not_gt fun gt => he.1 _ gt hd.2)

theorem before_iff (a : Book V) (d : Dot) :
    ClearBefore a d ↔ ∀ e, First a e → ¬ e < d := by
  constructor
  · exact fun clear e first lt => clear e lt first.2
  · intro h e lt clash
    obtain ⟨k, first⟩ := (first_exists a).mpr ⟨e, clash⟩
    exact h k first (lt_of_le_of_lt (le_of_not_gt fun gt => first.1 e gt clash) lt)

private theorem earlier {a : Book V} {d e : Dot} (good : ClearBefore a d) (lt : e < d) :
    ClearBefore a e := fun k hl => good k (lt_trans hl lt)

theorem trim_conflict (a : Book V) (d : Dot) : trim a d = .conflict ↔ First a d := by
  by_cases good : ClearBefore a d <;> simp [trim, good, First]

theorem trim_congr {a b : Book V} (same : ∀ d, ClearBefore a d → a d = b d) :
    trim a = trim b := by
  funext d
  by_cases good : ClearBefore a d
  · have other : ClearBefore b d := by
      intro e lt
      rw [← same e (earlier good lt)]
      exact good e lt
    simp [trim, good, other, same d good]
  · have other : ¬ ClearBefore b d := by
      intro clear
      apply good
      rw [before_iff]
      intro e first lt
      exact clear e lt ((same e first.1).symm.trans first.2)
    simp [trim, good, other]

variable [DecidableEq V]

/-- It is safe to discard each batch's tail *before* looking for earlier
cross-batch disagreements. -/
theorem trim_combine (a b : Book V) :
    trim (combine (trim a) (trim b)) = trim (combine a b) := by
  symm
  apply trim_congr
  intro d ok
  have l : ClearBefore a d := fun e lt => Cell.left (ok e lt)
  have r : ClearBefore b d := fun e lt => Cell.right (ok e lt)
  simp [combine, trim, l, r]

omit [DecidableEq V] in
theorem trim_idem (a : Book V) : trim (trim a) = trim a := by
  symm
  apply trim_congr
  intro d ok
  simp [trim, ok]

def reduce (a b : Book V) := trim (combine a b)

theorem reduce_comm (a b : Book V) : reduce a b = reduce b a := by
  apply congrArg trim
  funext d
  unfold combine
  cases a d <;> cases b d <;> simp [Cell.combine]
  split_ifs <;> simp_all

theorem reduce_self (a : Book V) : reduce a a = trim a := by
  apply congrArg trim
  funext d
  unfold combine
  cases a d <;> simp [Cell.combine]

theorem combine_assoc (a b c : Book V) : combine (combine a b) c = combine a (combine b c) := by
  funext d
  unfold combine
  cases a d <;> cases b d <;> cases c d <;> simp [Cell.combine]
  all_goals split_ifs <;> simp_all

theorem reduce_left (a b : Book V) : reduce (trim a) b = reduce a b := by
  unfold reduce
  rw [← trim_combine (trim a) b, trim_idem, trim_combine]

theorem reduce_assoc (a b c : Book V) : reduce (reduce a b) c = reduce a (reduce b c) := by
  change reduce (trim (combine a b)) c = reduce a (trim (combine b c))
  rw [reduce_left, reduce_comm a, reduce_left, reduce_comm _ a]
  exact congrArg trim (combine_assoc a b c)

def single (d : Dot) (v : V) : Book V := fun e => if e = d then .live v else .empty

theorem first_single (a : Book V) (d : Dot) (v : V) :
    First (combine a (single d v)) d ↔ ClearBefore a d ∧ ¬ (a d).allows v := by
  have earlier : ClearBefore (combine a (single d v)) d ↔ ClearBefore a d := by
    unfold ClearBefore
    apply forall_congr'
    intro e
    by_cases lt : e < d
    · cases h : a e <;> simp [lt, combine, single, ne_of_lt lt, h, Cell.combine]
    · simp [lt]
  rw [First, earlier]
  cases h : a d <;> simp [combine, single, h, Cell.combine, Cell.allows]

/-- Two summaries coincide exactly when their current answers match and
no one additional binding can distinguish them at its own dot. -/
theorem singleton_tests [Nontrivial V] (a b : Book V) :
    trim a = trim b ↔ (∀ d, First a d ↔ First b d) ∧
      ∀ d v, First (combine a (single d v)) d ↔ First (combine b (single d v)) d := by
  constructor
  · intro same
    constructor
    · intro d
      rw [← trim_conflict, ← trim_conflict b, same]
    · intro d v
      rw [← trim_conflict, ← trim_conflict (combine b _), ← trim_combine, same, trim_combine]
  · rintro ⟨initial, future⟩
    apply trim_congr
    intro d ok
    have ok' : ClearBefore b d := by
      rw [before_iff]
      exact fun e h => (before_iff a d).mp ok e ((initial e).mpr h)
    apply Cell.determine
    intro v
    have tested := future d v
    rw [first_single, first_single, and_iff_right ok, and_iff_right ok'] at tested
    exact not_iff_not.mp tested

end Minerva.Verification.DotAgreement

/-- info: 'Minerva.Verification.DotAgreement.Cell.combine_allows' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DotAgreement.Cell.combine_allows

/-- info: 'Minerva.Verification.DotAgreement.Cell.determine' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotAgreement.Cell.determine

/-- info: 'Minerva.Verification.DotAgreement.Cell.consistent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotAgreement.Cell.consistent

/-- info: 'Minerva.Verification.DotAgreement.first_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotAgreement.first_exists

/-- info: 'Minerva.Verification.DotAgreement.first_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotAgreement.first_unique

/-- info: 'Minerva.Verification.DotAgreement.trim_conflict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotAgreement.trim_conflict

/-- info: 'Minerva.Verification.DotAgreement.trim_combine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotAgreement.trim_combine

/-- info: 'Minerva.Verification.DotAgreement.trim_idem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotAgreement.trim_idem

/-- info: 'Minerva.Verification.DotAgreement.reduce_comm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotAgreement.reduce_comm

/-- info: 'Minerva.Verification.DotAgreement.reduce_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotAgreement.reduce_self

/-- info: 'Minerva.Verification.DotAgreement.reduce_assoc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotAgreement.reduce_assoc

/-- info: 'Minerva.Verification.DotAgreement.singleton_tests' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotAgreement.singleton_tests

/-- info: 'Minerva.Verification.DotAgreement.combine_assoc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotAgreement.combine_assoc

/-- info: 'Minerva.Verification.DotAgreement.trim_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotAgreement.trim_congr

/-- info: 'Minerva.Verification.DotAgreement.reduce_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotAgreement.reduce_left

/-- info: 'Minerva.Verification.DotAgreement.before_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotAgreement.before_iff

/-- info: 'Minerva.Verification.DotAgreement.first_single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotAgreement.first_single
