import Minerva.Intuit.SymbolicForcing.Phase

/-! Finite parent and edge equations certify the least attainable expenditure
in each residue. Certificate acceptance has no semantic or source oracle. -/

namespace Minerva.Intuit.SymbolicForcing

open WeightedObserver

variable (menu : WeightedObserver.Menu) (nonempty : menu.demands.Nonempty)

abbrev Residue := Fin (Menu.delta menu nonempty)

def residue (n : Nat) : Residue menu nonempty :=
  ⟨n % Menu.delta menu nonempty, Nat.mod_lt _ (Menu.delta_positive menu nonempty)⟩

@[simp] theorem residue_val (n : Nat) : (residue menu nonempty n).val =
    n % Menu.delta menu nonempty := rfl

@[simp] theorem residue_zero : (residue menu nonempty 0).val = 0 := by
  simp [residue]

@[simp] theorem residue_self (r : Residue menu nonempty) : residue menu nonempty r.val = r := by
  apply Fin.ext
  exact Nat.mod_eq_of_lt r.isLt

theorem residue_add (h d : Nat) :
    residue menu nonempty ((residue menu nonempty h).val + d) =
      residue menu nonempty (h + d) := by
  apply Fin.ext
  simp [residue, Nat.add_mod]

structure NeutralCertificate where
  value : Residue menu nonempty → Nat
  parent : Residue menu nonempty → Option (Residue menu nonempty × menu.demands)

/-- Every quantifier in these equations ranges over a finite table domain. -/
structure NeutralCertificate.Valid (C : NeutralCertificate menu nonempty) : Prop where
  zero : C.value (residue menu nonempty 0) = 0
  root : C.parent (residue menu nonempty 0) = none
  congruent : ∀ r, C.value r % Menu.delta menu nonempty = r.val
  parent : ∀ r, r.val ≠ 0 → ∃ previous demand,
    C.parent r = some (previous, demand) ∧
    r = residue menu nonempty (previous.val + Menu.normalized menu demand) ∧
    C.value r = C.value previous + Menu.normalized menu demand
  edge : ∀ r demand,
    C.value (residue menu nonempty (r.val + Menu.normalized menu demand)) ≤
      C.value r + Menu.normalized menu demand

/-- Positive demand costs make parent descent well founded. -/
theorem neutral_attainable (C : NeutralCertificate menu nonempty) (valid : C.Valid menu nonempty)
    (r : Residue menu nonempty) : ∃ counts : menu.Counts,
      Menu.normSpend menu counts = C.value r := by
  classical
  have descend : ∀ n, ∀ r : Residue menu nonempty, C.value r = n →
      ∃ counts : menu.Counts, Menu.normSpend menu counts = C.value r := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro r equal
      by_cases zero : r.val = 0
      · have rzero : r = residue menu nonempty 0 := by apply Fin.ext; simpa using zero
        exact ⟨0, by simp [rzero, valid.zero]⟩
      · obtain ⟨previous, demand, _, _, value⟩ := valid.parent r zero
        have lower : C.value previous < n := by
          have positive := Menu.normalized_positive menu demand
          omega
        obtain ⟨counts, spend⟩ := ih _ lower previous rfl
        refine ⟨counts + Function.update (0 : menu.Counts) demand 1, ?_⟩
        rw [Menu.normSpend_add, Menu.normSpend_single, Nat.one_mul, spend, value]
  exact descend (C.value r) r rfl

private theorem neutral_add_bound (C : NeutralCertificate menu nonempty)
    (valid : C.Valid menu nonempty) (h : Nat) (d : menu.demands) :
    C.value (residue menu nonempty (h + Menu.normalized menu d)) ≤
      C.value (residue menu nonempty h) + Menu.normalized menu d := by
  simpa only [residue_add] using valid.edge (residue menu nonempty h) d

private theorem neutral_multiple_bound (C : NeutralCertificate menu nonempty)
    (valid : C.Valid menu nonempty) (h : Nat) (d : menu.demands) (n : Nat) :
    C.value (residue menu nonempty (h + n * Menu.normalized menu d)) ≤
      C.value (residue menu nonempty h) + n * Menu.normalized menu d := by
  induction n with
  | zero => simp
  | succ n ih =>
    have step := neutral_add_bound menu nonempty C valid
      (h + n * Menu.normalized menu d) d
    rw [Nat.succ_mul] at *
    have assoc : h + (n * Menu.normalized menu d + Menu.normalized menu d) =
        h + n * Menu.normalized menu d + Menu.normalized menu d := by omega
    rw [assoc]
    omega

/-- All expenditure count vectors are bounded below by the certified value. -/
theorem neutral_lower_bound (C : NeutralCertificate menu nonempty)
    (valid : C.Valid menu nonempty) (counts : menu.Counts) :
    C.value (residue menu nonempty (Menu.normSpend menu counts)) ≤ Menu.normSpend menu counts := by
  classical
  have bound : ∀ batch : Finset menu.demands,
      C.value (residue menu nonempty (∑ d ∈ batch, counts d * Menu.normalized menu d)) ≤
        ∑ d ∈ batch, counts d * Menu.normalized menu d := by
    intro batch
    induction batch using Finset.induction_on with
    | empty => simp [valid.zero]
    | @insert d batch absent ih =>
      rw [Finset.sum_insert absent]
      have step := neutral_multiple_bound menu nonempty C valid
        (∑ j ∈ batch, counts j * Menu.normalized menu j) d (counts d)
      have comm : counts d * Menu.normalized menu d +
          ∑ j ∈ batch, counts j * Menu.normalized menu j =
          (∑ j ∈ batch, counts j * Menu.normalized menu j) + counts d * Menu.normalized menu d := by omega
      rw [comm]
      omega
  exact bound Finset.univ

/-- The minimum generator fills the residue tail without an oracle premise. -/
theorem neutral_minima_exact (C : NeutralCertificate menu nonempty)
    (valid : C.Valid menu nonempty) (h : Nat) :
    (∃ counts : menu.Counts, Menu.normSpend menu counts = h) ↔
      C.value (residue menu nonempty h) ≤ h := by
  constructor
  · rintro ⟨counts, rfl⟩
    exact neutral_lower_bound menu nonempty C valid counts
  · intro below
    let r := residue menu nonempty h
    obtain ⟨counts, spend⟩ := neutral_attainable menu nonempty C valid r
    have same := valid.congruent r
    have hd := Nat.div_add_mod h (Menu.delta menu nonempty)
    have vd := Nat.div_add_mod (C.value r) (Menu.delta menu nonempty)
    rw [same] at vd
    have lower : C.value r / Menu.delta menu nonempty ≤ h / Menu.delta menu nonempty := by
      exact Nat.div_le_div_right below
    let tail := h / Menu.delta menu nonempty - C.value r / Menu.delta menu nonempty
    have fill : C.value r + tail * Menu.delta menu nonempty = h := by
      have eq := Nat.sub_add_cancel lower
      have product := congrArg (Menu.delta menu nonempty * ·) eq
      rw [Nat.mul_add] at product
      change Menu.delta menu nonempty * tail +
        Menu.delta menu nonempty * (C.value r / Menu.delta menu nonempty) = _ at product
      rw [Nat.mul_comm tail]
      have rv : r.val = h % Menu.delta menu nonempty := rfl
      rw [rv] at vd
      omega
    refine ⟨counts + Function.update (0 : menu.Counts) (Menu.least menu nonempty) tail, ?_⟩
    rw [Menu.normSpend_add, Menu.normSpend_single, spend]
    exact fill

end Minerva.Intuit.SymbolicForcing

/-- info: 'Minerva.Intuit.SymbolicForcing.residue_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.SymbolicForcing.residue_val
/-- info: 'Minerva.Intuit.SymbolicForcing.residue_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.SymbolicForcing.residue_zero
/-- info: 'Minerva.Intuit.SymbolicForcing.residue_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.SymbolicForcing.residue_self
/-- info: 'Minerva.Intuit.SymbolicForcing.residue_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.SymbolicForcing.residue_add
/-- info: 'Minerva.Intuit.SymbolicForcing.neutral_attainable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.SymbolicForcing.neutral_attainable
/-- info: 'Minerva.Intuit.SymbolicForcing.neutral_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.SymbolicForcing.neutral_lower_bound
/-- info: 'Minerva.Intuit.SymbolicForcing.neutral_minima_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.SymbolicForcing.neutral_minima_exact
