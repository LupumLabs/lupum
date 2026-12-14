import Minerva.Intuit.WeightedObserver.MenuReachability
import Minerva.Intuit.WeightedObserver.Principal.Sectors
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Potential phases normalize arbitrary positive neutral menus. The interval
checks are finite and do not assume a principal menu or coordinate owner selector. -/

namespace Minerva.Intuit.SymbolicForcing

open WeightedObserver

namespace Menu

def modulus (menu : WeightedObserver.Menu) : Nat := menu.demands.gcd id

theorem modulus_dvd (menu : WeightedObserver.Menu) (d : menu.demands) :
    modulus menu ∣ d.val := Finset.gcd_dvd d.property

theorem modulus_positive (menu : WeightedObserver.Menu) (nonempty : menu.demands.Nonempty) :
    0 < modulus menu := by
  obtain ⟨d, member⟩ := nonempty
  have divides := modulus_dvd menu ⟨d, member⟩
  have positive := menu.positive d member
  by_contra absent
  have zero : modulus menu = 0 := by omega
  have dzero : d = 0 := by simpa [zero] using divides
  exact (Nat.ne_of_gt positive) dzero

def normalized (menu : WeightedObserver.Menu) (d : menu.demands) : Nat := d.val / modulus menu

theorem normalized_positive (menu : WeightedObserver.Menu) (d : menu.demands) :
    0 < normalized menu d := by
  exact Nat.div_pos (Nat.le_of_dvd (menu.positive d.val d.property) (modulus_dvd menu d))
    (modulus_positive menu ⟨d.val, d.property⟩)

theorem original_eq (menu : WeightedObserver.Menu) (d : menu.demands) :
    d.val = modulus menu * normalized menu d :=
  (Nat.mul_div_cancel' (modulus_dvd menu d)).symm

/-- The normalized demands have gcd one; no coprimality premise is added. -/
theorem normalized_gcd (menu : WeightedObserver.Menu) (nonempty : menu.demands.Nonempty) :
    menu.demands.gcd (fun d => d / modulus menu) = 1 := by
  obtain ⟨d, member⟩ := nonempty
  exact Finset.gcd_div_id_eq_one member (Nat.ne_of_gt (menu.positive d member))

def delta (menu : WeightedObserver.Menu) (nonempty : menu.demands.Nonempty) : Nat :=
  menu.minimum nonempty / modulus menu

def least (menu : WeightedObserver.Menu) (nonempty : menu.demands.Nonempty) : menu.demands :=
  ⟨menu.minimum nonempty, menu.minimum_mem nonempty⟩

theorem delta_positive (menu : WeightedObserver.Menu) (nonempty : menu.demands.Nonempty) :
    0 < delta menu nonempty := normalized_positive menu (least menu nonempty)

def normSpend (menu : WeightedObserver.Menu) (counts : menu.Counts) : Nat :=
  ∑ d : menu.demands, counts d * normalized menu d

@[simp] theorem normSpend_zero (menu : WeightedObserver.Menu) : normSpend menu 0 = 0 := by
  simp [normSpend]

theorem normSpend_add (menu : WeightedObserver.Menu) (first second : menu.Counts) :
    normSpend menu (first + second) = normSpend menu first + normSpend menu second := by
  simp [normSpend, Pi.add_apply, Nat.add_mul, Finset.sum_add_distrib]

@[simp] theorem normSpend_single (menu : WeightedObserver.Menu) (d : menu.demands) (n : Nat) :
    normSpend menu (Function.update 0 d n) = n * normalized menu d := by
  classical
  unfold normSpend
  rw [Finset.sum_eq_single d]
  · simp
  · intro other _ different
    simp [Function.update_of_ne different]
  · simp

theorem spend_eq (menu : WeightedObserver.Menu) (counts : menu.Counts) :
    menu.spend counts = modulus menu * normSpend menu counts := by
  unfold WeightedObserver.Menu.spend normSpend
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  rw [original_eq menu d]
  ac_rfl

end Menu

variable {Atom : Type*}
variable (w : Cost Atom) (menu : WeightedObserver.Menu)

abbrev level (rho : Nat) (S : Finset Atom) : Nat :=
  WeightedObserver.Principal.boundary w (Menu.modulus menu) rho S

def phase (S : Finset Atom) (k : Nat) : Nat :=
  WeightedObserver.Principal.potential w S k % Menu.modulus menu

/-- A nonmaximal homogeneous subinterval is allowed. -/
structure Phase where
  lo : Nat
  hi : Nat

def Phase.Valid (P : Phase) : Prop := P.lo < P.hi ∧ P.hi ≤ Menu.modulus menu ∧
  ∀ S : Finset Atom, level w menu P.lo S = level w menu (P.hi - 1) S

def Phase.InScope (P : Phase) (S : Finset Atom) (k : Nat) : Prop :=
  P.lo ≤ phase w menu S k ∧ phase w menu S k < P.hi

theorem phase_lt (nonempty : menu.demands.Nonempty) (S : Finset Atom) (k : Nat) :
    phase w menu S k < Menu.modulus menu :=
  Nat.mod_lt _ (Menu.modulus_positive menu nonempty)

theorem phase_level_constant (nonempty : menu.demands.Nonempty) (P : Phase)
    (valid : P.Valid w menu) {rho : Nat} (inside : P.lo ≤ rho ∧ rho < P.hi)
    (S : Finset Atom) : level w menu P.lo S = level w menu rho S := by
  have positive := Menu.modulus_positive menu nonempty
  obtain ⟨loHi, hiQ, constant⟩ := valid
  have last := constant S
  have lo : P.lo < Menu.modulus menu := by omega
  have hi : P.hi - 1 < Menu.modulus menu := by omega
  have current : rho < Menu.modulus menu := by omega
  unfold level at *
  rw [WeightedObserver.Principal.boundary_eq w _ positive lo S,
    WeightedObserver.Principal.boundary_eq w _ positive hi S] at last
  rw [WeightedObserver.Principal.boundary_eq w _ positive lo S,
    WeightedObserver.Principal.boundary_eq w _ positive current S]
  split_ifs at * <;> omega

theorem level_mono (nonempty : menu.demands.Nonempty) (rho : Nat) {S T : Finset Atom}
    (nested : S ⊆ T) : level w menu rho S ≤ level w menu rho T :=
  WeightedObserver.Principal.boundary_mono w _ (Menu.modulus_positive menu nonempty) rho nested

/-- Exact energy decomposition uses the potential residue, not raw-credit residue. -/
theorem encode (nonempty : menu.demands.Nonempty) (S : Finset Atom) (k : Nat) :
    k + w.sum S = Menu.modulus menu * (k / Menu.modulus menu +
      level w menu (phase w menu S k) S) + phase w menu S k := by
  let Q := Menu.modulus menu
  have positive : 0 < Q := Menu.modulus_positive menu nonempty
  have km := Nat.mod_lt k positive
  have sm := Nat.mod_lt (w.sum S) positive
  have kd := Nat.div_add_mod k Q
  have sd := Nat.div_add_mod (w.sum S) Q
  have ph : phase w menu S k = (k + w.sum S) % Q := rfl
  have lt := phase_lt w menu nonempty S k
  change k + w.sum S = Q * (k / Q + WeightedObserver.Principal.boundary w Q
    (phase w menu S k) S) + phase w menu S k
  rw [WeightedObserver.Principal.boundary_eq w Q positive lt S]
  by_cases carry : Q ≤ k % Q + w.sum S % Q
  · have residue : phase w menu S k = k % Q + w.sum S % Q - Q := by
      rw [ph]
      have identity := Nat.add_mod_add_of_le_add_mod carry
      omega
    have cut : phase w menu S k < w.sum S % Q := by omega
    rw [if_pos cut, residue, Nat.mul_add, Nat.mul_add, Nat.mul_one]
    change k + w.sum S = Q * (k / Q) + (Q * (w.sum S / Q) + Q) + _
    omega
  · have small : k % Q + w.sum S % Q < Q := by omega
    have residue : phase w menu S k = k % Q + w.sum S % Q := by
      rw [ph]
      exact Nat.add_mod_of_add_mod_lt small
    have cut : ¬ phase w menu S k < w.sum S % Q := by omega
    rw [if_neg cut, Nat.add_zero, residue, Nat.mul_add]
    change k + w.sum S = Q * (k / Q) + Q * (w.sum S / Q) + _
    omega

/-- Decoding is safe because the boundary pays for every mask. -/
def decode (rho : Nat) (S : Finset Atom) (x : Nat) : Nat :=
  Menu.modulus menu * (x + level w menu rho S) + rho - w.sum S

theorem decode_energy (nonempty : menu.demands.Nonempty) (rho : Nat) (S : Finset Atom)
    (x : Nat) : decode w menu rho S x + w.sum S =
      Menu.modulus menu * (x + level w menu rho S) + rho := by
  have affordable := (WeightedObserver.Principal.boundary_le_iff w _
    (Menu.modulus_positive menu nonempty) rho (level w menu rho S) S).mp le_rfl
  unfold decode
  rw [Nat.sub_add_cancel]
  rw [Nat.mul_add]
  omega

theorem decode_phase (nonempty : menu.demands.Nonempty) {rho : Nat}
    (residue : rho < Menu.modulus menu) (S : Finset Atom) (x : Nat) :
    phase w menu S (decode w menu rho S x) = rho := by
  unfold phase WeightedObserver.Principal.potential
  rw [decode_energy w menu nonempty, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt residue]

theorem decode_credit (nonempty : menu.demands.Nonempty) {rho : Nat}
    (residue : rho < Menu.modulus menu) (S : Finset Atom) (x : Nat) :
    decode w menu rho S x / Menu.modulus menu = x := by
  have first := decode_energy w menu nonempty rho S x
  have second := encode w menu nonempty S (decode w menu rho S x)
  rw [decode_phase w menu nonempty residue] at second
  have eq : Menu.modulus menu * (decode w menu rho S x / Menu.modulus menu +
      level w menu rho S) = Menu.modulus menu * (x + level w menu rho S) := by omega
  have cancel := Nat.eq_of_mul_eq_mul_left (Menu.modulus_positive menu nonempty) eq
  omega

theorem decode_encode (nonempty : menu.demands.Nonempty) (S : Finset Atom) (k : Nat) :
    decode w menu (phase w menu S k) S (k / Menu.modulus menu) = k := by
  have identity := encode w menu nonempty S k
  unfold decode
  omega

theorem cost_difference [DecidableEq Atom] {S T : Finset Atom} (nested : S ⊆ T) :
    w.sum T = w.sum S + w.sum (T \ S) := by
  simpa using w.sum_sdiff_add (Finset.empty_subset S) nested

/-- Normalized coordinate equations are equivalent to raw spending equations. -/
theorem normalize_accounting [DecidableEq Atom] (nonempty : menu.demands.Nonempty) {S T : Finset Atom}
    (nested : S ⊆ T) (k j : Nat) (counts : menu.Counts)
    (same : phase w menu S k = phase w menu T j) :
    k = j + w.sum (T \ S) + menu.spend counts ↔
      k / Menu.modulus menu = j / Menu.modulus menu +
        (level w menu (phase w menu S k) T - level w menu (phase w menu S k) S) +
        Menu.normSpend menu counts := by
  have first := encode w menu nonempty S k
  have second := encode w menu nonempty T j
  rw [← same] at second
  have cost := cost_difference w nested
  have levels := level_mono w menu nonempty (phase w menu S k) nested
  rw [Menu.spend_eq menu]
  constructor
  · intro budget
    have product : Menu.modulus menu * (k / Menu.modulus menu +
        level w menu (phase w menu S k) S) =
        Menu.modulus menu * (j / Menu.modulus menu +
          level w menu (phase w menu S k) T + Menu.normSpend menu counts) := by
      simp only [Nat.mul_add] at first second ⊢
      omega
    have canceled := Nat.eq_of_mul_eq_mul_left (Menu.modulus_positive menu nonempty) product
    omega
  · intro budget
    have product := congrArg (Menu.modulus menu * ·) budget
    rw [Nat.mul_add, Nat.mul_add] at product
    have diff : Menu.modulus menu * (level w menu (phase w menu S k) T -
        level w menu (phase w menu S k) S) +
        Menu.modulus menu * level w menu (phase w menu S k) S =
        Menu.modulus menu * level w menu (phase w menu S k) T := by
      rw [← Nat.mul_add, Nat.sub_add_cancel levels]
    rw [Nat.mul_add] at first second
    omega

universe v r
variable [Fintype Atom] [DecidableEq Atom]
variable {State : Type v} {Return : Type r} (e : Execution Atom State Return)

theorem path_phase (policy : e.GlobalMenu w menu) {source target : State}
    {receipts : List Return} (path : e.calls.Path receipts source target) :
    phase w menu (e.present source) (e.credit source) =
      phase w menu (e.present target) (e.credit target) := by
  obtain ⟨nested, counts, credit⟩ := e.path_expenditure w menu policy path
  have cost := cost_difference w nested
  unfold phase WeightedObserver.Principal.potential
  rw [Menu.spend_eq menu] at credit
  have energy : e.credit source + w.sum (e.present source) =
      Menu.modulus menu * Menu.normSpend menu counts +
        (e.credit target + w.sum (e.present target)) := by omega
  rw [energy, Nat.mul_add_mod_self_left]

theorem normalized_realize_iff (policy : e.GlobalMenu w menu) (uniform : e.Uniform w)
    (nonempty : menu.demands.Nonempty) (source : State) (T : Finset Atom) (j : Nat) :
    (∃ target receipts, e.calls.Path receipts source target ∧
      e.present target = T ∧ e.credit target = j) ↔
    (e.present source ⊆ T ∧
      phase w menu (e.present source) (e.credit source) = phase w menu T j ∧
      ∃ counts : menu.Counts, e.credit source / Menu.modulus menu = j / Menu.modulus menu +
        (level w menu (phase w menu (e.present source) (e.credit source)) T -
          level w menu (phase w menu (e.present source) (e.credit source)) (e.present source)) +
        Menu.normSpend menu counts) := by
  constructor
  · rintro ⟨target, receipts, path, mask, credit⟩
    obtain ⟨nested, counts, budget⟩ := e.path_expenditure w menu policy path
    have same := path_phase w menu e policy path
    rw [mask] at nested budget same
    rw [credit] at budget same
    exact ⟨nested, same, counts,
      (normalize_accounting w menu nonempty nested _ _ counts same).mp budget⟩
  · rintro ⟨nested, same, counts, budget⟩
    apply (e.realize_coordinates_iff w menu policy uniform source T j).mpr
    exact ⟨nested, counts,
      (normalize_accounting w menu nonempty nested _ _ counts same).mpr budget⟩

end Minerva.Intuit.SymbolicForcing

/-- info: 'Minerva.Intuit.SymbolicForcing.Menu.modulus_dvd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.SymbolicForcing.Menu.modulus_dvd
/-- info: 'Minerva.Intuit.SymbolicForcing.Menu.modulus_positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.SymbolicForcing.Menu.modulus_positive
/-- info: 'Minerva.Intuit.SymbolicForcing.Menu.normalized_positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.SymbolicForcing.Menu.normalized_positive
/-- info: 'Minerva.Intuit.SymbolicForcing.Menu.original_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.SymbolicForcing.Menu.original_eq
/-- info: 'Minerva.Intuit.SymbolicForcing.Menu.normalized_gcd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.SymbolicForcing.Menu.normalized_gcd
/-- info: 'Minerva.Intuit.SymbolicForcing.Menu.delta_positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.SymbolicForcing.Menu.delta_positive
/-- info: 'Minerva.Intuit.SymbolicForcing.Menu.normSpend_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.SymbolicForcing.Menu.normSpend_zero
/-- info: 'Minerva.Intuit.SymbolicForcing.Menu.normSpend_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.SymbolicForcing.Menu.normSpend_add
/-- info: 'Minerva.Intuit.SymbolicForcing.Menu.normSpend_single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.SymbolicForcing.Menu.normSpend_single
/-- info: 'Minerva.Intuit.SymbolicForcing.Menu.spend_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.SymbolicForcing.Menu.spend_eq
/-- info: 'Minerva.Intuit.SymbolicForcing.phase_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.SymbolicForcing.phase_lt
/-- info: 'Minerva.Intuit.SymbolicForcing.phase_level_constant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.SymbolicForcing.phase_level_constant
/-- info: 'Minerva.Intuit.SymbolicForcing.level_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.SymbolicForcing.level_mono
/-- info: 'Minerva.Intuit.SymbolicForcing.encode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.SymbolicForcing.encode
/-- info: 'Minerva.Intuit.SymbolicForcing.decode_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.SymbolicForcing.decode_energy
/-- info: 'Minerva.Intuit.SymbolicForcing.decode_phase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.SymbolicForcing.decode_phase
/-- info: 'Minerva.Intuit.SymbolicForcing.decode_credit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.SymbolicForcing.decode_credit
/-- info: 'Minerva.Intuit.SymbolicForcing.decode_encode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.SymbolicForcing.decode_encode
/-- info: 'Minerva.Intuit.SymbolicForcing.cost_difference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.SymbolicForcing.cost_difference
/-- info: 'Minerva.Intuit.SymbolicForcing.normalize_accounting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.SymbolicForcing.normalize_accounting
/-- info: 'Minerva.Intuit.SymbolicForcing.path_phase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.SymbolicForcing.path_phase
/-- info: 'Minerva.Intuit.SymbolicForcing.normalized_realize_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.SymbolicForcing.normalized_realize_iff
