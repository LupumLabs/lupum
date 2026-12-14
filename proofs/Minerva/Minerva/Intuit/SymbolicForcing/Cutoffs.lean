import Minerva.Intuit.SymbolicForcing.NeutralMinima
import Mathlib.Algebra.Order.Monoid.WithTop
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Data.Finset.Lattice.Fold

/-! First-nonforcing cutoffs use tagged infinity. Neutral and first-acquisition
closure are finite table equations, including zero normalized acquisition cost. -/

namespace Minerva.Intuit.SymbolicForcing

open WeightedObserver

variable (menu : WeightedObserver.Menu) (nonempty : menu.demands.Nonempty)

/-- Subtract a residue only after adding the positive modulus. -/
def shift (r : Residue menu nonempty) (c : Nat) : Residue menu nonempty :=
  residue menu nonempty (r.val + Menu.delta menu nonempty - c % Menu.delta menu nonempty)

theorem shift_add (r : Residue menu nonempty) (c : Nat) :
    residue menu nonempty (c + (shift menu nonempty r c).val) = r := by
  let d := Menu.delta menu nonempty
  have dp : 0 < d := Menu.delta_positive menu nonempty
  have cm := Nat.mod_lt c dp
  have rm : r.val < d := r.isLt
  apply Fin.ext
  change (c + ((r.val + d - c % d) % d)) % d = r.val
  rw [Nat.add_mod, Nat.mod_mod]
  by_cases low : r.val < c % d
  · have small : r.val + d - c % d < d := by omega
    rw [Nat.mod_eq_of_lt small]
    have eq : c % d + (r.val + d - c % d) = r.val + d := by omega
    rw [eq, Nat.add_mod_right, Nat.mod_eq_of_lt rm]
  · have eq : r.val + d - c % d = (r.val - c % d) + d := by omega
    rw [eq, Nat.add_mod_right, Nat.mod_eq_of_lt (show r.val - c % d < d by omega)]
    have sum : c % d + (r.val - c % d) = r.val := by omega
    rw [sum, Nat.mod_eq_of_lt rm]

/-- The safe shift is exactly the residue of every nonnegative predecessor. -/
theorem shift_sum (r : Residue menu nonempty) (c x : Nat)
    (same : residue menu nonempty (c + x) = r) :
    residue menu nonempty x = shift menu nonempty r c := by
  have identity := shift_add menu nonempty r c
  have eq : Nat.ModEq (Menu.delta menu nonempty)
      (c + x) (c + (shift menu nonempty r c).val) := by
    have first := congrArg Fin.val same
    have second := congrArg Fin.val identity
    exact first.trans second.symm
  have canceled := eq.add_left_cancel' c
  apply Fin.ext
  exact canceled.trans (Nat.mod_eq_of_lt (shift menu nonempty r c).isLt)

theorem shift_sub (x c : Nat) (below : c ≤ x) :
    residue menu nonempty (x - c) = shift menu nonempty (residue menu nonempty x) c := by
  apply shift_sum menu nonempty _ c (x - c)
  rw [Nat.add_sub_of_le below]

abbrev finiteCut (n : Nat) : WithTop Nat := .some n

abbrev Row (Atom : Type*) := Finset Atom → Residue menu nonempty → WithTop Nat

def Row.Valid {Atom : Type*} (B : Row menu nonempty Atom) : Prop :=
  ∀ S r, (B S r).recTopCoe True (fun b => b % Menu.delta menu nonempty = r.val)

/-- Eliminate the finite payload check without searching over natural numbers. -/
theorem Row.Valid.finite_payload {Atom : Type*} {B : Row menu nonempty Atom}
    (valid : B.Valid menu nonempty) (S : Finset Atom) (r : Residue menu nonempty)
    (b : Nat) (equal : B S r = finiteCut b) : b % Menu.delta menu nonempty = r.val := by
  have checked := valid S r
  rw [equal] at checked
  exact checked

def good {Atom : Type*} (B : Row menu nonempty Atom) (S : Finset Atom) (x : Nat) : Prop :=
  finiteCut x < B S (residue menu nonempty x)

def bad {Atom : Type*} (F G : Row menu nonempty Atom) (S : Finset Atom) (x : Nat) : Prop :=
  good menu nonempty F S x ∧ G S (residue menu nonempty x) ≤ finiteCut x

def seedLift (C : NeutralCertificate menu nonempty) (r : Residue menu nonempty)
    (b : WithTop Nat) : WithTop Nat :=
  b.recTopCoe ⊤ (fun n => finiteCut (n + C.value (shift menu nonempty r n)))

def neutralCandidate {Atom : Type*} (C : NeutralCertificate menu nonempty)
    (F G : Row menu nonempty Atom) (S : Finset Atom)
    (r s : Residue menu nonempty) : WithTop Nat :=
  if G S s < F S s then seedLift menu nonempty C r (G S s) else ⊤

def neutralPredecessor {Atom : Type*} (C : NeutralCertificate menu nonempty)
    (F G : Row menu nonempty Atom) (S : Finset Atom) (r : Residue menu nonempty) : WithTop Nat :=
  Finset.univ.inf (neutralCandidate menu nonempty C F G S r)

variable {Atom : Type*} [Fintype Atom] [DecidableEq Atom]
variable (w : Cost Atom) (P : Phase)

def acquisitionCost (S T : Finset Atom) : Nat := level w menu P.lo T - level w menu P.lo S

def acquisitionPredecessor (B : Row menu nonempty Atom)
    (S : Finset Atom) (r : Residue menu nonempty) : WithTop Nat :=
  (Finset.univ \ S).inf fun a =>
    finiteCut (acquisitionCost menu w P S (insert a S)) +
      B (insert a S) (shift menu nonempty r (acquisitionCost menu w P S (insert a S)))

def ImpEquation (C : NeutralCertificate menu nonempty) (F G B : Row menu nonempty Atom) : Prop :=
  ∀ S r, B S r = min (neutralPredecessor menu nonempty C F G S r)
    (acquisitionPredecessor menu nonempty w P B S r)

/-- Pure arithmetic bad futures; this is a proof predicate, not an acceptance field. -/
def BadFuture (F G : Row menu nonempty Atom) (S : Finset Atom) (x : Nat) : Prop :=
  ∃ T y, S ⊆ T ∧ (∃ counts : menu.Counts,
    x = y + acquisitionCost menu w P S T + Menu.normSpend menu counts) ∧
    bad menu nonempty F G T y

def LocalPredecessor (F G : Row menu nonempty Atom) (S : Finset Atom) (x : Nat) : Prop :=
  ∃ y, (∃ counts : menu.Counts, x = y + Menu.normSpend menu counts) ∧
    bad menu nonempty F G S y

private theorem withTop_add_le (c x : Nat) (b : WithTop Nat) :
    finiteCut c + b ≤ finiteCut x ↔
      c ≤ x ∧ b ≤ finiteCut (x - c) := by
  cases b using WithTop.recTopCoe with
  | top => simp
  | coe b =>
    rw [← WithTop.coe_add c b, WithTop.coe_le_coe, WithTop.coe_le_coe]
    omega


private theorem residue_sub_same (x y : Nat) (below : y ≤ x)
    (same : residue menu nonempty x = residue menu nonempty y) :
    residue menu nonempty (x - y) = residue menu nonempty 0 := by
  have eq : Nat.ModEq (Menu.delta menu nonempty) x y := congrArg Fin.val same
  have diff := eq.sub below (Nat.le_refl y) (Nat.ModEq.rfl (a := y))
  apply Fin.ext
  simpa [Nat.ModEq] using diff

omit [Fintype Atom] [DecidableEq Atom] in
private theorem neutralCandidate_le_iff (C : NeutralCertificate menu nonempty)
    (F G : Row menu nonempty Atom) (S : Finset Atom) (r s : Residue menu nonempty) (x : Nat) :
    neutralCandidate menu nonempty C F G S r s ≤ finiteCut x ↔
      ∃ b : Nat, G S s = finiteCut b ∧ finiteCut b < F S s ∧
        b + C.value (shift menu nonempty r b) ≤ x := by
  classical
  unfold neutralCandidate
  by_cases seed : G S s < F S s
  · rw [if_pos seed]
    cases eq : G S s using WithTop.recTopCoe with
    | top => simp [eq] at seed
    | coe b =>
      rw [eq] at seed
      simp [seedLift, finiteCut, seed]
      change WithTop.some (b + C.value (shift menu nonempty r b)) ≤ WithTop.some x ↔ _
      exact WithTop.coe_le_coe (α := Nat)
  · rw [if_neg seed]
    constructor
    · simp
    · rintro ⟨b, eq, below, _⟩
      exact (seed (eq ▸ below)).elim

omit [Fintype Atom] [DecidableEq Atom] in
private theorem neutralPredecessor_exact (C : NeutralCertificate menu nonempty)
    (valid : C.Valid menu nonempty) (F G : Row menu nonempty Atom)
    (gv : G.Valid menu nonempty) (S : Finset Atom) (x : Nat) :
    neutralPredecessor menu nonempty C F G S (residue menu nonempty x) ≤ finiteCut x ↔
      LocalPredecessor menu nonempty F G S x := by
  classical
  rw [neutralPredecessor, Finset.inf_le_iff ((WithTop.coe_lt_top (α := Nat) x))]
  simp only [Finset.mem_univ, true_and, neutralCandidate_le_iff]
  constructor
  · rintro ⟨s, b, eq, seed, bound⟩
    have below : b ≤ x := by omega
    have res : residue menu nonempty b = s := by
      apply Fin.ext
      exact gv.finite_payload menu nonempty S s b eq
    have shifted := shift_sub menu nonempty x b below
    have value : C.value (residue menu nonempty (x - b)) ≤ x - b := by
      rw [shifted]
      omega
    obtain ⟨counts, spend⟩ := (neutral_minima_exact menu nonempty C valid (x - b)).mpr value
    refine ⟨b, ⟨counts, by omega⟩, ?_⟩
    exact ⟨by simpa [good, res] using seed, by simp [res, eq]⟩
  · rintro ⟨y, ⟨counts, budget⟩, fy, gy⟩
    obtain ⟨b, eq, below⟩ := WithTop.le_coe_iff.mp gy
    have res : residue menu nonempty b = residue menu nonempty y := by
      apply Fin.ext
      exact gv.finite_payload menu nonempty S (residue menu nonempty y) b eq
    have zero := residue_sub_same menu nonempty y b below res.symm
    have affordable : C.value (residue menu nonempty (y - b)) ≤ y - b := by
      rw [zero, valid.zero]
      omega
    obtain ⟨tail, tailSpend⟩ := (neutral_minima_exact menu nonempty C valid (y - b)).mpr affordable
    have spend : Menu.normSpend menu (counts + tail) = x - b := by
      rw [Menu.normSpend_add, tailSpend]
      omega
    have bound := neutral_lower_bound menu nonempty C valid (counts + tail)
    rw [spend, shift_sub menu nonempty x b (by omega)] at bound
    refine ⟨residue menu nonempty y, b, eq, ?_, ?_⟩
    · exact lt_of_le_of_lt (WithTop.coe_le_coe.mpr below) fy
    · omega

include nonempty in
omit [Fintype Atom] [DecidableEq Atom] in
private theorem acquisitionCost_add {S U T : Finset Atom} (first : S ⊆ U) (second : U ⊆ T) :
    acquisitionCost menu w P S T =
      acquisitionCost menu w P S U + acquisitionCost menu w P U T := by
  have one := level_mono w menu nonempty P.lo first
  have two := level_mono w menu nonempty P.lo second
  unfold acquisitionCost
  omega

omit [Fintype Atom] in
private theorem badFuture_split (F G : Row menu nonempty Atom) (S : Finset Atom) (x : Nat) :
    BadFuture menu nonempty w P F G S x ↔
      LocalPredecessor menu nonempty F G S x ∨
      ∃ a, a ∉ S ∧ acquisitionCost menu w P S (insert a S) ≤ x ∧
        BadFuture menu nonempty w P F G (insert a S)
          (x - acquisitionCost menu w P S (insert a S)) := by
  constructor
  · rintro ⟨T, y, nested, ⟨counts, budget⟩, bad⟩
    by_cases equal : S = T
    · left
      subst T
      exact ⟨y, ⟨counts, by simpa [acquisitionCost] using budget⟩, bad⟩
    · obtain ⟨a, missing, next⟩ := Finset.ssubset_iff.mp
        (Finset.ssubset_iff_subset_ne.mpr ⟨nested, equal⟩)
      have cost := acquisitionCost_add menu nonempty w P (Finset.subset_insert a S) next
      right
      refine ⟨a, missing, by omega, T, y, next, ⟨counts, ?_⟩, bad⟩
      omega
  · rintro (⟨y, ⟨counts, budget⟩, bad⟩ | ⟨a, _, below, T, y, nested, ⟨counts, budget⟩, bad⟩)
    · exact ⟨S, y, Finset.Subset.refl S, ⟨counts, by simpa [acquisitionCost] using budget⟩, bad⟩
    · have cost := acquisitionCost_add menu nonempty w P (Finset.subset_insert a S) nested
      exact ⟨T, y, (Finset.subset_insert a S).trans nested, ⟨counts, by omega⟩, bad⟩

/-- The finite recurrence closes every implication failure, at arbitrary credit. -/
theorem imp_equation_exact (C : NeutralCertificate menu nonempty) (cv : C.Valid menu nonempty)
    (F G B : Row menu nonempty Atom) (gv : G.Valid menu nonempty)
    (equation : ImpEquation menu nonempty w P C F G B) (S : Finset Atom) (x : Nat) :
    B S (residue menu nonempty x) ≤ finiteCut x ↔
      BadFuture menu nonempty w P F G S x := by
  classical
  have prove : ∀ n, ∀ S : Finset Atom, (Finset.univ \ S).card = n → ∀ x,
      B S (residue menu nonempty x) ≤ finiteCut x ↔
        BadFuture menu nonempty w P F G S x := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro S size x
      rw [equation S (residue menu nonempty x), min_le_iff,
        neutralPredecessor_exact menu nonempty C cv F G gv, badFuture_split menu nonempty w P]
      apply or_congr Iff.rfl
      rw [acquisitionPredecessor, Finset.inf_le_iff ((WithTop.coe_lt_top (α := Nat) x))]
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, withTop_add_le]
      constructor
      · rintro ⟨a, missing, below, bound⟩
        have smaller : (Finset.univ \ insert a S).card < n := by
          rw [← size]
          have strict : Finset.univ \ insert a S ⊂ Finset.univ \ S := by
            apply Finset.ssubset_iff_subset_ne.mpr
            constructor
            · intro b member
              simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, true_and, not_or] at *
              exact member.2
            · intro equal
              have member : a ∈ Finset.univ \ S := by simp [missing]
              rw [← equal] at member
              simp at member
          exact Finset.card_lt_card strict
        rw [← shift_sub menu nonempty x _ below] at bound
        exact ⟨a, missing, below, (ih _ smaller (insert a S) rfl _).mp bound⟩
      · rintro ⟨a, missing, below, future⟩
        have smaller : (Finset.univ \ insert a S).card < n := by
          rw [← size]
          have removed : Finset.univ \ insert a S = (Finset.univ \ S).erase a := by
            ext b; simp
          rw [removed]
          exact Finset.card_erase_lt_of_mem (by simp [missing])
        refine ⟨a, missing, below, ?_⟩
        rw [← shift_sub menu nonempty x _ below]
        exact (ih _ smaller (insert a S) rfl _).mpr future
  exact prove (Finset.univ \ S).card S rfl x


open MinervaOrder.Intuitionistic

universe v r
variable {State : Type v} {Return : Type r} (e : Execution Atom State Return)

def RowCorrect (covered : e.Covered w) (formula : Formula Atom)
    (B : Row menu nonempty Atom) : Prop := ∀ source : State,
  P.InScope w menu (e.present source) (e.credit source) →
  ((e.model w covered).Forces ⟨source⟩ formula ↔
    good menu nonempty B (e.present source) (e.credit source / Menu.modulus menu))

private theorem actual_bad_future_iff (policy : e.GlobalMenu w menu) (uniform : e.Uniform w)
    (pv : P.Valid w menu) (left right : Formula Atom) (F G : Row menu nonempty Atom)
    (fc : RowCorrect menu nonempty w P e policy.covered left F)
    (gc : RowCorrect menu nonempty w P e policy.covered right G)
    (source : State) (scope : P.InScope w menu (e.present source) (e.credit source)) :
    BadFuture menu nonempty w P F G (e.present source) (e.credit source / Menu.modulus menu) ↔
      ¬ (e.model w policy.covered).Forces ⟨source⟩ (.imp left right) := by
  classical
  let rho := phase w menu (e.present source) (e.credit source)
  have rhoLt : rho < Menu.modulus menu := phase_lt w menu nonempty _ _
  have inside : P.lo ≤ rho ∧ rho < P.hi := scope
  constructor
  · rintro ⟨T, y, nested, ⟨counts, budget⟩, goodLeft, badRight⟩
    let j := decode w menu rho T y
    have same : phase w menu (e.present source) (e.credit source) = phase w menu T j :=
      (decode_phase w menu nonempty rhoLt T y).symm
    have coordinateBudget : e.credit source / Menu.modulus menu = j / Menu.modulus menu +
        (level w menu (phase w menu (e.present source) (e.credit source)) T -
          level w menu (phase w menu (e.present source) (e.credit source)) (e.present source)) +
        Menu.normSpend menu counts := by
      rw [decode_credit w menu nonempty rhoLt,
        ← phase_level_constant w menu nonempty P pv inside T,
        ← phase_level_constant w menu nonempty P pv inside (e.present source)]
      exact budget
    obtain ⟨target, receipts, path, mask, credit⟩ :=
      (normalized_realize_iff w menu e policy uniform nonempty source T j).mpr
        ⟨nested, same, counts, coordinateBudget⟩
    have targetScope : P.InScope w menu (e.present target) (e.credit target) := by
      change P.lo ≤ phase w menu (e.present target) (e.credit target) ∧
        phase w menu (e.present target) (e.credit target) < P.hi
      rw [mask, credit, ← same]
      exact scope
    have forceLeft : (e.model w policy.covered).Forces ⟨target⟩ left := by
      apply (fc target targetScope).mpr
      rw [mask, credit, decode_credit w menu nonempty rhoLt]
      exact goodLeft
    have notRight : ¬ (e.model w policy.covered).Forces ⟨target⟩ right := by
      intro forced
      have value := (gc target targetScope).mp forced
      rw [mask, credit, decode_credit w menu nonempty rhoLt] at value
      exact not_lt_of_ge badRight value
    intro forced
    exact notRight (forced ⟨target⟩ path.reach forceLeft)
  · intro notForced
    change ¬ (∀ target : e.World, e.calls.Reach source target.state →
      (e.model w policy.covered).Forces target left →
        (e.model w policy.covered).Forces target right) at notForced
    obtain ⟨target, failure⟩ := not_forall.mp notForced
    obtain ⟨future, failure⟩ := Classical.not_imp.mp failure
    obtain ⟨forceLeft, notRight⟩ := Classical.not_imp.mp failure
    obtain ⟨receipts, path⟩ := e.calls.reach_iff_path.mp future
    obtain ⟨nested, same, counts, budget⟩ :=
      (normalized_realize_iff w menu e policy uniform nonempty source
        (e.present target.state) (e.credit target.state)).mp
        ⟨target.state, receipts, path, rfl, rfl⟩
    have targetScope : P.InScope w menu (e.present target.state) (e.credit target.state) := by
      change P.lo ≤ phase w menu (e.present target.state) (e.credit target.state) ∧
        phase w menu (e.present target.state) (e.credit target.state) < P.hi
      rw [← same]
      exact scope
    have goodLeft := (fc target.state targetScope).mp forceLeft
    have badRight : G (e.present target.state)
        (residue menu nonempty (e.credit target.state / Menu.modulus menu)) ≤
        finiteCut (e.credit target.state / Menu.modulus menu) := by
      apply le_of_not_gt
      intro good
      exact notRight ((gc target.state targetScope).mpr good)
    rw [← phase_level_constant w menu nonempty P pv inside (e.present target.state),
      ← phase_level_constant w menu nonempty P pv inside (e.present source)] at budget
    exact ⟨e.present target.state, e.credit target.state / Menu.modulus menu,
      nested, ⟨counts, budget⟩, goodLeft, badRight⟩

/-- Finite closure equations give exact implication semantics at every actual source. -/
theorem imp_forces_iff (policy : e.GlobalMenu w menu) (uniform : e.Uniform w)
    (pv : P.Valid w menu) (C : NeutralCertificate menu nonempty) (cv : C.Valid menu nonempty)
    (left right : Formula Atom) (F G B : Row menu nonempty Atom) (gv : G.Valid menu nonempty)
    (fc : RowCorrect menu nonempty w P e policy.covered left F)
    (gc : RowCorrect menu nonempty w P e policy.covered right G)
    (equation : ImpEquation menu nonempty w P C F G B)
    (source : State) (scope : P.InScope w menu (e.present source) (e.credit source)) :
    (e.model w policy.covered).Forces ⟨source⟩ (.imp left right) ↔
      good menu nonempty B (e.present source) (e.credit source / Menu.modulus menu) := by
  classical
  rw [good, lt_iff_not_ge, imp_equation_exact menu nonempty w P C cv F G B gv equation,
    actual_bad_future_iff menu nonempty w P e policy uniform pv left right F G fc gc source scope]
  exact (not_not).symm

end Minerva.Intuit.SymbolicForcing

/-- info: 'Minerva.Intuit.SymbolicForcing.shift_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.SymbolicForcing.shift_add
/-- info: 'Minerva.Intuit.SymbolicForcing.shift_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.SymbolicForcing.shift_sum
/-- info: 'Minerva.Intuit.SymbolicForcing.shift_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.SymbolicForcing.shift_sub
/-- info: 'Minerva.Intuit.SymbolicForcing.Row.Valid.finite_payload' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.SymbolicForcing.Row.Valid.finite_payload
/-- info: 'Minerva.Intuit.SymbolicForcing.imp_equation_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.SymbolicForcing.imp_equation_exact
/-- info: 'Minerva.Intuit.SymbolicForcing.imp_forces_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.SymbolicForcing.imp_forces_iff
