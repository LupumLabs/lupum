import Minerva.Experiments.FutureEvidence.FutureEvidenceCoefficientBounds
import Mathlib.Data.List.Sublists

/-!+# Finite representatives of static coefficient sections

Positive disjunctive normal forms cover every static formula. Enumeration keeps
redundant rows and equivalent formulas; its bound counts emitted candidates.
-/

namespace MinervaOrder.FutureEvidence.Polynomial.Coefficients

variable {static fresh : Nat}

theorem Formula.eval_static_mono (p : Formula static fresh) (input : Fin fresh → Bool)
    {lower upper : Fin static → Bool} (below : ∀ i, lower i ≤ upper i) :
    p.eval lower input ≤ p.eval upper input := by
  induction p with
  | var _ | empty => exact le_refl _
  | const c => cases c with
    | none => exact le_refl _
    | some i => exact below i
  | union p q hp hq => exact sup_le_sup hp hq
  | inter p q hp hq => exact inf_le_inf hp hq

namespace StaticSections

def monomialFrom (bits : Fin static → Bool) : List (Fin static) → Formula static 0
  | [] => .const none
  | i :: rest => if bits i then .inter (.const (some i)) (monomialFrom bits rest)
      else monomialFrom bits rest

theorem monomialFrom_eval (bits fixed : Fin static → Bool) (indices : List (Fin static))
    (input : Fin 0 → Bool) :
    (monomialFrom bits indices).eval fixed input = true ↔
      ∀ i ∈ indices, bits i = true → fixed i = true := by
  induction indices with
  | nil => simp [monomialFrom, Formula.eval, Expr.truth, constantBits]
  | cons i rest ih =>
    cases value : bits i <;>
      simp_all [monomialFrom, Formula.eval, Expr.truth, constantBits]

def monomial (bits : Fin static → Bool) : Formula static 0 :=
  monomialFrom bits (List.finRange static)

theorem monomial_eval (bits fixed : Fin static → Bool) (input : Fin 0 → Bool) :
    (monomial bits).eval fixed input = true ↔ ∀ i, bits i ≤ fixed i := by
  simp [monomial, monomialFrom_eval, Bool.le_iff_imp]

def ofRows : List (Fin static → Bool) → Formula static 0
  | [] => .empty
  | bits :: rest => .union (monomial bits) (ofRows rest)

theorem ofRows_eval (rows : List (Fin static → Bool)) (fixed : Fin static → Bool)
    (input : Fin 0 → Bool) :
    (ofRows rows).eval fixed input = true ↔ ∃ bits ∈ rows, ∀ i, bits i ≤ fixed i := by
  induction rows with
  | nil => simp [ofRows, Formula.eval, Expr.truth]
  | cons bits rest ih =>
    change ((monomial bits).eval fixed input || (ofRows rest).eval fixed input) = true ↔ _
    simp only [Bool.or_eq_true, monomial_eval, ih, List.mem_cons, exists_eq_or_imp]

def enumerate (static : Nat) : List (Formula static 0) :=
  (patterns static).sublists.map ofRows

def normalize (p : Formula static 0) : Formula static 0 :=
  ofRows ((patterns static).filter (fun bits => p.eval bits Fin.elim0))

theorem normalize_equivalent (p : Formula static 0) : Formula.Equivalent (normalize p) p := by
  intro fixed input
  have input_eq : input = Fin.elim0 := by funext i; exact Fin.elim0 i
  subst input
  apply Bool.eq_iff_iff.mpr
  rw [normalize, ofRows_eval]
  constructor
  · rintro ⟨bits, member, below⟩
    have true_at_bits := (List.mem_filter.mp member).2
    exact Bool.le_iff_imp.mp (p.eval_static_mono Fin.elim0 below) true_at_bits
  · intro present
    exact ⟨fixed, List.mem_filter.mpr ⟨patterns_complete fixed, present⟩, fun _ => le_refl _⟩

theorem normalize_mem (p : Formula static 0) : normalize p ∈ enumerate static := by
  apply List.mem_map.mpr
  exact ⟨_, List.mem_sublists.mpr List.filter_sublist, rfl⟩

theorem normalize_eval (p : Formula static 0) (fixed : Fin static → Bool)
    (input : Fin 0 → Bool) : (normalize p).eval fixed input = p.eval fixed input :=
  normalize_equivalent p fixed input

theorem enumerate_complete (p : Formula static 0) :
    ∃ q ∈ enumerate static, Formula.Equivalent q p :=
  ⟨normalize p, normalize_mem p, normalize_equivalent p⟩

theorem enumerate_length (static : Nat) : (enumerate static).length = 2 ^ (2 ^ static) := by
  simp [enumerate, List.length_sublists, patterns_length]

theorem monomialFrom_wordLength (bits : Fin static → Bool) (indices : List (Fin static)) :
    (monomialFrom bits indices).wordLength = 1 := by
  induction indices with
  | nil => rfl
  | cons i rest ih =>
    cases value : bits i <;> simp [monomialFrom, value, Formula.wordLength, ih]

theorem ofRows_wordLength (rows : List (Fin static → Bool)) :
    (ofRows rows).wordLength = rows.length := by
  induction rows with
  | nil => rfl
  | cons bits rest ih =>
    simp [ofRows, Formula.wordLength, monomial, monomialFrom_wordLength, ih, Nat.add_comm]

theorem normalize_wordLength (p : Formula static 0) : (normalize p).wordLength ≤ 2 ^ static := by
  rw [normalize, ofRows_wordLength, ← patterns_length static]
  exact List.length_filter_le _ _

theorem normalize_word {Atom : Type*} [DecidableEq Atom] {root : Finset Atom}
    (p : Formula static 0) (layout : Layout Atom static 0 root) :
    Seeds.denote ((normalize p).word layout) = Seeds.denote (p.word layout) :=
  ((normalize p).word_eq_iff p layout).mpr (normalize_equivalent p)

end StaticSections
end MinervaOrder.FutureEvidence.Polynomial.Coefficients

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Formula.eval_static_mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Formula.eval_static_mono

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.StaticSections.monomialFrom_eval' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.StaticSections.monomialFrom_eval

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.StaticSections.monomial_eval' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.StaticSections.monomial_eval

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.StaticSections.ofRows_eval' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.StaticSections.ofRows_eval

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.StaticSections.normalize_equivalent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.StaticSections.normalize_equivalent

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.StaticSections.normalize_mem' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.StaticSections.normalize_mem

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.StaticSections.normalize_eval' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.StaticSections.normalize_eval

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.StaticSections.enumerate_complete' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.StaticSections.enumerate_complete

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.StaticSections.enumerate_length' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.StaticSections.enumerate_length

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.StaticSections.monomialFrom_wordLength' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.StaticSections.monomialFrom_wordLength

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.StaticSections.ofRows_wordLength' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.StaticSections.ofRows_wordLength

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.StaticSections.normalize_wordLength' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.StaticSections.normalize_wordLength

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.StaticSections.normalize_word' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.StaticSections.normalize_word
