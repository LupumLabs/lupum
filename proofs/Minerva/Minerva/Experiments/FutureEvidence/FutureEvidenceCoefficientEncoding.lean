import MinervaOrder.FutureEvidenceCallablePairs

/-!
# Finite unit words in a supplied coefficient layout

Coverage keeps every non-root birth atom named without changing static and
fresh roles. Encoding preserves the entire native denotation and seed count.
-/

namespace MinervaOrder.FutureEvidence.Polynomial.Coefficients

open CategoryTheory Seeds Unrestricted.Callable
open scoped Classical

universe u

variable {Atom : Type u} [DecidableEq Atom] {static fresh : Nat} {root : Finset Atom}

namespace WordEncoding

def literal : Fin static ⊕ Fin fresh → Formula static fresh
  | .inl i => .const (some i)
  | .inr i => .var i

theorem literal_eval (i : Fin static ⊕ Fin fresh)
    (fixed : Fin static → Bool) (input : Fin fresh → Bool) :
    (literal i).eval fixed input = Sum.elim fixed input i := by
  cases i <;> rfl

def conjunction (layout : Layout Atom static fresh root) (birth : Finset Atom) :
    List (Fin static ⊕ Fin fresh) → Formula static fresh
  | [] => .const none
  | i :: rest => if layout.names i ∈ birth
      then .inter (literal i) (conjunction layout birth rest)
      else conjunction layout birth rest

theorem conjunction_eval (layout : Layout Atom static fresh root) (birth : Finset Atom)
    (indices : List (Fin static ⊕ Fin fresh))
    (fixed : Fin static → Bool) (input : Fin fresh → Bool) :
    (conjunction layout birth indices).eval fixed input = true ↔
      ∀ i ∈ indices, layout.names i ∈ birth → Sum.elim fixed input i = true := by
  induction indices with
  | nil => simp [conjunction, Formula.eval, Expr.truth, constantBits]
  | cons i rest ih =>
    by_cases member : layout.names i ∈ birth
    · simp only [conjunction, member, ↓reduceIte]
      change ((literal i).eval fixed input &&
        (conjunction layout birth rest).eval fixed input) = true ↔ _
      simp [Bool.and_eq_true, literal_eval, ih, member]
    · simp [conjunction, member, ih]

def indices (static fresh : Nat) : List (Fin static ⊕ Fin fresh) :=
  (List.finRange static).map Sum.inl ++ (List.finRange fresh).map Sum.inr

theorem mem_indices (i : Fin static ⊕ Fin fresh) : i ∈ indices static fresh := by
  cases i <;> simp [indices]

def seed (layout : Layout Atom static fresh root) (s : Seed (unitDisplay Atom) root) :
    Formula static fresh := conjunction layout s.birth (indices static fresh)

def Covered (layout : Layout Atom static fresh root) (s : Seed (unitDisplay Atom) root) : Prop :=
  ∀ a ∈ s.birth, a ∈ root ∨ ∃ i, layout.names i = a

theorem seed_eval (layout : Layout Atom static fresh root) (s : Seed (unitDisplay Atom) root)
    (covered : Covered layout s) {target : Finset Atom} (later : root ⊆ target) :
    (seed layout s).eval (fun i => decide (layout.names (.inl i) ∈ target))
      (fun i => decide (layout.names (.inr i) ∈ target)) = true ↔ s.birth ⊆ target := by
  rw [seed, conjunction_eval]
  have bits (i : Fin static ⊕ Fin fresh) :
      Sum.elim (fun i => decide (layout.names (.inl i) ∈ target))
        (fun i => decide (layout.names (.inr i) ∈ target)) i =
      decide (layout.names i ∈ target) := by cases i <;> rfl
  simp only [bits, decide_eq_true_eq]
  constructor
  · intro present a member
    rcases covered a member with atRoot | ⟨i, rfl⟩
    · exact later atRoot
    · exact present i (mem_indices i) member
  · intro included i _ member
    exact included member

def word (layout : Layout Atom static fresh root) :
    List (Seed (unitDisplay Atom) root) → Formula static fresh
  | [] => .empty
  | s :: rest => .union (seed layout s) (word layout rest)

theorem word_eval (layout : Layout Atom static fresh root) (w : List (Seed (unitDisplay Atom) root))
    (covered : ∀ s ∈ w, Covered layout s) {target : Finset Atom} (later : root ⊆ target) :
    (word layout w).eval (fun i => decide (layout.names (.inl i) ∈ target))
      (fun i => decide (layout.names (.inr i) ∈ target)) = true ↔
      ∃ s ∈ w, s.birth ⊆ target := by
  induction w with
  | nil => simp [word, Formula.eval, Expr.truth]
  | cons s rest ih =>
    change ((seed layout s).eval _ _ || (word layout rest).eval _ _) = true ↔ _
    rw [Bool.or_eq_true, seed_eval layout s (covered s (List.mem_cons_self ..)) later,
      ih (fun t member => covered t (List.mem_cons_of_mem _ member))]
    simp

theorem word_realizes (layout : Layout Atom static fresh root)
    (w : List (Seed (unitDisplay Atom) root)) (covered : ∀ s ∈ w, Covered layout s) :
    denote ((word layout w).word layout) = denote w := by
  classical
  apply Behavior.ext
  intro target f
  apply Finset.ext
  intro b
  have unit : b = PUnit.unit := Subsingleton.elim _ _
  subst b
  have member := (word layout w).mem_native layout (leOfHom f)
  rw [← Formula.word_realizes,
    show homOfLE (leOfHom f) = f from Subsingleton.elim _ _] at member
  refine member.trans ((word_eval layout w covered (leOfHom f)).trans ?_)
  rw [mem_denote]
  constructor
  · rintro ⟨s, present, later⟩
    exact ⟨s, present, later, Subsingleton.elim _ _⟩
  · rintro ⟨s, present, later, _⟩
    exact ⟨s, present, later⟩

theorem conjunction_wordLength (layout : Layout Atom static fresh root) (birth : Finset Atom)
    (indices : List (Fin static ⊕ Fin fresh)) :
    (conjunction layout birth indices).wordLength = 1 := by
  induction indices with
  | nil => rfl
  | cons i rest ih =>
    by_cases member : layout.names i ∈ birth
    · cases i <;> simp [conjunction, member, literal, Formula.wordLength, ih]
    · simp [conjunction, member, ih]

theorem word_wordLength (layout : Layout Atom static fresh root)
    (w : List (Seed (unitDisplay Atom) root)) : (word layout w).wordLength = w.length := by
  induction w with
  | nil => rfl
  | cons s rest ih =>
    simp [word, Formula.wordLength, seed, conjunction_wordLength, ih, Nat.add_comm]

theorem word_length (layout : Layout Atom static fresh root)
    (w : List (Seed (unitDisplay Atom) root)) :
    ((word layout w).word layout).length = w.length := by
  rw [Formula.word_length, word_wordLength]

end WordEncoding
end MinervaOrder.FutureEvidence.Polynomial.Coefficients

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.WordEncoding.literal_eval' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.WordEncoding.literal_eval

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.WordEncoding.conjunction_eval' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.WordEncoding.conjunction_eval

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.WordEncoding.mem_indices' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.WordEncoding.mem_indices

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.WordEncoding.seed_eval' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.WordEncoding.seed_eval

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.WordEncoding.word_eval' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.WordEncoding.word_eval

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.WordEncoding.word_realizes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.WordEncoding.word_realizes

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.WordEncoding.conjunction_wordLength' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.WordEncoding.conjunction_wordLength

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.WordEncoding.word_wordLength' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.WordEncoding.word_wordLength

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.WordEncoding.word_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.WordEncoding.word_length
