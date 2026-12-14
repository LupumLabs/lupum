import MinervaOrder.UnitEnvelope

/-! A small executable envelope synthesis fragment. Mathematical constants and
coordinate reads compose through min, max, and saturated addition. Targets are
bounded and inflationary by construction. This syntax has no wrapping arithmetic, effects, or guards.
An extracted evaluator still needs a proof that it denotes the synthesized target. -/
namespace MinervaOrder.EnvelopeExpr
open MinervaOrder.SignedEnvelope MinervaOrder.UnitEnvelope

inductive Expr (ι : Type*) where
  | constant : ℕ → Expr ι
  | coordinate : ι → Expr ι
  | min : Expr ι → Expr ι → Expr ι
  | max : Expr ι → Expr ι → Expr ι
  | satAdd : ℕ → Expr ι → Expr ι → Expr ι
  deriving DecidableEq

namespace Expr
variable {ι : Type*}

def eval : Expr ι → (ι → ℕ) → ℕ
  | .constant c, _ => c
  | .coordinate i, x => x i
  | .min a b, x => Nat.min (a.eval x) (b.eval x)
  | .max a b, x => Nat.max (a.eval x) (b.eval x)
  | .satAdd cap a b, x => Nat.min cap (a.eval x + b.eval x)

def reads [DecidableEq ι] : Expr ι → Finset ι
  | .constant _ => ∅
  | .coordinate i => {i}
  | .min a b => a.reads ∪ b.reads
  | .max a b => a.reads ∪ b.reads
  | .satAdd _ a b => a.reads ∪ b.reads

/-- The syntactic read set bounds all value dependencies. -/
theorem eval_agree [DecidableEq ι] (e : Expr ι) {x y : ι → ℕ}
    (h : ∀ i ∈ e.reads, x i = y i) : e.eval x = e.eval y := by
  induction e with
  | constant c => rfl
  | coordinate i => exact h i (by simp [reads])
  | min a b ha hb =>
    exact congrArg₂ Nat.min (ha (fun i hi => h i (by simp [reads, hi])))
      (hb (fun i hi => h i (by simp [reads, hi])))
  | max a b ha hb =>
    exact congrArg₂ Nat.max (ha (fun i hi => h i (by simp [reads, hi])))
      (hb (fun i hi => h i (by simp [reads, hi])))
  | satAdd cap a b ha hb =>
    exact congrArg (Nat.min cap) (congrArg₂ Nat.add
      (ha (fun i hi => h i (by simp [reads, hi])))
      (hb (fun i hi => h i (by simp [reads, hi]))))

/-- Clamp intervals are ordered at construction; evaluation uses the shared min/max semantics. -/
def clamp (lo hi : ℕ) (_ : lo ≤ hi) (e : Expr ι) : Expr ι :=
  .min (.constant hi) (.max (.constant lo) e)

theorem eval_clamp_bounds (lo hi : ℕ) (h : lo ≤ hi) (e : Expr ι) (x : ι → ℕ) :
    lo ≤ (clamp lo hi h e).eval x ∧ (clamp lo hi h e).eval x ≤ hi :=
  ⟨le_min h (le_max_left _ _), min_le_left _ _⟩

/-- Every admitted expression is monotone under ordinary natural arithmetic. -/
theorem eval_monotone (e : Expr ι) : Monotone e.eval := by
  intro x y hxy
  induction e with
  | constant c => exact le_rfl
  | coordinate i => exact hxy i
  | min a b ha hb => exact min_le_min ha hb
  | max a b ha hb => exact max_le_max ha hb
  | satAdd cap a b ha hb => exact min_le_min le_rfl (Nat.add_le_add ha hb)
end Expr

variable {ι : Type*} [DecidableEq ι] {h : ι → ℕ}

/-- The wrapper fixes the bounded, inflationary semantics of the expression family. -/
def target (exprs : ι → Expr ι) : Net h := fun x =>
  ⟨fun i => max (x.1 i) (min (h i) ((exprs i).eval x.1)),
    fun i => max_le (x.2 i) (min_le_left _ _)⟩

/-- Positive reads and positive self retention are the only permitted raw arcs. -/
def infer (exprs : ι → Expr ι) : Envelope ι :=
  fun j i sign => sign = 1 ∧ (j = i ∨ j ∈ (exprs i).reads)

/-- Synthesis constructs a raw containment proof for the exact wrapped denotation. -/
theorem certificate (exprs : ι → Expr ι) : RawCertificate (infer exprs) (target (h := h) exprs) := by
  refine ⟨fun x i => le_max_left _ _, ?_⟩
  rintro j i sign ⟨x, hj, hs⟩
  have hm : (target exprs x).1 i ≤ (target exprs (raise x j hj)).1 i :=
    max_le_max (le_raise x j hj i)
      (min_le_min le_rfl ((exprs i).eval_monotone (le_raise x j hj)))
  rcases hs with ⟨rfl, hlt⟩ | ⟨rfl, hlt⟩
  · refine ⟨rfl, ?_⟩
    by_contra hn
    have hji : j ≠ i := fun he => hn (Or.inl he)
    have hread : j ∉ (exprs i).reads := fun he => hn (Or.inr he)
    have he : (exprs i).eval x.1 = (exprs i).eval (raise x j hj).1 := by
      apply Expr.eval_agree
      intro k hk
      exact (raise_apply_ne x hj (fun he => hread (he ▸ hk))).symm
    have heq : (target exprs (raise x j hj)).1 i = (target exprs x).1 i := by
      simp only [target, raise_apply_ne x hj (Ne.symm hji), he]
    exact (ne_of_lt hlt) heq.symm
  · exact False.elim (not_lt_of_ge hm hlt)

/-- Every inferred envelope passes the abstract admission rule. -/
theorem infer_safe (exprs : ι → Expr ι) : Safe (infer exprs) := by
  intro j i _ ha
  exact False.elim ((by decide : (-1 : ℤˣ) ≠ 1) ha.1)

omit [DecidableEq ι] in
/-- Constant expressions specialize exactly to fixed-input pointwise merge. -/
theorem constants_target (incoming : Box h) :
    target (fun i => Expr.constant (incoming.1 i)) = joinTarget incoming := by
  funext x
  apply Subtype.ext
  funext i
  simp [target, Expr.eval, joinTarget, Nat.min_eq_right (incoming.2 i)]

/-- The synthesized envelope for a constant family is exactly the diagonal one. -/
theorem constants_infer (values : ι → ℕ) :
    infer (fun i => Expr.constant (values i)) = diagonalEnvelope := by
  funext j i sign
  simp [infer, Expr.reads, diagonalEnvelope, and_comm]

/-- info: 'MinervaOrder.EnvelopeExpr.Expr.eval_agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.EnvelopeExpr.Expr.eval_agree

/-- info: 'MinervaOrder.EnvelopeExpr.Expr.eval_clamp_bounds' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.EnvelopeExpr.Expr.eval_clamp_bounds

/-- info: 'MinervaOrder.EnvelopeExpr.Expr.eval_monotone' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.EnvelopeExpr.Expr.eval_monotone

/-- info: 'MinervaOrder.EnvelopeExpr.certificate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.EnvelopeExpr.certificate

/-- info: 'MinervaOrder.EnvelopeExpr.infer_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.EnvelopeExpr.infer_safe

/-- info: 'MinervaOrder.EnvelopeExpr.constants_target' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.EnvelopeExpr.constants_target

/-- info: 'MinervaOrder.EnvelopeExpr.constants_infer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.EnvelopeExpr.constants_infer

end MinervaOrder.EnvelopeExpr
