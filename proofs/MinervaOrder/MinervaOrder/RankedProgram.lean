import MinervaOrder.RankedDemand
import MinervaOrder.EnvelopeExpr

/-!
# Literal ranked-demand programs

Demand uses the shared monotone numeric syntax. Guards are total Boolean
expressions with no monotonicity obligation. Explicit blockers refer to the
same globally resolved demand vector; a strict global rank constructs semantic
evidence. This is a Lean denotation and producer, not a Rust checker.
-/

namespace MinervaOrder.RankedProgram

open MinervaOrder.SignedEnvelope MinervaOrder.FairClosure MinervaOrder.RankedDemand
open MinervaOrder.EnvelopeExpr

inductive Guard (ι : Type*) where
  | constant : Bool → Guard ι
  | le : Expr ι → Expr ι → Guard ι
  | eq : Expr ι → Expr ι → Guard ι
  | not : Guard ι → Guard ι
  | and : Guard ι → Guard ι → Guard ι
  | or : Guard ι → Guard ι → Guard ι
  deriving DecidableEq

def Guard.eval {ι : Type*} : Guard ι → (ι → ℕ) → Bool
  | .constant b, _ => b
  | .le a b, s => decide (a.eval s ≤ b.eval s)
  | .eq a b, s => decide (a.eval s = b.eval s)
  | .not a, s => !(a.eval s)
  | .and a b, s => a.eval s && b.eval s
  | .or a b, s => a.eval s || b.eval s

structure Row (ι : Type*) where
  demand : Expr ι
  guard : Guard ι
  blockers : Finset ι

abbrev Program (ι : Type*) := ι → Row ι

variable {ι : Type*} {h : ι → ℕ}

def demand (p : Program ι) : Net h := fun s =>
  ⟨fun i => min (h i) ((p i).demand.eval s.1), fun _ => min_le_left _ _⟩

def released (p : Program ι) (s : Box h) (i : ι) : Bool :=
  (p i).guard.eval s.1 || decide (∀ j ∈ (p i).blockers, (demand p s).1 j ≤ s.1 j)

def target (p : Program ι) : Net h := fun s =>
  ⟨fun i => if released p s i then max (s.1 i) ((demand p s).1 i) else s.1 i,
    fun i => by
      change (if released p s i then max (s.1 i) ((demand p s).1 i) else s.1 i) ≤ h i
      split_ifs
      · exact max_le (s.2 i) ((demand p s).2 i)
      · exact s.2 i⟩

/-- Numeric dependencies may cycle; every blocking edge strictly lowers this one rank. -/
def Ranked (p : Program ι) (rank : ι → ℕ) : Prop :=
  ∀ i j, j ∈ (p i).blockers → rank j < rank i

theorem demand_monotone (p : Program ι) : Monotone (demand (h := h) p) :=
  fun _ _ hab i => min_le_min le_rfl ((p i).demand.eval_monotone hab)

theorem target_inflationary (p : Program ι) : Inflationary (target (h := h) p) := by
  intro s i
  change s.1 i ≤ if released p s i then max (s.1 i) ((demand p s).1 i) else s.1 i
  split_ifs
  · exact le_max_left _ _
  · exact le_rfl

theorem enabled_iff (p : Program ι) (s : Box h) (i : ι) :
    Enabled (target p) s i ↔ Deficit (demand p) s i ∧ released p s i = true := by
  simp only [Enabled, target, Deficit]
  split_ifs with hr <;> simp [hr]

theorem certificate (p : Program ι) {rank : ι → ℕ} (hr : Ranked p rank) :
    Certificate (target (h := h) p) (demand p) rank where
  inflationary := target_inflationary p
  support s i he := ((enabled_iff p s i).mp he).1
  descent s i hd hn := by
    classical
    have hblocked : ∃ j ∈ (p i).blockers, Deficit (demand p) s j := by
      by_contra hnone
      have hall : ∀ j ∈ (p i).blockers, (demand p s).1 j ≤ s.1 j := by
        intro j hj
        exact Nat.le_of_not_lt (fun hdef => hnone ⟨j, hj, hdef⟩)
      apply hn
      apply (enabled_iff p s i).mpr
      exact ⟨hd, by simp only [released, Bool.or_eq_true, decide_eq_true_eq]; exact Or.inr hall⟩
    obtain ⟨j, hj, hdj⟩ := hblocked
    exact ⟨j, hr i j hj, hdj⟩

variable [DecidableEq ι]

theorem leastClosure [Fintype ι] (p : Program ι) {rank : ι → ℕ} (hr : Ranked p rank)
    (s : Box h) : LeastClosure (unit (target p)) s :=
  (certificate p hr).leastClosure (demand_monotone p) s

/-- Completion is checked at the supplied endpoint, independent of schedule fairness. -/
theorem observed_completion (p : Program ι) {rank : ι → ℕ} (hr : Ranked p rank)
    (w : List ι) (s : Box h) (ht : target p (stepWord (unit (target p)) w s) =
      stepWord (unit (target p)) w s) :
    LeastCommonFixed (unit (target p)) s (stepWord (unit (target p)) w s) :=
  (certificate p hr).observed_completion (demand_monotone p) ⟨w, rfl⟩ ht

end MinervaOrder.RankedProgram

/-- info: 'MinervaOrder.RankedProgram.demand_monotone' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RankedProgram.demand_monotone

/-- info: 'MinervaOrder.RankedProgram.target_inflationary' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RankedProgram.target_inflationary

/-- info: 'MinervaOrder.RankedProgram.enabled_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RankedProgram.enabled_iff

/-- info: 'MinervaOrder.RankedProgram.certificate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RankedProgram.certificate

/-- info: 'MinervaOrder.RankedProgram.leastClosure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RankedProgram.leastClosure

/-- info: 'MinervaOrder.RankedProgram.observed_completion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RankedProgram.observed_completion
