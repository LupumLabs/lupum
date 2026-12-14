import MinervaOrder.ThresholdPartition

/-!
# Admitted threshold programs and their quotient

The syntax observes only constant thresholds, with arbitrary Boolean negation.
Each immutable program owns its heights and one unit action per coordinate.
Cuts are derived from every guard; admission is constructive, not a claim about
an arbitrary circuit. The quotient uses the existing bounded-box unit semantics.
-/

namespace MinervaOrder.Threshold

open MinervaOrder.SignedEnvelope MinervaOrder.FairClosure

/-- Explicit constant observations; relative values and raw bits are absent. -/
inductive Guard (ι : Type*) where
  | const : Bool → Guard ι
  | threshold : ι → ℕ → Guard ι
  | neg : Guard ι → Guard ι
  | conj : Guard ι → Guard ι → Guard ι
  | disj : Guard ι → Guard ι → Guard ι
  deriving DecidableEq

namespace Guard

variable {ι : Type*} [DecidableEq ι] {h : ι → ℕ}

def eval : Guard ι → (ι → ℕ) → Bool
  | .const b, _ => b
  | .threshold j t, x => decide (t ≤ x j)
  | .neg e, x => !(e.eval x)
  | .conj e f, x => e.eval x && f.eval x
  | .disj e f, x => e.eval x || f.eval x

/-- Syntactic collection includes observations under negation. -/
def thresholds : Guard ι → ι → List ℕ
  | .const _, _ => []
  | .threshold j t, k => if k = j then [t] else []
  | .neg e, k => e.thresholds k
  | .conj e f, k => e.thresholds k ++ f.thresholds k
  | .disj e f, k => e.thresholds k ++ f.thresholds k

/-- Trivial atoms become constants; all others become ordinal comparisons. -/
def translate (C : ∀ j, Partition (h j)) : Guard ι → Guard ι
  | .const b => .const b
  | .threshold j t =>
      if t = 0 then .const true
      else if h j < t then .const false else .threshold j ((C j).index t)
  | .neg e => .neg (translate C e)
  | .conj e f => .conj (translate C e) (translate C f)
  | .disj e f => .disj (translate C e) (translate C f)

/-- Validity for an arbitrary partition; normalized programs prove it below. -/
def Admitted (C : ∀ j, Partition (h j)) (e : Guard ι) : Prop :=
  ∀ j t, t ∈ e.thresholds j → 0 < t → t ≤ h j → t ∈ (C j).cuts

theorem eval_translate (C : ∀ j, Partition (h j)) (e : Guard ι)
    (he : e.Admitted C) (x : Box h) :
    (e.translate C).eval (fun j => (C j).index (x.1 j)) = e.eval x.1 := by
  induction e with
  | const b => rfl
  | threshold j t =>
    by_cases ht : t = 0
    · simp [translate, eval, ht]
    · by_cases hh : h j < t
      · have hx : ¬t ≤ x.1 j := fun hx => (Nat.not_le_of_lt hh) (hx.trans (x.2 j))
        simp [translate, eval, ht, hh, hx]
      · have hm := he j t (by simp [thresholds]) (Nat.pos_of_ne_zero ht) (Nat.le_of_not_gt hh)
        simp only [translate, if_neg ht, if_neg hh, eval]
        simp only [← (C j).threshold_iff hm]
  | neg e ih => exact congrArg Bool.not (ih he)
  | conj e f ihe ihf =>
    have he' : e.Admitted C := fun j t ht => he j t (by simp [thresholds, ht])
    have hf' : f.Admitted C := fun j t ht => he j t (by simp [thresholds, ht])
    exact congrArg₂ Bool.and (ihe he') (ihf hf')
  | disj e f ihe ihf =>
    have he' : e.Admitted C := fun j t ht => he j t (by simp [thresholds, ht])
    have hf' : f.Admitted C := fun j t ht => he j t (by simp [thresholds, ht])
    exact congrArg₂ Bool.or (ihe he') (ihf hf')

end Guard

variable {ι : Type*} [DecidableEq ι] {h : ι → ℕ}

/-- A fixed family of threshold guards on a fixed box. -/
structure Program (h : ι → ℕ) where
  guard : ι → Guard ι

namespace Program

/-- Enabled coordinates target their cap; disabled coordinates retain their value. -/
def net (P : Program h) : Net h := fun x =>
  ⟨fun j => if (P.guard j).eval x.1 then h j else x.1 j,
    fun j => by dsimp; split <;> simp_all only [le_refl, x.2 j]⟩

omit [DecidableEq ι] in
theorem net_inflationary (P : Program h) : Inflationary P.net := by
  intro x j
  change x.1 j ≤ if (P.guard j).eval x.1 then h j else x.1 j
  split
  · exact x.2 j
  · exact le_rfl

omit [DecidableEq ι] in
theorem enabled_iff (P : Program h) (x : Box h) (i : ι) :
    Enabled P.net x i ↔ (P.guard i).eval x.1 = true ∧ x.1 i < h i := by
  change (x.1 i < if (P.guard i).eval x.1 then h i else x.1 i) ↔ _
  cases (P.guard i).eval x.1 <;> simp

variable [Fintype ι]

/-- Collect all observations before normalizing each coordinate. -/
def partition (P : Program h) (j : ι) : Partition (h j) :=
  Partition.ofCuts (h j) (Finset.univ.biUnion fun i => ((P.guard i).thresholds j).toFinset)

theorem admitted (P : Program h) (i : ι) : (P.guard i).Admitted P.partition := by
  intro j t ht hpos hbound
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_insert_of_mem ?_, hpos, hbound⟩
  exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, by simpa using ht⟩

/-- Quotient heights depend on explicit cuts, not concrete magnitudes. -/
def height (P : Program h) (j : ι) : ℕ := (P.partition j).size

def project (P : Program h) (x : Box h) : Box P.height :=
  ⟨fun j => (P.partition j).index (x.1 j), fun j => (P.partition j).index_le _⟩

def quotient (P : Program h) : Program P.height where
  guard i := (P.guard i).translate P.partition

theorem project_mono (P : Program h) : Monotone P.project :=
  fun _ _ hxy j => (P.partition j).index_mono (hxy j)

/-- Guard correspondence includes inhibited and within-cell states. -/
theorem guard_project (P : Program h) (x : Box h) (i : ι) :
    (P.quotient.guard i).eval (P.project x).1 = (P.guard i).eval x.1 :=
  Guard.eval_translate P.partition _ (P.admitted i) x

theorem guard_const (P : Program h) {x y : Box h} (heq : P.project x = P.project y) (i : ι) :
    (P.guard i).eval x.1 = (P.guard i).eval y.1 := by
  rw [← P.guard_project x i, ← P.guard_project y i, heq]

/-- The singleton cap makes action enabledness a cell observation too. -/
theorem enabled_project (P : Program h) (x : Box h) (i : ι) :
    Enabled P.quotient.net (P.project x) i ↔ Enabled P.net x i := by
  rw [P.quotient.enabled_iff, P.enabled_iff, P.guard_project]
  exact and_congr_right fun _ => (P.partition i).index_lt_size_iff (x.2 i)

/-- Fixedness is reflected and preserved at every concrete state. -/
theorem fixed_project (P : Program h) (x : Box h) :
    CommonFixed (unit P.quotient.net) (P.project x) ↔ CommonFixed (unit P.net) x := by
  unfold CommonFixed
  apply forall_congr'
  intro i
  exact not_iff_not.mp (by simp only [unit_ne_iff, P.enabled_project])

/-- No quotient state is an uninhabited artifact of the representation. -/
theorem project_surjective (P : Program h) : Function.Surjective P.project := by
  intro a
  classical
  have hex := fun i => (P.partition i).index_surjective (a.1 i) (a.2 i)
  choose x hx heq using hex
  exact ⟨⟨x, hx⟩, Subtype.ext (funext heq)⟩

end Program
end MinervaOrder.Threshold

/-- info: 'MinervaOrder.Threshold.Guard.eval_translate' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Threshold.Guard.eval_translate

/-- info: 'MinervaOrder.Threshold.Program.net_inflationary' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.Threshold.Program.net_inflationary

/-- info: 'MinervaOrder.Threshold.Program.enabled_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.Threshold.Program.enabled_iff

/-- info: 'MinervaOrder.Threshold.Program.admitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Threshold.Program.admitted

/-- info: 'MinervaOrder.Threshold.Program.project_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Threshold.Program.project_mono

/-- info: 'MinervaOrder.Threshold.Program.guard_project' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Threshold.Program.guard_project

/-- info: 'MinervaOrder.Threshold.Program.guard_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Threshold.Program.guard_const

/-- info: 'MinervaOrder.Threshold.Program.enabled_project' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Threshold.Program.enabled_project

/-- info: 'MinervaOrder.Threshold.Program.fixed_project' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Threshold.Program.fixed_project

/-- info: 'MinervaOrder.Threshold.Program.project_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Threshold.Program.project_surjective
