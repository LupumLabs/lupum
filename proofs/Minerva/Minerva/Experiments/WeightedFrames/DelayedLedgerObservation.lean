import Minerva.Experiments.WeightedFrames.DelayedLedger
import Minerva.Experiments.WeightedFrames.ResidualObservation
import Minerva.Intuit.WeightedObserver.GlobalMenuExamples
import Mathlib.Data.Fin.VecNotation

/-! # Observations on the canonical two-three execution

The strict empty futures have the delay used by the ledger. The original
disjunction of all atoms has a bounded ordinary unary index attaining four
when the minimum atom weight is two, although every nonempty index is one.
-/

namespace Minerva.Experiments.WeightedFrames.DelayedLedger

open MinervaOrder.Intuitionistic
open Minerva.Intuit.WeightedObserver
open Minerva.Intuit.WeightedObserver.NeutralSpending (BudgetAccess)
open Minerva.Intuit.WeightedObserver.GlobalMenuExamples (spendTwoThree)
open ResidualObservation (observedModel instantiate forces_instantiate_iff)
open DelayedMex

private theorem two_three_nonempty : spendTwoThree.demands.Nonempty := by decide

private theorem spendable_two_three (d : ℕ) :
    Spendable spendTwoThree d ↔ d = 0 ∨ 2 ≤ d := by
  have least : spendTwoThree.minimum two_three_nonempty = 2 := by decide
  have two : Spendable spendTwoThree 2 := by
    simpa using spendable_mul spendTwoThree (d := 2) (by decide) 1
  have three : Spendable spendTwoThree 3 := by
    simpa using spendable_mul spendTwoThree (d := 3) (by decide) 1
  constructor
  · intro spend
    by_cases zero : d = 0
    · exact Or.inl zero
    · exact Or.inr (by simpa only [least] using
        minimum_le_of_spendable spendTwoThree two_three_nonempty spend (by omega))
  · rintro (rfl | large)
    · exact spendable_zero spendTwoThree
    · induction d using Nat.strong_induction_on with
      | _ d ih =>
        by_cases initial : d < 4
        · have cases : d = 2 ∨ d = 3 := by omega
          rcases cases with rfl | rfl
          · exact two
          · exact three
        · have next := spendable_add spendTwoThree (ih (d - 2) (by omega) (by omega)) two
          rwa [show d - 2 + 2 = d by omega] at next

section MenuFrame

variable {Atom : Type*} [Fintype Atom] [DecidableEq Atom]

abbrev menuExecution (w : Cost Atom) := GlobalMenuExamples.execution w spendTwoThree

private abbrev menuPolicy (w : Cost Atom) := GlobalMenuExamples.policy w spendTwoThree

private abbrev menuUniform (w : Cost Atom) := GlobalMenuExamples.uniform w spendTwoThree

abbrev MenuWorld (w : Cost Atom) := (menuExecution w).World

abbrev menuModel (w : Cost Atom) := (menuExecution w).model w (menuPolicy w).covered

def emptyWorld (w : Cost Atom) (q : ℕ) : MenuWorld w := ⟨⟨∅, q⟩⟩

omit [Fintype Atom] in
theorem eq_emptyWorld {w : Cost Atom} {x : MenuWorld w} (empty : x.state.present = ∅) :
    x = emptyWorld w x.state.credit := by
  rcases x with ⟨⟨present, credit⟩⟩
  cases empty
  rfl

private theorem reach_iff {w : Cost Atom} {x y : MenuWorld w} :
    x ≤ y ↔ x.state.present ⊆ y.state.present ∧
      ∃ spent, Spendable spendTwoThree spent ∧
        x.state.credit = y.state.credit + w.sum (y.state.present \ x.state.present) + spent := by
  constructor
  · intro le
    obtain ⟨receipts, path⟩ := (menuExecution w).calls.reach_iff_path.mp le
    obtain ⟨nested, counts, credit⟩ :=
      (menuExecution w).path_expenditure w spendTwoThree (menuPolicy w) path
    exact ⟨nested, spendTwoThree.spend counts, ⟨counts, rfl⟩, credit⟩
  · rintro ⟨nested, spent, ⟨counts, rfl⟩, credit⟩
    obtain ⟨target, receipts, path, mask, remaining⟩ :=
      ((menuExecution w).realize_coordinates_iff w spendTwoThree (menuPolicy w)
        (menuUniform w) x.state y.state.present y.state.credit).mpr ⟨nested, counts, credit⟩
    have heq : target = y.state := by
      rcases y with ⟨⟨ymask, ycredit⟩⟩
      rcases target with ⟨tmask, tcredit⟩
      change tmask = ymask at mask
      change tcredit = ycredit at remaining
      subst tmask
      subst tcredit
      rfl
    exact (menuExecution w).calls.reach_iff_path.mpr ⟨receipts, heq ▸ path⟩

/-- On the empty row, equal potential allows reflexivity and every strict
future spends at least two. -/
theorem emptyWorld_reach_iff (w : Cost Atom) (q v : ℕ) :
    emptyWorld w q ≤ emptyWorld w v ↔ q = v ∨ v + 2 ≤ q := by
  rw [reach_iff]
  simp only [emptyWorld, Finset.Subset.refl, Finset.sdiff_self, Cost.sum_empty, Nat.add_zero,
    true_and]
  constructor
  · rintro ⟨spent, spends, rfl⟩
    rcases (spendable_two_three spent).mp spends with rfl | large
    · simp
    · omega
  · rintro (rfl | low)
    · exact ⟨0, spendable_zero spendTwoThree, by omega⟩
    · exact ⟨q - v, (spendable_two_three _).mpr (Or.inr (by omega)), by omega⟩

/-- A first-arrival ledger gives all nonempty future indices exactly when
membership is equivalent to a reachable, nonempty witness of that rank. -/
def RealizesExternal {w : Cost Atom} (rank : MenuWorld w → ℕ) (external : ℕ → Finset ℕ) : Prop :=
  ∀ q k, k ∈ external q ↔
    ∃ y : MenuWorld w, emptyWorld w q ≤ y ∧ y.state.present.Nonempty ∧ rank y = k

/-- A cone-exact ordinary ladder on the weighted frame obeys the delayed
empty-row recursion. Nonempty membership is the obligation for the ledger. -/
theorem indexAt_of_ladder {w : Cost Atom} {θ : Formula Atom}
    (L : LadderIndex (observedModel (menuModel w) θ) () (fun _ => True))
    {external : ℕ → Finset ℕ} (realizes : RealizesExternal L.index external) (q : ℕ) :
    IndexAt external (fun v => (menuModel w).Forces (emptyWorld w v) θ)
      (fun v => L.index (emptyWorld w v)) q := by
  constructor
  · exact (L.atom _ trivial).mp
  · intro no
    let J := fun v => L.index (emptyWorld w v)
    change J q = positiveMex (input external J q) + 1
    have positive := L.positive (emptyWorld w q) trivial
    have not_one : J q ≠ 1 := fun one => no ((L.atom _ trivial).mpr one)
    have large : 2 ≤ J q := by change 0 < J q at positive; omega
    have absent : J q - 1 ∉ input external J q := by
      intro member
      have impossible (y : MenuWorld w) (reaches : emptyWorld w q ≤ y)
          (rank : L.index y = J q - 1) : False := by
        have access := L.forth _ y trivial reaches
        change J q = L.index y ∨ L.index y + 2 ≤ J q at access
        omega
      rcases Finset.mem_union.mp member with outside | past
      · obtain ⟨y, reaches, _, rank⟩ := (realizes _ _).mp outside
        exact impossible y reaches rank
      · obtain ⟨v, delay, rank⟩ := mem_emptyPast.mp past
        exact impossible (emptyWorld w v) ((emptyWorld_reach_iff w q v).mpr (Or.inr delay)) rank
    have below : ∀ k, 0 < k → k < J q - 1 → k ∈ input external J q := by
      intro k pos low
      obtain ⟨y, reaches, rank⟩ := L.back (emptyWorld w q) k trivial pos (Or.inr (by
        change k + 2 ≤ J q
        omega))
      by_cases occupied : y.state.present.Nonempty
      · exact Finset.mem_union_left _ ((realizes _ _).mpr ⟨y, reaches, occupied, rank⟩)
      · have empty := eq_emptyWorld (Finset.not_nonempty_iff_eq_empty.mp occupied)
        rw [empty] at reaches rank
        change J y.state.credit = k at rank
        rcases (emptyWorld_reach_iff w q y.state.credit).mp reaches with equal | delay
        · rw [← equal] at rank
          omega
        · exact Finset.mem_union_right _ (mem_emptyPast.mpr ⟨y.state.credit, delay, rank⟩)
    have gap := positiveMex_eq_of_gap (m := J q - 1) (by omega) absent below
    omega

private theorem nonempty_future_iff {w : Cost Atom} {a : Atom} (weight_two : w.weight a = 2)
    (minimum : ∀ a, 2 ≤ w.weight a) (q : ℕ) :
    (∃ y : MenuWorld w, emptyWorld w q ≤ y ∧ y.state.present.Nonempty) ↔ 2 ≤ q := by
  constructor
  · rintro ⟨y, le, b, member⟩
    obtain ⟨_, spent, _, credit⟩ := reach_iff.mp le
    have cost : w.weight b ≤ w.sum y.state.present := by
      simpa only [Cost.sum, Finset.sum_singleton] using
        w.sum_mono (Finset.singleton_subset_iff.mpr member)
    have min := minimum b
    change q = y.state.credit + w.sum (y.state.present \ ∅) + spent at credit
    rw [Finset.sdiff_empty] at credit
    omega
  · intro enough
    let y : MenuWorld w := ⟨⟨{a}, q - 2⟩⟩
    refine ⟨y, reach_iff.mpr ⟨Finset.empty_subset _, 0, spendable_zero spendTwoThree, ?_⟩,
      ⟨a, Finset.mem_singleton_self _⟩⟩
    change q = q - 2 + w.sum ({a} \ ∅) + 0
    simp only [Finset.sdiff_empty, Cost.sum, Finset.sum_singleton, weight_two]
    omega

/-- The ordinary unary ranks of the disjunction of all original atoms. -/
def disjunctionIndex (w : Cost Atom) (x : MenuWorld w) : ℕ :=
  if x.state.present.Nonempty then 1 else if x.state.credit < 2 then 2 else 4

omit [Fintype Atom] in
theorem disjunctionIndex_empty (w : Cost Atom) (q : ℕ) :
    disjunctionIndex w (emptyWorld w q) = if q < 2 then 2 else 4 := by
  simp [disjunctionIndex, emptyWorld]

omit [Fintype Atom] in
private theorem disjunction_values (w : Cost Atom) (x : MenuWorld w) :
    disjunctionIndex w x = 1 ∨ disjunctionIndex w x = 2 ∨ disjunctionIndex w x = 4 := by
  unfold disjunctionIndex
  split_ifs <;> simp

/-- A cone-exact index of the original disjunction of atoms in an execution
whose minimum weight is two. The valuation is induced by the original forcing. -/
def disjunctionLadder (w : Cost Atom) {a : Atom} (weight_two : w.weight a = 2)
    (minimum : ∀ a, 2 ≤ w.weight a) :
    LadderIndex (observedModel (menuModel w) anyAtom) () (fun _ => True) where
  index := disjunctionIndex w
  upward _ _ _ _ := trivial
  positive x _ := by rcases disjunction_values w x with h | h | h <;> omega
  atom x _ := by
    change (menuModel w).Forces x anyAtom ↔ disjunctionIndex w x = 1
    rw [forces_anyAtom_iff (menuExecution w) w (menuPolicy w).covered x.state]
    change x.state.present.Nonempty ↔ disjunctionIndex w x = 1
    simp only [disjunctionIndex]
    split_ifs <;> simp_all
  forth x y _ le := by
    obtain ⟨nested, spent, _, accounting⟩ := reach_iff.mp le
    by_cases occupied : x.state.present.Nonempty
    · simp [disjunctionIndex, occupied, occupied.mono nested, BudgetAccess]
    · by_cases small : x.state.credit < 2
      · have eq := eq_emptyWorld (Finset.not_nonempty_iff_eq_empty.mp occupied)
        have short : y.state.credit < 2 := by omega
        have empty : ¬ y.state.present.Nonempty := by
          intro occupied'
          have enough := (nonempty_future_iff weight_two minimum x.state.credit).mp
            ⟨y, eq ▸ le, occupied'⟩
          omega
        simp [disjunctionIndex, occupied, small, short, empty, BudgetAccess]
      · rw [show disjunctionIndex w x = 4 by simp [disjunctionIndex, occupied, small]]
        rcases disjunction_values w y with h | h | h <;> simp [h, BudgetAccess]
  back x m _ positive access := by
    rcases access with equal | low
    · exact ⟨x, le_rfl, equal⟩
    · have big : disjunctionIndex w x = 4 := by
        rcases disjunction_values w x with h | h | h <;> omega
      have occupied : ¬ x.state.present.Nonempty := by
        intro yes
        simp [disjunctionIndex, yes] at big
      have enough : 2 ≤ x.state.credit := by
        by_contra! short
        simp [disjunctionIndex, occupied, short] at big
      have eq := eq_emptyWorld (Finset.not_nonempty_iff_eq_empty.mp occupied)
      have cases : m = 1 ∨ m = 2 := by omega
      rcases cases with rfl | rfl
      · obtain ⟨y, le, yes⟩ :=
          (nonempty_future_iff weight_two minimum x.state.credit).mpr enough
        exact ⟨y, by rw [eq]; exact le, by simp [disjunctionIndex, yes]⟩
      · refine ⟨emptyWorld w 0, ?_, by simp [disjunctionIndex_empty]⟩
        rw [eq]
        exact (emptyWorld_reach_iff w x.state.credit 0).mpr (Or.inr (by omega))

/-- The report's principal piece `F(S,u)`, in the original language. -/
noncomputable def principalPiece (w : Cost Atom) (S : Finset Atom) (u : ℕ) : Formula Atom :=
  .and (allOf S)
    (((Finset.univ : Finset Atom).powerset.filter (fun U => u < w.sum U)).toList.foldr
      (fun U rest => .and (allOf U).neg rest) Formula.top)

/-- Principal pieces are tested by ordinary affordability in the original
frame. Every negative conjunct tests an original conjunction against bottom. -/
theorem forces_principalPiece_iff (w : Cost Atom) (x : MenuWorld w) (S : Finset Atom) (u : ℕ) :
    (menuModel w).Forces x (principalPiece w S u) ↔
      S ⊆ x.state.present ∧ ∀ U, u < w.sum U → x.state.credit < w.sum (U \ x.state.present) := by
  have fold (masks : List (Finset Atom)) :
      (menuModel w).Forces x (masks.foldr (fun U rest => .and (allOf U).neg rest) Formula.top) ↔
        ∀ U ∈ masks, x.state.credit < w.sum (U \ x.state.present) := by
    induction masks with
    | nil =>
      simp only [List.foldr_nil, List.not_mem_nil, false_implies, implies_true, iff_true]
      exact Model.forces_top _ _
    | cons U masks ih =>
      change ((menuModel w).Forces x (allOf U).neg ∧
          (menuModel w).Forces x
            (masks.foldr (fun V rest => .and (allOf V).neg rest) Formula.top)) ↔ _
      rw [forces_neg_allOf_iff (menuExecution w) w spendTwoThree (menuPolicy w) (menuUniform w),
        ih]
      simp only [List.forall_mem_cons, menuExecution, GlobalMenuExamples.execution]
  change ((menuModel w).Forces x (allOf S) ∧
    (menuModel w).Forces x (((Finset.univ : Finset Atom).powerset.filter
      (fun U => u < w.sum U)).toList.foldr
        (fun U rest => .and (allOf U).neg rest) Formula.top)) ↔ _
  rw [forces_allOf_iff (menuExecution w) w (menuPolicy w).covered, fold]
  simp only [menuExecution, GlobalMenuExamples.execution, Finset.mem_toList, Finset.mem_filter,
    Finset.mem_powerset, Finset.subset_univ, true_and]

private noncomputable def principalObservation (w : Cost Atom)
    (pieces : List (Finset Atom × ℕ)) : Formula Atom :=
  pieces.foldr (fun entry rest => .or (principalPiece w entry.1 entry.2) rest) .bot

private theorem principalObservation_false_empty (w : Cost Atom) (q : ℕ)
    (pieces : List (Finset Atom × ℕ)) (nonempty : ∀ entry ∈ pieces, entry.1.Nonempty) :
    ¬ (menuModel w).Forces (emptyWorld w q) (principalObservation w pieces) := by
  induction pieces with
  | nil => exact id
  | cons entry pieces ih =>
    intro forcing
    change (menuModel w).Forces (emptyWorld w q) (principalPiece w entry.1 entry.2) ∨
      (menuModel w).Forces (emptyWorld w q) (principalObservation w pieces) at forcing
    rcases forcing with yes | more
    · have subset := ((forces_principalPiece_iff w (emptyWorld w q) entry.1 entry.2).mp yes).1
      obtain ⟨a, has⟩ := nonempty entry List.mem_cons_self
      exact Finset.notMem_empty a (subset has)
    · exact ih (fun piece member => nonempty piece (List.mem_cons_of_mem _ member)) more

private theorem rule_of_false_empty {w : Cost Atom} {θ : Formula Atom}
    (L : LadderIndex (observedModel (menuModel w) θ) () (fun _ => True))
    {external : ℕ → Finset ℕ} (realizes : RealizesExternal L.index external)
    (none : ∀ q, ¬ (menuModel w).Forces (emptyWorld w q) θ) (q : ℕ) :
    IndexAt external (fun _ => False) (fun v => L.index (emptyWorld w v)) q :=
  ⟨False.elim, fun _ => (indexAt_of_ladder L realizes q).2 (none q)⟩

end MenuFrame

/-- The primary six-atom execution, with the report's atom order. -/
def primaryCost : Cost (Fin 6) where
  weight := ![2, 17, 19, 11, 13, 15]
  positive := by intro a; fin_cases a <;> decide

private theorem primary_weight_minimum (a : Fin 6) : 2 ≤ primaryCost.weight a := by
  fin_cases a <;> decide

/-- The repeated-weight control retains the same six distinct atom names. -/
def controlCost : Cost (Fin 6) where
  weight := ![2, 2, 16, 7, 7, 7]
  positive := by intro a; fin_cases a <;> decide

private def primaryPieces : List (Finset (Fin 6) × ℕ) :=
  [({4, 5}, 28), ({0}, 32), ({2}, 34), ({1}, 36), ({2, 5}, 75)]

private def controlPieces : List (Finset (Fin 6) × ℕ) :=
  [({1, 3}, 32), ({1}, 9), ({0}, 4), ({2}, 18), ({4}, 14), ({0, 5}, 16), ({0, 3}, 16),
    ({1, 4, 5}, 34)]

/-- The five principal generators at the report's primary weights. -/
noncomputable def primaryObservation : Formula (Fin 6) :=
  principalObservation primaryCost primaryPieces

/-- The eight principal generators at the report's repeated control weights. -/
noncomputable def controlObservation : Formula (Fin 6) :=
  principalObservation controlCost controlPieces

theorem primaryObservation_false_empty (q : ℕ) :
    ¬ (menuModel primaryCost).Forces (emptyWorld primaryCost q) primaryObservation := by
  apply principalObservation_false_empty
  intro entry member
  simp only [primaryPieces, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl <;> decide

theorem controlObservation_false_empty (q : ℕ) :
    ¬ (menuModel controlCost).Forces (emptyWorld controlCost q) controlObservation := by
  apply principalObservation_false_empty
  intro entry member
  simp only [controlPieces, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- The primary observation's original unary forcing, given a cone-exact
index whose nonempty futures realize the complete first-arrival ledger. -/
theorem primary_forces_psi_of_ledger
    (L : LadderIndex (observedModel (menuModel primaryCost) primaryObservation) () (fun _ => True))
    (realizes : RealizesExternal L.index (arrivals primaryArrivals)) (q n : ℕ) :
    (menuModel primaryCost).Forces (emptyWorld primaryCost q)
      (instantiate primaryObservation (rnAt () (n + 1)).2) ↔ primaryIndex q ≤ n + 1 := by
  rw [← primary_eq (rule_of_false_empty L realizes primaryObservation_false_empty) q]
  exact (forces_instantiate_iff _ _ _ _).symm.trans (L.forces_psi_iff trivial n)

/-- The repeated control's original unary forcing under its corresponding
nonempty ledger obligation. -/
theorem control_forces_psi_of_ledger
    (L : LadderIndex (observedModel (menuModel controlCost) controlObservation) () (fun _ => True))
    (realizes : RealizesExternal L.index (arrivals controlArrivals)) (q n : ℕ) :
    (menuModel controlCost).Forces (emptyWorld controlCost q)
      (instantiate controlObservation (rnAt () (n + 1)).2) ↔ controlIndex q ≤ n + 1 := by
  rw [← control_eq (rule_of_false_empty L realizes controlObservation_false_empty) q]
  exact (forces_instantiate_iff _ _ _ _).symm.trans (L.forces_psi_iff trivial n)

/-- The index here is for the actual original disjunction in the primary
six-atom execution. Every nonempty rank is one and every empty point from
potential two onward attains its bounded maximum of four. -/
theorem disjunction_attains_external_max_add_three :
    let L := disjunctionLadder primaryCost (a := 0) (by decide) primary_weight_minimum
    (∀ x, x.state.present.Nonempty → L.index x = 1) ∧
    (∀ q, L.index (emptyWorld primaryCost q) = if q < 2 then 2 else 1 + 3) := by
  exact ⟨fun x yes => by simp [disjunctionLadder, disjunctionIndex, yes],
    disjunctionIndex_empty primaryCost⟩

/-- The first and only external rank of the original disjunction enters at two. -/
def disjunctionExternal (q : ℕ) : Finset ℕ := if q < 2 then ∅ else {1}

theorem disjunction_realizes_external :
    RealizesExternal (disjunctionIndex primaryCost) disjunctionExternal := by
  intro q k
  constructor
  · intro member
    have enough : 2 ≤ q := by
      by_contra! early
      simp [disjunctionExternal, early] at member
    have one : k = 1 := by simpa [disjunctionExternal, Nat.not_lt.mpr enough] using member
    obtain ⟨y, reaches, occupied⟩ :=
      (nonempty_future_iff (w := primaryCost) (a := 0) (by decide) primary_weight_minimum q).mpr enough
    exact ⟨y, reaches, occupied, by simp [disjunctionIndex, occupied, one]⟩
  · rintro ⟨y, reaches, occupied, rank⟩
    have enough :=
      (nonempty_future_iff (w := primaryCost) (a := 0) (by decide) primary_weight_minimum q).mp
        ⟨y, reaches, occupied⟩
    simp [disjunctionIndex, occupied] at rank
    simp [disjunctionExternal, Nat.not_lt.mpr enough, ← rank]

/-- The report's printed single-seed launch test fails for the disjunction of
all atoms in the primary frame. At `t = 1` the input is empty and rank one
first arrives at two. The additional delayed rank two makes the next output
four, whereas the printed test predicts three. -/
theorem disjunction_refutes_single_seed_launch :
    let holds := fun q => (menuModel primaryCost).Forces (emptyWorld primaryCost q) anyAtom
    let J := fun q => disjunctionIndex primaryCost (emptyWorld primaryCost q)
    (∀ q, ¬ holds q) ∧
    (∀ q, IndexAt disjunctionExternal holds J q) ∧
    J 1 = 2 ∧ input disjunctionExternal J 1 = positivePrefix (2 - 1) ∧
    (∀ q < 2, 1 ∉ disjunctionExternal q) ∧ 1 ∈ disjunctionExternal 2 ∧
    (∀ q k, k ∈ disjunctionExternal q → k = 1) ∧
    J 0 = 2 ∧ J 2 = 4 := by
  refine ⟨fun q => ?_, fun q => ?_, ?_⟩
  · intro yes
    exact Finset.not_nonempty_empty
      ((forces_anyAtom_iff (menuExecution primaryCost) primaryCost (menuPolicy primaryCost).covered
        (emptyWorld primaryCost q).state).mp yes)
  · exact indexAt_of_ladder
      (disjunctionLadder primaryCost (a := 0) (by decide) primary_weight_minimum)
      disjunction_realizes_external q
  · refine ⟨by decide, by decide, fun q early => ?_, by decide, fun q k member => ?_,
      by decide, by decide⟩
    · simp [disjunctionExternal, early]
    · by_cases early : q < 2
      · simp [disjunctionExternal, early] at member
      · simpa [disjunctionExternal, early] using member

end Minerva.Experiments.WeightedFrames.DelayedLedger

/-- info: 'Minerva.Experiments.WeightedFrames.DelayedLedger.eq_emptyWorld' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.WeightedFrames.DelayedLedger.eq_emptyWorld

/-- info: 'Minerva.Experiments.WeightedFrames.DelayedLedger.emptyWorld_reach_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.WeightedFrames.DelayedLedger.emptyWorld_reach_iff

/-- info: 'Minerva.Experiments.WeightedFrames.DelayedLedger.indexAt_of_ladder' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.WeightedFrames.DelayedLedger.indexAt_of_ladder

/-- info: 'Minerva.Experiments.WeightedFrames.DelayedLedger.disjunctionIndex_empty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.WeightedFrames.DelayedLedger.disjunctionIndex_empty

/-- info: 'Minerva.Experiments.WeightedFrames.DelayedLedger.forces_principalPiece_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.WeightedFrames.DelayedLedger.forces_principalPiece_iff

/-- info: 'Minerva.Experiments.WeightedFrames.DelayedLedger.primaryObservation_false_empty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.WeightedFrames.DelayedLedger.primaryObservation_false_empty

/-- info: 'Minerva.Experiments.WeightedFrames.DelayedLedger.controlObservation_false_empty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.WeightedFrames.DelayedLedger.controlObservation_false_empty

/-- info: 'Minerva.Experiments.WeightedFrames.DelayedLedger.primary_forces_psi_of_ledger' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.WeightedFrames.DelayedLedger.primary_forces_psi_of_ledger

/-- info: 'Minerva.Experiments.WeightedFrames.DelayedLedger.control_forces_psi_of_ledger' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.WeightedFrames.DelayedLedger.control_forces_psi_of_ledger

/-- info: 'Minerva.Experiments.WeightedFrames.DelayedLedger.disjunction_attains_external_max_add_three' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.WeightedFrames.DelayedLedger.disjunction_attains_external_max_add_three

/-- info: 'Minerva.Experiments.WeightedFrames.DelayedLedger.disjunction_realizes_external' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.WeightedFrames.DelayedLedger.disjunction_realizes_external

/-- info: 'Minerva.Experiments.WeightedFrames.DelayedLedger.disjunction_refutes_single_seed_launch' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.WeightedFrames.DelayedLedger.disjunction_refutes_single_seed_launch
