import Minerva.Experiments.WeightedFrames.DelayedLedgerObservation

/-! # A stopping certificate for the two-three menu

A cone-exact ordinary unary index on the weighted execution is eventually
linear once an empty index exceeds the nonempty bound by four. The certificate
uses the exact nonempty contributions and their monotonicity. It allows true
empty points before the resulting tail and external arrivals during it.

Inhabited atoms give a positive bound on nonempty ranks. For arbitrary
persistent valuations on the empty row alone, a zero bound would be
insufficient. Truth at precisely potentials zero and two gives ranks
`1, 2, 1, 4, 4, …`. This valuation is outside the original atom-free language.
-/

namespace Minerva.Experiments.WeightedFrames.DelayedLedger

open DelayedMex
open MinervaOrder.Intuitionistic (Formula)
open Minerva.Intuit.WeightedObserver (Cost)
open Minerva.Intuit.WeightedObserver.NeutralSpending (BudgetAccess)
open ResidualObservation (observedModel)

private theorem input_mono {external : ℕ → Finset ℕ} (monotone : Monotone external)
    (J : ℕ → ℕ) : Monotone (input external J) := by
  intro p q le k member
  rcases Finset.mem_union.mp member with arrived | past
  · exact Finset.mem_union_left _ (monotone le arrived)
  · obtain ⟨v, low, rank⟩ := mem_emptyPast.mp past
    exact Finset.mem_union_right _ (mem_emptyPast.mpr ⟨v, low.trans le, rank⟩)

private theorem false_index_mono {external : ℕ → Finset ℕ} {holds : ℕ → Prop} {J : ℕ → ℕ}
    (rule : ∀ q, IndexAt external holds J q) (monotone : Monotone external) {p q : ℕ}
    (le : p ≤ q) (false_p : ¬ holds p) (false_q : ¬ holds q) : J p ≤ J q := by
  rw [(rule p).2 false_p, (rule q).2 false_q]
  exact Nat.succ_le_succ (positiveMex_mono (input_mono monotone J le))

private theorem false_of_rank {external : ℕ → Finset ℕ} {holds : ℕ → Prop} {J : ℕ → ℕ}
    (rule : ∀ q, IndexAt external holds J q) {q : ℕ} (large : 1 < J q) : ¬ holds q :=
  fun yes => large.ne' ((rule q).1 yes)

private theorem linear_from_adjacent {external : ℕ → Finset ℕ} {holds : ℕ → Prop} {J : ℕ → ℕ}
    (rule : ∀ q, IndexAt external holds J q) (monotone : Monotone external)
    (persistent : ∀ q v, v + 2 ≤ q → holds q → holds v) {M t r : ℕ}
    (bounded : ∀ q k, k ∈ external q → 0 < k ∧ k ≤ M)
    (large : 2 ≤ r) (above : M < r) (first : J t = r) (second : J (t + 1) = r + 1) :
    ∀ n, J (t + 1 + n) = r + 1 + n := by
  have false_first := false_of_rank rule (q := t) (by omega)
  have false_second := false_of_rank rule (q := t + 1) (by omega)
  have earlier (v : ℕ) (le : v ≤ t) : 0 < J v ∧ J v ≤ r := by
    by_cases yes : holds v
    · rw [(rule v).1 yes]
      omega
    · have positive := positiveMex_pos (input external J v)
      have ordered := false_index_mono rule monotone le yes false_first
      rw [(rule v).2 yes, first] at ordered
      rw [(rule v).2 yes]
      omega
  have input_bound (q : ℕ) (low : q ≤ t + 2) (k : ℕ) (member : k ∈ input external J q) :
      0 < k ∧ k ≤ r := by
    rcases Finset.mem_union.mp member with arrived | past
    · obtain ⟨positive, le⟩ := bounded q k arrived
      exact ⟨positive, le.trans above.le⟩
    · obtain ⟨v, seen, rfl⟩ := mem_emptyPast.mp past
      exact earlier v (by omega)
  have gap : positiveMex (input external J (t + 1)) = r := by
    have value := (rule (t + 1)).2 false_second
    omega
  have seed : input external J (t + 1) = positivePrefix r := by
    apply Finset.Subset.antisymm
    · intro k member
      obtain ⟨positive, le⟩ := input_bound (t + 1) (by omega) k member
      have missing := positiveMex_not_mem (input external J (t + 1))
      rw [gap] at missing
      exact mem_prefix.mpr ⟨positive, lt_of_le_of_ne le (fun equal => missing (equal ▸ member))⟩
    · intro k member
      obtain ⟨positive, smaller⟩ := mem_prefix.mp member
      exact mem_of_pos_lt_positiveMex positive (by simpa only [gap] using smaller)
  have next_seed : input external J (t + 2) = positivePrefix (r + 1) := by
    apply Finset.Subset.antisymm
    · intro k member
      obtain ⟨positive, le⟩ := input_bound (t + 2) le_rfl k member
      exact mem_prefix.mpr ⟨positive, Nat.lt_succ_of_le le⟩
    · intro k member
      obtain ⟨positive, smaller⟩ := mem_prefix.mp member
      by_cases equal : k = r
      · exact Finset.mem_union_right _ (mem_emptyPast.mpr ⟨t, le_rfl, first.trans equal.symm⟩)
      · have old : k ∈ input external J (t + 1) := by
          rw [seed]
          exact mem_prefix.mpr ⟨positive, by omega⟩
        exact input_mono monotone J (by omega : t + 1 ≤ t + 2) old
  have false_tail (q : ℕ) (later : t + 1 ≤ q) : ¬ holds q := by
    intro yes
    by_cases equal : q = t + 1
    · exact false_second (equal ▸ yes)
    · exact false_first (persistent q t (by omega) yes)
  exact launch (t := t + 1) (L := r + 1) (by omega) monotone
    (fun q later => (rule q).2 (false_tail q later)) (by simpa using seed) next_seed
    (fun n k _ member => by
      obtain ⟨positive, le⟩ := bounded (t + 1 + n) k member
      exact ⟨positive, by omega⟩)

section Weighted

variable {Atom : Type*} [Fintype Atom] [DecidableEq Atom]
variable {w : Cost Atom} {θ : Formula Atom}

private theorem empty_rank_witness_above
    (L : LadderIndex (observedModel (menuModel w) θ) () (fun _ => True)) {M q k : ℕ}
    (bounded : ∀ x : MenuWorld w, x.state.present.Nonempty → L.index x ≤ M)
    (above : M < k) (access : BudgetAccess (L.index (emptyWorld w q)) k) :
    ∃ v, v ≤ q ∧ L.index (emptyWorld w v) = k := by
  obtain ⟨x, reaches, rank⟩ := L.back (emptyWorld w q) k trivial (by omega) access
  have empty : x.state.present = ∅ := Finset.not_nonempty_iff_eq_empty.mp fun occupied => by
    have le := bounded x occupied
    omega
  rw [eq_emptyWorld empty] at reaches rank
  have earlier := (emptyWorld_reach_iff w q x.state.credit).mp reaches
  exact ⟨x.state.credit, by omega, rank⟩

/-- If an empty world has rank at least `M + 4` and every nonempty world
has rank at most `M`, the rank increases by one at every subsequent potential.
The exact nonempty rank sets must grow by inclusion. Inhabited atoms guarantee
a positive bound on nonempty ranks. -/
theorem linear_after_high_index [Nonempty Atom]
    (L : LadderIndex (observedModel (menuModel w) θ) () (fun _ => True))
    {external : ℕ → Finset ℕ} (realizes : RealizesExternal L.index external)
    (monotone : Monotone external) {M q : ℕ}
    (bounded : ∀ x : MenuWorld w, x.state.present.Nonempty → L.index x ≤ M)
    (high : M + 4 ≤ L.index (emptyWorld w q)) :
    ∀ n, L.index (emptyWorld w (q + n)) = L.index (emptyWorld w q) + n := by
  let J (v : ℕ) := L.index (emptyWorld w v)
  let r := J q - 3
  have positive_bound : 0 < M := by
    obtain ⟨a⟩ := ‹Nonempty Atom›
    let x : MenuWorld w := ⟨⟨{a}, 0⟩⟩
    exact (L.positive x trivial).trans_le (bounded x (by simp [x]))
  change M + 4 ≤ J q at high
  have above : M < r := by dsimp [r]; omega
  have large : 2 ≤ r := by omega
  have access₁ : BudgetAccess (J q) r := Or.inr (by dsimp [r]; omega)
  have access₂ : BudgetAccess (J q) (r + 1) := Or.inr (by dsimp [r]; omega)
  obtain ⟨s, _, first⟩ := empty_rank_witness_above L bounded above access₁
  obtain ⟨t, t_before, second⟩ := empty_rank_witness_above L bounded (by omega) access₂
  change J s = r at first
  change J t = r + 1 at second
  have reach_order (u v : ℕ) (low : v + 2 ≤ u) : BudgetAccess (J u) (J v) :=
    L.forth _ _ trivial ((emptyWorld_reach_iff w u v).mpr (Or.inr low))
  have near₁ : ¬ s + 2 ≤ t := by
    intro low
    have order := reach_order t s low
    rw [first, second] at order
    unfold BudgetAccess at order
    omega
  have near₂ : ¬ t + 2 ≤ s := by
    intro low
    have order := reach_order s t low
    rw [first, second] at order
    unfold BudgetAccess at order
    omega
  have different : s ≠ t := by
    rintro rfl
    omega
  let holds (v : ℕ) := (menuModel w).Forces (emptyWorld w v) θ
  have rule (v : ℕ) : IndexAt external holds J v := indexAt_of_ladder L realizes v
  have oriented : t = s + 1 := by
    have false_s := false_of_rank rule (q := s) (by omega)
    have false_t := false_of_rank rule (q := t) (by omega)
    by_contra unequal
    have reversed := false_index_mono rule monotone (by omega : t ≤ s) false_t false_s
    omega
  have persistent (u v : ℕ) (low : v + 2 ≤ u) : holds u → holds v :=
    (menuModel w).forces_mono θ ((emptyWorld_reach_iff w u v).mpr (Or.inr low))
  have input_bounded (v k : ℕ) (member : k ∈ external v) : 0 < k ∧ k ≤ M := by
    obtain ⟨x, _, occupied, rfl⟩ := (realizes v k).mp member
    exact ⟨L.positive x trivial, bounded x occupied⟩
  have growing := linear_from_adjacent rule monotone persistent input_bounded large above first
    (by simpa only [← oriented] using second)
  obtain ⟨offset, hq⟩ := Nat.exists_eq_add_of_le t_before
  have value (n : ℕ) : J (q + n) = r + 1 + (offset + n) := by
    rw [hq, oriented, Nat.add_assoc]
    exact growing _
  have current : J q = r + 1 + offset := by simpa only [Nat.add_zero] using value 0
  intro n
  change J (q + n) = J q + n
  rw [value n, current, Nat.add_assoc (r + 1) offset n]

/-- Any rank above the stopping bound certifies arbitrarily high ranks at
empty potentials at least as large as the verified potential. -/
theorem unbounded_of_high_index [Nonempty Atom]
    (L : LadderIndex (observedModel (menuModel w) θ) () (fun _ => True))
    {external : ℕ → Finset ℕ} (realizes : RealizesExternal L.index external)
    (monotone : Monotone external) {M q : ℕ}
    (bounded : ∀ x : MenuWorld w, x.state.present.Nonempty → L.index x ≤ M)
    (high : M + 4 ≤ L.index (emptyWorld w q)) (N : ℕ) :
    ∃ v, q ≤ v ∧ N < L.index (emptyWorld w v) := by
  refine ⟨q + N, by omega, ?_⟩
  rw [linear_after_high_index L realizes monotone bounded high N]
  omega

end Weighted

/-- On six atoms, rank 68 suffices given a verified bound of 64 on nonempty
ranks and exact, monotone external contributions. -/
theorem unbounded_of_index_at_least_68 {w : Cost (Fin 6)} {θ : Formula (Fin 6)}
    (L : LadderIndex (observedModel (menuModel w) θ) () (fun _ => True))
    {external : ℕ → Finset ℕ} (realizes : RealizesExternal L.index external)
    (monotone : Monotone external) {q : ℕ}
    (bounded : ∀ x : MenuWorld w, x.state.present.Nonempty → L.index x ≤ 64)
    (high : 68 ≤ L.index (emptyWorld w q)) (N : ℕ) :
    ∃ v, q ≤ v ∧ N < L.index (emptyWorld w v) :=
  unbounded_of_high_index L realizes monotone bounded high N

end Minerva.Experiments.WeightedFrames.DelayedLedger

/-- info: 'Minerva.Experiments.WeightedFrames.DelayedLedger.linear_after_high_index' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.WeightedFrames.DelayedLedger.linear_after_high_index

/-- info: 'Minerva.Experiments.WeightedFrames.DelayedLedger.unbounded_of_high_index' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.WeightedFrames.DelayedLedger.unbounded_of_high_index

/-- info: 'Minerva.Experiments.WeightedFrames.DelayedLedger.unbounded_of_index_at_least_68' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.WeightedFrames.DelayedLedger.unbounded_of_index_at_least_68
