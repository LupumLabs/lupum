import MinervaOrder.FairClosure

/-! Fixed finite families of whole-state joins. One covering word suffices;
no conversion of a whole-state join into coordinate unit actions is used. -/
namespace MinervaOrder.JoinFamily
open MinervaOrder.FairClosure
variable {ι S : Type*} [SemilatticeSup S]

def action (inputs : ι → S) (i : ι) (s : S) : S := s ⊔ inputs i

/-- Every prefix retains its seed. -/
theorem seed_le_word (inputs : ι → S) (w : List ι) (s : S) :
    s ≤ stepWord (action inputs) w s := by
  induction w generalizing s with
  | nil => exact le_rfl
  | cons i w ih => exact le_trans le_sup_left (ih (action inputs i s))

/-- Every selected input is retained by the remainder of the word. -/
theorem input_le_word (inputs : ι → S) {w : List ι} {i : ι} (hi : i ∈ w) (s : S) :
    inputs i ≤ stepWord (action inputs) w s := by
  induction w generalizing s with
  | nil => simp at hi
  | cons j w ih =>
    rcases List.mem_cons.mp hi with rfl | hi
    · exact le_trans le_sup_right (seed_le_word inputs w (action inputs i s))
    · exact ih hi (action inputs j s)

/-- A common upper bound is preserved by the entire word. -/
theorem word_le (inputs : ι → S) (w : List ι) {s z : S}
    (hs : s ≤ z) (hi : ∀ i ∈ w, inputs i ≤ z) : stepWord (action inputs) w s ≤ z := by
  induction w generalizing s with
  | nil => exact hs
  | cons i w ih =>
    exact ih (sup_le hs (hi i (by simp))) (fun j hj => hi j (by simp [hj]))

variable [Fintype ι] [Nonempty ι]

noncomputable def endpoint (inputs : ι → S) (s : S) : S :=
  s ⊔ Finset.univ.sup' Finset.univ_nonempty inputs

/-- The explicit endpoint is least among all common fixed points above the seed. -/
theorem endpoint_least (inputs : ι → S) (s : S) :
    LeastCommonFixed (action inputs) s (endpoint inputs s) := by
  refine ⟨?_, le_sup_left, ?_⟩
  · intro i
    apply sup_eq_left.mpr
    exact le_trans (Finset.le_sup' inputs (Finset.mem_univ i)) le_sup_right
  · intro z hs hz
    apply sup_le hs
    exact Finset.sup'_le _ _ fun i _ => le_trans le_sup_right (le_of_eq (hz i))

/-- Any word selecting every input reaches the endpoint, with duplicates permitted. -/
theorem word_eq_endpoint (inputs : ι → S) (w : List ι) (hc : Covers w) (s : S) :
    stepWord (action inputs) w s = endpoint inputs s := by
  apply le_antisymm
  · apply word_le inputs w le_sup_left
    intro i _
    exact le_trans (Finset.le_sup' inputs (Finset.mem_univ i)) le_sup_right
  · exact sup_le (seed_le_word inputs w s)
      (Finset.sup'_le _ _ fun i _ => input_le_word inputs (hc i) s)

/-- A fair run stabilizes after its first covering prefix, independently of numeric heights. -/
theorem leastClosure (inputs : ι → S) (s : S) : LeastClosure (action inputs) s := by
  refine ⟨endpoint inputs s, endpoint_least inputs s, ?_⟩
  intro schedule hfair
  obtain ⟨T, _, hcov⟩ := hfair.exists_covers 0
  simp only [List.drop_zero] at hcov
  have he : run (action inputs) s schedule T = endpoint inputs s := by
    rw [run_eq_stepWord_played]
    exact word_eq_endpoint inputs _ hcov s
  have hf : CommonFixed (action inputs) (run (action inputs) s schedule T) :=
    he ▸ (endpoint_least inputs s).1
  exact he ▸ hf.stabilizes

/-- info: 'MinervaOrder.JoinFamily.seed_le_word' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.JoinFamily.seed_le_word

/-- info: 'MinervaOrder.JoinFamily.input_le_word' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.JoinFamily.input_le_word

/-- info: 'MinervaOrder.JoinFamily.word_le' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.JoinFamily.word_le

/-- info: 'MinervaOrder.JoinFamily.endpoint_least' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.JoinFamily.endpoint_least

/-- info: 'MinervaOrder.JoinFamily.word_eq_endpoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.JoinFamily.word_eq_endpoint

/-- info: 'MinervaOrder.JoinFamily.leastClosure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.JoinFamily.leastClosure

end MinervaOrder.JoinFamily
