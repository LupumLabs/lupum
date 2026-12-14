/-
Detection arity as a computed invariant (S822 intake).

`ReceiverDescent` states descent at a fixed arity `k` and identifies it with
`k`-skeleton determination.  This module collapses that indexed family of
predicates into one number, the least arity at which a family descends, and
proves it exact in both directions.

Two degenerate families report arity zero and should not be read alike: the
family that admits everything descends for the honest reason, while an
unrooted family descends only because the local hypothesis of descent is
already unsatisfiable.  Rootedness is what separates them, and the raw-row
statements below carry it where it matters.

The candidate and raw-row numbers differ at exactly one place.  A singleton
obstruction is a candidate obstruction of size one, but two receivers are
still needed to exhibit one conflicting station, so its raw-row price is two.
That correction is the whole content of the arity table.

Non-claims.  Complete delivery and enough receivers throughout.  No detector,
recognizer, decision procedure, or source correspondence is modeled here.  Of
the brief's three named decisive exhibits, two are carried below; the
six-player non-weighted constant-sum clutter is not, because the brief fixes
only six of its ten minimal winning triples and leaves the rest a free choice,
so it names a class of games rather than one game.
-/
import MinervaOrder.ReceiverDecisive

namespace MinervaOrder

namespace ReceiverArity

open FloorFamily ReceiverDescent ReceiverDecisive

variable {S : Type*} [DecidableEq S] [Fintype S]

/-! ## The minimal obstructions as a finite set -/

/-- The minimal nonfaces of `𝒜`, collected. -/
def minNonfaces (𝒜 : Family S) : Finset (Finset S) :=
  Finset.univ.filter fun C => C ∉ 𝒜 ∧ ∀ D ∈ C.powerset, D ≠ C → D ∈ 𝒜

theorem mem_minNonfaces {𝒜 : Family S} {C : Finset S} :
    C ∈ minNonfaces 𝒜 ↔ MinNonface 𝒜 C := by
  simp only [minNonfaces, Finset.mem_filter, Finset.mem_univ, true_and, MinNonface,
    Finset.mem_powerset]
  refine and_congr_right fun _ => ⟨fun h D hD => ?_, fun h D hDC hne => ?_⟩
  · obtain ⟨hDC, hne⟩ := Finset.ssubset_iff_subset_ne.mp hD
    exact h D hDC hne
  · exact h D (Finset.ssubset_iff_subset_ne.mpr ⟨hDC, hne⟩)

/-- A rooted family has no empty obstruction, so every minimal nonface of it
carries at least one station. -/
theorem card_pos_of_mem_minNonfaces {𝒜 : Family S} (h0 : ∅ ∈ 𝒜) {C : Finset S}
    (hC : C ∈ minNonfaces 𝒜) : 0 < C.card := by
  rcases Finset.eq_empty_or_nonempty C with rfl | hne
  · exact absurd h0 (mem_minNonfaces.mp hC).1
  · exact Finset.card_pos.mpr hne

/-- Every inadmissible set of a rooted family covers a minimal obstruction. -/
theorem exists_mem_minNonfaces {𝒜 : Family S} {C : Finset S} (hC : C ∉ 𝒜) :
    ∃ D ∈ minNonfaces 𝒜, D ⊆ C := by
  obtain ⟨D, hDC, hD⟩ := exists_minNonface_subset hC
  exact ⟨D, mem_minNonfaces.mpr hD, hDC⟩

/-! ## Candidate arity -/

/-- The candidate detection arity: the size of the largest minimal
obstruction. -/
def candidateArity (𝒜 : Family S) : ℕ := (minNonfaces 𝒜).sup Finset.card

/-- **Skeleton determination is an inequality on one number.** -/
theorem skeleton_iff_candidateArity_le {k : ℕ} {𝒜 : Family S} :
    Skeleton k 𝒜 ↔ candidateArity 𝒜 ≤ k := by
  rw [skeleton_iff_minNonface_card_le, candidateArity, Finset.sup_le_iff]
  exact ⟨fun h C hC => h C (mem_minNonfaces.mp hC), fun h C hC => h C (mem_minNonfaces.mpr hC)⟩

/-- The arity is attained. -/
theorem skeleton_candidateArity (𝒜 : Family S) : Skeleton (candidateArity 𝒜) 𝒜 :=
  skeleton_iff_candidateArity_le.mpr le_rfl

/-- And nothing below it works. -/
theorem not_skeleton_of_lt_candidateArity {k : ℕ} {𝒜 : Family S}
    (h : k < candidateArity 𝒜) : ¬Skeleton k 𝒜 :=
  fun hk => absurd (skeleton_iff_candidateArity_le.mp hk) (by omega)

/-- Candidate descent is exactly the candidate arity bound. -/
theorem candidateDescent_iff_candidateArity_le {R V : Type*} [DecidableEq R] [Fintype R]
    [DecidableEq V] {k : ℕ} {𝒜 : Family S} (hD : Downward 𝒜)
    (hR : k + 1 ≤ Fintype.card R) {v w : V} (hvw : v ≠ w) :
    CandidateDescent R V k 𝒜 ↔ candidateArity 𝒜 ≤ k := by
  rw [candidateDescent_iff_skeleton hD hR hvw, skeleton_iff_candidateArity_le]

/-! ## The raw-row correction

One receiver conflicts with nobody, so arity below two carries no information
about a rooted family with any obstruction at all. -/

omit [Fintype S] in
/-- A receiver never conflicts with itself. -/
theorem conflict_eq_empty_of_card_le_one {R V : Type*} [DecidableEq R] [DecidableEq V]
    {x : Scenario S R V} {U : Finset R} (hU : U.card ≤ 1) : x.conflict U = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro s hs
  obtain ⟨r, hrU, t, htU, -, -, hne⟩ := x.mem_conflict.mp hs
  exact hne (Finset.card_le_one.mp hU r hrU t htU ▸ rfl)

/-- **The singleton correction.** A rooted family with any obstruction fails
row descent below arity two, however small its obstructions are. -/
theorem not_rowDescent_of_le_one {R V : Type*} [DecidableEq R] [Fintype R] [DecidableEq V]
    {k : ℕ} {𝒜 : Family S} (hk : k ≤ 1) (h0 : ∅ ∈ 𝒜) {C : Finset S} (hC : C ∉ 𝒜)
    (hR : 2 ≤ Fintype.card R) {v w : V} (hvw : v ≠ w) : ¬RowDescent R V k 𝒜 := by
  obtain ⟨r₀, r₁, hr⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card R)
  intro h
  refine hC ?_
  have hlocal : ∀ U : Finset R, U.card ≤ k →
      (singletonGroup (fun _ => r₀) C v w).conflict U ∈ 𝒜 := by
    intro U hU
    rw [conflict_eq_empty_of_card_le_one (hU.trans hk)]
    exact h0
  have htotal := h _ (singletonGroup_complete _ C v w) hlocal
  rwa [singletonGroup_conflict_univ hr hvw] at htotal

/-! ## Raw-row arity -/

/-- The raw-row detection arity: the candidate arity, with singleton
obstructions repriced at two. -/
def rowArity (𝒜 : Family S) : ℕ :=
  (minNonfaces 𝒜).sup fun C => if C.card = 1 then 2 else C.card

theorem candidateArity_le_rowArity (𝒜 : Family S) : candidateArity 𝒜 ≤ rowArity 𝒜 :=
  Finset.sup_mono_fun fun C _ => by by_cases h : C.card = 1 <;> simp [h]

theorem rowArity_le_max (𝒜 : Family S) : rowArity 𝒜 ≤ max 2 (candidateArity 𝒜) := by
  refine Finset.sup_le fun C hC => ?_
  by_cases h : C.card = 1
  · simp [h]
  · exact (le_max_iff.mpr (Or.inr (Finset.le_sup (f := Finset.card) hC))).trans' (by simp [h])

/-- Above the correction the two numbers agree. -/
theorem rowArity_le_iff_candidateArity_le {k : ℕ} {𝒜 : Family S} (hk : 2 ≤ k) :
    rowArity 𝒜 ≤ k ↔ candidateArity 𝒜 ≤ k := by
  simp only [rowArity, candidateArity, Finset.sup_le_iff]
  refine forall_congr' fun C => forall_congr' fun _ => ?_
  by_cases h : C.card = 1
  · rw [if_pos h, h]
    exact iff_of_true hk (by omega)
  · rw [if_neg h]

/-- A rooted family with any obstruction pays at least two. -/
theorem two_le_rowArity {𝒜 : Family S} (h0 : ∅ ∈ 𝒜) {C : Finset S} (hC : C ∉ 𝒜) :
    2 ≤ rowArity 𝒜 := by
  obtain ⟨D, hD, -⟩ := exists_mem_minNonfaces hC
  have hpos := card_pos_of_mem_minNonfaces h0 hD
  refine le_trans ?_ (Finset.le_sup (f := fun C => if C.card = 1 then 2 else C.card) hD)
  by_cases h : D.card = 1
  · simp [h]
  · simp only [if_neg h]
    omega

/-- **Complete-delivery row descent is exactly the raw-row arity bound**, at
every arity, with the singleton correction carried by the number itself. -/
theorem rowDescent_iff_rowArity_le {R V : Type*} [DecidableEq R] [Fintype R] [DecidableEq V]
    {k : ℕ} {𝒜 : Family S} (hD : Downward 𝒜) (hR : k + 1 ≤ Fintype.card R)
    (hR2 : 2 ≤ Fintype.card R) {v w : V} (hvw : v ≠ w) :
    RowDescent R V k 𝒜 ↔ rowArity 𝒜 ≤ k := by
  rcases Nat.lt_or_ge k 2 with hk | hk
  swap
  · rw [rowDescent_iff_skeleton hk hD hR hvw, skeleton_iff_candidateArity_le,
      rowArity_le_iff_candidateArity_le hk]
  have hk1 : k ≤ 1 := by omega
  by_cases h0 : (∅ : Finset S) ∈ 𝒜
  · by_cases hfull : ∀ C : Finset S, C ∈ 𝒜
    · refine iff_of_true (fun _ _ _ => hfull _) (Finset.sup_le fun C hC => ?_)
      exact absurd (hfull C) (mem_minNonfaces.mp hC).1
    · obtain ⟨C, hC⟩ := not_forall.mp hfull
      exact iff_of_false (not_rowDescent_of_le_one hk1 h0 hC hR2 hvw)
        (by have := two_le_rowArity h0 hC; omega)
  · refine iff_of_true (fun _ _ hlocal => ?_) (Finset.sup_le fun C hC => ?_)
    · have hempty := hlocal ∅ (by simp)
      rw [conflict_eq_empty_of_card_le_one (by simp)] at hempty
      exact absurd hempty h0
    · have hCe : C = ∅ := by
        by_contra hne
        exact h0 ((mem_minNonfaces.mp hC).2 ∅
          (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.empty_subset C, Ne.symm hne⟩))
      simp [hCe]

/-! ## The arity of the decisive shapes

The classification of `ReceiverDecisive` sorts decisive pair-determined
complexes into two shapes.  They carry the same raw-row price and differ by
one in the candidate price, which is exactly the singleton correction. -/

section Shapes

variable {n : ℕ}

theorem candidateArity_of_dictatorshipShape {A : AdversaryStructure n} {g : Fin n}
    (h : DictatorshipShape A g) : candidateArity A = 1 := by
  refine le_antisymm (skeleton_iff_candidateArity_le.mp h.skeleton_one) ?_
  by_contra hlt
  have h0 : Skeleton 0 A := skeleton_iff_candidateArity_le.mpr (by omega)
  refine (h {g}).mp (h0 {g} fun C _ hC0 => ?_) (Finset.mem_singleton_self g)
  rw [Nat.le_zero, Finset.card_eq_zero] at hC0
  exact hC0 ▸ (h ∅).mpr (Finset.notMem_empty g)

theorem rowArity_of_dictatorshipShape {A : AdversaryStructure n} {g : Fin n}
    (h : DictatorshipShape A g) : rowArity A = 2 := by
  refine le_antisymm ?_ (two_le_rowArity ((h ∅).mpr (Finset.notMem_empty g))
    (fun hg => (h {g}).mp hg (Finset.mem_singleton_self g)))
  simpa [candidateArity_of_dictatorshipShape h] using rowArity_le_max A

theorem candidateArity_of_majorityShape {A : AdversaryStructure n} {a b c : Fin n}
    (h : MajorityShape A a b c) : candidateArity A = 2 := by
  refine le_antisymm (skeleton_iff_candidateArity_le.mp h.skeleton_two) ?_
  by_contra hlt
  exact h.not_skeleton_one (skeleton_iff_candidateArity_le.mpr (by omega))

theorem rowArity_of_majorityShape {A : AdversaryStructure n} {a b c : Fin n}
    (h : MajorityShape A a b c) : rowArity A = 2 := by
  refine le_antisymm ?_ ?_
  · simpa [candidateArity_of_majorityShape h] using rowArity_le_max A
  · have hle := candidateArity_le_rowArity A
    rw [candidateArity_of_majorityShape h] at hle
    exact hle

/-- **The decisive pair-determined shapes cost two raw rows, and only the
dictatorship saves a candidate comparison.** -/
theorem rowArity_eq_two_of_shapes {A : AdversaryStructure n}
    (h : (∃ g : Fin n, DictatorshipShape A g) ∨ ∃ a b c : Fin n, MajorityShape A a b c) :
    rowArity A = 2 := by
  rcases h with ⟨g, hg⟩ | ⟨a, b, c, hM⟩
  · exact rowArity_of_dictatorshipShape hg
  · exact rowArity_of_majorityShape hM

end Shapes

/-! ## A decisive structure beyond the classification

The weighted quota `[3; 2, 1, 1, 1]`: one heavy station of weight two and
three light stations of weight one, with threshold three over a total of
five.  Its minimal winning coalitions are each heavy-light pair and the set
of all three light stations, so its admissible complex is the eight sets of
weight at most two.  It is decisive and has arity three, which is why the
pair-determined classification cannot reach it. -/

/-- The admissible (losing) complex of the quota game `[3; 2, 1, 1, 1]`. -/
def quota3211 : AdversaryStructure 4 := {∅, {0}, {1}, {2}, {3}, {1, 2}, {1, 3}, {2, 3}}

theorem quota3211_downward : Downward quota3211 := by decide

theorem quota3211_nonempty : quota3211.Nonempty := ⟨∅, by decide⟩

/-- The quota game is decisive: exactly one of every complementary pair
of coalitions wins. -/
theorem quota3211_selfDual : SelfDual quota3211 :=
  (selfDual_iff_faceSelfDual quota3211_downward).mpr (by decide)

theorem quota3211_not_skeleton_two : ¬Skeleton 2 quota3211 := by decide

theorem quota3211_skeleton_three : Skeleton 3 quota3211 := by decide

/-- Its candidate arity is three: the all-light coalition is a minimal
obstruction of size three. -/
theorem quota3211_candidateArity : candidateArity quota3211 = 3 := by
  refine le_antisymm (skeleton_iff_candidateArity_le.mp quota3211_skeleton_three) ?_
  by_contra hlt
  exact quota3211_not_skeleton_two (skeleton_iff_candidateArity_le.mpr (by omega))

/-- Its raw-row arity is three as well: the correction only ever lifts
singleton obstructions. -/
theorem quota3211_rowArity : rowArity quota3211 = 3 := by
  refine le_antisymm ?_ ?_
  · simpa [quota3211_candidateArity] using rowArity_le_max quota3211
  · have h := candidateArity_le_rowArity quota3211
    rw [quota3211_candidateArity] at h
    exact h

/-- **The classification is sharp at arity two.** A decisive complex of
arity three is neither a dictatorship nor a three-station majority, so
raising the detection arity by one leaves the classified shapes behind. -/
theorem quota3211_beyond_classification :
    ¬((∃ g : Fin 4, DictatorshipShape quota3211 g) ∨
      ∃ a b c : Fin 4, MajorityShape quota3211 a b c) := fun h =>
  quota3211_not_skeleton_two
    ((selfDual_and_skeleton_two_iff_shapes quota3211_downward quota3211_nonempty).mpr h).2

/-! ## A non-weighted decisive structure of the same arity

The Fano game on seven stations, whose minimal winning coalitions are the
seven lines of the Fano plane.  The research brief names this game but fixes
no labelling of its points, so the incidence property is proved here rather
than assumed: the line set below is checked to put every two distinct
stations on exactly one line.  The brief records it as non-weighted, which is
why it is worth carrying beside the quota game; that attribute is cited, not
mechanized, and nothing below depends on it. -/

/-- The seven lines of a Fano plane on seven stations. -/
def fanoLines : Finset (Finset (Fin 7)) :=
  {{0, 1, 2}, {0, 3, 4}, {0, 5, 6}, {1, 3, 5}, {1, 4, 6}, {2, 3, 6}, {2, 4, 5}}

/-- The admissible complex of the Fano game: the sets containing no line. -/
def fano : AdversaryStructure 7 :=
  Finset.univ.filter fun X => ∀ L ∈ fanoLines, ¬L ⊆ X

theorem mem_fano {X : Finset (Fin 7)} : X ∈ fano ↔ ∀ L ∈ fanoLines, ¬L ⊆ X := by
  simp [fano]

set_option maxRecDepth 4000 in
theorem fanoLines_card : ∀ L ∈ fanoLines, L.card = 3 := by decide

set_option maxRecDepth 4000 in
/-- The defining incidence property, which earns the name. -/
theorem fanoLines_pairwise : ∀ p q : Fin 7, p ≠ q →
    (fanoLines.filter fun L => p ∈ L ∧ q ∈ L).card = 1 := by decide

theorem fano_downward : Downward fano := fun _ hB _ hCB =>
  mem_fano.mpr fun L hL hLC => mem_fano.mp hB L hL (hLC.trans hCB)

theorem fano_nonempty : fano.Nonempty :=
  ⟨∅, mem_fano.mpr fun L hL hL0 => by
    have hcard := fanoLines_card L hL
    rw [Finset.subset_empty.mp hL0] at hcard
    simp at hcard⟩

set_option maxRecDepth 20000 in
theorem fano_faceSelfDual : FaceSelfDual fano := by decide

theorem fano_selfDual : SelfDual fano :=
  (selfDual_iff_faceSelfDual fano_downward).mpr fano_faceSelfDual

/-- A set is inadmissible only through a line, and lines have three
stations, so the game is `3`-determined without any search. -/
theorem fano_skeleton_three : Skeleton 3 fano := by
  intro B hB
  refine mem_fano.mpr fun L hL hLB => ?_
  exact mem_fano.mp (hB L hLB (by rw [fanoLines_card L hL])) L hL subset_rfl

set_option maxRecDepth 8000 in
theorem fano_not_skeleton_two : ¬Skeleton 2 fano := by decide

theorem fano_candidateArity : candidateArity fano = 3 := by
  refine le_antisymm (skeleton_iff_candidateArity_le.mp fano_skeleton_three) ?_
  by_contra hlt
  exact fano_not_skeleton_two (skeleton_iff_candidateArity_le.mpr (by omega))

theorem fano_rowArity : rowArity fano = 3 := by
  refine le_antisymm ?_ ?_
  · simpa [fano_candidateArity] using rowArity_le_max fano
  · have h := candidateArity_le_rowArity fano
    rw [fano_candidateArity] at h
    exact h

theorem fano_beyond_classification :
    ¬((∃ g : Fin 7, DictatorshipShape fano g) ∨
      ∃ a b c : Fin 7, MajorityShape fano a b c) := fun h =>
  fano_not_skeleton_two
    ((selfDual_and_skeleton_two_iff_shapes fano_downward fano_nonempty).mpr h).2

end ReceiverArity

end MinervaOrder

/-- info: 'MinervaOrder.ReceiverArity.minNonfaces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverArity.minNonfaces

/-- info: 'MinervaOrder.ReceiverArity.mem_minNonfaces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverArity.mem_minNonfaces

/-- info: 'MinervaOrder.ReceiverArity.card_pos_of_mem_minNonfaces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverArity.card_pos_of_mem_minNonfaces

/-- info: 'MinervaOrder.ReceiverArity.exists_mem_minNonfaces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverArity.exists_mem_minNonfaces

/-- info: 'MinervaOrder.ReceiverArity.candidateArity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverArity.candidateArity

/-- info: 'MinervaOrder.ReceiverArity.skeleton_iff_candidateArity_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverArity.skeleton_iff_candidateArity_le

/-- info: 'MinervaOrder.ReceiverArity.skeleton_candidateArity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverArity.skeleton_candidateArity

/-- info: 'MinervaOrder.ReceiverArity.not_skeleton_of_lt_candidateArity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverArity.not_skeleton_of_lt_candidateArity

/-- info: 'MinervaOrder.ReceiverArity.candidateDescent_iff_candidateArity_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverArity.candidateDescent_iff_candidateArity_le

/-- info: 'MinervaOrder.ReceiverArity.conflict_eq_empty_of_card_le_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverArity.conflict_eq_empty_of_card_le_one

/-- info: 'MinervaOrder.ReceiverArity.not_rowDescent_of_le_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverArity.not_rowDescent_of_le_one

/-- info: 'MinervaOrder.ReceiverArity.rowArity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverArity.rowArity

/-- info: 'MinervaOrder.ReceiverArity.candidateArity_le_rowArity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverArity.candidateArity_le_rowArity

/-- info: 'MinervaOrder.ReceiverArity.rowArity_le_max' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverArity.rowArity_le_max

/-- info: 'MinervaOrder.ReceiverArity.rowArity_le_iff_candidateArity_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverArity.rowArity_le_iff_candidateArity_le

/-- info: 'MinervaOrder.ReceiverArity.two_le_rowArity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverArity.two_le_rowArity

/-- info: 'MinervaOrder.ReceiverArity.rowDescent_iff_rowArity_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverArity.rowDescent_iff_rowArity_le

/-- info: 'MinervaOrder.ReceiverArity.candidateArity_of_dictatorshipShape' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverArity.candidateArity_of_dictatorshipShape

/-- info: 'MinervaOrder.ReceiverArity.rowArity_of_dictatorshipShape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverArity.rowArity_of_dictatorshipShape

/-- info: 'MinervaOrder.ReceiverArity.candidateArity_of_majorityShape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverArity.candidateArity_of_majorityShape

/-- info: 'MinervaOrder.ReceiverArity.rowArity_of_majorityShape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverArity.rowArity_of_majorityShape

/-- info: 'MinervaOrder.ReceiverArity.rowArity_eq_two_of_shapes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverArity.rowArity_eq_two_of_shapes

/-- info: 'MinervaOrder.ReceiverArity.quota3211' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverArity.quota3211

/-- info: 'MinervaOrder.ReceiverArity.quota3211_downward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverArity.quota3211_downward

/-- info: 'MinervaOrder.ReceiverArity.quota3211_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverArity.quota3211_nonempty

/-- info: 'MinervaOrder.ReceiverArity.quota3211_selfDual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverArity.quota3211_selfDual

/-- info: 'MinervaOrder.ReceiverArity.quota3211_not_skeleton_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverArity.quota3211_not_skeleton_two

/-- info: 'MinervaOrder.ReceiverArity.quota3211_skeleton_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverArity.quota3211_skeleton_three

/-- info: 'MinervaOrder.ReceiverArity.quota3211_candidateArity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverArity.quota3211_candidateArity

/-- info: 'MinervaOrder.ReceiverArity.quota3211_rowArity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverArity.quota3211_rowArity

/-- info: 'MinervaOrder.ReceiverArity.quota3211_beyond_classification' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverArity.quota3211_beyond_classification

/-- info: 'MinervaOrder.ReceiverArity.fanoLines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverArity.fanoLines

/-- info: 'MinervaOrder.ReceiverArity.fano' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverArity.fano

/-- info: 'MinervaOrder.ReceiverArity.mem_fano' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverArity.mem_fano

/-- info: 'MinervaOrder.ReceiverArity.fanoLines_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverArity.fanoLines_card

/-- info: 'MinervaOrder.ReceiverArity.fanoLines_pairwise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverArity.fanoLines_pairwise

/-- info: 'MinervaOrder.ReceiverArity.fano_downward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverArity.fano_downward

/-- info: 'MinervaOrder.ReceiverArity.fano_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverArity.fano_nonempty

/-- info: 'MinervaOrder.ReceiverArity.fano_faceSelfDual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverArity.fano_faceSelfDual

/-- info: 'MinervaOrder.ReceiverArity.fano_selfDual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverArity.fano_selfDual

/-- info: 'MinervaOrder.ReceiverArity.fano_skeleton_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverArity.fano_skeleton_three

/-- info: 'MinervaOrder.ReceiverArity.fano_not_skeleton_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverArity.fano_not_skeleton_two

/-- info: 'MinervaOrder.ReceiverArity.fano_candidateArity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverArity.fano_candidateArity

/-- info: 'MinervaOrder.ReceiverArity.fano_rowArity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverArity.fano_rowArity

/-- info: 'MinervaOrder.ReceiverArity.fano_beyond_classification' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverArity.fano_beyond_classification
