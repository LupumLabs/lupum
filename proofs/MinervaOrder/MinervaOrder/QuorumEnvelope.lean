/-
The quorum envelope, mechanized (S393, ruling R-112).

Layer-1 statements for the S391/S392 robust-aggregation record
(`docs/metis-quorum-median.adoc`): the structured-adversary envelope
theorem, the Q2 feasibility bound in both directions, the symmetric
instance as order statistics, and the collapse to the unique quorum
median at `n = 2f + 1`.

Statement discipline: every theorem is stated over the weakest
structure that carries it. The envelope and both Q2 directions hold in
an arbitrary lattice, with hull-validity defined free of any structure
hypothesis and the envelope itself needing only the per-member
honest-survivor condition, strictly weaker than Q2 (the interval may
be empty); the two-spellings collapse takes `DistribLattice` alone,
the hypothesis the executable suite's `M3` exhibit proved
load-bearing, and `BoundedOrder` appears only inside the proof as the
scaffolding of an intermediate total-fold lemma, discharged through
the doubly pointed completion. The suite
(`src/metis/tests/history/median.rs`, `coterie.rs`) pins the same laws
at bounded model sizes; these declarations are the authority on
quantifier scope at arbitrary size.
-/
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Data.Fintype.Powerset

namespace MinervaOrder

open Finset

variable {L : Type*} {n : ℕ}

/-- An adversary structure over `n` reporters: the admissible corrupt
sets. The candidate honest sets are the complements. -/
abbrev AdversaryStructure (n : ℕ) := Finset (Finset (Fin n))

/-- The Q2 condition: no two admissible corrupt sets cover the roster
(pairs of a set with itself included, so no admissible set is the
whole roster). -/
def Q2 (𝒜 : AdversaryStructure n) : Prop :=
  ∀ ⦃A⦄, A ∈ 𝒜 → ∀ ⦃B⦄, B ∈ 𝒜 → A ∪ B ≠ Finset.univ

/-- Under Q2, every two candidate honest sets share a reporter. -/
theorem Q2.compl_inter_nonempty {𝒜 : AdversaryStructure n} (h : Q2 𝒜)
    {A B : Finset (Fin n)} (hA : A ∈ 𝒜) (hB : B ∈ 𝒜) :
    (Aᶜ ∩ Bᶜ).Nonempty := by
  rw [← Finset.compl_union, Finset.nonempty_iff_ne_empty, Ne,
    Finset.compl_eq_empty_iff]
  exact h hA hB

/-- Under Q2, every candidate honest set is nonempty. -/
theorem Q2.compl_nonempty {𝒜 : AdversaryStructure n} (h : Q2 𝒜)
    {A : Finset (Fin n)} (hA : A ∈ 𝒜) : (Aᶜ : Finset (Fin n)).Nonempty := by
  simpa using h.compl_inter_nonempty hA hA

/-- The per-member form: every admissible corrupt set leaves at least
one honest reporter. Strictly weaker than Q2, and the envelope
theorem needs only this. -/
theorem Q2.honest_nonempty {𝒜 : AdversaryStructure n} (h : Q2 𝒜) :
    ∀ A ∈ 𝒜, (Aᶜ : Finset (Fin n)).Nonempty :=
  fun _ hA => h.compl_nonempty hA

section GeneralLattice

variable [Lattice L]

/-- Hull-validity of a value `p` at a profile `x` under the structure
`𝒜`: whichever admissible set is corrupt, some honest reporter
remains and `p` lies between the meet and the join of the honest
reports. The definition assumes nothing about `𝒜`; an admissible
whole-roster corruption leaves no honest hull, so nothing is valid
under it. -/
def HullValid (𝒜 : AdversaryStructure n) (x : Fin n → L) (p : L) : Prop :=
  ∀ A ∈ 𝒜, ∃ hne : (Aᶜ : Finset (Fin n)).Nonempty,
    (Aᶜ).inf' hne x ≤ p ∧ p ≤ (Aᶜ).sup' hne x

/-- The lower coalition term: the join over admissible corrupt sets of
the meet of the honest complement. Defined under the per-member
honest-survivor hypothesis alone, strictly weaker than Q2. -/
def lowTerm (𝒜 : AdversaryStructure n) (h𝒜 : 𝒜.Nonempty)
    (hne : ∀ A ∈ 𝒜, (Aᶜ : Finset (Fin n)).Nonempty)
    (x : Fin n → L) : L :=
  𝒜.attach.sup' (Finset.attach_nonempty_iff.mpr h𝒜)
    fun A => (A.1ᶜ).inf' (hne A.1 A.2) x

/-- The upper coalition term: the meet over admissible corrupt sets of
the join of the honest complement. -/
def highTerm (𝒜 : AdversaryStructure n) (h𝒜 : 𝒜.Nonempty)
    (hne : ∀ A ∈ 𝒜, (Aᶜ : Finset (Fin n)).Nonempty)
    (x : Fin n → L) : L :=
  𝒜.attach.inf' (Finset.attach_nonempty_iff.mpr h𝒜)
    fun A => (A.1ᶜ).sup' (hne A.1 A.2) x

/-- **The structured envelope theorem.** In an arbitrary lattice, a
value of any provenance is hull-valid at a profile exactly when it
lies between the two coalition terms. Neither distributivity,
down-closure, nor Q2 is needed — only the per-member honest-survivor
hypothesis that makes the terms speakable; the interval may be empty. -/
theorem hullValid_iff_between {𝒜 : AdversaryStructure n}
    (h𝒜 : 𝒜.Nonempty) (hne : ∀ A ∈ 𝒜, (Aᶜ : Finset (Fin n)).Nonempty)
    (x : Fin n → L) (p : L) :
    HullValid 𝒜 x p ↔
      lowTerm 𝒜 h𝒜 hne x ≤ p ∧ p ≤ highTerm 𝒜 h𝒜 hne x := by
  unfold lowTerm highTerm
  constructor
  · intro h
    refine ⟨Finset.sup'_le _ _ fun A _ => ?_,
      Finset.le_inf' _ _ fun A _ => ?_⟩
    · obtain ⟨hne', h1, -⟩ := h A.1 A.2
      exact h1
    · obtain ⟨hne', -, h2⟩ := h A.1 A.2
      exact h2
  · rintro ⟨hl, hh⟩ A hA
    exact ⟨hne A hA,
      le_trans
        (Finset.le_sup'
          (f := fun A : {A // A ∈ 𝒜} =>
            (A.1ᶜ).inf' (hne A.1 A.2) x)
          (mem_attach _ ⟨A, hA⟩)) hl,
      le_trans hh
        (Finset.inf'_le
          (f := fun A : {A // A ∈ 𝒜} =>
            (A.1ᶜ).sup' (hne A.1 A.2) x)
          (mem_attach _ ⟨A, hA⟩))⟩

/-- An admissible whole-roster corruption falsifies validity outright:
there is no honest hull to stand in. -/
theorem not_hullValid_of_univ_mem {𝒜 : AdversaryStructure n}
    (huniv : Finset.univ ∈ 𝒜) (x : Fin n → L) (p : L) :
    ¬HullValid 𝒜 x p := by
  intro hp
  obtain ⟨hne, -⟩ := hp _ huniv
  rw [Finset.compl_univ] at hne
  exact Finset.not_nonempty_empty hne

/-- **Q2 is sufficient.** Under Q2 the envelope is nonempty at every
profile: a reporter honest under both candidate corrupt sets wedges
every lower term below every upper term. -/
theorem lowTerm_le_highTerm {𝒜 : AdversaryStructure n}
    (h𝒜 : 𝒜.Nonempty) (hQ : Q2 𝒜) (x : Fin n → L) :
    lowTerm 𝒜 h𝒜 hQ.honest_nonempty x ≤
      highTerm 𝒜 h𝒜 hQ.honest_nonempty x := by
  refine Finset.sup'_le _ _ fun A _ => Finset.le_inf' _ _ fun B _ => ?_
  obtain ⟨i, hi⟩ := hQ.compl_inter_nonempty A.2 B.2
  rw [Finset.mem_inter] at hi
  exact le_trans (Finset.inf'_le _ hi.1) (Finset.le_sup' _ hi.2)

/-- Under Q2 a hull-valid value exists at every profile: the lower
coalition term itself. -/
theorem hullValid_lowTerm {𝒜 : AdversaryStructure n}
    (h𝒜 : 𝒜.Nonempty) (hQ : Q2 𝒜) (x : Fin n → L) :
    HullValid 𝒜 x (lowTerm 𝒜 h𝒜 hQ.honest_nonempty x) :=
  (hullValid_iff_between h𝒜 hQ.honest_nonempty x _).mpr
    ⟨le_refl _, lowTerm_le_highTerm h𝒜 hQ x⟩

/-- The covering profile: reporters honest under `A` say `b`, the rest
say `a`. -/
def coverProfile (A : Finset (Fin n)) (a b : L) : Fin n → L :=
  fun i => if i ∈ Aᶜ then b else a

/-- **Q2 is necessary.** In a lattice with two strictly comparable
elements, a covering pair of corrupt sets admits a profile at which no
value satisfies both hull constraints: validity would force
`b ≤ p ≤ a`. -/
theorem no_valid_value_of_cover {A B : Finset (Fin n)}
    (hcover : A ∪ B = Finset.univ)
    (hAc : (Aᶜ : Finset (Fin n)).Nonempty)
    (hBc : (Bᶜ : Finset (Fin n)).Nonempty) {a b : L} (hab : a < b) :
    ¬∃ p : L,
      ((Aᶜ).inf' hAc (coverProfile A a b) ≤ p ∧
        p ≤ (Aᶜ).sup' hAc (coverProfile A a b)) ∧
      ((Bᶜ).inf' hBc (coverProfile A a b) ≤ p ∧
        p ≤ (Bᶜ).sup' hBc (coverProfile A a b)) := by
  rintro ⟨p, ⟨hlow, -⟩, ⟨-, hhigh⟩⟩
  have hb : b ≤ (Aᶜ).inf' hAc (coverProfile A a b) :=
    Finset.le_inf' _ _ fun i hi => by simp [coverProfile, hi]
  have ha : (Bᶜ).sup' hBc (coverProfile A a b) ≤ a := by
    refine Finset.sup'_le _ _ fun i hi => ?_
    have hiA : i ∉ (Aᶜ : Finset (Fin n)) := by
      rw [Finset.mem_compl] at hi ⊢
      rw [not_not]
      rcases Finset.mem_union.mp (hcover ▸ Finset.mem_univ i) with h | h
      · exact h
      · exact absurd h hi
    simp [coverProfile, hiA]
  exact lt_irrefl a
    (lt_of_lt_of_le hab (le_trans hb (le_trans hlow (le_trans hhigh ha))))

/-- **Uniform satisfiability is exactly Q2.** In a lattice with one
strict pair, a hull-valid value exists at every profile iff no two
admissible corrupt sets cover the roster: a covering pair either
leaves some honest set empty (killing every profile) or is refuted on
the covering profile. -/
theorem exists_hullValid_iff {𝒜 : AdversaryStructure n}
    (h𝒜 : 𝒜.Nonempty) {a b : L} (hab : a < b) :
    (∀ x : Fin n → L, ∃ p, HullValid 𝒜 x p) ↔ Q2 𝒜 := by
  constructor
  · intro hall A hA B hB hcover
    by_cases hAc : (Aᶜ : Finset (Fin n)).Nonempty
    · by_cases hBc : (Bᶜ : Finset (Fin n)).Nonempty
      · obtain ⟨p, hp⟩ := hall (coverProfile A a b)
        obtain ⟨hne1, hpair1⟩ := hp A hA
        obtain ⟨hne2, hpair2⟩ := hp B hB
        exact no_valid_value_of_cover hcover hAc hBc hab ⟨p, hpair1, hpair2⟩
      · obtain ⟨p, hp⟩ := hall fun _ => a
        obtain ⟨hne, -⟩ := hp B hB
        exact hBc hne
    · obtain ⟨p, hp⟩ := hall fun _ => a
      obtain ⟨hne, -⟩ := hp A hA
      exact hAc hne
  · intro hQ x
    exact ⟨lowTerm 𝒜 h𝒜 hQ.honest_nonempty x, hullValid_lowTerm h𝒜 hQ x⟩

end GeneralLattice

/-! ## The symmetric instance: order statistics -/

/-- The symmetric adversary structure with fault budget `f`: every set
of at most `f` reporters is admissible. -/
def symmFamily (n f : ℕ) : AdversaryStructure n :=
  Finset.univ.powerset.filter fun A => A.card ≤ f

theorem mem_symmFamily {f : ℕ} {A : Finset (Fin n)} :
    A ∈ symmFamily n f ↔ A.card ≤ f := by
  simp [symmFamily]

theorem symmFamily_nonempty (n f : ℕ) : (symmFamily n f).Nonempty :=
  ⟨∅, mem_symmFamily.mpr (by simp)⟩

/-- **The symmetric feasibility bound.** The symmetric structure
satisfies Q2 exactly when `n ≥ 2f + 1`. -/
theorem q2_symmFamily_iff {f : ℕ} :
    Q2 (symmFamily n f) ↔ 2 * f + 1 ≤ n := by
  constructor
  · intro hQ
    by_contra hn
    obtain ⟨A, -, hcard⟩ :=
      Finset.exists_subset_card_eq
        (show min f n ≤ (Finset.univ : Finset (Fin n)).card by
          simp only [Finset.card_univ, Fintype.card_fin]
          exact min_le_right f n)
    have hAmem : A ∈ symmFamily n f :=
      mem_symmFamily.mpr (hcard ▸ min_le_left f n)
    have hBmem : Aᶜ ∈ symmFamily n f := by
      rw [mem_symmFamily, Finset.card_compl, hcard]
      simp only [Fintype.card_fin]
      omega
    exact hQ hAmem hBmem (Finset.union_compl A)
  · intro hn A hA B hB hcover
    have h1 : (A ∪ B).card = n := by
      rw [hcover]
      simp
    have h2 := Finset.card_union_le A B
    have h3 := mem_symmFamily.mp hA
    have h4 := mem_symmFamily.mp hB
    omega

section SymmValidity

variable [Lattice L]

/-- Uniform satisfiability under the symmetric structure is exactly
the roster bound: in a lattice with one strict pair, a hull-valid
value exists at every profile iff `n ≥ 2f + 1`. -/
theorem exists_hullValid_symmFamily_iff {f : ℕ} {a b : L} (hab : a < b) :
    (∀ x : Fin n → L, ∃ p, HullValid (symmFamily n f) x p) ↔
      2 * f + 1 ≤ n :=
  (exists_hullValid_iff (symmFamily_nonempty n f) hab).trans
    q2_symmFamily_iff

end SymmValidity

section OrderStat

variable [Lattice L]

/-- The `k`-th smallest of `n` reports as a lattice term, `k` 1-based:
the join over exact-cardinality `(n - k + 1)`-subsets of their meets
(the disjunctive spelling). -/
def orderStat (k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) (x : Fin n → L) : L :=
  ((Finset.univ : Finset (Fin n)).powersetCard (n + 1 - k)).attach.sup'
    (Finset.attach_nonempty_iff.mpr (Finset.powersetCard_nonempty.mpr (by
      simp only [Finset.card_univ, Fintype.card_fin]
      omega)))
    fun S => S.1.inf'
      (Finset.card_pos.mp (by
        rw [(Finset.mem_powersetCard.mp S.2).2]
        omega)) x

/-- The dual spelling: the meet over exact-cardinality `k`-subsets of
their joins (the conjunctive spelling). -/
def orderStatDual (k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) (x : Fin n → L) : L :=
  ((Finset.univ : Finset (Fin n)).powersetCard k).attach.inf'
    (Finset.attach_nonempty_iff.mpr (Finset.powersetCard_nonempty.mpr (by
      simp only [Finset.card_univ, Fintype.card_fin]
      omega)))
    fun S => S.1.sup'
      (Finset.card_pos.mp (by
        rw [(Finset.mem_powersetCard.mp S.2).2]
        omega)) x

theorem orderStatDual_congr {k k' : ℕ} (h : k = k') {hk : 1 ≤ k}
    {hkn : k ≤ n} (x : Fin n → L) :
    orderStatDual k hk hkn x = orderStatDual k' (h ▸ hk) (h ▸ hkn) x := by
  subst h
  rfl

/-- The symmetric lower coalition term is the `(f+1)`-th smallest
order statistic. -/
theorem lowTerm_symmFamily {f : ℕ} (hfn : f < n)
    (hQ : Q2 (symmFamily n f)) (x : Fin n → L) :
    lowTerm (symmFamily n f) (symmFamily_nonempty n f)
        hQ.honest_nonempty x =
      orderStat (f + 1) (by omega) (by omega) x := by
  apply le_antisymm
  · -- Every honest complement contains an exact `(n - f)`-subset.
    refine Finset.sup'_le _ _ fun A _ => ?_
    have hAcard : A.1.card ≤ f := mem_symmFamily.mp A.2
    have hsub : n - f ≤ (A.1ᶜ).card := by
      rw [Finset.card_compl]
      simp only [Fintype.card_fin]
      omega
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hsub
    have hSmem : S ∈ (Finset.univ : Finset (Fin n)).powersetCard
        (n + 1 - (f + 1)) := by
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ S, by omega⟩
    refine le_trans ?_ (Finset.le_sup' _ (mem_attach _ ⟨S, hSmem⟩))
    exact Finset.le_inf' _ _ fun i hi => Finset.inf'_le _ (hSsub hi)
  · -- Every exact `(n - f)`-subset is some honest complement.
    refine Finset.sup'_le _ _ fun S _ => ?_
    have hScard : S.1.card = n + 1 - (f + 1) :=
      (Finset.mem_powersetCard.mp S.2).2
    have hAmem : S.1ᶜ ∈ symmFamily n f := by
      rw [mem_symmFamily, Finset.card_compl, hScard]
      simp only [Fintype.card_fin]
      omega
    refine le_trans ?_ (Finset.le_sup' _ (mem_attach _ ⟨S.1ᶜ, hAmem⟩))
    exact Finset.le_inf' _ _ fun i hi =>
      Finset.inf'_le _ (by simpa using hi)

/-- The symmetric upper coalition term is the conjunctive spelling of
the `(n-f)`-th smallest order statistic. -/
theorem highTerm_symmFamily {f : ℕ} (hfn : f < n)
    (hQ : Q2 (symmFamily n f)) (x : Fin n → L) :
    highTerm (symmFamily n f) (symmFamily_nonempty n f)
        hQ.honest_nonempty x =
      orderStatDual (n - f) (by omega) (by omega) x := by
  apply le_antisymm
  · refine Finset.le_inf' _ _ fun S _ => ?_
    have hScard : S.1.card = n - f := (Finset.mem_powersetCard.mp S.2).2
    have hAmem : S.1ᶜ ∈ symmFamily n f := by
      rw [mem_symmFamily, Finset.card_compl, hScard]
      simp only [Fintype.card_fin]
      omega
    refine le_trans (Finset.inf'_le _ (mem_attach _ ⟨S.1ᶜ, hAmem⟩)) ?_
    exact Finset.sup'_le _ _ fun i hi =>
      Finset.le_sup' _ (by simpa using hi)
  · refine Finset.le_inf' _ _ fun A _ => ?_
    have hAcard : A.1.card ≤ f := mem_symmFamily.mp A.2
    have hsub : n - f ≤ (A.1ᶜ).card := by
      rw [Finset.card_compl]
      simp only [Fintype.card_fin]
      omega
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hsub
    have hSmem : S ∈ (Finset.univ : Finset (Fin n)).powersetCard (n - f) := by
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ S, hScard⟩
    refine le_trans (Finset.inf'_le _ (mem_attach _ ⟨S, hSmem⟩)) ?_
    exact Finset.sup'_le _ _ fun i hi => Finset.le_sup' _ (hSsub hi)

/-- The disjunctive spelling sits below the conjunctive one in any
lattice: two exact-cardinality subsets with total size beyond the
roster intersect. This direction needs no distributivity. -/
theorem orderStat_le_orderStatDual (k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n)
    (x : Fin n → L) :
    orderStat k hk hkn x ≤ orderStatDual k hk hkn x := by
  refine Finset.sup'_le _ _ fun S _ => Finset.le_inf' _ _ fun T _ => ?_
  have hScard : S.1.card = n + 1 - k := (Finset.mem_powersetCard.mp S.2).2
  have hTcard : T.1.card = k := (Finset.mem_powersetCard.mp T.2).2
  have hinter : (S.1 ∩ T.1).Nonempty := by
    rw [← Finset.card_pos]
    have h1 := Finset.card_inter_add_card_union S.1 T.1
    have h2 : (S.1 ∪ T.1).card ≤ n := by
      refine le_trans (Finset.card_le_card (Finset.subset_univ _)) ?_
      simp
    omega
  obtain ⟨i, hi⟩ := hinter
  rw [Finset.mem_inter] at hi
  exact le_trans (Finset.inf'_le _ hi.1) (Finset.le_sup' _ hi.2)

end OrderStat

/-! ## The collapse at `n = 2f + 1`

The two spellings of one order statistic agree over any distributive
lattice; at `n = 2f + 1` the lower and upper coalition terms are the
two spellings of the same rank `f + 1`, so the envelope is one point
and the quorum median is the unique hull-valid value of any
provenance. Distributivity is load-bearing: the suite's `M3` exhibit
shows the spellings diverging without it. `BoundedOrder` is internal
scaffolding only: the intermediate lemma works with total folds in a
bounded lattice, and the public theorems transport it back through the
doubly pointed completion `WithBot (WithTop L)`. -/

section CollapseBounded

variable [DistribLattice L] [BoundedOrder L]

/-- The unbounded fold form of the disjunctive spelling. -/
theorem orderStat_eq_fold (k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n)
    (x : Fin n → L) :
    orderStat k hk hkn x =
      ((Finset.univ : Finset (Fin n)).powersetCard (n + 1 - k)).sup
        fun S => S.inf x := by
  rw [orderStat, Finset.sup'_eq_sup]
  conv_rhs => rw [← Finset.sup_attach]
  simp only [Finset.inf'_eq_inf]

/-- The unbounded fold form of the conjunctive spelling. -/
theorem orderStatDual_eq_fold (k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n)
    (x : Fin n → L) :
    orderStatDual k hk hkn x =
      ((Finset.univ : Finset (Fin n)).powersetCard k).inf
        fun T => T.sup x := by
  rw [orderStatDual, Finset.inf'_eq_inf]
  conv_rhs => rw [← Finset.inf_attach]
  simp only [Finset.sup'_eq_sup]

open scoped Classical in
/-- The transversal distribution: in a bounded distributive lattice, a
meet of joins over a family sits below the join, over every set
meeting each family member, of that set's meet. Proved by
cons-induction with the two finite distributive laws. -/
theorem inf_sup_le_transversal_sup (𝒯 : Finset (Finset (Fin n)))
    (x : Fin n → L) :
    (𝒯.inf fun T => T.sup x) ≤
      ((Finset.univ : Finset (Finset (Fin n))).filter
        fun S => ∀ T ∈ 𝒯, (S ∩ T).Nonempty).sup fun S => S.inf x := by
  induction 𝒯 using Finset.cons_induction with
  | empty =>
      rw [Finset.inf_empty]
      have hmem : (∅ : Finset (Fin n)) ∈
          (Finset.univ : Finset (Finset (Fin n))).filter
            (fun S => ∀ T ∈ (∅ : Finset (Finset (Fin n))),
              (S ∩ T).Nonempty) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩
      calc (⊤ : L) = (∅ : Finset (Fin n)).inf x := Finset.inf_empty.symm
        _ ≤ _ := Finset.le_sup (f := fun S : Finset (Fin n) => S.inf x) hmem
  | cons T₀ 𝒯 _hT₀ ih =>
      rw [Finset.inf_cons]
      refine le_trans (inf_le_inf_left _ ih) ?_
      rw [Finset.sup_inf_distrib_left]
      refine Finset.sup_le fun S hS => ?_
      rw [Finset.sup_inf_distrib_right]
      refine Finset.sup_le fun i hi => ?_
      rw [← Finset.inf_insert]
      refine Finset.le_sup (f := fun S : Finset (Fin n) => S.inf x) ?_
      rw [Finset.mem_filter] at hS ⊢
      refine ⟨Finset.mem_univ _, fun T hT => ?_⟩
      rcases Finset.mem_cons.mp hT with rfl | hT
      · exact ⟨i, Finset.mem_inter.mpr ⟨Finset.mem_insert_self i S, hi⟩⟩
      · obtain ⟨j, hj⟩ := hS.2 T hT
        rw [Finset.mem_inter] at hj
        exact ⟨j, Finset.mem_inter.mpr
          ⟨Finset.mem_insert_of_mem hj.1, hj.2⟩⟩

/-- The bounded stepping stone: over a bounded distributive lattice
the conjunctive spelling sits below the disjunctive one — it
distributes into a join over transversals, and a transversal of every
`k`-subset misses at most `k - 1` reporters, so it contains an
`(n - k + 1)`-subset. The boundedness is scaffolding for the total
folds; the public theorem removes it by completion. -/
theorem orderStatDual_le_orderStat_of_boundedOrder (k : ℕ) (hk : 1 ≤ k)
    (hkn : k ≤ n) (x : Fin n → L) :
    orderStatDual k hk hkn x ≤ orderStat k hk hkn x := by
  classical
  rw [orderStat_eq_fold, orderStatDual_eq_fold]
  refine le_trans (inf_sup_le_transversal_sup _ x) ?_
  refine Finset.sup_le fun S hS => ?_
  rw [Finset.mem_filter] at hS
  have hcard : n + 1 - k ≤ S.card := by
    by_contra hlt
    have hk' : k ≤ (Sᶜ : Finset (Fin n)).card := by
      rw [Finset.card_compl]
      simp only [Fintype.card_fin]
      omega
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hk'
    have hTmem : T ∈ (Finset.univ : Finset (Fin n)).powersetCard k :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hTcard⟩
    obtain ⟨j, hj⟩ := hS.2 T hTmem
    rw [Finset.mem_inter] at hj
    have := hTsub hj.2
    rw [Finset.mem_compl] at this
    exact this hj.1
  obtain ⟨S', hS'sub, hS'card⟩ := Finset.exists_subset_card_eq hcard
  have hS'mem : S' ∈ (Finset.univ : Finset (Fin n)).powersetCard
      (n + 1 - k) :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS'card⟩
  refine le_trans ?_ (Finset.le_sup hS'mem)
  exact Finset.le_inf fun i hi => Finset.inf_le (hS'sub hi)

end CollapseBounded

section Collapse

variable [DistribLattice L]

/-- The doubly pointed completion receives `L` by a lattice
embedding; the collapse is proved there with total folds and
transported back, so the public theorems need no `BoundedOrder`. -/
private def toCompletion : LatticeHom L (WithBot (WithTop L)) where
  toFun a := ((a : WithTop L) : WithBot (WithTop L))
  map_sup' a b := by rw [← WithBot.coe_sup, ← WithTop.coe_sup]
  map_inf' a b := by rw [← WithBot.coe_inf, ← WithTop.coe_inf]

private theorem toCompletion_le_iff {a b : L} :
    toCompletion a ≤ toCompletion b ↔ a ≤ b :=
  ⟨fun h => WithTop.coe_le_coe.mp (WithBot.coe_le_coe.mp h),
    fun h => WithBot.coe_le_coe.mpr (WithTop.coe_le_coe.mpr h)⟩

private theorem toCompletion_orderStat (k : ℕ) (hk : 1 ≤ k)
    (hkn : k ≤ n) (x : Fin n → L) :
    toCompletion (orderStat k hk hkn x) =
      orderStat k hk hkn fun i => toCompletion (x i) := by
  rw [orderStat, orderStat, map_finset_sup']
  exact Finset.sup'_congr _ rfl fun S _ => map_finset_inf' _ _ _

private theorem toCompletion_orderStatDual (k : ℕ) (hk : 1 ≤ k)
    (hkn : k ≤ n) (x : Fin n → L) :
    toCompletion (orderStatDual k hk hkn x) =
      orderStatDual k hk hkn fun i => toCompletion (x i) := by
  rw [orderStatDual, orderStatDual, map_finset_inf']
  exact Finset.inf'_congr _ rfl fun S _ => map_finset_sup' _ _ _

/-- **The two spellings agree** over any distributive lattice:
boundedness is discharged inside the proof by passing through the
doubly pointed completion. Distributivity itself is load-bearing
(the executable suite's `M3` exhibit). -/
theorem orderStatDual_le_orderStat (k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n)
    (x : Fin n → L) :
    orderStatDual k hk hkn x ≤ orderStat k hk hkn x := by
  have h := orderStatDual_le_orderStat_of_boundedOrder
    (L := WithBot (WithTop L)) k hk hkn fun i => toCompletion (x i)
  rw [← toCompletion_orderStat, ← toCompletion_orderStatDual] at h
  exact toCompletion_le_iff.mp h

/-- The two spellings of one order statistic coincide (Goodstein). -/
theorem orderStat_eq_orderStatDual (k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n)
    (x : Fin n → L) :
    orderStat k hk hkn x = orderStatDual k hk hkn x :=
  le_antisymm (orderStat_le_orderStatDual k hk hkn x)
    (orderStatDual_le_orderStat k hk hkn x)

/-- **The collapse.** At `n = 2f + 1` the envelope is one point: a
value of any provenance is hull-valid under the symmetric structure
exactly when it *is* the quorum median `σ_(f+1)`. This is the S391
envelope trilogy's center, kernel-checked at arbitrary roster size
over an arbitrary distributive lattice. -/
theorem hullValid_iff_eq_quorumMedian {f : ℕ} (hn : n = 2 * f + 1)
    (x : Fin n → L) (p : L) :
    HullValid (symmFamily n f) x p ↔
      p = orderStat (f + 1) (by omega) (by omega) x := by
  have hfn : f < n := by omega
  have hQ : Q2 (symmFamily n f) := q2_symmFamily_iff.mpr (by omega)
  rw [hullValid_iff_between (symmFamily_nonempty n f) hQ.honest_nonempty x p,
    lowTerm_symmFamily hfn hQ x, highTerm_symmFamily hfn hQ x,
    orderStatDual_congr (show n - f = f + 1 by omega) x,
    ← orderStat_eq_orderStatDual]
  constructor
  · rintro ⟨h1, h2⟩
    exact le_antisymm h2 h1
  · rintro rfl
    exact ⟨le_refl _, le_refl _⟩

end Collapse

end MinervaOrder

/-! Axiom reports. -/

/-- info: 'MinervaOrder.Q2.compl_inter_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Q2.compl_inter_nonempty

/-- info: 'MinervaOrder.Q2.compl_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Q2.compl_nonempty

/-- info: 'MinervaOrder.Q2.honest_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Q2.honest_nonempty

/-- info: 'MinervaOrder.hullValid_iff_between' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.hullValid_iff_between

/-- info: 'MinervaOrder.not_hullValid_of_univ_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.not_hullValid_of_univ_mem

/-- info: 'MinervaOrder.lowTerm_le_highTerm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.lowTerm_le_highTerm

/-- info: 'MinervaOrder.hullValid_lowTerm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.hullValid_lowTerm

/-- info: 'MinervaOrder.no_valid_value_of_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.no_valid_value_of_cover

/-- info: 'MinervaOrder.exists_hullValid_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.exists_hullValid_iff

/-- info: 'MinervaOrder.mem_symmFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.mem_symmFamily

/-- info: 'MinervaOrder.symmFamily_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.symmFamily_nonempty

/-- info: 'MinervaOrder.q2_symmFamily_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.q2_symmFamily_iff

/-- info: 'MinervaOrder.exists_hullValid_symmFamily_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.exists_hullValid_symmFamily_iff

/-- info: 'MinervaOrder.orderStatDual_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.orderStatDual_congr

/-- info: 'MinervaOrder.lowTerm_symmFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.lowTerm_symmFamily

/-- info: 'MinervaOrder.highTerm_symmFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.highTerm_symmFamily

/-- info: 'MinervaOrder.orderStat_le_orderStatDual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.orderStat_le_orderStatDual

/-- info: 'MinervaOrder.orderStat_eq_fold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.orderStat_eq_fold

/-- info: 'MinervaOrder.orderStatDual_eq_fold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.orderStatDual_eq_fold

/-- info: 'MinervaOrder.inf_sup_le_transversal_sup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.inf_sup_le_transversal_sup

/-- info: 'MinervaOrder.orderStatDual_le_orderStat_of_boundedOrder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.orderStatDual_le_orderStat_of_boundedOrder

/-- info: 'MinervaOrder.orderStatDual_le_orderStat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.orderStatDual_le_orderStat

/-- info: 'MinervaOrder.orderStat_eq_orderStatDual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.orderStat_eq_orderStatDual

/-- info: 'MinervaOrder.hullValid_iff_eq_quorumMedian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.hullValid_iff_eq_quorumMedian
