/-
Free-permutation prefix counts for the failed-level race.

The factorized constructor records an ordering of the initial helpers,
the first blocker, and the remainder. A typed exhaustive partition and
an arbitrary-order decoder identify that factorization with the
extensional exact-prefix event before cardinality is extracted. The
level specialization then identifies rank failure with non-coverage by
that exact helper set and transfers the factorial sum to `failureOrders`.
-/
import Mathlib.Data.List.NodupEquivFin
import MinervaOrder.AmortizationCounting

namespace MinervaOrder.Amortization.Counting

open FiniteSupport GradeAbstraction VectorShell
open scoped BigOperators

/-! ## Typed prefix partitions -/

/-- A binary classification of every labeled occurrence. Blockers are
definitionally the complement of helpers. -/
structure PrefixPartition (m : ℕ) where
  helpers : Finset (Fin m)

namespace PrefixPartition

/-- The occurrences outside the helper class. -/
def blockers (partition : PrefixPartition m) : Finset (Fin m) :=
  partition.helpersᶜ

theorem disjoint (partition : PrefixPartition m) :
    Disjoint partition.helpers partition.blockers := by
  exact disjoint_compl_right

theorem exhaustive (partition : PrefixPartition m) :
    partition.helpers ∪ partition.blockers = Finset.univ := by
  simp [blockers]

end PrefixPartition

/-- A prefix partition with a blocker that can end the helper prefix. -/
structure EligiblePrefixPartition (m : ℕ) extends PrefixPartition m where
  blockers_nonempty : toPrefixPartition.blockers.Nonempty

/-- A helper subset whose containment proof travels with the set. -/
abbrev HelperSubset {m : ℕ} (partition : PrefixPartition m) :=
  { initial : Finset (Fin m) // initial ⊆ partition.helpers }

abbrev PrefixFactorization {m : ℕ}
    (initial blockers : Finset (Fin m)) :=
  blockers × Equiv.Perm (Fin initial.card) ×
    Equiv.Perm (Fin (m - initial.card - 1))

/-- The factor type for a legal helper subset of an eligible partition. -/
abbrev PrefixFactor {m : ℕ} (partition : EligiblePrefixPartition m)
    (initial : HelperSubset partition.toPrefixPartition) :=
  PrefixFactorization initial.1 partition.toPrefixPartition.blockers

theorem card_prefixFactorization {m : ℕ}
    (initial blockers : Finset (Fin m)) :
    Fintype.card (PrefixFactorization initial blockers) =
      blockers.card * initial.card.factorial *
        (m - initial.card - 1).factorial := by
  simp [PrefixFactorization, Fintype.card_perm, mul_assoc]

def prefixRemainder {m : ℕ} (initial : Finset (Fin m))
    (first : Fin m) : Finset (Fin m) :=
  (insert first initial)ᶜ

theorem card_prefixRemainder {m : ℕ}
    {initial blockers : Finset (Fin m)}
    (hdisjoint : Disjoint initial blockers) (first : blockers) :
    (prefixRemainder initial first).card =
      m - initial.card - 1 := by
  have hfirst : (first : Fin m) ∉ initial := fun hmem =>
    Finset.disjoint_left.mp hdisjoint hmem first.2
  rw [prefixRemainder, Finset.card_compl,
    Finset.card_insert_of_notMem hfirst, Fintype.card_fin]
  omega

def prefixFactorizationList {m : ℕ}
    {initial blockers : Finset (Fin m)}
    (hdisjoint : Disjoint initial blockers)
    (factorization : PrefixFactorization initial blockers) :
    List (Fin m) :=
  List.ofFn (fun position =>
      (initial.orderIsoOfFin rfl (factorization.2.1 position)).1)
    ++ [factorization.1.1]
    ++ List.ofFn (fun position =>
      ((prefixRemainder initial factorization.1).orderIsoOfFin
        (card_prefixRemainder hdisjoint factorization.1)
        (factorization.2.2 position)).1)

theorem length_prefixFactorizationList {m : ℕ}
    {initial blockers : Finset (Fin m)}
    (hdisjoint : Disjoint initial blockers)
    (factorization : PrefixFactorization initial blockers) :
    (prefixFactorizationList hdisjoint factorization).length = m := by
  simp only [prefixFactorizationList, List.length_append,
    List.length_ofFn, List.length_singleton]
  have hle : initial.card + 1 ≤ m := by
    have hfirst : (factorization.1 : Fin m) ∉ initial := fun hmem =>
      Finset.disjoint_left.mp hdisjoint hmem factorization.1.2
    have := Finset.card_le_univ (insert factorization.1.1 initial)
    rwa [Finset.card_insert_of_notMem hfirst, Fintype.card_fin] at this
  rw [Nat.sub_sub]
  exact Nat.add_sub_of_le hle

theorem nodup_prefixFactorizationList {m : ℕ}
    {initial blockers : Finset (Fin m)}
    (hdisjoint : Disjoint initial blockers)
    (factorization : PrefixFactorization initial blockers) :
    (prefixFactorizationList hdisjoint factorization).Nodup := by
  rw [prefixFactorizationList, List.nodup_append,
    List.nodup_append]
  refine ⟨⟨List.nodup_ofFn_ofInjective ?_, by simp, ?_⟩,
    List.nodup_ofFn_ofInjective ?_, ?_⟩
  · exact Subtype.val_injective.comp <|
      (initial.orderIsoOfFin rfl).injective.comp
        factorization.2.1.injective
  · intro before hbefore first hfirst heq
    rw [List.mem_ofFn] at hbefore
    obtain ⟨position, rfl⟩ := hbefore
    simp only [List.mem_singleton] at hfirst
    apply Finset.disjoint_left.mp hdisjoint
      (initial.orderIsoOfFin rfl
        (factorization.2.1 position)).2
    rw [heq, hfirst]
    exact factorization.1.2
  · exact Subtype.val_injective.comp <|
      ((prefixRemainder initial factorization.1).orderIsoOfFin
        (card_prefixRemainder hdisjoint factorization.1)).injective.comp
          factorization.2.2.injective
  · intro before hbefore later hlater heq
    rw [List.mem_ofFn] at hlater
    obtain ⟨position', rfl⟩ := hlater
    have hlater' := ((prefixRemainder initial factorization.1).orderIsoOfFin
      (card_prefixRemainder hdisjoint factorization.1)
      (factorization.2.2 position')).2
    simp only [prefixRemainder, Finset.mem_compl,
      Finset.mem_insert, not_or] at hlater'
    simp only [List.mem_append, List.mem_singleton] at hbefore
    rcases hbefore with hinitial | hfirst
    · rw [List.mem_ofFn] at hinitial
      obtain ⟨position, rfl⟩ := hinitial
      apply hlater'.2
      exact heq ▸ (initial.orderIsoOfFin rfl
        (factorization.2.1 position)).2
    · exact hlater'.1 (heq.symm.trans hfirst)

theorem take_prefixFactorizationList {m : ℕ}
    {initial blockers : Finset (Fin m)}
    (hdisjoint : Disjoint initial blockers)
    (factorization : PrefixFactorization initial blockers) :
    (prefixFactorizationList hdisjoint factorization).take initial.card =
      List.ofFn fun position =>
        (initial.orderIsoOfFin rfl
          (factorization.2.1 position)).1 := by
  simp [prefixFactorizationList]

theorem drop_prefixFactorizationList {m : ℕ}
    {initial blockers : Finset (Fin m)}
    (hdisjoint : Disjoint initial blockers)
    (factorization : PrefixFactorization initial blockers) :
    (prefixFactorizationList hdisjoint factorization).drop
        (initial.card + 1) =
      List.ofFn fun position =>
        ((prefixRemainder initial factorization.1).orderIsoOfFin
          (card_prefixRemainder hdisjoint factorization.1)
          (factorization.2.2 position)).1 := by
  unfold prefixFactorizationList
  rw [show initial.card + 1 =
      (List.ofFn (fun position =>
        (initial.orderIsoOfFin rfl
          (factorization.2.1 position)).1) ++
          [factorization.1.1]).length by simp]
  exact List.drop_left

theorem mem_prefixFactorizationList {m : ℕ}
    {initial blockers : Finset (Fin m)}
    (hdisjoint : Disjoint initial blockers)
    (factorization : PrefixFactorization initial blockers)
    (occurrence : Fin m) :
    occurrence ∈ prefixFactorizationList hdisjoint factorization := by
  have hnodup := nodup_prefixFactorizationList hdisjoint factorization
  have hcard :
      (prefixFactorizationList hdisjoint factorization).toFinset.card =
        Fintype.card (Fin m) := by
    rw [List.toFinset_card_of_nodup hnodup,
      length_prefixFactorizationList, Fintype.card_fin]
  have huniv := Finset.eq_univ_of_card
    (prefixFactorizationList hdisjoint factorization).toFinset hcard
  rw [← List.mem_toFinset, huniv]
  exact Finset.mem_univ occurrence

def prefixFactorizationOrder {m : ℕ}
    {initial blockers : Finset (Fin m)}
    (hdisjoint : Disjoint initial blockers)
    (factorization : PrefixFactorization initial blockers) :
    OccurrenceOrder m :=
  (finCongr
      (length_prefixFactorizationList hdisjoint factorization)).symm.trans
    ((nodup_prefixFactorizationList hdisjoint factorization).getEquivOfForallMemList
      (prefixFactorizationList hdisjoint factorization)
      (mem_prefixFactorizationList hdisjoint factorization))

theorem ofFn_prefixFactorizationOrder {m : ℕ}
    {initial blockers : Finset (Fin m)}
    (hdisjoint : Disjoint initial blockers)
    (factorization : PrefixFactorization initial blockers) :
    List.ofFn (prefixFactorizationOrder hdisjoint factorization) =
      prefixFactorizationList hdisjoint factorization := by
  apply List.ext_get
  · simpa only [List.length_ofFn] using
      (length_prefixFactorizationList hdisjoint factorization).symm
  · intro position hleft hright
    simp [prefixFactorizationOrder]

theorem prefixFactorizationOrder_injective {m : ℕ}
    {initial blockers : Finset (Fin m)}
    (hdisjoint : Disjoint initial blockers) :
    Function.Injective
      (prefixFactorizationOrder hdisjoint :
        PrefixFactorization initial blockers → OccurrenceOrder m) := by
  intro left right horder
  have hlists : prefixFactorizationList hdisjoint left =
      prefixFactorizationList hdisjoint right := by
    rw [← ofFn_prefixFactorizationOrder,
      ← ofFn_prefixFactorizationOrder, horder]
  have hfirst : left.1 = right.1 := by
    have h := congrArg (fun list => list[initial.card]?) hlists
    simpa [prefixFactorizationList] using h
  apply Prod.ext hfirst
  apply Prod.ext
  · apply Equiv.ext
    intro position
    apply (initial.orderIsoOfFin rfl).injective
    apply Subtype.val_injective
    have h := congrArg (List.take initial.card) hlists
    have hfunctions :
        (fun position =>
          (initial.orderIsoOfFin rfl (left.2.1 position)).1) =
        (fun position =>
          (initial.orderIsoOfFin rfl (right.2.1 position)).1) :=
      List.ofFn_injective <| by
        simpa [prefixFactorizationList] using h
    exact congrFun hfunctions position
  · apply Equiv.ext
    intro position
    apply ((prefixRemainder initial left.1).orderIsoOfFin
      (card_prefixRemainder hdisjoint left.1)).injective
    apply Subtype.val_injective
    have h := congrArg (List.drop (initial.card + 1)) hlists
    have hfunctions :
        (fun position =>
          ((prefixRemainder initial left.1).orderIsoOfFin
            (card_prefixRemainder hdisjoint left.1)
            (left.2.2 position)).1) =
        (fun position =>
          ((prefixRemainder initial left.1).orderIsoOfFin
            (card_prefixRemainder hdisjoint left.1)
            (right.2.2 position)).1) :=
      List.ofFn_injective <| by
        rw [drop_prefixFactorizationList,
          drop_prefixFactorizationList] at h
        simpa [hfirst] using h
    exact congrFun hfunctions position

/-- Orders generated by a prefix factorization. -/
def factorizedPrefixOrders {m : ℕ} {initial blockers : Finset (Fin m)}
    (hdisjoint : Disjoint initial blockers) : Finset (OccurrenceOrder m) :=
  Finset.univ.map ⟨prefixFactorizationOrder hdisjoint,
    prefixFactorizationOrder_injective hdisjoint⟩

theorem card_factorizedPrefixOrders {m : ℕ}
    {initial blockers : Finset (Fin m)}
    (hdisjoint : Disjoint initial blockers) :
    (factorizedPrefixOrders hdisjoint).card =
      initial.card.factorial * blockers.card *
        (m - initial.card - 1).factorial := by
  rw [factorizedPrefixOrders, Finset.card_map, Finset.card_univ,
    card_prefixFactorization]
  ac_rfl

/-- The labeled occurrences in the first `length` positions. -/
def occurrencePrefix {m : ℕ} (order : OccurrenceOrder m)
    (length : ℕ) : Finset (Fin m) :=
  ((List.ofFn order).take length).toFinset

theorem card_occurrencePrefix {m : ℕ} (order : OccurrenceOrder m)
    {length : ℕ} (hlength : length ≤ m) :
    (occurrencePrefix order length).card = length := by
  rw [occurrencePrefix, List.toFinset_card_of_nodup]
  · simp [hlength]
  · exact (List.nodup_ofFn_ofInjective order.injective).take

theorem mem_occurrencePrefix_iff_rank_lt {m : ℕ}
    (order : OccurrenceOrder m) (occurrence : Fin m) (length : ℕ) :
    occurrence ∈ occurrencePrefix order length ↔
      occurrenceRank order occurrence < length := by
  rw [occurrencePrefix, List.mem_toFinset, List.mem_take_iff_getElem]
  constructor
  · rintro ⟨position, hposition, hget⟩
    have hlength : (List.ofFn order).length = m := List.length_ofFn
    rw [hlength] at hposition
    simp only [List.getElem_ofFn] at hget
    have heq : (⟨position, by omega⟩ : Fin m) = order.symm occurrence := by
      apply order.injective
      simpa using hget
    have hval : position = (order.symm occurrence).val :=
      congrArg Fin.val heq
    have hlt : position < length :=
      hposition.trans_le (min_le_left _ _)
    simpa [occurrenceRank, ← hval] using hlt
  · intro hrank
    refine ⟨occurrenceRank order occurrence, ?_, ?_⟩
    · simp only [List.length_ofFn, occurrenceRank]
      exact lt_min hrank (order.symm occurrence).isLt
    · simp [occurrenceRank]

theorem occurrenceRank_injective {m : ℕ} (order : OccurrenceOrder m) :
    Function.Injective (occurrenceRank order) := by
  intro left right heq
  apply order.symm.injective
  apply Fin.ext
  exact heq

theorem occurrenceRank_eq_of_getElem?_eq_some {m : ℕ}
    {order : OccurrenceOrder m} {position : ℕ} {occurrence : Fin m}
    (hoccurrence : (List.ofFn order)[position]? = some occurrence) :
    occurrenceRank order occurrence = position := by
  rw [List.getElem?_eq_some_iff] at hoccurrence
  obtain ⟨hposition, hget⟩ := hoccurrence
  simp only [List.length_ofFn] at hposition
  simp only [List.getElem_ofFn] at hget
  rw [← hget, occurrenceRank_apply]

theorem helperSubset_card_lt {m : ℕ}
    (partition : EligiblePrefixPartition m)
    (initial : HelperSubset partition.toPrefixPartition) :
    initial.1.card < m := by
  obtain ⟨blocker, hblocker⟩ := partition.blockers_nonempty
  have hblocker_not_helper : blocker ∉ partition.helpers := by
    simpa [PrefixPartition.blockers] using hblocker
  have hblocker_not_initial : blocker ∉ initial.1 := fun hmem =>
    hblocker_not_helper (initial.2 hmem)
  have hcard := Finset.card_le_univ (insert blocker initial.1)
  rw [Finset.card_insert_of_notMem hblocker_not_initial,
    Fintype.card_fin] at hcard
  omega

/-- The helpers that precede every blocker in an arbitrary order. -/
def helpersBeforeEveryBlocker {m : ℕ} (partition : PrefixPartition m)
    (order : OccurrenceOrder m) : Finset (Fin m) :=
  partition.helpers.filter fun helper =>
    ∀ blocker ∈ partition.blockers,
      occurrenceRank order helper < occurrenceRank order blocker

/-- The extensional event that the complete pre-blocker helper set is
`initial`. Eligibility excludes the vacuous empty-blocker case. -/
def ExactPreBlockerSet {m : ℕ} (partition : EligiblePrefixPartition m)
    (initial : HelperSubset partition.toPrefixPartition)
    (order : OccurrenceOrder m) : Prop :=
  helpersBeforeEveryBlocker partition.toPrefixPartition order = initial.1

instance {m : ℕ} (partition : EligiblePrefixPartition m)
    (initial : HelperSubset partition.toPrefixPartition)
    (order : OccurrenceOrder m) :
    Decidable (ExactPreBlockerSet partition initial order) := by
  unfold ExactPreBlockerSet helpersBeforeEveryBlocker
  infer_instance

private def PrefixThenBlocker {m : ℕ}
    (partition : EligiblePrefixPartition m)
    (initial : HelperSubset partition.toPrefixPartition)
    (order : OccurrenceOrder m) : Prop :=
  occurrencePrefix order initial.1.card = initial.1 ∧
    ∃ first : partition.toPrefixPartition.blockers,
      (List.ofFn order)[initial.1.card]? = some first

private theorem exactPreBlockerSet_iff_prefixThenBlocker {m : ℕ}
    (partition : EligiblePrefixPartition m)
    (initial : HelperSubset partition.toPrefixPartition)
    (order : OccurrenceOrder m) :
    ExactPreBlockerSet partition initial order ↔
      PrefixThenBlocker partition initial order := by
  constructor
  · intro hexact
    obtain ⟨first, hfirst, hfirst_le⟩ := Finset.exists_min_image
      partition.toPrefixPartition.blockers (occurrenceRank order)
      partition.blockers_nonempty
    have hprefix :
        occurrencePrefix order (occurrenceRank order first) = initial.1 := by
      apply Finset.Subset.antisymm
      · intro occurrence hoccurrence
        have hrank := (mem_occurrencePrefix_iff_rank_lt order occurrence _).1
          hoccurrence
        have hhelper : occurrence ∈ partition.helpers := by
          by_contra hnot
          have hblocker : occurrence ∈
              partition.toPrefixPartition.blockers := by
            simpa [PrefixPartition.blockers] using hnot
          exact (Nat.not_lt_of_ge (hfirst_le occurrence hblocker)) hrank
        have hbefore : occurrence ∈ helpersBeforeEveryBlocker
            partition.toPrefixPartition order := by
          rw [helpersBeforeEveryBlocker, Finset.mem_filter]
          refine ⟨hhelper, ?_⟩
          intro blocker hblocker
          exact hrank.trans_le (hfirst_le blocker hblocker)
        exact hexact ▸ hbefore
      · intro occurrence hoccurrence
        have hbefore : occurrence ∈ helpersBeforeEveryBlocker
            partition.toPrefixPartition order := by
          rw [hexact]
          exact hoccurrence
        exact (mem_occurrencePrefix_iff_rank_lt order occurrence _).2
          ((Finset.mem_filter.mp hbefore).2 first hfirst)
    have hrank : occurrenceRank order first = initial.1.card := by
      have hcard := card_occurrencePrefix order
        (Nat.le_of_lt (order.symm first).isLt)
      change (occurrencePrefix order (occurrenceRank order first)).card =
        occurrenceRank order first at hcard
      rw [hprefix] at hcard
      exact hcard.symm
    refine ⟨?_, ⟨⟨first, hfirst⟩, ?_⟩⟩
    · rwa [← hrank]
    · rw [← hrank]
      simp [occurrenceRank]
  · rintro ⟨hprefix, ⟨first, hfirst⟩⟩
    have hfirst_rank : occurrenceRank order first = initial.1.card :=
      occurrenceRank_eq_of_getElem?_eq_some hfirst
    apply Finset.Subset.antisymm
    · intro helper hhelper
      have hrank := (Finset.mem_filter.mp hhelper).2 first first.2
      rw [hfirst_rank] at hrank
      have hmem :=
        (mem_occurrencePrefix_iff_rank_lt order helper _).2 hrank
      rwa [hprefix] at hmem
    · intro helper hhelper
      have hhelper_rank : occurrenceRank order helper < initial.1.card :=
        (mem_occurrencePrefix_iff_rank_lt order helper _).1
          (by rwa [hprefix])
      rw [helpersBeforeEveryBlocker, Finset.mem_filter]
      refine ⟨initial.2 hhelper, ?_⟩
      intro blocker hblocker
      have hblocker_rank : initial.1.card ≤ occurrenceRank order blocker := by
        by_contra hnot
        have hmem := (mem_occurrencePrefix_iff_rank_lt order blocker _).2
          (Nat.lt_of_not_ge hnot)
        have hblocker_helper : blocker ∈ partition.helpers :=
          initial.2 (by rwa [hprefix] at hmem)
        have hblocker_not_helper : blocker ∉ partition.helpers := by
          simpa [PrefixPartition.blockers] using hblocker
        exact hblocker_not_helper hblocker_helper
      exact hhelper_rank.trans_le hblocker_rank

private noncomputable def prefixSegmentEquiv {m : ℕ}
    (initial : Finset (Fin m)) (order : OccurrenceOrder m)
    (hprefix : occurrencePrefix order initial.card = initial) :
    Fin initial.card ≃ initial :=
  Equiv.ofBijective
    (fun position => ⟨order ⟨position, by
      have := Finset.card_le_univ initial
      simp only [Fintype.card_fin] at this
      omega⟩, by
        have hmem := (mem_occurrencePrefix_iff_rank_lt order
          (order ⟨position, by
            have := Finset.card_le_univ initial
            simp only [Fintype.card_fin] at this
            omega⟩) initial.card).2 (by
              rw [occurrenceRank_apply]
              exact position.isLt)
        rwa [hprefix] at hmem⟩)
    ⟨by
      intro left right heq
      apply Fin.ext
      have hpositions := order.injective (Subtype.mk.inj heq)
      exact congrArg (fun position : Fin m => position.val) hpositions,
    by
      intro occurrence
      have hmem : (occurrence : Fin m) ∈
          occurrencePrefix order initial.card := by
        rw [hprefix]
        exact occurrence.2
      have hrank : occurrenceRank order occurrence < initial.card :=
        (mem_occurrencePrefix_iff_rank_lt order occurrence initial.card).1
          hmem
      refine ⟨⟨occurrenceRank order occurrence, hrank⟩, ?_⟩
      apply Subtype.ext
      simp [occurrenceRank]⟩

private noncomputable def suffixSegmentEquiv {m : ℕ}
    (initial blockers : Finset (Fin m))
    (hdisjoint : Disjoint initial blockers) (order : OccurrenceOrder m)
    (first : blockers)
    (hprefix : occurrencePrefix order initial.card = initial)
    (hfirst : (List.ofFn order)[initial.card]? = some first) :
    Fin (m - initial.card - 1) ≃ prefixRemainder initial first :=
  Equiv.ofBijective
    (fun position => ⟨order ⟨initial.card + 1 + position, by
      have hfirst_not_initial : (first : Fin m) ∉ initial := fun hmem =>
        Finset.disjoint_left.mp hdisjoint hmem first.2
      have hcard := Finset.card_le_univ (insert first.1 initial)
      rw [Finset.card_insert_of_notMem hfirst_not_initial,
        Fintype.card_fin] at hcard
      omega⟩, by
        have hfirst_rank : occurrenceRank order first = initial.card :=
          occurrenceRank_eq_of_getElem?_eq_some hfirst
        have hposition_rank : occurrenceRank order
            (order ⟨initial.card + 1 + position, by
              have hfirst_not_initial : (first : Fin m) ∉ initial := fun hmem =>
                Finset.disjoint_left.mp hdisjoint hmem first.2
              have hcard := Finset.card_le_univ (insert first.1 initial)
              rw [Finset.card_insert_of_notMem hfirst_not_initial,
                Fintype.card_fin] at hcard
              omega⟩) = initial.card + 1 + position := by
          rw [occurrenceRank_apply]
        rw [prefixRemainder, Finset.mem_compl, Finset.mem_insert, not_or]
        constructor
        · intro heq
          have := congrArg (occurrenceRank order) heq
          omega
        · intro hmem
          have hprefix_rank := (mem_occurrencePrefix_iff_rank_lt order _ _).1
            (by rwa [hprefix])
          omega⟩)
    ⟨by
      intro left right heq
      apply Fin.ext
      have hpositions := order.injective (Subtype.mk.inj heq)
      have hvalues : initial.card + 1 + left.val =
          initial.card + 1 + right.val :=
        congrArg (fun position : Fin m => position.val) hpositions
      omega,
    by
      intro occurrence
      have hfirst_rank : occurrenceRank order first = initial.card :=
        occurrenceRank_eq_of_getElem?_eq_some hfirst
      have hnot_first : (occurrence : Fin m) ≠ first := by
        intro heq
        have hmem := occurrence.2
        simp only [prefixRemainder, Finset.mem_compl, Finset.mem_insert,
          not_or] at hmem
        exact hmem.1 heq
      have hnot_initial : (occurrence : Fin m) ∉ initial := by
        have hmem := occurrence.2
        simp only [prefixRemainder, Finset.mem_compl, Finset.mem_insert,
          not_or] at hmem
        exact hmem.2
      have hrank_ge : initial.card ≤ occurrenceRank order occurrence := by
        by_contra hnot
        have hmem := (mem_occurrencePrefix_iff_rank_lt order occurrence _).2
          (Nat.lt_of_not_ge hnot)
        rw [hprefix] at hmem
        exact hnot_initial hmem
      have hrank_ne : occurrenceRank order occurrence ≠ initial.card := by
        intro heq
        apply hnot_first
        apply occurrenceRank_injective order
        exact heq.trans hfirst_rank.symm
      have hrank_gt : initial.card < occurrenceRank order occurrence :=
        lt_of_le_of_ne hrank_ge hrank_ne.symm
      have hbound : occurrenceRank order occurrence < m := by
        exact (order.symm occurrence).isLt
      refine ⟨⟨occurrenceRank order occurrence - (initial.card + 1), by
        omega⟩, ?_⟩
      apply Subtype.ext
      apply occurrenceRank_injective order
      rw [occurrenceRank_apply]
      change initial.card + 1 +
        (occurrenceRank order occurrence - (initial.card + 1)) =
          occurrenceRank order occurrence
      omega⟩

private noncomputable def decodePrefixFactor {m : ℕ}
    (partition : EligiblePrefixPartition m)
    (initial : HelperSubset partition.toPrefixPartition)
    (order : OccurrenceOrder m)
    (hboundary : PrefixThenBlocker partition initial order) :
    PrefixFactor partition initial :=
  let first := hboundary.2.choose
  let hfirst := hboundary.2.choose_spec
  ⟨first,
    (prefixSegmentEquiv initial.1 order hboundary.1).trans
      (initial.1.orderIsoOfFin rfl).symm.toEquiv,
    (suffixSegmentEquiv initial.1 partition.toPrefixPartition.blockers
      (partition.toPrefixPartition.disjoint.mono initial.2
        Finset.Subset.rfl) order first hboundary.1 hfirst).trans
      ((prefixRemainder initial.1 first).orderIsoOfFin
      (card_prefixRemainder
        (partition.toPrefixPartition.disjoint.mono initial.2
          Finset.Subset.rfl) first)).symm.toEquiv⟩

private theorem decodePrefixFactor_suffix_apply {m : ℕ}
    (partition : EligiblePrefixPartition m)
    (initial : HelperSubset partition.toPrefixPartition)
    (order : OccurrenceOrder m)
    (hboundary : PrefixThenBlocker partition initial order)
    (position : Fin (m - initial.1.card - 1)) :
    ((prefixRemainder initial.1
        (decodePrefixFactor partition initial order hboundary).1).orderIsoOfFin
        (card_prefixRemainder
          (partition.toPrefixPartition.disjoint.mono initial.2
            Finset.Subset.rfl)
          (decodePrefixFactor partition initial order hboundary).1)
        ((decodePrefixFactor partition initial order hboundary).2.2 position)) =
      suffixSegmentEquiv initial.1 partition.toPrefixPartition.blockers
        (partition.toPrefixPartition.disjoint.mono initial.2
          Finset.Subset.rfl) order hboundary.2.choose hboundary.1
          hboundary.2.choose_spec position := by
  dsimp [decodePrefixFactor]
  exact OrderIso.apply_symm_apply _ _

private theorem prefixFactorizationOrder_decode {m : ℕ}
    (partition : EligiblePrefixPartition m)
    (initial : HelperSubset partition.toPrefixPartition)
    (order : OccurrenceOrder m)
    (hboundary : PrefixThenBlocker partition initial order) :
    prefixFactorizationOrder
        (partition.toPrefixPartition.disjoint.mono initial.2
          Finset.Subset.rfl)
        (decodePrefixFactor partition initial order hboundary) = order := by
  let hdisjoint := partition.toPrefixPartition.disjoint.mono initial.2
    Finset.Subset.rfl
  apply Equiv.ext
  intro deliveryPosition
  have hlists : List.ofFn
      (prefixFactorizationOrder hdisjoint
        (decodePrefixFactor partition initial order hboundary)) =
      List.ofFn order := by
    rw [ofFn_prefixFactorizationOrder]
    apply List.ext_getElem?
    intro position
    unfold prefixFactorizationList
    by_cases hbefore : position < initial.1.card
    · have hvalid : position < m := by
        have := Finset.card_le_univ initial.1
        simp only [Fintype.card_fin] at this
        omega
      rw [List.getElem?_append_left (by simp; omega),
        List.getElem?_append_left (by simpa)]
      simp [decodePrefixFactor, prefixSegmentEquiv, hbefore, hvalid]
    · by_cases hat : position = initial.1.card
      · subst position
        rw [List.getElem?_append_left (by simp),
          List.getElem?_append_right (by simp)]
        simp only [List.length_ofFn, Nat.sub_self]
        simp only [List.getElem?_cons_zero]
        exact hboundary.2.choose_spec.symm
      · have hafter : initial.1.card + 1 ≤ position := by omega
        rw [List.getElem?_append_right (by simp; omega)]
        simp only [List.length_append, List.length_ofFn,
          List.length_singleton]
        by_cases hvalid : position < m
        · have hsuffix : position - (initial.1.card + 1) <
              m - initial.1.card - 1 := by omega
          rw [List.getElem?_ofFn, dif_pos hsuffix,
            List.getElem?_ofFn, dif_pos hvalid]
          congr 2
          rw [decodePrefixFactor_suffix_apply]
          change order ⟨initial.1.card + 1 +
              (position - (initial.1.card + 1)), _⟩ =
            order ⟨position, hvalid⟩
          congr 1
          apply Fin.ext
          change initial.1.card + 1 +
            (position - (initial.1.card + 1)) = position
          omega
        · have hsuffix : ¬ position - (initial.1.card + 1) <
              m - initial.1.card - 1 := by omega
          simp [decodePrefixFactor, suffixSegmentEquiv, hsuffix, hvalid]
  have hget := congrArg (fun list => list[deliveryPosition.val]?) hlists
  have : some
      ((prefixFactorizationOrder hdisjoint
        (decodePrefixFactor partition initial order hboundary))
          deliveryPosition) = some (order deliveryPosition) := by
    simpa only [List.getElem?_ofFn, deliveryPosition.isLt, dite_true]
      using hget
  exact Option.some.inj this

theorem occurrencePrefix_prefixFactorizationOrder {m : ℕ}
    {initial blockers : Finset (Fin m)}
    (hdisjoint : Disjoint initial blockers)
    (factorization : PrefixFactorization initial blockers) :
    occurrencePrefix (prefixFactorizationOrder hdisjoint factorization)
        initial.card = initial := by
  rw [occurrencePrefix, ofFn_prefixFactorizationOrder]
  rw [take_prefixFactorizationList]
  ext occurrence
  rw [List.mem_toFinset, List.mem_ofFn]
  constructor
  · rintro ⟨position, rfl⟩
    exact (initial.orderIsoOfFin rfl
      (factorization.2.1 position)).2
  · intro hmem
    obtain ⟨index, hindex⟩ :=
      (initial.orderIsoOfFin rfl).surjective ⟨occurrence, hmem⟩
    refine ⟨factorization.2.1.symm index, ?_⟩
    simpa using congrArg Subtype.val hindex

theorem next_prefixFactorizationOrder {m : ℕ}
    {initial blockers : Finset (Fin m)}
    (hdisjoint : Disjoint initial blockers)
    (factorization : PrefixFactorization initial blockers) :
    (List.ofFn (prefixFactorizationOrder hdisjoint factorization))[
        initial.card]? = some factorization.1 := by
  rw [ofFn_prefixFactorizationOrder]
  simp [prefixFactorizationList]

/-- Factor data is a coordinate system for the extensional exact-prefix
event. Both directions are constructive up to finite choice. -/
noncomputable def exactPreBlockerEquiv {m : ℕ}
    (partition : EligiblePrefixPartition m)
    (initial : HelperSubset partition.toPrefixPartition) :
    PrefixFactor partition initial ≃
      { order : OccurrenceOrder m //
        ExactPreBlockerSet partition initial order } :=
  let hdisjoint := partition.toPrefixPartition.disjoint.mono initial.2
    Finset.Subset.rfl
  Equiv.ofBijective
    (fun factorization =>
      ⟨prefixFactorizationOrder hdisjoint factorization,
        (exactPreBlockerSet_iff_prefixThenBlocker partition initial _).2
          ⟨occurrencePrefix_prefixFactorizationOrder hdisjoint factorization,
            ⟨factorization.1,
              next_prefixFactorizationOrder hdisjoint factorization⟩⟩⟩)
    ⟨by
      intro left right heq
      apply prefixFactorizationOrder_injective hdisjoint
      exact Subtype.mk.inj heq,
    by
      intro order
      have hboundary :=
        (exactPreBlockerSet_iff_prefixThenBlocker partition initial order).1
          order.2
      refine ⟨decodePrefixFactor partition initial order hboundary, ?_⟩
      apply Subtype.ext
      exact prefixFactorizationOrder_decode partition initial order hboundary⟩

/-- Exact cardinality of the extensional pre-blocker helper-set event. -/
theorem card_exactPreBlocker {m : ℕ}
    (partition : EligiblePrefixPartition m)
    (initial : HelperSubset partition.toPrefixPartition) :
    Fintype.card
      { order : OccurrenceOrder m //
        ExactPreBlockerSet partition initial order } =
      initial.1.card.factorial *
        partition.toPrefixPartition.blockers.card *
        (m - initial.1.card - 1).factorial := by
  calc
    Fintype.card
        { order : OccurrenceOrder m //
          ExactPreBlockerSet partition initial order } =
      Fintype.card (PrefixFactor partition initial) :=
        Fintype.card_congr (exactPreBlockerEquiv partition initial).symm
    _ = initial.1.card.factorial *
        partition.toPrefixPartition.blockers.card *
        (m - initial.1.card - 1).factorial := by
      rw [card_prefixFactorization]
      ac_rfl

theorem mem_factorizedPrefixOrders_iff {m : ℕ}
    {initial blockers : Finset (Fin m)}
    (hdisjoint : Disjoint initial blockers)
    (order : OccurrenceOrder m) :
    order ∈ factorizedPrefixOrders hdisjoint ↔
      ∃ factorization : PrefixFactorization initial blockers,
        prefixFactorizationOrder hdisjoint factorization = order := by
  simp [factorizedPrefixOrders]

/-- The explicit bijection onto the factorization constructor's image. -/
noncomputable def prefixFactorizationEquiv {m : ℕ}
    {initial blockers : Finset (Fin m)}
    (hdisjoint : Disjoint initial blockers) :
    PrefixFactorization initial blockers ≃
      { order // order ∈ factorizedPrefixOrders hdisjoint } :=
  Equiv.ofBijective
    (fun factorization =>
      ⟨prefixFactorizationOrder hdisjoint factorization,
        (mem_factorizedPrefixOrders_iff hdisjoint _).2
          ⟨factorization, rfl⟩⟩)
    ⟨fun left right heq =>
        prefixFactorizationOrder_injective hdisjoint
          (Subtype.mk.inj heq),
      fun order => by
        have horder := order.2
        rw [mem_factorizedPrefixOrders_iff] at horder
        obtain ⟨factorization, hfactorization⟩ := horder
        exact ⟨factorization, Subtype.ext hfactorization⟩⟩

theorem mem_occurrencePrefix_of_getElem?_eq_some {m : ℕ}
    {order : OccurrenceOrder m} {position length : ℕ}
    {occurrence : Fin m} (hposition : position < length)
    (hoccurrence : (List.ofFn order)[position]? = some occurrence) :
    occurrence ∈ occurrencePrefix order length := by
  rw [List.getElem?_eq_some_iff] at hoccurrence
  obtain ⟨hbound, hget⟩ := hoccurrence
  simp only [List.length_ofFn] at hbound
  rw [occurrencePrefix, List.mem_toFinset]
  have htake : position < ((List.ofFn order).take length).length := by
    simp only [List.length_take, List.length_ofFn]
    omega
  have hmem := List.getElem_mem htake
  rw [List.getElem_take] at hmem
  simpa [hget] using hmem

theorem disjoint_factorizedPrefixOrders {m : ℕ}
    {helpers blockers left right : Finset (Fin m)}
    (hdisjoint : Disjoint helpers blockers)
    (hleft : left ⊆ helpers) (hright : right ⊆ helpers)
    (hne : left ≠ right) :
    Disjoint
      (factorizedPrefixOrders (hdisjoint.mono hleft Finset.Subset.rfl))
      (factorizedPrefixOrders (hdisjoint.mono hright Finset.Subset.rfl)) := by
  rw [Finset.disjoint_left]
  intro order horderLeft horderRight
  rw [mem_factorizedPrefixOrders_iff] at horderLeft horderRight
  obtain ⟨leftFactorization, hleftOrder⟩ := horderLeft
  obtain ⟨rightFactorization, hrightOrder⟩ := horderRight
  have hprefixLeft : occurrencePrefix order left.card = left := by
    rw [← hleftOrder]
    exact occurrencePrefix_prefixFactorizationOrder _ _
  have hprefixRight : occurrencePrefix order right.card = right := by
    rw [← hrightOrder]
    exact occurrencePrefix_prefixFactorizationOrder _ _
  rcases lt_trichotomy left.card right.card with hcard | hcard | hcard
  · have hnext : (List.ofFn order)[left.card]? =
        some leftFactorization.1 := by
      rw [← hleftOrder]
      exact next_prefixFactorizationOrder _ _
    have hmem := mem_occurrencePrefix_of_getElem?_eq_some hcard hnext
    have hhelper : (leftFactorization.1 : Fin m) ∈ helpers :=
      hright (hprefixRight ▸ hmem)
    exact Finset.disjoint_left.mp hdisjoint hhelper
      leftFactorization.1.2
  · apply hne
    rw [← hprefixLeft, ← hprefixRight, hcard]
  · have hnext : (List.ofFn order)[right.card]? =
        some rightFactorization.1 := by
      rw [← hrightOrder]
      exact next_prefixFactorizationOrder _ _
    have hmem := mem_occurrencePrefix_of_getElem?_eq_some hcard hnext
    have hhelper : (rightFactorization.1 : Fin m) ∈ helpers :=
      hleft (hprefixLeft ▸ hmem)
    exact Finset.disjoint_left.mp hdisjoint hhelper
      rightFactorization.1.2

/-- A family certified to contain only helper subsets. -/
abbrev HelperSubsetFamily {m : ℕ} (helpers : Finset (Fin m)) :=
  { family : Finset (Finset (Fin m)) // family ⊆ helpers.powerset }

/-- Factorized orders indexed by an arbitrary helper-subset family. -/
def helperSubsetFamilyOrders {m : ℕ}
    {helpers blockers : Finset (Fin m)}
    (hdisjoint : Disjoint helpers blockers)
    (family : HelperSubsetFamily helpers) :
    Finset (OccurrenceOrder m) :=
  family.1.attach.biUnion fun initial =>
    factorizedPrefixOrders <| hdisjoint.mono
      (Finset.mem_powerset.mp (family.2 initial.2)) Finset.Subset.rfl

/-- An arbitrary helper-subset family is a disjoint sum of factorized fibers. -/
theorem card_helperSubsetFamilyOrders {m : ℕ}
    {helpers blockers : Finset (Fin m)}
    (hdisjoint : Disjoint helpers blockers)
    (family : HelperSubsetFamily helpers) :
    (helperSubsetFamilyOrders hdisjoint family).card =
      ∑ initial ∈ family.1,
        initial.card.factorial * blockers.card *
          (m - initial.card - 1).factorial := by
  rw [helperSubsetFamilyOrders, Finset.card_biUnion]
  · simp_rw [card_factorizedPrefixOrders]
    exact Finset.sum_attach family.1 fun initial =>
      initial.card.factorial * blockers.card *
        (m - initial.card - 1).factorial
  · intro left _ right _ hne
    apply disjoint_factorizedPrefixOrders hdisjoint
      (Finset.mem_powerset.mp (family.2 left.2))
      (Finset.mem_powerset.mp (family.2 right.2))
    exact fun heq => hne (Subtype.ext heq)

/-! ## Failed-level coverage -/

/-- The union of the supports carried by a set of labeled occurrences. -/
def joinedFrames {m : ℕ} (frames : Fin m → Supp)
    (occurrences : Finset (Fin m)) : Supp :=
  occurrences.biUnion frames

/-- A helper set covers `j` together with the initial state. -/
def CoversAt {m : ℕ} (j : ℕ) (frames : Fin m → Supp) (state : Supp)
    (helpers : Finset (Fin m)) : Prop :=
  j ≤ floor (state ∪ joinedFrames frames helpers)

instance {m : ℕ} (j : ℕ) (frames : Fin m → Supp) (state : Supp)
    (helpers : Finset (Fin m)) : Decidable (CoversAt j frames state helpers) :=
  by
    unfold CoversAt
    infer_instance

/-- At level `j`, helpers are exactly the sub-level frames. -/
def levelPrefixPartition {m : ℕ} (j : ℕ)
    (frames : Fin m → Supp) : PrefixPartition m where
  helpers := Finset.univ.filter fun occurrence => floor (frames occurrence) < j

@[simp] theorem mem_levelPrefixPartition_helpers {m : ℕ} (j : ℕ)
    (frames : Fin m → Supp) (occurrence : Fin m) :
    occurrence ∈ (levelPrefixPartition j frames).helpers ↔
      floor (frames occurrence) < j := by
  simp [levelPrefixPartition]

@[simp] theorem mem_levelPrefixPartition_blockers {m : ℕ} (j : ℕ)
    (frames : Fin m → Supp) (occurrence : Fin m) :
    occurrence ∈ (levelPrefixPartition j frames).blockers ↔
      j ≤ floor (frames occurrence) := by
  simp [levelPrefixPartition, PrefixPartition.blockers]

/-- A witnessed blocker makes the level partition eligible. -/
def eligibleLevelPrefixPartition {m : ℕ} (j : ℕ)
    (frames : Fin m → Supp)
    (hblocker : ∃ occurrence, j ≤ floor (frames occurrence)) :
    EligiblePrefixPartition m where
  toPrefixPartition := levelPrefixPartition j frames
  blockers_nonempty := by
    obtain ⟨occurrence, hoccurrence⟩ := hblocker
    exact ⟨occurrence, (mem_levelPrefixPartition_blockers
      j frames occurrence).2 hoccurrence⟩

/-- The subsets of `helpers` satisfying an extensional predicate. -/
def coverFamily {m : ℕ} (helpers : Finset (Fin m))
    (Covers : Finset (Fin m) → Prop) [DecidablePred Covers] :
    Finset (Finset (Fin m)) :=
  helpers.powerset.filter Covers

@[simp] theorem mem_coverFamily {m : ℕ} (helpers : Finset (Fin m))
    (Covers : Finset (Fin m) → Prop) [DecidablePred Covers]
    (initial : Finset (Fin m)) :
    initial ∈ coverFamily helpers Covers ↔
      initial ⊆ helpers ∧ Covers initial := by
  simp [coverFamily]

private theorem foldl_union_map_eq_joinedFrames {m : ℕ}
    (frames : Fin m → Supp) (occurrences : List (Fin m)) (state : Supp) :
    (occurrences.map frames).foldl (· ∪ ·) state =
      state ∪ joinedFrames frames occurrences.toFinset := by
  induction occurrences generalizing state with
  | nil => simp [joinedFrames]
  | cons occurrence rest ih =>
      simp only [List.map_cons, List.foldl_cons]
      rw [ih]
      simp [joinedFrames, Finset.union_left_comm, Finset.union_comm]

private theorem subset_foldl_union (before : List Supp) (state : Supp) :
    state ⊆ before.foldl (· ∪ ·) state := by
  induction before generalizing state with
  | nil => exact Finset.Subset.rfl
  | cons frame rest ih =>
      simp only [List.foldl_cons]
      exact Finset.subset_union_left.trans (ih (state ∪ frame))

private theorem blockerBeforeCoverage_append_iff {j : ℕ}
    (before suffix : List Supp) (blocker state : Supp)
    (hlow : ∀ frame ∈ before, floor frame < j)
    (hblocker : j ≤ floor blocker) :
    ArrivalRank.Before
        (firstBlockerRank j (before ++ blocker :: suffix))
        (coverageRank j (before ++ blocker :: suffix) state) ↔
      floor (before.foldl (· ∪ ·) state) < j := by
  induction before generalizing state with
  | nil =>
      by_cases hstate : j ≤ floor state
      · simp [firstBlockerRank, coverageRank, hblocker, hstate,
          ArrivalRank.Before, Nat.not_lt.mpr hstate]
      · have hmiss : floor state < j := Nat.not_le.mp hstate
        have hrace : ArrivalRank.Before
            (firstBlockerRank j (blocker :: suffix))
            (coverageRank j (blocker :: suffix) state) := by
          simp only [firstBlockerRank, coverageRank, if_pos hblocker,
            if_neg hstate]
          exact ArrivalRank.zero_before_shift _
        exact ⟨fun _ => hmiss, fun _ => hrace⟩
  | cons frame rest ih =>
      have hframe : floor frame < j := hlow frame (by simp)
      have hnotBlocker : ¬j ≤ floor frame := Nat.not_le.mpr hframe
      have hrest : ∀ candidate ∈ rest, floor candidate < j := by
        intro candidate hcandidate
        exact hlow candidate (by simp [hcandidate])
      simp only [List.cons_append, firstBlockerRank, coverageRank,
        if_neg hnotBlocker]
      by_cases hstate : j ≤ floor state
      · rw [if_pos hstate]
        have hsubset : state ⊆ rest.foldl (· ∪ ·) (state ∪ frame) :=
          Finset.subset_union_left.trans (subset_foldl_union rest (state ∪ frame))
        have hcovered : j ≤ floor (rest.foldl (· ∪ ·) (state ∪ frame)) :=
          hstate.trans (floor_mono hsubset)
        cases firstBlockerRank j (rest ++ blocker :: suffix) <;>
          simp [ArrivalRank.shift, ArrivalRank.Before,
            Nat.not_lt.mpr hcovered]
      · rw [if_neg hstate, ArrivalRank.shift_before_shift]
        exact ih (state ∪ frame) hrest

/-- Failure of the rank race is exactly non-coverage by the complete
pre-blocker helper set. -/
theorem blockerBeforeCoverage_iff_not_coversAt {m : ℕ} (j : ℕ)
    (frames : Fin m → Supp) (state : Supp)
    (hblocker : ∃ occurrence, j ≤ floor (frames occurrence))
    (order : OccurrenceOrder m) :
    ArrivalRank.Before
        (firstBlockerRank j (deliver frames order))
        (coverageRank j (deliver frames order) state) ↔
      ¬ CoversAt j frames state
        (helpersBeforeEveryBlocker
          (eligibleLevelPrefixPartition j frames hblocker).toPrefixPartition
          order) := by
  let partition := eligibleLevelPrefixPartition j frames hblocker
  let initial : HelperSubset partition.toPrefixPartition :=
    ⟨helpersBeforeEveryBlocker partition.toPrefixPartition order,
      Finset.filter_subset _ _⟩
  have hexact : ExactPreBlockerSet partition initial order := rfl
  have hboundary :=
    (exactPreBlockerSet_iff_prefixThenBlocker partition initial order).1 hexact
  obtain ⟨first, hfirst⟩ := hboundary.2
  obtain ⟨hfirstBound, hfirstValue⟩ :=
    List.getElem?_eq_some_iff.mp hfirst
  let occurrences := List.ofFn order
  have hdecomposition : occurrences =
      occurrences.take initial.1.card ++
        (first : Fin m) :: occurrences.drop (initial.1.card + 1) := by
    calc
      occurrences = occurrences.take initial.1.card ++
          occurrences.drop initial.1.card :=
        (List.take_append_drop initial.1.card occurrences).symm
      _ = occurrences.take initial.1.card ++
          occurrences[initial.1.card] ::
            occurrences.drop (initial.1.card + 1) := by
        rw [List.cons_getElem_drop_succ (h := hfirstBound)]
      _ = occurrences.take initial.1.card ++
          (first : Fin m) :: occurrences.drop (initial.1.card + 1) := by
        rw [hfirstValue]
  have hdeliver : deliver frames order = occurrences.map frames := by
    simp [deliver, occurrences, Function.comp_def]
  have hlow : ∀ frame ∈ (occurrences.take initial.1.card).map frames,
      floor frame < j := by
    intro frame hframe
    obtain ⟨occurrence, hoccurrence, rfl⟩ := List.mem_map.mp hframe
    have hprefix : occurrence ∈ occurrencePrefix order initial.1.card := by
      rw [occurrencePrefix]
      exact List.mem_toFinset.mpr hoccurrence
    have hinitial : occurrence ∈ initial.1 := hboundary.1 ▸ hprefix
    have hhelper := initial.2 hinitial
    exact (mem_levelPrefixPartition_helpers j frames occurrence).1 hhelper
  have hfirstBlocker : j ≤ floor (frames first) :=
    (mem_levelPrefixPartition_blockers j frames first).1 first.2
  rw [hdeliver, hdecomposition, List.map_append, List.map_cons]
  rw [blockerBeforeCoverage_append_iff _ _ _ _ hlow hfirstBlocker]
  rw [foldl_union_map_eq_joinedFrames]
  have hprefixToFinset :
      (occurrences.take initial.1.card).toFinset = initial.1 := by
    simpa [occurrencePrefix, occurrences] using hboundary.1
  change floor
      (state ∪ joinedFrames frames (occurrences.take initial.1.card).toFinset) < j ↔
    ¬ CoversAt j frames state initial.1
  rw [hprefixToFinset]
  simp [CoversAt]

/-- Orders selected by an extensional predicate on their complete
pre-blocker helper set. -/
def coveredPreBlockerOrders {m : ℕ} (partition : EligiblePrefixPartition m)
    (Covers : Finset (Fin m) → Prop) [DecidablePred Covers] :
    Finset (OccurrenceOrder m) :=
  Finset.univ.filter fun order =>
    Covers (helpersBeforeEveryBlocker partition.toPrefixPartition order)

private def coveringHelperSubsetFamily {m : ℕ}
    (partition : EligiblePrefixPartition m)
    (Covers : Finset (Fin m) → Prop) [DecidablePred Covers] :
    HelperSubsetFamily partition.toPrefixPartition.helpers :=
  ⟨coverFamily partition.toPrefixPartition.helpers Covers, by
    intro initial hinitial
    exact Finset.mem_powerset.mpr
      ((mem_coverFamily _ Covers initial).1 hinitial).1⟩

theorem mem_factorizedPrefixOrders_iff_exactPreBlockerSet {m : ℕ}
    (partition : EligiblePrefixPartition m)
    (initial : HelperSubset partition.toPrefixPartition)
    (order : OccurrenceOrder m) :
    order ∈ factorizedPrefixOrders
        (partition.toPrefixPartition.disjoint.mono initial.2
          Finset.Subset.rfl) ↔
      ExactPreBlockerSet partition initial order := by
  rw [mem_factorizedPrefixOrders_iff]
  constructor
  · rintro ⟨factorization, rfl⟩
    exact (exactPreBlockerEquiv partition initial factorization).2
  · intro hexact
    let eventOrder : { candidate : OccurrenceOrder m //
        ExactPreBlockerSet partition initial candidate } := ⟨order, hexact⟩
    let factorization := (exactPreBlockerEquiv partition initial).symm eventOrder
    refine ⟨factorization, ?_⟩
    exact congrArg Subtype.val
      ((exactPreBlockerEquiv partition initial).apply_symm_apply eventOrder)

private theorem mem_helperSubsetFamilyOrders_iff {m : ℕ}
    (partition : EligiblePrefixPartition m)
    (family : HelperSubsetFamily partition.toPrefixPartition.helpers)
    (order : OccurrenceOrder m) :
    order ∈ helperSubsetFamilyOrders partition.toPrefixPartition.disjoint family ↔
      helpersBeforeEveryBlocker partition.toPrefixPartition order ∈ family.1 := by
  constructor
  · intro horder
    rw [helperSubsetFamilyOrders, Finset.mem_biUnion] at horder
    obtain ⟨initial, _, hinitialOrder⟩ := horder
    have hexact :=
      (mem_factorizedPrefixOrders_iff_exactPreBlockerSet partition
        ⟨initial.1, Finset.mem_powerset.mp (family.2 initial.2)⟩ order).1
        hinitialOrder
    rw [hexact]
    exact initial.2
  · intro hselected
    let initial : { candidate : Finset (Fin m) // candidate ∈ family.1 } :=
      ⟨helpersBeforeEveryBlocker partition.toPrefixPartition order, hselected⟩
    rw [helperSubsetFamilyOrders, Finset.mem_biUnion]
    refine ⟨initial, Finset.mem_attach _ _, ?_⟩
    apply (mem_factorizedPrefixOrders_iff_exactPreBlockerSet partition
      ⟨initial.1, Finset.mem_powerset.mp (family.2 initial.2)⟩ order).2
    rfl

/-- Coverage partitions the order space by its exact pre-blocker helper set. -/
theorem card_coveredPreBlockerOrders {m : ℕ}
    (partition : EligiblePrefixPartition m)
    (Covers : Finset (Fin m) → Prop) [DecidablePred Covers] :
    (coveredPreBlockerOrders partition Covers).card =
      ∑ initial ∈ coverFamily partition.toPrefixPartition.helpers Covers,
        initial.card.factorial * partition.toPrefixPartition.blockers.card *
          (m - initial.card - 1).factorial := by
  have horders : coveredPreBlockerOrders partition Covers =
      helperSubsetFamilyOrders partition.toPrefixPartition.disjoint
        (coveringHelperSubsetFamily partition Covers) := by
    ext order
    simp only [coveredPreBlockerOrders, Finset.mem_filter, Finset.mem_univ,
      true_and]
    rw [mem_helperSubsetFamilyOrders_iff]
    constructor
    · intro hcovers
      exact (mem_coverFamily _ Covers _).2
        ⟨Finset.filter_subset _ _, hcovers⟩
    · intro hselected
      exact ((mem_coverFamily _ Covers _).1 hselected).2
  rw [horders]
  simpa [coveringHelperSubsetFamily] using
    card_helperSubsetFamilyOrders partition.toPrefixPartition.disjoint
      (coveringHelperSubsetFamily partition Covers)

/-- Orders whose complete pre-blocker helper set does not cover `j`. -/
def failedLevelPrefixOrders {m : ℕ} (j : ℕ) (frames : Fin m → Supp)
    (state : Supp)
    (hblocker : ∃ occurrence, j ≤ floor (frames occurrence)) :
    Finset (OccurrenceOrder m) :=
  coveredPreBlockerOrders (eligibleLevelPrefixPartition j frames hblocker)
    fun helpers => ¬ CoversAt j frames state helpers

/-- The coverage event is extensionally the existing failed-order race. -/
theorem failedLevelPrefixOrders_eq_failureOrders {m : ℕ} (j : ℕ)
    (frames : Fin m → Supp) (state : Supp)
    (hblocker : ∃ occurrence, j ≤ floor (frames occurrence)) :
    failedLevelPrefixOrders j frames state hblocker =
      failureOrders (allOrders m) j frames state := by
  ext order
  simp only [failedLevelPrefixOrders, coveredPreBlockerOrders,
    failureOrders, allOrders, Finset.mem_filter, Finset.mem_univ, true_and]
  exact (blockerBeforeCoverage_iff_not_coversAt
    j frames state hblocker order).symm

/-- Exact failed-order count as a sum over genuinely non-covering helper
subsets. -/
theorem card_failureOrders_eq_noncoveringHelperSum {m : ℕ} (j : ℕ)
    (frames : Fin m → Supp) (state : Supp)
    (hblocker : ∃ occurrence, j ≤ floor (frames occurrence)) :
    (failureOrders (allOrders m) j frames state).card =
      ∑ initial ∈ coverFamily
          (levelPrefixPartition j frames).helpers
          (fun helpers => ¬ CoversAt j frames state helpers),
        initial.card.factorial *
          (levelPrefixPartition j frames).blockers.card *
          (m - initial.card - 1).factorial := by
  rw [← failedLevelPrefixOrders_eq_failureOrders j frames state hblocker]
  exact card_coveredPreBlockerOrders
    (eligibleLevelPrefixPartition j frames hblocker)
    (fun helpers => ¬ CoversAt j frames state helpers)

/-! ## Axiom footprint -/

/-- info: 'MinervaOrder.Amortization.Counting.mem_levelPrefixPartition_helpers' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms mem_levelPrefixPartition_helpers

/-- info: 'MinervaOrder.Amortization.Counting.mem_levelPrefixPartition_blockers' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms mem_levelPrefixPartition_blockers

/-- info: 'MinervaOrder.Amortization.Counting.mem_coverFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mem_coverFamily

/-- info: 'MinervaOrder.Amortization.Counting.blockerBeforeCoverage_iff_not_coversAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms blockerBeforeCoverage_iff_not_coversAt

/-- info: 'MinervaOrder.Amortization.Counting.mem_factorizedPrefixOrders_iff_exactPreBlockerSet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms mem_factorizedPrefixOrders_iff_exactPreBlockerSet

/-- info: 'MinervaOrder.Amortization.Counting.card_coveredPreBlockerOrders' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms card_coveredPreBlockerOrders

/-- info: 'MinervaOrder.Amortization.Counting.failedLevelPrefixOrders_eq_failureOrders' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms failedLevelPrefixOrders_eq_failureOrders

/-- info: 'MinervaOrder.Amortization.Counting.card_failureOrders_eq_noncoveringHelperSum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms card_failureOrders_eq_noncoveringHelperSum

/-- info: 'MinervaOrder.Amortization.Counting.PrefixPartition.disjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrefixPartition.disjoint

/-- info: 'MinervaOrder.Amortization.Counting.PrefixPartition.exhaustive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms PrefixPartition.exhaustive

/-- info: 'MinervaOrder.Amortization.Counting.card_occurrencePrefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms card_occurrencePrefix

/-- info: 'MinervaOrder.Amortization.Counting.mem_occurrencePrefix_iff_rank_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms mem_occurrencePrefix_iff_rank_lt

/-- info: 'MinervaOrder.Amortization.Counting.occurrenceRank_injective' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms occurrenceRank_injective

/-- info: 'MinervaOrder.Amortization.Counting.occurrenceRank_eq_of_getElem?_eq_some' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms occurrenceRank_eq_of_getElem?_eq_some

/-- info: 'MinervaOrder.Amortization.Counting.helperSubset_card_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms helperSubset_card_lt

/-- info: 'MinervaOrder.Amortization.Counting.card_exactPreBlocker' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms card_exactPreBlocker

/-- info: 'MinervaOrder.Amortization.Counting.card_prefixFactorization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Amortization.Counting.card_prefixFactorization

/-- info: 'MinervaOrder.Amortization.Counting.card_prefixRemainder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Amortization.Counting.card_prefixRemainder

/-- info: 'MinervaOrder.Amortization.Counting.length_prefixFactorizationList' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Amortization.Counting.length_prefixFactorizationList

/-- info: 'MinervaOrder.Amortization.Counting.nodup_prefixFactorizationList' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Amortization.Counting.nodup_prefixFactorizationList

/-- info: 'MinervaOrder.Amortization.Counting.take_prefixFactorizationList' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Amortization.Counting.take_prefixFactorizationList

/-- info: 'MinervaOrder.Amortization.Counting.drop_prefixFactorizationList' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Amortization.Counting.drop_prefixFactorizationList

/-- info: 'MinervaOrder.Amortization.Counting.mem_prefixFactorizationList' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Amortization.Counting.mem_prefixFactorizationList

/-- info: 'MinervaOrder.Amortization.Counting.ofFn_prefixFactorizationOrder' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Amortization.Counting.ofFn_prefixFactorizationOrder

/-- info: 'MinervaOrder.Amortization.Counting.prefixFactorizationOrder_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Amortization.Counting.prefixFactorizationOrder_injective

/-- info: 'MinervaOrder.Amortization.Counting.card_factorizedPrefixOrders' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Amortization.Counting.card_factorizedPrefixOrders

/-- info: 'MinervaOrder.Amortization.Counting.occurrencePrefix_prefixFactorizationOrder' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Amortization.Counting.occurrencePrefix_prefixFactorizationOrder

/-- info: 'MinervaOrder.Amortization.Counting.next_prefixFactorizationOrder' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Amortization.Counting.next_prefixFactorizationOrder

/-- info: 'MinervaOrder.Amortization.Counting.mem_factorizedPrefixOrders_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Amortization.Counting.mem_factorizedPrefixOrders_iff

/-- info: 'MinervaOrder.Amortization.Counting.mem_occurrencePrefix_of_getElem?_eq_some' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Amortization.Counting.mem_occurrencePrefix_of_getElem?_eq_some

/-- info: 'MinervaOrder.Amortization.Counting.disjoint_factorizedPrefixOrders' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Amortization.Counting.disjoint_factorizedPrefixOrders

/-- info: 'MinervaOrder.Amortization.Counting.card_helperSubsetFamilyOrders' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Amortization.Counting.card_helperSubsetFamilyOrders

end MinervaOrder.Amortization.Counting
