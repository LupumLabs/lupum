/- Denotational layer for the extracted `VersionVector` lattice reads.

This module closes the semantic contact left open by the fold layer: the
generated `meet` denotes the pointwise minimum, the generated
`difference` denotes the exact owed-set filter, and the co-Heyting
universal property holds over the generated results, with the generated
`merge` supplying the join side. This is the denotational consumer named
by the transmission gate and by R-178.

The bridge section reconstructs the owed fact spans from the claim: over
the generated `difference`, the embedded claim without the creditor
prefix is exactly the owed span, and the claim is the high water of that
span. The pure span lemmas live in `MinervaOrder.Repair`; this file
instantiates them at the generated result. The claim value and the owed
fact set are never identified; `MinervaOrder.Repair` holds the
refutation.

Hypotheses follow the collection contract: the pointwise theorems assume
`Ordered` entries where the pure `getValue` read is consulted, which the
production invariant supplies. The claims remain relative to the
executable `BTreeMap` model in `FunsExternal` and to translation
adequacy; no binary or runtime statement is made. -/
import VersionVector.Proofs
import MinervaOrder.Repair

open Aeneas Aeneas.Std Result ControlFlow Error
open minerva

namespace VersionVector

/-- Bridge to the `max` spelling the `omega` normalizer understands. -/
private theorem natMax_eq (left right : Nat) :
    Nat.max left right = max left right := rfl

/-- Bridge to the `min` spelling the `omega` normalizer understands. -/
private theorem natMin_eq (left right : Nat) :
    Nat.min left right = min left right := rfl

/-- Positive, strictly ordered entries have a unique extensional denotation. -/
theorem canonicalEntries_eq_of_denote_eq (left right : List (Key × Value))
    (leftPositive : Positive left) (rightPositive : Positive right)
    (leftOrdered : Ordered left) (rightOrdered : Ordered right)
    (same : ∀ query, denoteNat left query = denoteNat right query) :
    left = right := by
  apply MinervaExtract.OrderedEntries.canonical_eq_of_get_eq left right
    ⟨leftPositive, leftOrdered⟩ ⟨rightPositive, rightOrdered⟩
  intro query
  apply UScalar.eq_of_val_eq
  rw [← denote_getValue left leftOrdered query,
    ← denote_getValue right rightOrdered query]
  exact same query

/-- The causal order induced by zero-defaulting coordinate observations. -/
def PointwiseLE
    (left right : minerva.metis.version_vector.VersionVector) : Prop :=
  EntriesLE left.counters.entries right.counters.entries

/-- Replacement insertion overwrites exactly its own key. -/
private theorem denote_insertValue (key : Key) (value : Value)
    (entries : List (Key × Value)) (hOrdered : Ordered entries)
    (query : Key) :
    denoteNat (insertValue key value entries) query =
      if key.val = query.val then value.val else denoteNat entries query := by
  induction entries with
  | nil => simp [insertValue, denoteNat]
  | cons pair rest ih =>
      rcases pair with ⟨heldKey, heldValue⟩
      have hRest : Ordered rest := MinervaExtract.ListChain.tail hOrdered
      have hTail := ordered_head_lt hOrdered
      by_cases hBefore : key.val < heldKey.val
      · rw [show insertValue key value ((heldKey, heldValue) :: rest) =
            (key, value) :: (heldKey, heldValue) :: rest from by
          simp [insertValue, hBefore]]
        simp only [denoteNat]
        by_cases hAt : key.val = query.val
        · have hHead : heldKey.val ≠ query.val := by omega
          have hRestAbsent : denoteNat rest query = 0 :=
            denote_absent rest query fun pair hPair => by
              have := hTail pair hPair
              omega
          simp only [if_pos hAt, if_neg hHead, hRestAbsent, natMax_eq]
          omega
        · simp only [if_neg hAt]
      · by_cases hSame : key.val = heldKey.val
        · have hKey : key = heldKey := UScalar.eq_of_val_eq hSame
          subst hKey
          rw [show insertValue key value ((key, heldValue) :: rest) =
              (key, value) :: rest from by
            simp [insertValue]]
          simp only [denoteNat]
          by_cases hAt : key.val = query.val
          · have hRestAbsent : denoteNat rest query = 0 :=
              denote_absent rest query fun pair hPair => by
                have := hTail pair hPair
                omega
            simp only [if_pos hAt, hRestAbsent, natMax_eq]
            omega
          · simp only [if_neg hAt]
        · rw [show insertValue key value ((heldKey, heldValue) :: rest) =
              (heldKey, heldValue) :: insertValue key value rest from by
            simp [insertValue, hBefore, hSame]]
          simp only [denoteNat]
          rw [ih hRest]
          by_cases hHead : heldKey.val = query.val
          · have hAt : key.val ≠ query.val := by omega
            simp only [if_pos hHead, if_neg hAt]
          · simp only [if_neg hHead]

/-- The observation step takes the pointwise maximum at its own key and
    changes nothing elsewhere. -/
theorem denote_observePure (station : Key) (counter : Value)
    (entries : List (Key × Value)) (hOrdered : Ordered entries)
    (query : Key) :
    denoteNat (observePure station counter entries) query =
      if station.val = query.val
      then Nat.max (denoteNat entries query) counter.val
      else denoteNat entries query := by
  change denoteNat
    (MinervaExtract.OrderedEntries.observe station counter entries) query = _
  unfold MinervaExtract.OrderedEntries.observe
  by_cases hAdvances : (getValue station entries).val < counter.val
  · rw [if_pos hAdvances, denote_insertValue station counter entries hOrdered]
    by_cases hAt : station.val = query.val
    · have hKey : station = query := UScalar.eq_of_val_eq hAt
      subst hKey
      rw [if_pos rfl, if_pos rfl, denote_getValue entries hOrdered station]
      simp only [natMax_eq]
      omega
    · rw [if_neg hAt, if_neg hAt]
  · rw [if_neg hAdvances]
    by_cases hAt : station.val = query.val
    · have hKey : station = query := UScalar.eq_of_val_eq hAt
      subst hKey
      rw [if_pos rfl, denote_getValue entries hOrdered station]
      simp only [natMax_eq]
      omega
    · rw [if_neg hAt]

/-! ## Pointwise closed forms for the two folds -/

/-- The meet fold denotes the pointwise minimum against the executable
    read of the other side, joined onto the accumulator. -/
theorem denote_meetFold (otherEntries schedule acc : List (Key × Value))
    (hAcc : Ordered acc) (query : Key) :
    denoteNat (meetFold otherEntries schedule acc) query =
      Nat.max (denoteNat acc query)
        (Nat.min (denoteNat schedule query)
          (getValue query otherEntries).val) := by
  induction schedule generalizing acc with
  | nil =>
      simp [meetFold, denoteNat]
  | cons pair rest ih =>
      rcases pair with ⟨station, counter⟩
      have hStep : Ordered (meetStep otherEntries acc (station, counter)) :=
        ordered_observePure _ _ _ hAcc
      change denoteNat (meetFold otherEntries rest
        (meetStep otherEntries acc (station, counter))) query = _
      rw [ih _ hStep]
      simp only [meetStep]
      rw [denote_observePure _ _ _ hAcc]
      by_cases hAt : station.val = query.val
      · have hKey : station = query := UScalar.eq_of_val_eq hAt
        subst hKey
        rw [if_pos rfl]
        simp only [denoteNat, if_true,
          core.cmp.impls.OrdU64.min_val, natMax_eq, natMin_eq]
        omega
      · rw [if_neg hAt]
        simp only [denoteNat, if_neg hAt]

/-- Replacement insertion introduces its own pair and keeps only
    existing pairs otherwise. -/
private theorem mem_insertValue (key : Key) (value : Value)
    (entries : List (Key × Value)) (pair : Key × Value)
    (hMem : pair ∈ insertValue key value entries) :
    pair = (key, value) ∨ pair ∈ entries := by
  induction entries with
  | nil => simpa [insertValue] using hMem
  | cons held rest ih =>
      rcases held with ⟨heldKey, heldValue⟩
      by_cases hBefore : key.val < heldKey.val
      · simp only [MinervaExtract.OrderedEntries.insert, if_pos hBefore,
          List.mem_cons] at hMem
        rcases hMem with hNew | hHead | hTail
        · exact Or.inl hNew
        · exact Or.inr (List.mem_cons.mpr (Or.inl hHead))
        · exact Or.inr (List.mem_cons_of_mem _ hTail)
      · by_cases hSame : key.val = heldKey.val
        · simp only [MinervaExtract.OrderedEntries.insert, if_neg hBefore,
            if_pos hSame,
            List.mem_cons] at hMem
          rcases hMem with hNew | hTail
          · exact Or.inl hNew
          · exact Or.inr (List.mem_cons_of_mem _ hTail)
        · simp only [MinervaExtract.OrderedEntries.insert, if_neg hBefore,
            if_neg hSame,
            List.mem_cons] at hMem
          rcases hMem with hHead | hInserted
          · exact Or.inr (List.mem_cons.mpr (Or.inl hHead))
          · rcases ih hInserted with hNew | hTail
            · exact Or.inl hNew
            · exact Or.inr (List.mem_cons_of_mem _ hTail)

/-- One difference step updates exactly its firing station. -/
private theorem denote_differenceStep
    (otherEntries acc : List (Key × Value))
    (station : Key) (counter : Value)
    (hAcc : Ordered acc) (query : Key) :
    denoteNat (differenceStep otherEntries acc (station, counter)) query =
      if station.val = query.val then
        if (getValue station otherEntries).val < counter.val then
          counter.val
        else
          denoteNat acc query
      else
        denoteNat acc query := by
  simp only [differenceStep]
  by_cases hFires : (getValue station otherEntries).val < counter.val
  · rw [if_pos hFires, denote_insertValue station counter acc hAcc]
    by_cases hAt : station.val = query.val
    · simp [hAt, hFires]
    · simp [hAt]
  · rw [if_neg hFires]
    by_cases hAt : station.val = query.val
    · simp [hAt, hFires]
    · simp [hAt]

/-- The difference fold denotes the owed-set filter: where the schedule
    leads the other side it keeps the schedule's own counter, elsewhere
    nothing, joined onto a fresh accumulator. -/
theorem denote_differenceFold (otherEntries schedule acc : List (Key × Value))
    (hSchedule : Ordered schedule) (hAcc : Ordered acc)
    (hFresh : ∀ held ∈ acc, ∀ pending ∈ schedule, held.1.val < pending.1.val)
    (query : Key) :
    denoteNat (differenceFold otherEntries schedule acc) query =
      Nat.max (denoteNat acc query)
        (if (getValue query otherEntries).val < denoteNat schedule query
         then denoteNat schedule query else 0) := by
  induction schedule generalizing acc with
  | nil =>
      simp [differenceFold, denoteNat]
  | cons pair rest ih =>
      rcases pair with ⟨station, counter⟩
      have hRest : Ordered rest := MinervaExtract.ListChain.tail hSchedule
      have hTail := ordered_head_lt hSchedule
      have hStep : Ordered (differenceStep otherEntries acc (station, counter)) := by
        simp only [differenceStep]
        split
        · exact ordered_insertValue _ _ _ hAcc
        · exact hAcc
      have hFresh' : ∀ held ∈ differenceStep otherEntries acc (station, counter),
          ∀ pending ∈ rest, held.1.val < pending.1.val := by
        intro held hHeld pending hPending
        have hLater : pending ∈ (station, counter) :: rest :=
          List.mem_cons_of_mem _ hPending
        simp only [differenceStep] at hHeld
        by_cases hFires : (getValue station otherEntries).val < counter.val
        · rw [if_pos hFires] at hHeld
          rcases mem_insertValue station counter acc held hHeld with hNew | hOld
          · rw [hNew]
            exact hTail pending hPending
          · exact hFresh held hOld pending hLater
        · rw [if_neg hFires] at hHeld
          exact hFresh held hHeld pending hLater
      change denoteNat (differenceFold otherEntries rest
        (differenceStep otherEntries acc (station, counter))) query = _
      rw [ih _ hRest hStep hFresh']
      by_cases hAt : station.val = query.val
      · have hKey : station = query := UScalar.eq_of_val_eq hAt
        subst hKey
        have hAccAbsent : denoteNat acc station = 0 :=
          denote_absent acc station fun held hHeld => by
            have hBelow : held.1.val < station.val :=
              hFresh held hHeld (station, counter) (List.mem_cons_self ..)
            omega
        have hRestAbsent : denoteNat rest station = 0 :=
          denote_absent rest station fun pending hPending => by
            have := hTail pending hPending
            omega
        have hStepDenote :=
          denote_differenceStep otherEntries acc station counter hAcc station
        rw [if_pos rfl, hAccAbsent] at hStepDenote
        have hConsDenote :
            denoteNat ((station, counter) :: rest) station = counter.val := by
          simp [denoteNat, hRestAbsent]
        rw [hStepDenote, hRestAbsent, hAccAbsent, hConsDenote]
        simp
      · have hStepDenote :=
          denote_differenceStep otherEntries acc station counter hAcc query
        rw [if_neg hAt] at hStepDenote
        rw [hStepDenote]
        simp only [denoteNat, if_neg hAt]

/-! ## The generated meet denotes the pointwise minimum -/

/-- The source-linked meet computes the coordinatewise minimum. Missing
    stations denote zero, so zero elision is part of the statement. -/
theorem meet_pointwise_min
    (left right : minerva.metis.version_vector.VersionVector)
    (hRight : Ordered right.counters.entries) :
    minerva.metis.version_vector.lattice.version_vector_meet_extraction_root
        left right
      ⦃ result => ∀ query,
        denoteNat result.counters.entries query =
          Nat.min (denoteNat left.counters.entries query)
            (denoteNat right.counters.entries query) ⦄ := by
  step with meet_fold_exact
  rename_i query
  rw [result_post,
    denote_meetFold right.counters.entries left.counters.entries []
      (by simp [Ordered]) query,
    ← denote_getValue right.counters.entries hRight query]
  simp [denoteNat]

/-- Representation-relation spelling: the generated meet represents the
    pointwise minimum of the abstract counter functions. -/
theorem meet_refines (leftMeaning rightMeaning : Key → Nat)
    (left right : minerva.metis.version_vector.VersionVector)
    (hRight : Ordered right.counters.entries)
    (hLeft : Represents leftMeaning left.counters)
    (hRightMeaning : Represents rightMeaning right.counters) :
    minerva.metis.version_vector.lattice.version_vector_meet_extraction_root
        left right
      ⦃ result => Represents
        (fun query => Nat.min (leftMeaning query) (rightMeaning query))
        result.counters ⦄ := by
  step with meet_pointwise_min
  unfold Represents
  intro query
  rw [result_post query, hLeft query, hRightMeaning query]

/-! ## The generated difference denotes the owed-set filter -/

/-- The source-linked difference carries claims, never subtractions:
    where the left side leads, the result keeps the left counter itself,
    and elsewhere it stores nothing. -/
theorem difference_owed_filter
    (left right : minerva.metis.version_vector.VersionVector)
    (hLeft : Ordered left.counters.entries)
    (hRight : Ordered right.counters.entries) :
    minerva.metis.version_vector.lattice.version_vector_difference_extraction_root
        left right
      ⦃ result => ∀ query,
        denoteNat result.counters.entries query =
          if denoteNat right.counters.entries query <
              denoteNat left.counters.entries query
          then denoteNat left.counters.entries query else 0 ⦄ := by
  step with difference_fold_exact
  rename_i query
  rw [result_post,
    denote_differenceFold right.counters.entries left.counters.entries []
      hLeft (by simp [Ordered]) (by simp) query,
    ← denote_getValue right.counters.entries hRight query]
  simp [denoteNat]

/-- The owed filter is the station residual of `MinervaOrder.Repair`:
    the generated difference denotes `chainResidual` coordinatewise. -/
theorem difference_denotes_chainResidual
    (left right : minerva.metis.version_vector.VersionVector)
    (hLeft : Ordered left.counters.entries)
    (hRight : Ordered right.counters.entries) :
    minerva.metis.version_vector.lattice.version_vector_difference_extraction_root
        left right
      ⦃ result => ∀ query,
        denoteNat result.counters.entries query =
          MinervaOrder.Repair.chainResidual
            (denoteNat left.counters.entries query)
            (denoteNat right.counters.entries query) ⦄ := by
  refine Aeneas.Std.WP.spec_mono (difference_owed_filter left right hLeft hRight) ?_
  intro result resultForm query
  rw [resultForm query]
  unfold MinervaOrder.Repair.chainResidual
  by_cases hLeads :
      denoteNat right.counters.entries query <
        denoteNat left.counters.entries query
  · rw [if_pos hLeads, if_neg (by omega)]
  · rw [if_neg hLeads, if_pos (by omega)]

/-- Representation-relation spelling: the generated difference
    represents the coordinatewise station residual. -/
theorem difference_refines (leftMeaning rightMeaning : Key → Nat)
    (left right : minerva.metis.version_vector.VersionVector)
    (hLeft : Ordered left.counters.entries)
    (hRight : Ordered right.counters.entries)
    (hLeftMeaning : Represents leftMeaning left.counters)
    (hRightMeaning : Represents rightMeaning right.counters) :
    minerva.metis.version_vector.lattice.version_vector_difference_extraction_root
        left right
      ⦃ result => Represents
        (fun query => MinervaOrder.Repair.chainResidual
          (leftMeaning query) (rightMeaning query))
        result.counters ⦄ := by
  refine Aeneas.Std.WP.spec_mono
    (difference_denotes_chainResidual left right hLeft hRight) ?_
  intro result resultForm query
  rw [resultForm query, hLeftMeaning query, hRightMeaning query]

/-! ## The co-Heyting universal property over the generated results

The residual adjunction with the generated `merge` supplying the join:
the difference result falls under a probe exactly when the debtor falls
under the creditor merged with that probe. Both sides of the
biconditional read generated executions. -/

/-- The universal property, generated on both sides: for every probe,
    `difference left right ≤ probe` iff `left ≤ merge right probe`,
    in the pointwise denotational order. -/
theorem difference_residual_universal
    (left right probe : minerva.metis.version_vector.VersionVector)
    (hLeft : Ordered left.counters.entries)
    (hRight : Ordered right.counters.entries) :
    minerva.metis.version_vector.lattice.version_vector_difference_extraction_root
        left right
      ⦃ owed =>
        minerva.metis.version_vector.lattice.version_vector_merge_extraction_root
            right probe
          ⦃ joined => PointwiseLE owed probe ↔ PointwiseLE left joined ⦄ ⦄ := by
  refine Aeneas.Std.WP.spec_mono
    (difference_denotes_chainResidual left right hLeft hRight) ?_
  intro owed owedForm
  refine Aeneas.Std.WP.spec_mono (merge_pointwise_max right probe) ?_
  intro joined joinedForm
  constructor
  · intro below query
    have residualBelow := below query
    rw [owedForm query] at residualBelow
    have covered :=
      (MinervaOrder.Repair.chainResidual_le_iff _ _ _).mp residualBelow
    rw [joinedForm query]
    simp only [natMax_eq]
    exact covered
  · intro below query
    have covered := below query
    rw [joinedForm query] at covered
    simp only [natMax_eq] at covered
    rw [owedForm query]
    exact (MinervaOrder.Repair.chainResidual_le_iff _ _ _).mpr covered

/-- Exact repayment over the generated results: merging the creditor
    with the owed claim reaches exactly the join of debtor and
    creditor. -/
theorem difference_repays_to_merge
    (left right : minerva.metis.version_vector.VersionVector)
    (hLeft : Ordered left.counters.entries)
    (hRight : Ordered right.counters.entries) :
    minerva.metis.version_vector.lattice.version_vector_difference_extraction_root
        left right
      ⦃ owed =>
        minerva.metis.version_vector.lattice.version_vector_merge_extraction_root
            right owed
          ⦃ joined => ∀ query,
            denoteNat joined.counters.entries query =
              Nat.max (denoteNat left.counters.entries query)
                (denoteNat right.counters.entries query) ⦄ ⦄ := by
  refine Aeneas.Std.WP.spec_mono
    (difference_denotes_chainResidual left right hLeft hRight) ?_
  intro owed owedForm
  refine Aeneas.Std.WP.spec_mono (merge_pointwise_max right owed) ?_
  intro joined joinedForm query
  rw [joinedForm query, owedForm query]
  simp only [natMax_eq]
  calc
    Nat.max (denoteNat right.counters.entries query)
        (MinervaOrder.Repair.chainResidual
          (denoteNat left.counters.entries query)
          (denoteNat right.counters.entries query)) =
      Nat.max (denoteNat right.counters.entries query)
        (denoteNat left.counters.entries query) :=
      MinervaOrder.Repair.max_chainResidual _ _
    _ = Nat.max (denoteNat left.counters.entries query)
        (denoteNat right.counters.entries query) := Nat.max_comm _ _

/-- At each station, the generated difference is zero exactly under
    creditor domination. -/
theorem difference_zero_iff_dominated_at
    (left right : minerva.metis.version_vector.VersionVector)
    (hLeft : Ordered left.counters.entries)
    (hRight : Ordered right.counters.entries) :
    minerva.metis.version_vector.lattice.version_vector_difference_extraction_root
        left right
      ⦃ owed => ∀ query,
        (denoteNat owed.counters.entries query = 0 ↔
          denoteNat left.counters.entries query ≤
            denoteNat right.counters.entries query) ⦄ := by
  refine Aeneas.Std.WP.spec_mono
    (difference_denotes_chainResidual left right hLeft hRight) ?_
  intro owed owedForm query
  rw [owedForm query]
  exact MinervaOrder.Repair.chainResidual_eq_zero_iff _ _

/-- Bottom exactly on domination, over the generated result: the owed
    claim denotes zero everywhere iff the debtor is pointwise below the
    creditor. -/
theorem difference_eq_bot_iff_dominated
    (left right : minerva.metis.version_vector.VersionVector)
    (hLeft : Ordered left.counters.entries)
    (hRight : Ordered right.counters.entries) :
    minerva.metis.version_vector.lattice.version_vector_difference_extraction_root
        left right
      ⦃ owed =>
        ((∀ query, denoteNat owed.counters.entries query = 0) ↔
          PointwiseLE left right) ⦄ := by
  refine Aeneas.Std.WP.spec_mono
    (difference_zero_iff_dominated_at left right hLeft hRight) ?_
  intro owed pointwise
  constructor
  · intro bottom query
    exact (pointwise query).mp (bottom query)
  · intro dominated query
    exact (pointwise query).mpr (dominated query)

/-! ## Owed spans: the claim reconstructs the fact difference

The claim value is never the owed fact set; the reconstruction goes
through the creditor. Both directions instantiate the pure span lemmas
of `MinervaOrder.Repair` at the generated result. -/

/-- The prefix facts a station counter denotes: the counters
    `1..ceiling`. -/
def stationPrefix (ceiling : Nat) : Finset Nat := Finset.Icc 1 ceiling

/-- Creditor reconstruction over the generated difference: at every
    station, the embedded claim without the creditor prefix is exactly
    the owed fact span of the debtor over the creditor. -/
theorem difference_owed_span
    (left right : minerva.metis.version_vector.VersionVector)
    (hLeft : Ordered left.counters.entries)
    (hRight : Ordered right.counters.entries) :
    minerva.metis.version_vector.lattice.version_vector_difference_extraction_root
        left right
      ⦃ owed => ∀ query,
        stationPrefix (denoteNat owed.counters.entries query) \
            stationPrefix (denoteNat right.counters.entries query) =
          stationPrefix (denoteNat left.counters.entries query) \
            stationPrefix (denoteNat right.counters.entries query) ⦄ := by
  refine Aeneas.Std.WP.spec_mono
    (difference_denotes_chainResidual left right hLeft hRight) ?_
  intro owed owedForm query
  rw [owedForm query]
  exact MinervaOrder.Repair.chainResidual_sdiff _ _

/-- At every station the owed span is the half-open interval from the
    creditor's counter to the debtor's. -/
theorem difference_owed_span_eq_Ioc
    (left right : minerva.metis.version_vector.VersionVector)
    (hLeft : Ordered left.counters.entries)
    (hRight : Ordered right.counters.entries) :
    minerva.metis.version_vector.lattice.version_vector_difference_extraction_root
        left right
      ⦃ owed => ∀ query,
        stationPrefix (denoteNat owed.counters.entries query) \
            stationPrefix (denoteNat right.counters.entries query) =
          Finset.Ioc (denoteNat right.counters.entries query)
            (denoteNat left.counters.entries query) ⦄ := by
  refine Aeneas.Std.WP.spec_mono (difference_owed_span left right hLeft hRight) ?_
  intro owed owedForm query
  rw [owedForm query]
  exact MinervaOrder.Repair.icc_sdiff_icc _ _

/-- The claim is the high water of the owed span: over the generated
    result, each stored counter is exactly the top of the span it names.
    This is the `high_water (from_cut a \ from_cut b) = a \ b` adapter
    at station granularity. -/
theorem difference_high_water_of_owed
    (left right : minerva.metis.version_vector.VersionVector)
    (hLeft : Ordered left.counters.entries)
    (hRight : Ordered right.counters.entries) :
    minerva.metis.version_vector.lattice.version_vector_difference_extraction_root
        left right
      ⦃ owed => ∀ query,
        (stationPrefix (denoteNat left.counters.entries query) \
            stationPrefix (denoteNat right.counters.entries query)).sup id =
          denoteNat owed.counters.entries query ⦄ := by
  refine Aeneas.Std.WP.spec_mono
    (difference_denotes_chainResidual left right hLeft hRight) ?_
  intro owed owedForm query
  rw [owedForm query]
  exact MinervaOrder.Repair.sup_owed_eq_chainResidual _ _

/-! ## Axiom footprint -/

/-- info: 'VersionVector.PointwiseLE' does not depend on any axioms -/
#guard_msgs in #print axioms PointwiseLE

/-- info: 'VersionVector.canonicalEntries_eq_of_denote_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms canonicalEntries_eq_of_denote_eq

/-- info: 'VersionVector.denote_observePure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms denote_observePure

/-- info: '_private.VersionVector.Denotation.0.VersionVector.denote_differenceStep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms denote_differenceStep

/-- info: 'VersionVector.denote_meetFold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms denote_meetFold

/-- info: 'VersionVector.denote_differenceFold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms denote_differenceFold

/-- info: 'VersionVector.meet_pointwise_min' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms meet_pointwise_min

/-- info: 'VersionVector.meet_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms meet_refines

/-- info: 'VersionVector.difference_owed_filter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms difference_owed_filter

/-- info: 'VersionVector.difference_denotes_chainResidual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms difference_denotes_chainResidual

/-- info: 'VersionVector.difference_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms difference_refines

/-- info: 'VersionVector.difference_residual_universal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms difference_residual_universal

/-- info: 'VersionVector.difference_repays_to_merge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms difference_repays_to_merge

/-- info: 'VersionVector.difference_zero_iff_dominated_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms difference_zero_iff_dominated_at

/-- info: 'VersionVector.difference_eq_bot_iff_dominated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms difference_eq_bot_iff_dominated

/-- info: 'VersionVector.difference_owed_span' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms difference_owed_span

/-- info: 'VersionVector.difference_owed_span_eq_Ioc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms difference_owed_span_eq_Ioc

/-- info: 'VersionVector.difference_high_water_of_owed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms difference_high_water_of_owed

end VersionVector
