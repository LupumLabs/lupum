import Minerva.Experiments.AdditiveCapCertificates

set_option warningAsError true

/-! Budgeted expansion of the two sides of an compressed trade. -/

namespace Minerva.Experiments.AdditiveCapTradeExpansion

open AdditiveCapCertificates

variable {nx ny nz levels : Nat}

/-- One cell per occurrence, split into the same sides as the compressed trade. -/
structure ExpandedTrade (nx ny nz : Nat) where
  admitted : List (Cell nx ny nz)
  refused : List (Cell nx ny nz)

/-- The shared occurrence budget covers both sides. -/
def occurrenceCount (trade : Trade nx ny nz) : Nat :=
  Trade.total trade.admitted + Trade.total trade.refused

private def sideBytes (width : Cell nx ny nz → Nat) (side : List (TradeEntry nx ny nz)) : Nat :=
  (side.map fun entry => entry.count * width entry.cell).sum

/-- The total size of the serialized occurrence records. The caller supplies the exact byte
width of one record, including its delimiters. The side argument is true for admitted and
false for refused. This counts the record stream, including any delimiters assigned to records. -/
def serializedBytes (trade : Trade nx ny nz) (recordBytes : Bool → Cell nx ny nz → Nat) : Nat :=
  sideBytes (recordBytes true) trade.admitted + sideBytes (recordBytes false) trade.refused

private def expandSide (side : List (TradeEntry nx ny nz)) : List (Cell nx ny nz) :=
  side.flatMap fun entry => List.replicate entry.count entry.cell

/-- Check both budgets on the compressed input before materializing either side. `none`
reports budget exhaustion. The caller supplies exact record widths as in `serializedBytes`
and handles validation of the compressed trade and serialization of the result. -/
def expand (trade : Trade nx ny nz) (recordBytes : Bool → Cell nx ny nz → Nat)
    (maxOccurrences maxBytes : Nat) : Option (ExpandedTrade nx ny nz) :=
  if occurrenceCount trade ≤ maxOccurrences ∧ serializedBytes trade recordBytes ≤ maxBytes then
    some ⟨expandSide trade.admitted, expandSide trade.refused⟩
  else
    none

private theorem length_expandSide (side : List (TradeEntry nx ny nz)) :
    (expandSide side).length = Trade.total side := by
  simp [expandSide, Trade.total, List.length_flatMap]

private theorem countP_expandSide (coordinate : Cell nx ny nz → Fin levels)
    (side : List (TradeEntry nx ny nz)) (level : Fin levels) :
    (expandSide side).countP (fun cell => decide (coordinate cell = level)) =
      Trade.marginal coordinate side level := by
  induction side with
  | nil => rfl
  | cons entry tail ih =>
    simp [expandSide, Trade.marginal, List.countP_replicate] at ih ⊢
    simp [ih]

private theorem bytes_expandSide (width : Cell nx ny nz → Nat)
    (side : List (TradeEntry nx ny nz)) :
    ((expandSide side).map width).sum = sideBytes width side := by
  induction side with
  | nil => rfl
  | cons entry tail ih =>
    simp [expandSide, sideBytes] at ih ⊢
    rw [ih]

variable {trade : Trade nx ny nz} {recordBytes : Bool → Cell nx ny nz → Nat}
  {maxOccurrences maxBytes : Nat} {expanded : ExpandedTrade nx ny nz}

/-- Exceeding either budget gives an empty result before expansion. -/
theorem expand_eq_none_iff :
    expand trade recordBytes maxOccurrences maxBytes = none ↔
      maxOccurrences < occurrenceCount trade ∨ maxBytes < serializedBytes trade recordBytes := by
  unfold expand
  split
  · simp_all
  · simp_all
    omega

private theorem expand_eq_some
    (success : expand trade recordBytes maxOccurrences maxBytes = some expanded) :
    expanded = ⟨expandSide trade.admitted, expandSide trade.refused⟩ := by
  unfold expand at success
  split at success
  · exact (Option.some.inj success).symm
  · contradiction

/-- Successful expansion preserves the represented length of each side. -/
theorem expanded_lengths
    (success : expand trade recordBytes maxOccurrences maxBytes = some expanded) :
    expanded.admitted.length = Trade.total trade.admitted ∧
      expanded.refused.length = Trade.total trade.refused := by
  rw [expand_eq_some success]
  exact ⟨length_expandSide _, length_expandSide _⟩

/-- Successful expansion preserves every coordinate bucket on both sides. The three axis
projections are all instances of `coordinate`. -/
theorem expanded_marginals
    (success : expand trade recordBytes maxOccurrences maxBytes = some expanded)
    (coordinate : Cell nx ny nz → Fin levels) (level : Fin levels) :
    expanded.admitted.countP (fun cell => decide (coordinate cell = level)) =
        Trade.marginal coordinate trade.admitted level ∧
      expanded.refused.countP (fun cell => decide (coordinate cell = level)) =
        Trade.marginal coordinate trade.refused level := by
  rw [expand_eq_some success]
  exact ⟨countP_expandSide _ _ _, countP_expandSide _ _ _⟩

/-- The compressed byte calculation equals the sum of record widths after expansion. -/
theorem expanded_serializedBytes
    (success : expand trade recordBytes maxOccurrences maxBytes = some expanded) :
    (expanded.admitted.map (recordBytes true)).sum +
        (expanded.refused.map (recordBytes false)).sum = serializedBytes trade recordBytes := by
  rw [expand_eq_some success]
  exact congrArg₂ (· + ·) (bytes_expandSide _ _) (bytes_expandSide _ _)

/-- The two materialized lists fit both requested limits. -/
theorem expanded_within_budgets
    (success : expand trade recordBytes maxOccurrences maxBytes = some expanded) :
    expanded.admitted.length + expanded.refused.length ≤ maxOccurrences ∧
      (expanded.admitted.map (recordBytes true)).sum +
          (expanded.refused.map (recordBytes false)).sum ≤ maxBytes := by
  obtain ⟨admitted, refused⟩ := expanded_lengths success
  rw [admitted, refused, expanded_serializedBytes success]
  change occurrenceCount trade ≤ maxOccurrences ∧ serializedBytes trade recordBytes ≤ maxBytes
  unfold expand at success
  split at success
  · assumption
  · contradiction

private def twoTerms (count : Nat) : Trade 2 1 1 :=
  ⟨[⟨(0, 0, 0), count⟩], [⟨(1, 0, 0), count⟩]⟩

/-- One entry on each side can exceed the occurrence budget while the bytes fit. -/
theorem large_count_rejects_occurrence_budget :
    serializedBytes (twoTerms 1000000) (fun _ _ => 1) ≤ 2000000 ∧
      (expand (twoTerms 1000000) (fun _ _ => 1) 10 2000000).isNone = true := by
  decide

/-- At an exact occurrence limit the byte budget can still deny expansion. -/
theorem byte_budget_alone_rejects :
    occurrenceCount (twoTerms 2) = 4 ∧
      (expand (twoTerms 2) (fun side _ => if side then 3 else 5) 4 15).isNone = true := by
  decide

/-- Both limits include their exact endpoint. -/
theorem exact_fit_expands :
    (expand (twoTerms 2) (fun side _ => if side then 3 else 5) 4 16).isSome = true := by
  decide

/--
info: 'Minerva.Experiments.AdditiveCapTradeExpansion.expand_eq_none_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms expand_eq_none_iff

/-- info: 'Minerva.Experiments.AdditiveCapTradeExpansion.expanded_lengths' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms expanded_lengths

/--
info: 'Minerva.Experiments.AdditiveCapTradeExpansion.expanded_marginals' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms expanded_marginals

/-- info: 'Minerva.Experiments.AdditiveCapTradeExpansion.expanded_serializedBytes' depends on axioms: [propext] -/
#guard_msgs in
#print axioms expanded_serializedBytes

/-- info: 'Minerva.Experiments.AdditiveCapTradeExpansion.expanded_within_budgets' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms expanded_within_budgets

/-- info: 'Minerva.Experiments.AdditiveCapTradeExpansion.large_count_rejects_occurrence_budget' depends on axioms: [propext] -/
#guard_msgs in
#print axioms large_count_rejects_occurrence_budget

/-- info: 'Minerva.Experiments.AdditiveCapTradeExpansion.byte_budget_alone_rejects' depends on axioms: [propext] -/
#guard_msgs in
#print axioms byte_budget_alone_rejects

/-- info: 'Minerva.Experiments.AdditiveCapTradeExpansion.exact_fit_expands' depends on axioms: [propext] -/
#guard_msgs in
#print axioms exact_fit_expands

end Minerva.Experiments.AdditiveCapTradeExpansion
