import Mathlib.Data.List.Chain
import Mathlib.Order.Interval.Finset.Nat
import ListChain

/-!
Compact canonical rows for the have-set wire format.

The runtime representation compresses the prefix `1..=floor`; it must never
materialize that prefix merely to normalize a value. `Row.dots` below is an
extensional proof view. The executable carrier is `Row` itself.
-/
namespace MinervaExtract.CanonicalRows

/-- An inclusive interval before its endpoint obligations are checked. -/
structure ClosedRun where
  lo : ℕ
  hi : ℕ
deriving DecidableEq, Repr

namespace ClosedRun

/-- A run is nonempty, names dots rather than zero, and stays below `ceiling`. -/
def Valid (ceiling : ℕ) (run : ClosedRun) : Prop :=
  1 ≤ run.lo ∧ run.lo ≤ run.hi ∧ run.hi ≤ ceiling

/-- The proof-only extensional view of a closed run. -/
def dots (run : ClosedRun) : Finset ℕ :=
  Finset.Icc run.lo run.hi

/-- The number of dots named by a valid closed run. -/
def cost (run : ClosedRun) : ℕ :=
  run.hi + 1 - run.lo

end ClosedRun

/-- A bounded nonempty run. Endpoint legality is structural past validation. -/
abbrev Run (ceiling : ℕ) := {run : ClosedRun // run.Valid ceiling}

namespace Run

/-- Canonical runs leave at least one absent dot between them. -/
def Separated {ceiling : ℕ} (left right : Run ceiling) : Prop :=
  left.val.hi + 2 ≤ right.val.lo

instance {ceiling : ℕ} : IsTrans (Run ceiling) Separated where
  trans left middle right hab hbc := by
    have hmiddle := middle.property.2.1
    unfold Separated at hab hbc ⊢
    omega

/-- A valid run's cost is the cardinality of its extensional view. -/
theorem card_dots {ceiling : ℕ} (run : Run ceiling) :
    run.val.dots.card = run.val.cost := by
  exact Nat.card_Icc run.val.lo run.val.hi

end Run

/-! ## Wire runs -/

/-- The wire's `start, len` spelling, viewed in `Nat` before word refinement. -/
structure WireRun where
  start : ℕ
  len : ℕ
deriving DecidableEq, Repr

namespace WireRun

/-- The guarded-difference form of the decoder's nonoverflow check. -/
def Valid (ceiling : ℕ) (run : WireRun) : Prop :=
  1 ≤ run.start ∧ 1 ≤ run.len ∧
    run.start ≤ ceiling ∧ run.len - 1 ≤ ceiling - run.start

/-- Interpret a wire run as an inclusive closed run. -/
def toClosed (run : WireRun) : ClosedRun where
  lo := run.start
  hi := run.start + (run.len - 1)

theorem toClosed_valid {ceiling : ℕ} {run : WireRun}
    (valid : run.Valid ceiling) : run.toClosed.Valid ceiling := by
  simp only [WireRun.Valid] at valid
  simp only [WireRun.toClosed, ClosedRun.Valid]
  omega

/-- The wire length is exactly the closed run's cardinality. -/
theorem toClosed_cost {ceiling : ℕ} {run : WireRun}
    (valid : run.Valid ceiling) : run.toClosed.cost = run.len := by
  simp only [WireRun.Valid] at valid
  simp only [WireRun.toClosed, ClosedRun.cost]
  omega

end WireRun

namespace Run

/-- The unique wire spelling of a bounded closed run. -/
def toWire {ceiling : ℕ} (run : Run ceiling) : WireRun where
  start := run.val.lo
  len := run.val.hi + 1 - run.val.lo

theorem toWire_valid {ceiling : ℕ} (run : Run ceiling) :
    run.toWire.Valid ceiling := by
  have h := run.property
  simp only [ClosedRun.Valid] at h
  simp only [Run.toWire, WireRun.Valid]
  omega

theorem toClosed_toWire {ceiling : ℕ} (run : Run ceiling) :
    run.toWire.toClosed = run.val := by
  rcases run with ⟨⟨lo, hi⟩, valid⟩
  simp only [ClosedRun.Valid] at valid
  simp only [Run.toWire, WireRun.toClosed]
  congr
  omega

/-- The canonical wire length is the bounded run's cardinality. -/
theorem toWire_len {ceiling : ℕ} (run : Run ceiling) :
    run.toWire.len = run.val.cost := rfl

end Run

theorem WireRun.toWire_toClosed {ceiling : ℕ} {run : WireRun}
    (valid : run.Valid ceiling) :
    Run.toWire (⟨run.toClosed, run.toClosed_valid valid⟩ : Run ceiling) = run := by
  rcases run with ⟨start, len⟩
  simp only [WireRun.Valid] at valid
  simp only [Run.toWire, WireRun.toClosed]
  congr
  omega

/-- A compact row: one bounded prefix and bounded nonempty residual runs. -/
structure Row (ceiling : ℕ) where
  floor : {floor : ℕ // floor ≤ ceiling}
  runs : List (Run ceiling)
deriving DecidableEq, Repr

namespace Row

/-- The relational canonicality not already carried by `Row`'s field types. -/
def Canonical {ceiling : ℕ} (row : Row ceiling) : Prop :=
  (∀ run ∈ row.runs.head?, row.floor.val + 2 ≤ run.val.lo) ∧
    row.runs.IsChain Run.Separated

/-- The proof-only exceptional set. It never expands the compressed prefix. -/
def exceptionDots {ceiling : ℕ} : List (Run ceiling) → Finset ℕ
  | [] => ∅
  | run :: runs => run.val.dots ∪ exceptionDots runs

/-- Admission cost: the number of exceptional dots a decoder materializes. -/
def cost {ceiling : ℕ} : List (Run ceiling) → ℕ
  | [] => 0
  | run :: runs => run.val.cost + cost runs

/-- Row cost is the sum of the stored run costs. -/
theorem cost_eq_sum {ceiling : ℕ} (runs : List (Run ceiling)) :
    cost runs = (runs.map fun run => run.val.cost).sum := by
  induction runs with
  | nil => rfl
  | cons run runs induction =>
      simp only [cost, List.map_cons, List.sum_cons, induction]

/-- Extensional membership without enumerating the compressed prefix. -/
def Contains {ceiling : ℕ} (row : Row ceiling) (dot : ℕ) : Prop :=
  1 ≤ dot ∧
    (dot ≤ row.floor.val ∨ ∃ run ∈ row.runs, run.val.lo ≤ dot ∧ dot ≤ run.val.hi)

/-- A proof-only finite denotation. Do not use it as an executable carrier. -/
def dots {ceiling : ℕ} (row : Row ceiling) : Finset ℕ :=
  Finset.Icc 1 row.floor.val ∪ exceptionDots row.runs

/-- Lower endpoints of the stored residual runs. -/
def runStarts {ceiling : ℕ} (row : Row ceiling) : Finset ℕ :=
  (row.runs.map fun run => run.val.lo).toFinset

theorem mem_exceptionDots {ceiling dot : ℕ} {runs : List (Run ceiling)} :
    dot ∈ exceptionDots runs ↔
      ∃ run ∈ runs, run.val.lo ≤ dot ∧ dot ≤ run.val.hi := by
  induction runs with
  | nil => simp [exceptionDots]
  | cons run runs ih =>
      simp only [exceptionDots, Finset.mem_union, ClosedRun.dots,
        Finset.mem_Icc, ih, List.mem_cons]
      constructor
      · rintro (h | ⟨other, hmem, hdots⟩)
        · exact ⟨run, Or.inl rfl, h⟩
        · exact ⟨other, Or.inr hmem, hdots⟩
      · rintro ⟨other, rfl | hmem, hdots⟩
        · exact Or.inl hdots
        · exact Or.inr ⟨other, hmem, hdots⟩

theorem mem_dots_iff {ceiling dot : ℕ} {row : Row ceiling} :
    dot ∈ row.dots ↔ row.Contains dot := by
  simp only [dots, Finset.mem_union, Finset.mem_Icc, mem_exceptionDots, Contains]
  constructor
  · rintro (hprefix | hexception)
    · exact ⟨hprefix.1, Or.inl hprefix.2⟩
    · obtain ⟨run, hmem, hlo, hhi⟩ := hexception
      exact ⟨le_trans run.property.1 hlo, Or.inr ⟨run, hmem, hlo, hhi⟩⟩
  · rintro ⟨hone, hprefix | hexception⟩
    · exact Or.inl ⟨hone, hprefix⟩
    · exact Or.inr hexception

/-- An adjacent canonical chain separates every earlier run from every later one. -/
theorem pairwise_separated {ceiling : ℕ} {runs : List (Run ceiling)}
    (chain : runs.IsChain Run.Separated) : runs.Pairwise Run.Separated :=
  MinervaExtract.ListChain.pairwise chain

/-- Canonical run starts enumerate the stored residual runs exactly. -/
theorem card_runStarts {ceiling : ℕ} {row : Row ceiling}
    (canonical : row.Canonical) :
    row.runStarts.card = row.runs.length := by
  have startsOrdered :
      (row.runs.map fun run => run.val.lo).Pairwise (· < ·) :=
    (pairwise_separated canonical.2).map _ fun left _ separated => by
      have leftOrdered := left.property.2.1
      unfold Run.Separated at separated
      omega
  rw [runStarts, List.toFinset_card_of_nodup
    (startsOrdered.imp fun ordered => Nat.ne_of_lt ordered), List.length_map]

private theorem head_disjoint_exceptionTail {ceiling : ℕ}
    {run : Run ceiling} {runs : List (Run ceiling)}
    (chain : (run :: runs).IsChain Run.Separated) :
    Disjoint run.val.dots (exceptionDots runs) := by
  rw [Finset.disjoint_left]
  intro dot hhead htail
  rw [mem_exceptionDots] at htail
  obtain ⟨other, hmem, hlo, _⟩ := htail
  have hsep := MinervaExtract.ListChain.relCons chain hmem
  rw [ClosedRun.dots, Finset.mem_Icc] at hhead
  unfold Run.Separated at hsep
  omega

/-- Canonical separation makes exceptional cardinality exactly additive. -/
theorem card_exceptionDots_eq_cost {ceiling : ℕ} {runs : List (Run ceiling)}
    (chain : runs.IsChain Run.Separated) :
    (exceptionDots runs).card = cost runs := by
  induction runs with
  | nil => simp [exceptionDots, cost]
  | cons run runs ih =>
      rw [exceptionDots, cost,
        Finset.card_union_of_disjoint (head_disjoint_exceptionTail chain),
        Run.card_dots, ih (MinervaExtract.ListChain.tail chain)]

/-- Every residual run begins beyond the prefix's mandatory gap. -/
theorem run_lo_above_floor {ceiling : ℕ} {row : Row ceiling}
    {run : Run ceiling} (canonical : row.Canonical) (member : run ∈ row.runs) :
    row.floor.val + 2 ≤ run.val.lo := by
  cases hruns : row.runs with
  | nil => simp [hruns] at member
  | cons first rest =>
      have hhead : row.floor.val + 2 ≤ first.val.lo :=
        canonical.1 first (by simp [hruns])
      have hchain : (first :: rest).IsChain Run.Separated := by
        simpa [hruns] using canonical.2
      rw [hruns] at member
      cases member with
      | head => exact hhead
      | tail _ hrest =>
          have hsep := MinervaExtract.ListChain.relCons hchain hrest
          have hfirstValid := first.property.2.1
          unfold Run.Separated at hsep
          omega

private theorem run_start_pred_not_mem_dots {ceiling : ℕ}
    {row : Row ceiling} {run : Run ceiling}
    (canonical : row.Canonical) (runMember : run ∈ row.runs) :
    run.val.lo - 1 ∉ row.dots := by
  intro predecessorMember
  rw [mem_dots_iff] at predecessorMember
  rcases predecessorMember.2 with prefixMember |
      ⟨other, otherMember, otherLo, otherHi⟩
  · have aboveFloor := run_lo_above_floor canonical runMember
    omega
  · obtain ⟨runIndex, runAt⟩ := List.mem_iff_get.mp runMember
    obtain ⟨otherIndex, otherAt⟩ := List.mem_iff_get.mp otherMember
    rcases lt_trichotomy runIndex otherIndex with before | same | after
    · have separated := (pairwise_separated canonical.2).rel_get_of_lt before
      have runOrdered := run.property.2.1
      rw [runAt, otherAt] at separated
      unfold Run.Separated at separated
      omega
    · subst otherIndex
      rw [runAt] at otherAt
      subst other
      have runPositive := run.property.1
      omega
    · have separated := (pairwise_separated canonical.2).rel_get_of_lt after
      have runPositive := run.property.1
      rw [otherAt, runAt] at separated
      unfold Run.Separated at separated
      omega

/-- Stored run starts are exactly the exceptional component boundaries. -/
theorem mem_runStarts_iff {ceiling start : ℕ} {row : Row ceiling}
    (canonical : row.Canonical) :
    start ∈ row.runStarts ↔
      start ∈ row.dots ∧ row.floor.val + 1 < start ∧
        start - 1 ∉ row.dots := by
  simp only [runStarts, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨run, runMember, rfl⟩
    refine ⟨?_, ?_, run_start_pred_not_mem_dots canonical runMember⟩
    · rw [mem_dots_iff]
      exact ⟨run.property.1,
        Or.inr ⟨run, runMember, Nat.le_refl _, run.property.2.1⟩⟩
    · exact run_lo_above_floor canonical runMember
  · rintro ⟨startMember, aboveFloor, predecessorAbsent⟩
    rw [mem_dots_iff] at startMember
    rcases startMember.2 with prefixMember |
        ⟨run, runMember, runLo, runHi⟩
    · omega
    · refine ⟨run, runMember, ?_⟩
      apply Nat.le_antisymm runLo
      by_contra notLe
      apply predecessorAbsent
      rw [mem_dots_iff]
      exact ⟨by omega, Or.inr ⟨run, runMember, by omega, by omega⟩⟩

private theorem prefix_disjoint_exceptions {ceiling : ℕ} {row : Row ceiling}
    (canonical : row.Canonical) :
    Disjoint (Finset.Icc 1 row.floor.val) (exceptionDots row.runs) := by
  rw [Finset.disjoint_left]
  intro dot hprefix hexception
  rw [mem_exceptionDots] at hexception
  obtain ⟨run, hmem, hlo, _⟩ := hexception
  have hfirst := run_lo_above_floor canonical hmem
  rw [Finset.mem_Icc] at hprefix
  omega

/-- Every denoted dot respects the row's structural ceiling. -/
theorem dots_subset_ceiling {ceiling dot : ℕ} {row : Row ceiling}
    (member : dot ∈ row.dots) : dot ≤ ceiling := by
  rw [mem_dots_iff] at member
  rcases member.2 with hprefix | ⟨run, _, _, hhi⟩
  · exact hprefix.trans row.floor.property
  · exact hhi.trans run.property.2.2

/-- Canonical rows leave `floor + 1` absent. -/
theorem floor_succ_not_mem_dots {ceiling : ℕ} {row : Row ceiling}
    (canonical : row.Canonical) : row.floor.val + 1 ∉ row.dots := by
  intro member
  rw [mem_dots_iff] at member
  rcases member.2 with hprefix | ⟨run, hrun, hlo, _⟩
  · omega
  · have habove := run_lo_above_floor canonical hrun
    omega

/-- The proof-only denotation has the compressed prefix plus the exact cost. -/
theorem card_dots {ceiling : ℕ} {row : Row ceiling}
    (canonical : row.Canonical) :
    row.dots.card = row.floor.val + cost row.runs := by
  rw [dots, Finset.card_union_of_disjoint (prefix_disjoint_exceptions canonical),
    Nat.card_Icc, card_exceptionDots_eq_cost canonical.2]
  omega

end Row
end MinervaExtract.CanonicalRows

/-! Axiom guards pin the Mathlib finite-set footprint. -/

/-- info: 'MinervaExtract.CanonicalRows.Run.toWire_len' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaExtract.CanonicalRows.Run.toWire_len

/-- info: 'MinervaExtract.CanonicalRows.Row.cost_eq_sum' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaExtract.CanonicalRows.Row.cost_eq_sum

/-- info: 'MinervaExtract.CanonicalRows.Run.card_dots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaExtract.CanonicalRows.Run.card_dots

/-- info: 'MinervaExtract.CanonicalRows.Row.mem_exceptionDots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaExtract.CanonicalRows.Row.mem_exceptionDots

/-- info: 'MinervaExtract.CanonicalRows.WireRun.toClosed_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaExtract.CanonicalRows.WireRun.toClosed_valid

/-- info: 'MinervaExtract.CanonicalRows.WireRun.toClosed_cost' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaExtract.CanonicalRows.WireRun.toClosed_cost

/-- info: 'MinervaExtract.CanonicalRows.Run.toWire_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaExtract.CanonicalRows.Run.toWire_valid

/-- info: 'MinervaExtract.CanonicalRows.Run.toClosed_toWire' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaExtract.CanonicalRows.Run.toClosed_toWire

/-- info: 'MinervaExtract.CanonicalRows.WireRun.toWire_toClosed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaExtract.CanonicalRows.WireRun.toWire_toClosed

/-- info: 'MinervaExtract.CanonicalRows.Row.mem_dots_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaExtract.CanonicalRows.Row.mem_dots_iff

/-- info: 'MinervaExtract.CanonicalRows.Row.card_runStarts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaExtract.CanonicalRows.Row.card_runStarts

/-- info: 'MinervaExtract.CanonicalRows.Row.mem_runStarts_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaExtract.CanonicalRows.Row.mem_runStarts_iff

/-- info: 'MinervaExtract.CanonicalRows.Row.pairwise_separated' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaExtract.CanonicalRows.Row.pairwise_separated

/-- info: 'MinervaExtract.CanonicalRows.Row.card_exceptionDots_eq_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaExtract.CanonicalRows.Row.card_exceptionDots_eq_cost

/-- info: 'MinervaExtract.CanonicalRows.Row.run_lo_above_floor' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaExtract.CanonicalRows.Row.run_lo_above_floor

/-- info: 'MinervaExtract.CanonicalRows.Row.dots_subset_ceiling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaExtract.CanonicalRows.Row.dots_subset_ceiling

/-- info: 'MinervaExtract.CanonicalRows.Row.floor_succ_not_mem_dots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaExtract.CanonicalRows.Row.floor_succ_not_mem_dots

/-- info: 'MinervaExtract.CanonicalRows.Row.card_dots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaExtract.CanonicalRows.Row.card_dots
