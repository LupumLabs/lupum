import MinervaOrder.FiniteSupport
import Span.Rows

/-!
Grades and relational transport over canonical compact rows.

The realizable carrier is the image of canonical rows. This avoids treating
necessary arithmetic inequalities as a complete characterization of row
shape. Classifiers may use the ambient componentwise order, while source
claims can require a `ValidGrade` witness.

`SupportGrade` connects canonical rows to the shared finite-support
observations from `MinervaOrder`.
-/
namespace MinervaExtract

universe u v w x

/-! ## Relational transport -/

/-- A predicate closed under the grade's majorant order. -/
def DownClosed {Grade : Type u} [LE Grade] (representable : Grade → Prop) : Prop :=
  ∀ {smaller larger}, smaller ≤ larger → representable larger → representable smaller

/-- A classifier bounds every successful output using the complete input grade. -/
def Majorizes {Input : Type u} {Output : Type v} {InputGrade : Type w}
    {OutputGrade : Type x} [LE OutputGrade]
    (operation : Input → Output → Prop) (inputGrade : Input → InputGrade)
    (outputGrade : Output → OutputGrade) (classifier : InputGrade → OutputGrade) : Prop :=
  ∀ input output, operation input output →
    outputGrade output ≤ classifier (inputGrade input)

/-- A successful relational operation transports any admissible classified majorant. -/
theorem transport {Input : Type u} {Output : Type v} {InputGrade : Type w}
    {OutputGrade : Type x} [LE OutputGrade]
    {operation : Input → Output → Prop} {inputGrade : Input → InputGrade}
    {outputGrade : Output → OutputGrade} {classifier : InputGrade → OutputGrade}
    {representable : OutputGrade → Prop} {input : Input} {output : Output}
    (downClosed : DownClosed representable)
    (majorizes : Majorizes operation inputGrade outputGrade classifier)
    (classified : representable (classifier (inputGrade input)))
    (runs : operation input output) :
    representable (outputGrade output) :=
  downClosed (majorizes input output runs) classified

/-- A classifier depends only on a declared projection of the input grade. -/
def FactorsThrough {Grade : Type u} {Projection : Type v} {Bound : Type w}
    (projection : Grade → Projection) (classifier : Grade → Bound) : Prop :=
  ∃ projected : Projection → Bound, classifier = projected ∘ projection

/-- No classifier through `projection` majorizes the operation's observation. -/
def NoMajorantUnderProjection
    {Input : Type u} {Output : Type v} {Grade : Type w} {Projection : Type x}
    {Bound : Type*} [LE Bound]
    (operation : Input → Output → Prop) (inputGrade : Input → Grade)
    (outputGrade : Output → Bound) (projection : Grade → Projection) : Prop :=
  ¬ ∃ classifier : Grade → Bound,
      FactorsThrough projection classifier ∧
        Majorizes operation inputGrade outputGrade classifier

/-! ## Set-level support observations -/

namespace SupportGrade

open MinervaOrder.FiniteSupport

/-- A canonical compact row stores the exact floor of its denotation. -/
theorem floor_rowDots {ceiling : Nat} {row : CanonicalRows.Row ceiling}
    (canonical : row.Canonical) : floor row.dots = row.floor.val := by
  apply le_antisymm
  · by_contra bounded
    have deeper : row.floor.val < floor row.dots := Nat.lt_of_not_ge bounded
    have gapMember : row.floor.val + 1 ∈ row.dots :=
      floor_subset row.dots (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    exact CanonicalRows.Row.floor_succ_not_mem_dots canonical gapMember
  · apply le_floor
    exact Finset.subset_union_left

/-- A canonical compact row stores the exact excess of its denotation. -/
theorem excess_rowDots {ceiling : Nat} {row : CanonicalRows.Row ceiling}
    (canonical : row.Canonical) :
    excess row.dots = CanonicalRows.Row.cost row.runs := by
  rw [excess, floor_rowDots canonical, CanonicalRows.Row.card_dots canonical]
  omega

/-- Canonical residual runs are the semantic exceptional components. -/
theorem exceptionStarts_rowDots {ceiling : Nat}
    {row : CanonicalRows.Row ceiling} (canonical : row.Canonical) :
    exceptionStarts row.dots = row.runStarts := by
  ext start
  rw [CanonicalRows.Row.mem_runStarts_iff canonical]
  rw [mem_exceptionStarts_iff_above_floor, floor_rowDots canonical]
  simp only [Nat.pred_eq_sub_one]

end SupportGrade

/-! ## Row grades -/

/-- Resource observations of one canonical compact row. -/
structure RowGrade where
  floor : Nat
  exceptions : Nat
  runs : Nat
deriving DecidableEq, Repr

namespace RowGrade

/-- Total denoted dots. Redundancy is excluded from the stored grade. -/
def total (grade : RowGrade) : Nat :=
  grade.floor + grade.exceptions

instance : LE RowGrade where
  le left right :=
    left.floor ≤ right.floor ∧
      left.exceptions ≤ right.exceptions ∧
      left.runs ≤ right.runs

instance : PartialOrder RowGrade where
  le_refl grade := ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩
  le_trans left middle right hlm hmr :=
    ⟨Nat.le_trans hlm.1 hmr.1,
      Nat.le_trans hlm.2.1 hmr.2.1,
      Nat.le_trans hlm.2.2 hmr.2.2⟩
  le_antisymm left right hlr hrl := by
    cases left with
    | mk leftFloor leftExceptions leftRuns =>
      cases right with
      | mk rightFloor rightExceptions rightRuns =>
        congr
        · exact Nat.le_antisymm hlr.1 hrl.1
        · exact Nat.le_antisymm hlr.2.1 hrl.2.1
        · exact Nat.le_antisymm hlr.2.2 hrl.2.2

@[simp]
theorem le_iff {left right : RowGrade} :
    left ≤ right ↔
      left.floor ≤ right.floor ∧
        left.exceptions ≤ right.exceptions ∧
        left.runs ≤ right.runs :=
  Iff.rfl

/-- Derived totals respect the componentwise grade order. -/
theorem total_mono {left right : RowGrade} (ordered : left ≤ right) :
    left.total ≤ right.total := by
  exact Nat.add_le_add ordered.1 ordered.2.1

/-- Project one compact row into its resource observations. -/
def ofRow {ceiling : Nat} (row : CanonicalRows.Row ceiling) : RowGrade where
  floor := row.floor.val
  exceptions := CanonicalRows.Row.cost row.runs
  runs := row.runs.length

/-- Realizable grades are exactly projections of canonical rows. -/
def Valid (ceiling : Nat) (grade : RowGrade) : Prop :=
  ∃ row : CanonicalRows.Row ceiling,
    row.Canonical ∧ ofRow row = grade

/-- A realizable row grade carries its canonical-row witness. -/
abbrev ValidGrade (ceiling : Nat) := {grade : RowGrade // grade.Valid ceiling}

/-- Package a canonical row as a realizable grade. -/
def ofCanonicalRow {ceiling : Nat} (row : CanonicalRows.Row ceiling)
    (canonical : row.Canonical) : ValidGrade ceiling :=
  ⟨ofRow row, row, canonical, rfl⟩

@[simp]
theorem ofRow_floor {ceiling : Nat} (row : CanonicalRows.Row ceiling) :
    (ofRow row).floor = row.floor.val := rfl

@[simp]
theorem ofRow_exceptions {ceiling : Nat} (row : CanonicalRows.Row ceiling) :
    (ofRow row).exceptions = CanonicalRows.Row.cost row.runs := rfl

@[simp]
theorem ofRow_runs {ceiling : Nat} (row : CanonicalRows.Row ceiling) :
    (ofRow row).runs = row.runs.length := rfl

/-- Stored run count is the semantic exceptional-component count. -/
theorem ofRow_runs_eq_support {ceiling : Nat}
    {row : CanonicalRows.Row ceiling} (canonical : row.Canonical) :
    (ofRow row).runs =
      (MinervaOrder.FiniteSupport.exceptionStarts row.dots).card := by
  rw [ofRow_runs, ← CanonicalRows.Row.card_runStarts canonical,
    SupportGrade.exceptionStarts_rowDots canonical]

/-- Equal denotations determine the stored run count of canonical rows. -/
theorem ofRow_runs_congr_dots {ceiling : Nat}
    {left right : CanonicalRows.Row ceiling}
    (leftCanonical : left.Canonical) (rightCanonical : right.Canonical)
    (equalDots : left.dots = right.dots) :
    (ofRow left).runs = (ofRow right).runs := by
  rw [ofRow_runs_eq_support leftCanonical,
    ofRow_runs_eq_support rightCanonical, equalDots]

/-- A canonical representative of a union uses no more runs than its inputs. -/
theorem ofRow_runs_union_le {ceiling : Nat}
    {output left right : CanonicalRows.Row ceiling}
    (outputCanonical : output.Canonical)
    (leftCanonical : left.Canonical) (rightCanonical : right.Canonical)
    (outputDots : output.dots = left.dots ∪ right.dots) :
    (ofRow output).runs ≤ (ofRow left).runs + (ofRow right).runs := by
  rw [ofRow_runs_eq_support outputCanonical, outputDots,
    ofRow_runs_eq_support leftCanonical,
    ofRow_runs_eq_support rightCanonical]
  exact MinervaOrder.FiniteSupport.exceptionStarts_union_card_le
    left.dots right.dots

/-- The stored floor is the set-level floor of the row denotation. -/
theorem ofRow_floor_eq_support {ceiling : Nat} {row : CanonicalRows.Row ceiling}
    (canonical : row.Canonical) :
    (ofRow row).floor = MinervaOrder.FiniteSupport.floor row.dots :=
  (SupportGrade.floor_rowDots canonical).symm

/-- The stored exception cost is the set-level excess of the row denotation. -/
theorem ofRow_exceptions_eq_support {ceiling : Nat}
    {row : CanonicalRows.Row ceiling} (canonical : row.Canonical) :
    (ofRow row).exceptions = MinervaOrder.FiniteSupport.excess row.dots :=
  (SupportGrade.excess_rowDots canonical).symm

/-- A canonical row's derived total is its exact denotation cardinality. -/
theorem total_ofRow {ceiling : Nat} {row : CanonicalRows.Row ceiling}
    (canonical : row.Canonical) :
    (ofRow row).total = row.dots.card := by
  rw [total, ofRow, CanonicalRows.Row.card_dots canonical]

end RowGrade
end MinervaExtract

/-! The generic transport core and row projection add no axioms. -/

/-- info: 'MinervaExtract.transport' does not depend on any axioms -/
#guard_msgs in #print axioms MinervaExtract.transport

/-- info: 'MinervaExtract.RowGrade.le_iff' does not depend on any axioms -/
#guard_msgs in #print axioms MinervaExtract.RowGrade.le_iff

/-- info: 'MinervaExtract.RowGrade.total_mono' does not depend on any axioms -/
#guard_msgs in #print axioms MinervaExtract.RowGrade.total_mono

/-- info: 'MinervaExtract.RowGrade.ofRow_floor' does not depend on any axioms -/
#guard_msgs in #print axioms MinervaExtract.RowGrade.ofRow_floor

/-- info: 'MinervaExtract.RowGrade.ofRow_exceptions' does not depend on any axioms -/
#guard_msgs in #print axioms MinervaExtract.RowGrade.ofRow_exceptions

/-- info: 'MinervaExtract.RowGrade.ofRow_runs' does not depend on any axioms -/
#guard_msgs in #print axioms MinervaExtract.RowGrade.ofRow_runs

/-- info: 'MinervaExtract.SupportGrade.floor_rowDots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms MinervaExtract.SupportGrade.floor_rowDots

/-- info: 'MinervaExtract.SupportGrade.excess_rowDots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms MinervaExtract.SupportGrade.excess_rowDots

/-- info: 'MinervaExtract.SupportGrade.exceptionStarts_rowDots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms MinervaExtract.SupportGrade.exceptionStarts_rowDots

/-- info: 'MinervaExtract.RowGrade.ofRow_floor_eq_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms MinervaExtract.RowGrade.ofRow_floor_eq_support

/-- info: 'MinervaExtract.RowGrade.ofRow_exceptions_eq_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms MinervaExtract.RowGrade.ofRow_exceptions_eq_support

/-- info: 'MinervaExtract.RowGrade.ofRow_runs_eq_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms MinervaExtract.RowGrade.ofRow_runs_eq_support

/-- info: 'MinervaExtract.RowGrade.ofRow_runs_congr_dots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms MinervaExtract.RowGrade.ofRow_runs_congr_dots

/-- info: 'MinervaExtract.RowGrade.ofRow_runs_union_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms MinervaExtract.RowGrade.ofRow_runs_union_le

/-- info: 'MinervaExtract.RowGrade.total_ofRow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms MinervaExtract.RowGrade.total_ofRow
