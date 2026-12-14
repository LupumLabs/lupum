import Minerva.Experiments.AdditiveCapCertificates
import Mathlib.Data.Fin.VecNotation

/-!
# Additive cap certificate controls

The 27-cell cyclic table and the 125-cell height table use the report's
labels, profiles, and trades. All checks here reduce on the written data.
-/

namespace Minerva.Experiments.AdditiveCapCertificates.Examples

variable {nx ny nz : Nat}

private def unitEntries (cells : List (Cell nx ny nz)) : List (TradeEntry nx ny nz) :=
  cells.map fun p => ⟨p, 1⟩

private def cyclicAdmissions : List (Cell 3 3 3) :=
  [(0, 1, 2), (1, 2, 0), (2, 0, 1)]

/-- The fourteen admissions on the 27-cell grid are specified separately from the caps. -/
def table27 : Table 3 3 3 := fun p =>
  decide (p.1.val + p.2.1.val + p.2.2.val < 3) || p == (1, 1, 1) || cyclicAdmissions.contains p

def caps27 : List (Cap 3 3 3) :=
  [⟨![0, 4, 5], ![0, 3, 5], ![0, 2, 7], 10⟩,
   ⟨![0, 2, 6], ![0, 4, 7], ![0, 3, 5], 9⟩]

def trade27 : Trade 3 3 3 :=
  ⟨unitEntries cyclicAdmissions, unitEntries [(0, 2, 1), (1, 0, 2), (2, 1, 0)]⟩

theorem caps27_checked : checkCover table27 caps27 = true := by decide

theorem trade27_checked : trade27.check table27 = true := by decide

/-- The 27-cell table has an exact two-cap cover and every exact cover has at least two caps. -/
theorem table27_exact_two :
    (∃ caps : List (Cap 3 3 3), caps.length = 2 ∧ Realizes table27 caps) ∧
    ∀ caps : List (Cap 3 3 3), Realizes table27 caps → 2 ≤ caps.length :=
  ⟨⟨caps27, rfl, (checkCover_iff table27 caps27).mp caps27_checked⟩,
    fun _ cover => ((Trade.check_iff trade27 table27).mp trade27_checked).two_le_cover_length cover⟩

/-- Declaring an originally refused cell admitted invalidates the same upper certificate. -/
theorem extra_admission_rejected :
    checkCover (fun p => table27 p || p == (0, 2, 1)) caps27 = false := by decide

/-- Declaring an originally admitted cell refused also invalidates the upper certificate. -/
theorem missing_admission_rejected :
    checkCover (fun p => table27 p && p != (0, 1, 2)) caps27 = false := by decide

theorem trade_wrong_label_rejected :
    trade27.check (fun p => table27 p || p == (0, 2, 1)) = false := by decide

/-- Changing the last coordinate keeps the total and labels and breaks the z marginal. -/
theorem trade_wrong_marginal_rejected :
    ({ trade27 with refused := unitEntries [(0, 2, 2), (1, 0, 2), (2, 1, 0)] }).check table27 =
      false := by decide

/-- This cap accepts the whole grid and its first profile violates monotonicity. -/
theorem decreasing_profile_rejected :
    checkCover (nx := 2) (ny := 1) (nz := 1) (fun _ => true)
      [⟨![1, 0], ![0], ![0], 1⟩] = false := by decide

theorem empty_cover_checked_on_full_table :
    checkCover (nx := 1) (ny := 1) (nz := 1) (fun _ => true) [] = true := by decide

theorem negative_threshold_checked_on_empty_table :
    checkCover (nx := 1) (ny := 1) (nz := 1) (fun _ => false)
      [⟨![0], ![0], ![0], -1⟩] = true := by decide

private def heights125 : Fin 5 → Fin 5 → Nat :=
  ![![5, 5, 5, 4, 4],
    ![5, 5, 5, 3, 3],
    ![3, 3, 1, 1, 0],
    ![2, 1, 1, 1, 0],
    ![2, 1, 0, 0, 0]]

def table125 : Table 5 5 5 := fun p =>
  decide (p.2.2.val < heights125 p.1 p.2.1)

def caps125 : List (Cap 5 5 5) :=
  [⟨![0, 4, 14, 16, 16], ![0, 1, 3, 8, 11], ![0, 8, 9, 13, 17], 24⟩,
   ⟨![0, 0, 0, 0, 1], ![0, 0, 1, 1, 1], ![0, 0, 0, 0, 0], 1⟩]

def trade125 : Trade 5 5 5 where
  admitted := ⟨(3, 3, 0), 2⟩ :: unitEntries [(0, 4, 3), (1, 2, 4), (2, 1, 2), (4, 0, 1)]
  refused := unitEntries [(0, 3, 4), (1, 3, 3), (2, 4, 0), (3, 0, 2), (3, 1, 1), (4, 2, 0)]

theorem caps125_checked : checkCover table125 caps125 = true := by decide

/-- Five written admitted entries cancel six refused entries because one count is two. -/
theorem trade125_checked : trade125.check table125 = true := by decide

theorem table125_exact_two :
    (∃ caps : List (Cap 5 5 5), caps.length = 2 ∧ Realizes table125 caps) ∧
    ∀ caps : List (Cap 5 5 5), Realizes table125 caps → 2 ≤ caps.length :=
  ⟨⟨caps125, rfl, (checkCover_iff table125 caps125).mp caps125_checked⟩,
    fun _ cover => ((Trade.check_iff trade125 table125).mp trade125_checked).two_le_cover_length cover⟩

/-- Splitting a count of two preserves the histograms and violates distinctness. -/
theorem duplicate_entries_rejected :
    ({ trade125 with admitted := ⟨(3, 3, 0), 1⟩ :: ⟨(3, 3, 0), 1⟩ :: trade125.admitted.tail }).check
      table125 = false := by decide

/-- A distinct admitted cell with count zero leaves the histograms unchanged. -/
theorem zero_count_rejected :
    ({ trade125 with admitted := ⟨(0, 0, 0), 0⟩ :: trade125.admitted }).check table125 =
      false := by decide

/--
info: 'Minerva.Experiments.AdditiveCapCertificates.Examples.caps27_checked' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms caps27_checked

/--
info: 'Minerva.Experiments.AdditiveCapCertificates.Examples.trade27_checked' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms trade27_checked

/--
info: 'Minerva.Experiments.AdditiveCapCertificates.Examples.table27_exact_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms table27_exact_two

/--
info: 'Minerva.Experiments.AdditiveCapCertificates.Examples.extra_admission_rejected' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms extra_admission_rejected

/--
info: 'Minerva.Experiments.AdditiveCapCertificates.Examples.missing_admission_rejected' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms missing_admission_rejected

/--
info: 'Minerva.Experiments.AdditiveCapCertificates.Examples.trade_wrong_label_rejected' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms trade_wrong_label_rejected

/--
info: 'Minerva.Experiments.AdditiveCapCertificates.Examples.trade_wrong_marginal_rejected' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms trade_wrong_marginal_rejected

/--
info: 'Minerva.Experiments.AdditiveCapCertificates.Examples.decreasing_profile_rejected' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms decreasing_profile_rejected

/--
info: 'Minerva.Experiments.AdditiveCapCertificates.Examples.empty_cover_checked_on_full_table' does not depend on any axioms
-/
#guard_msgs in
#print axioms empty_cover_checked_on_full_table

/--
info: 'Minerva.Experiments.AdditiveCapCertificates.Examples.negative_threshold_checked_on_empty_table' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms negative_threshold_checked_on_empty_table

/--
info: 'Minerva.Experiments.AdditiveCapCertificates.Examples.caps125_checked' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms caps125_checked

/--
info: 'Minerva.Experiments.AdditiveCapCertificates.Examples.trade125_checked' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms trade125_checked

/--
info: 'Minerva.Experiments.AdditiveCapCertificates.Examples.table125_exact_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms table125_exact_two

/--
info: 'Minerva.Experiments.AdditiveCapCertificates.Examples.duplicate_entries_rejected' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms duplicate_entries_rejected

/--
info: 'Minerva.Experiments.AdditiveCapCertificates.Examples.zero_count_rejected' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms zero_count_rejected


end Minerva.Experiments.AdditiveCapCertificates.Examples
