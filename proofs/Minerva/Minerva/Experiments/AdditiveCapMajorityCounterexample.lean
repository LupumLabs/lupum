import Minerva.Experiments.AdditiveCapCertificates
import Mathlib.Data.Fin.VecNotation

/-!
# A side-nine majority cycle rejected by one additive cap

The complete table is specified by the upward closure of the nine rank triples
in the `evidence/majority_counterexample.json`. A single monotone cap
accepts all admissions and strictly rejects the three vertices of a directed
majority cycle. A competing boundary vertex blocks the proposed recombination.
-/

namespace Minerva.Experiments.AdditiveCapCertificates.MajorityCounterexample

abbrev Cell9 := Cell 9 9 9

def boundary : List Cell9 :=
  [(0, 6, 6), (3, 3, 7), (6, 0, 8),
   (1, 7, 3), (4, 4, 4), (7, 1, 5),
   (2, 8, 0), (5, 5, 1), (8, 2, 2)]

def table : Table 9 9 9 := fun p => !(boundary.any fun b => decide (b ≤ p))

private theorem table_eq_false_iff (p : Cell9) :
    table p = false ↔ ∃ b ∈ boundary, b ≤ p := by
  simp [table, List.any_eq_true]

private theorem boundary_antichain_checked :
    boundary.all (fun b => boundary.all (fun c => b == c || !decide (c ≤ b))) = true := by
  decide

/-- Every listed vertex is refused, and all cells strictly below it are admitted. -/
theorem boundary_minimal {b : Cell9} (vertex : b ∈ boundary) :
    table b = false ∧ ∀ p, p ≤ b → p ≠ b → table p = true := by
  refine ⟨(table_eq_false_iff b).mpr ⟨b, vertex, le_rfl⟩, ?_⟩
  intro p below distinct
  cases label : table p with
  | true => rfl
  | false =>
    obtain ⟨c, member, dominates⟩ := (table_eq_false_iff p).mp label
    have atVertex := List.all_eq_true.mp boundary_antichain_checked b vertex
    have checked := List.all_eq_true.mp atVertex c member
    have equal : b = c := by simpa [le_trans dominates below] using checked
    subst c
    exact (distinct (le_antisymm below dominates)).elim

def cells : List Cell9 :=
  (List.finRange 9).flatMap fun x =>
    (List.finRange 9).flatMap fun y =>
      (List.finRange 9).map fun z => (x, y, z)

private theorem mem_cells (p : Cell9) : p ∈ cells := by
  rcases p with ⟨x, y, z⟩
  simp [cells]

set_option maxRecDepth 4096 in
theorem admission_count : (cells.filter table).length = 438 := by decide

def u : Cell9 := (6, 0, 8)
def v : Cell9 := (7, 1, 5)
def w : Cell9 := (0, 6, 6)

/-- The number of the three rank orders on which `p` precedes `q`. -/
def precedenceCount (p q : Cell9) : Nat :=
  [decide (p.1 < q.1), decide (p.2.1 < q.2.1), decide (p.2.2 < q.2.2)].count true

theorem selected_majority_cycle :
    precedenceCount u v = 2 ∧ precedenceCount v w = 2 ∧ precedenceCount w u = 2 := by
  decide

def cap : Cap 9 9 9 :=
  ⟨![0, 0, 0, 0, 0, 0, 3, 5, 5], ![0, 2, 2, 2, 2, 2, 6, 6, 6],
    ![0, 4, 4, 4, 4, 5, 6, 6, 9], 11⟩

theorem cap_monotone : cap.ProfilesMonotone :=
  (Cap.checkMonotone_iff cap).mp (by decide)

set_option maxRecDepth 4096 in
private theorem all_admissions_checked :
    cells.all (fun p => !table p || decide (cap.load p ≤ cap.threshold)) = true := by
  decide

theorem cap_accepts_admissions (p : Cell9) (admitted : table p = true) : cap.Accepts p := by
  have checked := (List.all_eq_true.mp all_admissions_checked) p (mem_cells p)
  simpa [admitted, Cap.Accepts] using checked

theorem cap_rejects_selected :
    ∀ p ∈ [u, v, w], p ∈ boundary ∧ table p = false ∧ cap.load p = 12 ∧ cap.Rejects p := by
  intro p selected
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at selected
  unfold Cap.Rejects
  rcases selected with rfl | rfl | rfl <;> decide

def recombined : Cell9 := (u.1, w.2.1, v.2.2)

theorem recombination_refused :
    (4, 4, 4) ∈ boundary ∧ ((4, 4, 4) : Cell9) ≤ recombined ∧ table recombined = false := by
  have competitor : (4, 4, 4) ∈ boundary := by decide
  have below : ((4, 4, 4) : Cell9) ≤ recombined := by decide
  exact ⟨competitor, below, (table_eq_false_iff recombined).mpr ⟨_, competitor, below⟩⟩

/--
info: 'Minerva.Experiments.AdditiveCapCertificates.MajorityCounterexample.admission_count' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms admission_count

/--
info: 'Minerva.Experiments.AdditiveCapCertificates.MajorityCounterexample.boundary_minimal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms boundary_minimal

/--
info: 'Minerva.Experiments.AdditiveCapCertificates.MajorityCounterexample.selected_majority_cycle' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms selected_majority_cycle

/--
info: 'Minerva.Experiments.AdditiveCapCertificates.MajorityCounterexample.cap_monotone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cap_monotone

/--
info: 'Minerva.Experiments.AdditiveCapCertificates.MajorityCounterexample.cap_accepts_admissions' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms cap_accepts_admissions

/--
info: 'Minerva.Experiments.AdditiveCapCertificates.MajorityCounterexample.cap_rejects_selected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cap_rejects_selected

/--
info: 'Minerva.Experiments.AdditiveCapCertificates.MajorityCounterexample.recombination_refused' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms recombination_refused

end Minerva.Experiments.AdditiveCapCertificates.MajorityCounterexample
