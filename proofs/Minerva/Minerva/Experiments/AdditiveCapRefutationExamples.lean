import Minerva.Experiments.AdditiveCapRefutations
import Mathlib.Data.Fin.VecNotation

/-!
# Exact trade-refutation controls

The side-seven and side-five inputs use the boundary coordinates.
Their complete admission tables are defined independently of the cap witnesses.
-/

namespace Minerva.Experiments.AdditiveCapCertificates.Examples

variable {nx ny nz : Nat}

private def avoids (boundary : List (Cell nx ny nz)) : Table nx ny nz := fun p =>
  !boundary.any fun q => decide (q.1 ≤ p.1 ∧ q.2.1 ≤ p.2.1 ∧ q.2.2 ≤ p.2.2)

private def unitTrade (admitted refused : List (Cell nx ny nz)) : Trade nx ny nz :=
  ⟨admitted.map (fun p => ⟨p, 1⟩), refused.map (fun p => ⟨p, 1⟩)⟩

def boundary343 : Fin 7 → Cell 7 7 7 :=
  ![(0, 3, 5), (1, 1, 6), (2, 2, 4), (3, 6, 1), (4, 4, 2), (5, 5, 0), (6, 0, 3)]

def table343 : Table 7 7 7 := avoids ((List.finRange 7).map boundary343)

def caps343 : List (Cap 7 7 7) :=
  [⟨![0, 1, 1, 3, 4, 4, 4], ![0, 4, 4, 9, 10, 10, 12], ![0, 2, 3, 3, 3, 8, 12], 16⟩,
   ⟨![0, 0, 2, 2, 2, 3, 3], ![0, 0, 2, 2, 2, 3, 3], ![0, 0, 0, 0, 2, 2, 2], 5⟩,
   ⟨![0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 1, 1, 1], 1⟩]

private def leftTrade343 : Trade 7 7 7 :=
  unitTrade [(0, 2, 6), (1, 3, 4), (2, 1, 5)] [boundary343 0, boundary343 1, boundary343 2]

private def rightTrade343 : Trade 7 7 7 :=
  unitTrade [(3, 5, 2), (4, 6, 0), (5, 4, 1)] [boundary343 3, boundary343 4, boundary343 5]

private def crossTrade343 (left right : Fin 7) : Trade 7 7 7 :=
  let a := boundary343 left
  let c := boundary343 right
  let anchor := boundary343 6
  unitTrade [(a.1, c.2.1, anchor.2.2), (c.1, anchor.2.1, a.2.2), (anchor.1, a.2.1, c.2.2)]
    [a, c, anchor]

/-- The two internal supports followed by the nine cross supports in lexicographic order. -/
def trades343 : Fin 11 → Trade 7 7 7 :=
  ![leftTrade343, rightTrade343,
    crossTrade343 0 3, crossTrade343 0 4, crossTrade343 0 5,
    crossTrade343 1 3, crossTrade343 1 4, crossTrade343 1 5,
    crossTrade343 2 3, crossTrade343 2 4, crossTrade343 2 5]

private def scanRight343 (left : Fin 7) : Refutation 7 7 7 :=
  .split (boundary343 3) (.close (crossTrade343 left 3) false)
    (.split (boundary343 4) (.close (crossTrade343 left 4) false)
      (.split (boundary343 5) (.close (crossTrade343 left 5) false) (.close rightTrade343 true)))

/-- Scan each triple until its first false vertex. The anchor has color false. -/
def refutation343 : Refutation 7 7 7 :=
  .split (boundary343 0) (scanRight343 0)
    (.split (boundary343 1) (scanRight343 1)
      (.split (boundary343 2) (scanRight343 2) (.close leftTrade343 true)))

theorem caps343_checked : checkCover table343 caps343 = true := by decide

theorem trades343_checked : ∀ i, (trades343 i).check table343 = true := by decide

theorem refutation343_checked : refutation343.checkAnchored table343 (boundary343 6) = true :=
  by decide

/-- A balanced cross trade cannot close a branch with only the anchor assigned. -/
theorem unassigned_leaf343_rejected :
    (Refutation.close (crossTrade343 0 3) false).checkAnchored table343 (boundary343 6) = false :=
  by decide

/-- The side-seven table has a three-cap cover, and every exact cover uses at least three. -/
theorem table343_exact_three :
    (∃ caps : List (Cap 7 7 7), caps.length = 3 ∧ Realizes table343 caps) ∧
      ∀ caps : List (Cap 7 7 7), Realizes table343 caps → 3 ≤ caps.length :=
  ⟨⟨caps343, rfl, (checkCover_iff table343 caps343).mp caps343_checked⟩,
    fun _ cover => refutation343.three_le_cover_length_of_checkAnchored refutation343_checked cover⟩

/-- An explicit coloring after the named support is removed. -/
def omissionColor343 (omitted : Fin 11) (p : Cell 7 7 7) : Bool :=
  if omitted = 0 then !([boundary343 3, boundary343 6].contains p)
  else if omitted = 1 then !([boundary343 0, boundary343 6].contains p)
  else !((trades343 omitted).refused.any fun entry => entry.cell == p)

private def usesBothColors343 (color : Cell 7 7 7 → Bool) (trade : Trade 7 7 7) : Bool :=
  (trade.refused.any fun entry => !(color entry.cell)) &&
    (trade.refused.any fun entry => color entry.cell)

private theorem usesBothColors343_iff (color : Cell 7 7 7 → Bool) (trade : Trade 7 7 7) :
    usesBothColors343 color trade = true ↔
      (∃ entry ∈ trade.refused, color entry.cell = false) ∧
        (∃ entry ∈ trade.refused, color entry.cell = true) := by
  simp [usesBothColors343, List.any_eq_true]

private theorem omissionColors343_checked :
    ∀ omitted : Fin 11, omissionColor343 omitted (boundary343 6) = false ∧
      usesBothColors343 (omissionColor343 omitted) (trades343 omitted) = false ∧
      ∀ retained : Fin 11, retained ≠ omitted →
        usesBothColors343 (omissionColor343 omitted) (trades343 retained) = true := by decide

/-- For every omitted support, its given coloring respects the anchor and splits each retained support. -/
theorem every_single_omission343_colored (omitted : Fin 11) :
    omissionColor343 omitted (boundary343 6) = false ∧
      ∀ retained : Fin 11, retained ≠ omitted →
        (∃ entry ∈ (trades343 retained).refused, omissionColor343 omitted entry.cell = false) ∧
          (∃ entry ∈ (trades343 retained).refused, omissionColor343 omitted entry.cell = true) := by
  have h := omissionColors343_checked omitted
  exact ⟨h.1, fun retained different =>
    (usesBothColors343_iff _ _).mp (h.2.2 retained different)⟩

/-- The omitted support is itself monochromatic in the same coloring. -/
theorem omitted_support343_monochromatic (omitted : Fin 11) :
    ¬ ((∃ entry ∈ (trades343 omitted).refused, omissionColor343 omitted entry.cell = false) ∧
      (∃ entry ∈ (trades343 omitted).refused, omissionColor343 omitted entry.cell = true)) := by
  intro both
  have checked := (omissionColors343_checked omitted).2.1
  have color := (usesBothColors343_iff _ _).mpr both
  rw [checked] at color
  contradiction

def boundary125FourSupport : Fin 5 → Cell 5 5 5 :=
  ![(0, 2, 2), (1, 1, 4), (2, 3, 1), (3, 4, 0), (4, 0, 3)]

def table125FourSupport : Table 5 5 5 :=
  avoids ((List.finRange 5).map boundary125FourSupport)

def caps125FourSupport : List (Cap 5 5 5) :=
  [⟨![0, 2, 3, 3, 3], ![0, 2, 6, 7, 7], ![0, 1, 5, 5, 7], 10⟩,
   ⟨![0, 0, 0, 2, 3], ![0, 0, 0, 0, 2], ![0, 0, 0, 1, 1], 3⟩]

def trade125FourSupport : Trade 5 5 5 :=
  unitTrade [(1, 4, 1), (2, 1, 3), (3, 0, 4), (4, 3, 0)]
    ((List.finRange 4).map fun i => boundary125FourSupport i.succ)

theorem trade125FourSupport_checked : trade125FourSupport.check table125FourSupport = true :=
  by decide

theorem caps125FourSupport_checked : checkCover table125FourSupport caps125FourSupport = true :=
  by decide

theorem table125FourSupport_exact_two :
    (∃ caps : List (Cap 5 5 5), caps.length = 2 ∧ Realizes table125FourSupport caps) ∧
      ∀ caps : List (Cap 5 5 5), Realizes table125FourSupport caps → 2 ≤ caps.length :=
  ⟨⟨caps125FourSupport, rfl, (checkCover_iff table125FourSupport _).mp caps125FourSupport_checked⟩,
    fun _ cover =>
      ((Trade.check_iff _ _).mp trade125FourSupport_checked).two_le_cover_length cover⟩

/-- Each cap rejects all boundary entries except possibly the specified trade member. -/
private def maximalCap125 (missing : Fin 4) : Cap 5 5 5 :=
  ![⟨![0, 0, 3, 4, 5], ![0, 0, 6, 9, 11], ![0, 3, 9, 10, 10], 14⟩,
    ⟨![0, 1, 1, 2, 5], ![0, 2, 8, 8, 12], ![0, 0, 6, 9, 11], 13⟩,
    ⟨![0, 1, 2, 2, 5], ![0, 2, 8, 12, 12], ![0, 4, 10, 13, 15], 17⟩,
    ⟨![0, 1, 3, 4, 4], ![0, 4, 9, 11, 12], ![0, 2, 7, 7, 11], 15⟩] missing

private theorem maximalCaps125_checked :
    ∀ missing : Fin 4, (maximalCap125 missing).checkMonotone = true ∧
      (∀ x y z : Fin 5, table125FourSupport (x, y, z) = true →
        (maximalCap125 missing).load (x, y, z) ≤ (maximalCap125 missing).threshold) ∧
      ∀ i : Fin 5, i ≠ missing.succ →
        (maximalCap125 missing).threshold < (maximalCap125 missing).load (boundary125FourSupport i) :=
  by decide

/-- Feasibility requires accepting the common table and rejecting the assigned refusals. -/
def assignedFeasible125 (assigned : Fin 5 → Bool) : Prop :=
  ∃ cap : Cap 5 5 5, cap.ProfilesMonotone ∧
    (∀ p, table125FourSupport p = true → cap.Accepts p) ∧
    ∀ i : Fin 5, assigned i = true → cap.Rejects (boundary125FourSupport i)

/-- The only inclusion-minimal infeasible class consists of boundary indices 1, 2, 3, and 4. -/
theorem assigned_feasible125_iff (assigned : Fin 5 → Bool) :
    assignedFeasible125 assigned ↔ ∃ missing : Fin 4, assigned missing.succ = false := by
  constructor
  · intro ⟨cap, _, accepts, rejects⟩
    by_contra missing
    have valid := (Trade.check_iff _ _).mp trade125FourSupport_checked
    apply valid.excludes_cap accepts
    intro entry member
    change entry ∈ ((List.finRange 4).map fun i => ⟨boundary125FourSupport i.succ, 1⟩) at member
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp member
    exact rejects i.succ (Bool.eq_true_of_not_eq_false fun absent => missing ⟨i, absent⟩)
  · rintro ⟨missing, absent⟩
    have h := maximalCaps125_checked missing
    refine ⟨maximalCap125 missing, (Cap.checkMonotone_iff _).mp h.1,
      fun p => h.2.1 p.1 p.2.1 p.2.2, ?_⟩
    intro i included
    apply h.2.2 i
    rintro rfl
    simp [absent] at included

private theorem tripleMisses125 :
    ∀ a b c : Fin 5, ∃ missing : Fin 4, [a, b, c].contains missing.succ = false := by decide

theorem all_triples125_feasible (a b c : Fin 5) :
    assignedFeasible125 (fun i => [a, b, c].contains i) :=
  (assigned_feasible125_iff _).mpr (tripleMisses125 a b c)

/--
info: 'Minerva.Experiments.AdditiveCapCertificates.Examples.caps343_checked' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms caps343_checked

/--
info: 'Minerva.Experiments.AdditiveCapCertificates.Examples.trades343_checked' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms trades343_checked

/--
info: 'Minerva.Experiments.AdditiveCapCertificates.Examples.refutation343_checked' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms refutation343_checked

/--
info: 'Minerva.Experiments.AdditiveCapCertificates.Examples.unassigned_leaf343_rejected' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms unassigned_leaf343_rejected

/--
info: 'Minerva.Experiments.AdditiveCapCertificates.Examples.table343_exact_three' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms table343_exact_three

/--
info: 'Minerva.Experiments.AdditiveCapCertificates.Examples.every_single_omission343_colored' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms every_single_omission343_colored

/--
info: 'Minerva.Experiments.AdditiveCapCertificates.Examples.omitted_support343_monochromatic' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms omitted_support343_monochromatic

/--
info: 'Minerva.Experiments.AdditiveCapCertificates.Examples.trade125FourSupport_checked' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms trade125FourSupport_checked

/--
info: 'Minerva.Experiments.AdditiveCapCertificates.Examples.caps125FourSupport_checked' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms caps125FourSupport_checked

/--
info: 'Minerva.Experiments.AdditiveCapCertificates.Examples.table125FourSupport_exact_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms table125FourSupport_exact_two

/--
info: 'Minerva.Experiments.AdditiveCapCertificates.Examples.assigned_feasible125_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms assigned_feasible125_iff

/--
info: 'Minerva.Experiments.AdditiveCapCertificates.Examples.all_triples125_feasible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms all_triples125_feasible

end Minerva.Experiments.AdditiveCapCertificates.Examples
