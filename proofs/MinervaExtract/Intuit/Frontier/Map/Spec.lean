import Intuit.Frontier.Cover
import Intuit.Frontier.Negation.Profile

/-! Dense fixed-point maps name representatives without a mutable proof cache. -/

namespace Intuit.Frontier.Map

open Aeneas Aeneas.Std Result intuit

abbrev Table := Slice (Option Std.Usize)

def pending (P : presentation.Presentation) (root source : ℕ) : Bool :=
  Intuit.Frame.access P.reachability.frame root source &&
    !(Intuit.Rows.header P.reachability.rows source).exhausted

theorem pending_iff (P : presentation.Presentation) (root source : Encoding.World P) :
    pending P root.val source.val = true ↔ Encoding.Pending P root source := by
  simp [pending, Encoding.Pending]

def Entry (P : presentation.Presentation) (root : Encoding.World P)
    (mapping : Table) (source : Encoding.World P) : Prop :=
  match mapping.val.getD source.val none with
  | none => ¬Encoding.Pending P root source
  | some representative => ∃ inside : representative.val < P.reachability.frame.worlds.val,
      Encoding.Pending P root source ∧ Encoding.Pending P root ⟨representative.val, inside⟩ ∧
      mapping.val.getD representative.val none = some representative ∧
      Cover.Covers P ⟨representative.val, inside⟩ source

def Admitted (P : presentation.Presentation) (root : Encoding.World P) (mapping : Table) : Prop :=
  mapping.val.length = P.reachability.frame.worlds.val ∧ ∀ source, Entry P root mapping source

def representatives (P : presentation.Presentation) (mapping : Table) : List (Encoding.World P) :=
  (List.finRange P.reachability.frame.worlds.val).filter fun source =>
    decide ((mapping.val.getD source.val none).map UScalar.val = some source.val)

theorem checked {P : presentation.Presentation} {root : Encoding.World P} {mapping : Table}
    (admitted : Admitted P root mapping) : Cover.Checked P root (representatives P mapping) := by
  constructor
  · intro representative member
    have fixed := of_decide_eq_true (List.mem_filter.mp member).2
    change (mapping.val.getD representative.val none).map UScalar.val = some representative.val at fixed
    have entry := admitted.2 representative
    cases selected : mapping.val.getD representative.val none with
    | none => simp only [selected, Option.map_none, reduceCtorEq] at fixed
    | some raw =>
      simp only [Entry, selected] at entry
      exact entry.choose_spec.1
  · intro source eligible
    have entry := admitted.2 source
    cases selected : mapping.val.getD source.val none with
    | none =>
      simp only [Entry, selected] at entry
      exact False.elim (entry eligible)
    | some raw =>
      simp only [Entry, selected] at entry
      obtain ⟨inside, _, _, fixed, subset⟩ := entry
      refine ⟨⟨raw.val, inside⟩, List.mem_filter.mpr ⟨List.mem_finRange _, ?_⟩, subset⟩
      apply decide_eq_true
      change (mapping.val.getD raw.val none).map UScalar.val = some raw.val
      rw [fixed]
      rfl

def cost (P : presentation.Presentation) (root source : ℕ) : ℕ :=
  1 + if pending P root source then P.atoms.val else 0

def work (P : presentation.Presentation) (root stop : ℕ) : ℕ :=
  ∑ source ∈ Finset.range stop, cost P root source

theorem work_step (P : presentation.Presentation) (root stop : ℕ) :
    work P root (stop + 1) = work P root stop + cost P root stop := by
  exact Finset.sum_range_succ _ _

theorem work_mono (P : presentation.Presentation) (root : ℕ) {start stop : ℕ}
    (bound : start ≤ stop) : work P root start ≤ work P root stop :=
  Finset.sum_le_sum_of_subset (Finset.range_mono bound)

theorem work_eq (P : presentation.Presentation) (root stop : ℕ) :
    work P root stop = stop +
      ((Finset.range stop).filter fun source => pending P root source = true).card * P.atoms.val := by
  simp [work, cost, Finset.sum_add_distrib, ← Finset.sum_filter]

theorem atoms_iff {P : presentation.Presentation} {representative source : Encoding.World P}
    {values : Slice Bool} (bound : Rup.SourceAssumptions P source values) :
    Scan.Atoms (Presentation.rawModel P) representative.val values true ↔
      Cover.Covers P representative source := by
  constructor
  · intro atoms atom positive
    have compatible := atoms atom.val atom.isLt
    change Encoding.known P representative atom = true → values.val.getD atom.val false = true at compatible
    rw [← bound.cells atom]
    exact compatible positive
  · intro subset atom inside
    change Intuit.Model.value (Presentation.rawModel P) representative.val atom = true →
      values.val.getD atom false = true
    rw [bound.cells ⟨atom, inside⟩]
    exact subset ⟨atom, inside⟩

end Intuit.Frontier.Map

/-- info: 'Intuit.Frontier.Map.pending_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Map.pending_iff

/-- info: 'Intuit.Frontier.Map.checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Map.checked

/-- info: 'Intuit.Frontier.Map.work_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Map.work_step

/-- info: 'Intuit.Frontier.Map.work_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Map.work_mono

/-- info: 'Intuit.Frontier.Map.work_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Map.work_eq

/-- info: 'Intuit.Frontier.Map.atoms_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Intuit.Frontier.Map.atoms_iff
