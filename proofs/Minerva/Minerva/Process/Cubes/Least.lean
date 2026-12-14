import Minerva.Process.Cubes.Forward

/-! # Vector systems: under the forward cube axiom the least run of a class is the move-minimal one

`I3_of_forward`: under Droste's forward cube axiom (`ForwardCube`), for a linear order on the
threads, a run is least in its class iff no step moves left past a block, through legal vectors,
to a smaller word (`I3`). In print: Droste, Theoretical Computer Science 150 (1995), Prop. 5.1
(reported).

* Least implies move-minimal, with no axiom. A letter `a` moved left past a block `v` without `a`,
  through legal vectors, is reached by flips (`flips_move_left`, the ladder of `Forward` seen from
  the prefix).
* Move-minimal implies least. A smaller run `w` of the class of `r` has a common prefix `u` with
  `r`, then a letter `a` smaller than the letter `c` of `r` (`exists_split_of_lt`). Cancel `u`
  (`flips_cancel_left`); seen from `u`, the class of `c :: r'` has a run beginning with `a`, so the
  first `a` of `c :: r'` moves to the front through legal vectors (`front_of_forward`). That move
  gives a run smaller than `r`, which move-minimality excludes. The forward cube axiom enters
  here only, through the cancellation and the front lemma.

Without the axiom the second half fails (`box110_not_I3` in `Exhibits`). Not claimed: the Foata
normal form, a different statement. -/

namespace Minerva.Process.Cubes

open Relation

variable {Θ : Type*} [DecidableEq Θ] {S : VSys Θ}

/-! ## Words in lexicographic order -/

section Lex

variable [LinearOrder Θ]

omit [DecidableEq Θ] in
/-- Two words of one length, the first smaller: a common prefix, then a smaller letter. -/
theorem exists_split_of_lt : ∀ {w r : List Θ}, w < r → w.length = r.length →
    ∃ u a c w' r', w = u ++ a :: w' ∧ r = u ++ c :: r' ∧ a < c
  | [], [], h, _ => absurd h (lt_irrefl _)
  | [], _ :: _, _, hl => by simp at hl
  | _ :: _, [], _, hl => by simp at hl
  | x :: w, y :: r, h, hl => by
    rcases List.cons_lt_cons_iff.mp h with hxy | ⟨rfl, hwr⟩
    · exact ⟨[], x, y, w, r, rfl, rfl, hxy⟩
    · obtain ⟨u, a, c, w', r', rfl, rfl, hac⟩ := exists_split_of_lt hwr (by simpa using hl)
      exact ⟨x :: u, a, c, w', r', rfl, rfl, hac⟩

omit [DecidableEq Θ] in
theorem append_cons_lt {u x y : List Θ} {a c : Θ} (h : a < c) : u ++ a :: x < u ++ c :: y :=
  List.append_left_lt (List.cons_lt_cons_iff.mpr (Or.inl h))

end Lex

/-! ## Moves to the left -/

/-- A letter moved left past a block without it, through legal vectors, is reached by flips. -/
theorem flips_move_left {u v w : List Θ} {a : Θ} (hav : a ∉ v) (h1 : IsRun S (u ++ v ++ a :: w))
    (h2 : IsRun S (u ++ a :: v ++ w)) : Flips S (u ++ v ++ a :: w) (u ++ a :: v ++ w) := by
  have h1' : IsRun S (u ++ (v ++ a :: w)) := by simpa using h1
  have h2' : IsRun S (u ++ a :: (v ++ w)) := by simpa using h2
  have hu : IsRun S u := (isRun_append_iff.mp h1').1
  have := flips_append_left hu
    (flips_ladder hav (isRun_append_iff.mp h1').2 (isRun_append_iff.mp h2').2)
  simpa using this

/-! ## The least-run test -/

variable (S) in
/-- Under the forward cube axiom a run is least in its class iff it is move-minimal. -/
theorem I3_of_forward [LinearOrder Θ] (h : ForwardCube S) : I3 S := by
  intro r hr
  constructor
  · intro hl u v a w hrw hav hrun hlt
    subst hrw
    exact not_le.mpr hlt (hl _ (flips_move_left hav hr hrun))
  · intro hm w hf
    by_contra hle
    have hlt : w < r := not_le.mp hle
    have hlen : w.length = r.length := (perm_of_vec (flips_vec hf)).symm.length_eq
    obtain ⟨u, a, c, w', r', rfl, rfl, hac⟩ := exists_split_of_lt hlt hlen
    have hu : IsRun S u := (isRun_append_iff.mp hr).1
    have hF := forwardCube_shift h hu
    have hcr : IsRun (S.shift (vec u)) (c :: r') := (isRun_append_iff.mp hr).2
    have haw : IsRun (S.shift (vec u)) (a :: w') :=
      (isRun_append_iff.mp (flips_isRun hr hf)).2
    have hc := flips_cancel_left h hr hf
    obtain ⟨p, t, he, hap, hfl, -⟩ := front_of_forward hF haw (flips_symm hc)
    have hrun : IsRun (S.shift (vec u)) (a :: (p ++ t)) := flips_isRun hcr hfl
    refine hm u p a t (by rw [he, List.append_assoc]) hap ?_ ?_
    · have := isRun_append_iff.mpr ⟨hu, hrun⟩
      simpa using this
    · have : u ++ a :: p ++ t = u ++ a :: (p ++ t) := by simp
      rw [this]
      exact append_cons_lt hac

end Minerva.Process.Cubes

/-- info: 'Minerva.Process.Cubes.exists_split_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.exists_split_of_lt

/-- info: 'Minerva.Process.Cubes.append_cons_lt' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.append_cons_lt

/-- info: 'Minerva.Process.Cubes.flips_move_left' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.flips_move_left

/-- info: 'Minerva.Process.Cubes.I3_of_forward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.I3_of_forward
