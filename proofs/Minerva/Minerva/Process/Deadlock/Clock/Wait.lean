import Minerva.Process.Deadlock.Clock.Complete

/-!
# A clock and one thread per counter: dead ends are wait cycles

## The question

Where do the dead ends of `table` come from? A dead end of any maze is a state in which every
unfinished thread is blocked by its next partner, so it contains a cycle of waits. If the waits
of a state can be ranked, the state is not a dead end.

## What the module owns

* `Blocked`: thread `i` is blocked by `j`: its next step is against `j` and the new pair is
  excluded.
* `blocked_of_deadEnd`, `unfinished_of_blocked`: in a dead end every unfinished thread is blocked
  by an unfinished thread.
* `not_deadEnd_of_rank`: a state whose waits strictly decrease a rank is not a dead end.
* `clock_cell_live`: a legal cell of a clock plane has a legal move in the plane.
* `no_deadEnd_nil`: the table of a machine without checks reaches no dead end.

## Non-claims

With checks the table has dead ends (a cut band, a strip). `no_deadEnd_nil` says that they all
come from the checks: bands and rows alone never block both the clock and a counter thread.
-/

namespace Minerva.Process.Deadlock.Clock

open Minerva.Process.Deadlock.Exclusion

section Generic

variable {Θ : Type*} [LinearOrder Θ] (M : Maze Θ)

/-- Thread `i` is blocked by `j`: its next step is against `j` and the new pair is excluded. -/
def Blocked (σ : Θ → ℕ) (i j : Θ) : Prop :=
  (M.steps i)[σ i]? = some j ∧ M.bad i j (val M i j (σ i) + 1) (val M j i (σ j))

variable {M}

theorem blocked_of_deadEnd {σ : Θ → ℕ} (hd : DeadEnd M σ) {i : Θ}
    (hi : σ i < (M.steps i).length) : ∃ j, Blocked M σ i j := by
  refine ⟨(M.steps i)[σ i], List.getElem?_eq_getElem hi, ?_⟩
  by_contra h
  exact hd.2 i ⟨_, List.getElem?_eq_getElem hi, h⟩

theorem unfinished_of_blocked {σ : Θ → ℕ} {i j : Θ} (h : Blocked M σ i j) :
    σ j < (M.steps j).length := by
  by_contra hc
  have e : val M j i (σ j) = (M.steps j).count i := by
    unfold val
    rw [List.take_of_length_le (not_lt.mp hc)]
  have hb := h.2
  rw [M.symm, e] at hb
  exact M.last_free j i _ hb

/-- A state whose waits strictly decrease a rank is not a dead end. -/
theorem not_deadEnd_of_rank {σ : Θ → ℕ} (ρ : Θ → ℕ)
    (h : ∀ i j, Blocked M σ i j → ρ j < ρ i) : ¬DeadEnd M σ := by
  intro hd
  have key : ∀ m i, ρ i = m → σ i < (M.steps i).length → False := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro i hm hi
      obtain ⟨j, hj⟩ := blocked_of_deadEnd hd hi
      exact ih (ρ j) (hm ▸ h i j hj) j rfl (unfinished_of_blocked hj)
  obtain ⟨i, hi⟩ := hd.1
  exact key (ρ i) i rfl hi

end Generic

variable {k : ℕ} {n : ℕ} {cs : List (Check k)}

/-- A legal cell of a clock plane has a legal move in the plane. -/
theorem clock_cell_live {t x y : ℕ} (h : Band k n t x y ∨ OnRow n cs t x y) :
    (Band k n t (x + 1) y ∨ OnRow n cs t (x + 1) y) ∨
      (Band k n t x (y + 1) ∨ OnRow n cs t x (y + 1)) := by
  rcases h with ⟨w, hw, hb | hb⟩ | ⟨i, hi, hx, hxy, hle⟩
  · exact Or.inr (Or.inl ⟨w, hw, Or.inr (by omega)⟩)
  · exact Or.inl (Or.inl ⟨w, hw, Or.inl (by omega)⟩)
  · rcases Nat.lt_or_ge y (x + lead k n t n + 1) with hlt | hge
    · exact Or.inr (Or.inr ⟨i, hi, hx, by omega, by omega⟩)
    · exact Or.inl (Or.inl ⟨n, le_rfl, Or.inl (by omega)⟩)

/-- The clock and a counter thread never block each other in a table without checks. -/
theorem not_blocked_both {σ : Fin (k + 1) → ℕ}
    (hr : CReach (table n ([] : List (Check k))) σ) {t : Fin (k + 1)} (ht : t ≠ 0)
    (h1 : Blocked (table n ([] : List (Check k))) σ 0 t)
    (h2 : Blocked (table n ([] : List (Check k))) σ t 0) : False := by
  have htv := pos_of_ne ht
  obtain ⟨-, a1, a2, a3, a4, a5⟩ := h1
  obtain ⟨-, b1, b2, b3, b4, b5⟩ := h2
  have hl := legal_of_cReach _ (bad_irrefl n []) hr 0 t
  have hcore : ¬Core n ([] : List (Check k)) 0 t.val
      (val (table n []) 0 t (σ 0)) (val (table n []) t 0 (σ t)) :=
    fun hc => hl ⟨by omega, by omega, by omega, by omega, hc⟩
  have a5' : Core n ([] : List (Check k)) 0 t.val
      (val (table n []) 0 t (σ 0) + 1) (val (table n []) t 0 (σ t)) := a5
  have b5' : Core n ([] : List (Check k)) t.val 0
      (val (table n []) t 0 (σ t) + 1) (val (table n []) 0 t (σ 0)) := b5
  rw [core_clock_left (by omega)] at hcore a5'
  rw [core_clock_right (by omega)] at b5'
  have hu : ∀ x y, ¬Unary n ([] : List (Check k)) t.val x y := by
    rintro x y ⟨ci, hmem, -⟩
    simp at hmem
  have hleg : Band k n t.val (val (table n []) 0 t (σ 0)) (val (table n []) t 0 (σ t)) ∨
      OnRow n ([] : List (Check k)) t.val (val (table n []) 0 t (σ 0))
        (val (table n []) t 0 (σ t)) := by
    by_contra hc
    exact hcore (Or.inl hc)
  rcases clock_cell_live hleg with hm | hm
  · rcases a5' with h | h
    · exact h hm
    · exact hu _ _ h
  · rcases b5' with h | h
    · exact h hm
    · exact hu _ _ h

/-- The table of a machine without checks reaches no dead end. -/
theorem no_deadEnd_nil (n : ℕ) :
    ¬∃ σ, CReach (table n ([] : List (Check k))) σ ∧
      DeadEnd (table n ([] : List (Check k))) σ := by
  rintro ⟨σ, hr, hd⟩
  classical
  refine not_deadEnd_of_rank
    (fun i => if i = 0 then 1
      else if Blocked (table n ([] : List (Check k))) σ 0 i then 0 else 2) ?_ hd
  intro i j hb
  by_cases hi : i = 0
  · subst hi
    have hj : j ≠ 0 := ne_of_step _ hb.1
    simp only [if_neg hj, if_pos hb, if_true]
    omega
  · by_cases hj : j = 0
    · subst hj
      have hnb : ¬Blocked (table n ([] : List (Check k))) σ 0 i :=
        fun h1 => not_blocked_both hr hi h1 hb
      simp only [if_neg hi, if_neg hnb, if_true]
      omega
    · exfalso
      have hc : Core n ([] : List (Check k)) i.val j.val _ _ := hb.2.2.2.2.2
      have hiv := pos_of_ne hi
      have hjv := pos_of_ne hj
      have hne : i.val ≠ j.val := fun h => (ne_of_step _ hb.1) (Fin.ext h.symm)
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · rw [core_lt (by omega) hlt] at hc
        obtain ⟨ci, hmem, -⟩ := hc
        simp at hmem
      · rw [core_gt (by omega) hgt] at hc
        obtain ⟨ci, hmem, -⟩ := hc
        simp at hmem

end Minerva.Process.Deadlock.Clock

/-- info: 'Minerva.Process.Deadlock.Clock.blocked_of_deadEnd' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clock.blocked_of_deadEnd

/-- info: 'Minerva.Process.Deadlock.Clock.unfinished_of_blocked' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clock.unfinished_of_blocked

/-- info: 'Minerva.Process.Deadlock.Clock.not_deadEnd_of_rank' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clock.not_deadEnd_of_rank

/-- info: 'Minerva.Process.Deadlock.Clock.clock_cell_live' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clock.clock_cell_live

/-- info: 'Minerva.Process.Deadlock.Clock.not_blocked_both' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clock.not_blocked_both

/-- info: 'Minerva.Process.Deadlock.Clock.no_deadEnd_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clock.no_deadEnd_nil
