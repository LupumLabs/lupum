import Minerva.Experiments.FutureEvidence.TwoCounterBackwardBasis

/-!
# Two-counter backward basis examples

The pins use `N = 3` and explicit paths. They use no `decide` on semantics.
-/

namespace Minerva.Experiments.FutureEvidence.TwoCounterBackwardBasisExamples

open TwoCounterBackwardBasis

/-- Zero baselines. -/
abbrev zeroBase (n : Nat) : Fin n → Nat × Nat := fun _ => (0, 0)

private theorem zero_add_pair (z : Nat × Nat) : ((0, 0) : Nat × Nat) + z = z := by
  simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add, Nat.zero_add, and_self]

/-! ## Two seeds `(0,N)` and `(N,0)` -/

/-- One control, no edges, two incomparable seeds. -/
abbrev twoSeeds : Source := ⟨1, [], fun _ => [(0, 3), (3, 0)]⟩

theorem twoSeeds_win_iff (x : Nat × Nat) :
    Win twoSeeds 0 x ↔ (0, 3) ≤ x ∨ (3, 0) ≤ x := by
  rw [win_nil twoSeeds rfl]
  simp only [Covers, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
    exists_eq_left]

theorem twoSeeds_w2At : W2At twoSeeds 0 :=
  Or.inr (Or.inr ⟨(0, 3), (3, 0), Set.ext fun x => twoSeeds_win_iff x⟩)

theorem twoSeeds_origin_loses : ¬ Win twoSeeds 0 (0, 0) := by
  rw [twoSeeds_win_iff]
  simp only [Prod.mk_le_mk]
  omega

theorem twoSeeds_isMinima : ∀ v, IsMinima twoSeeds (zeroBase 1) v := by
  intro v
  obtain rfl : v = 0 := Subsingleton.elim v 0
  refine ⟨fun x _ => ⟨Nat.zero_le _, Nat.zero_le _⟩, fun _ => ⟨?_, ?_⟩⟩
  · exact ⟨(0, 3), (twoSeeds_win_iff _).2 (Or.inl le_rfl), rfl⟩
  · exact ⟨(3, 0), (twoSeeds_win_iff _).2 (Or.inr le_rfl), rfl⟩

/-- The normalized losing set is the box `[0,3) × [0,3)`. -/
theorem twoSeeds_lose_box :
    Lose (normalize twoSeeds (zeroBase 1)) (0 : Fin 1) = Box 3 3 := by
  rw [lose_normalize_eq twoSeeds_isMinima]
  ext z
  change ¬ Win twoSeeds 0 ((0, 0) + z) ↔ z.1 < 3 ∧ z.2 < 3
  rw [zero_add_pair, twoSeeds_win_iff]
  simp only [Prod.le_def]
  omega

/-! ## A third seed `(1,1)` -/

/-- The same control with the interior seed `(1,1)` added. -/
abbrev threeSeeds : Source := ⟨1, [], fun _ => [(0, 3), (1, 1), (3, 0)]⟩

theorem threeSeeds_win_iff (x : Nat × Nat) :
    Win threeSeeds 0 x ↔ (0, 3) ≤ x ∨ (1, 1) ≤ x ∨ (3, 0) ≤ x := by
  rw [win_nil threeSeeds rfl]
  simp only [Covers, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
    exists_eq_left]

theorem threeSeeds_isMinima : ∀ v, IsMinima threeSeeds (zeroBase 1) v := by
  intro v
  obtain rfl : v = 0 := Subsingleton.elim v 0
  refine ⟨fun x _ => ⟨Nat.zero_le _, Nat.zero_le _⟩, fun _ => ⟨?_, ?_⟩⟩
  · exact ⟨(0, 3), (threeSeeds_win_iff _).2 (Or.inl le_rfl), rfl⟩
  · exact ⟨(3, 0), (threeSeeds_win_iff _).2 (Or.inr (Or.inr le_rfl)), rfl⟩

/-- `(0,1)` and `(1,0)` lose, but their join `(1,1)` wins. -/
theorem threeSeeds_not_maxClosed :
    ¬ MaxClosed (Lose (normalize threeSeeds (zeroBase 1)) (0 : Fin 1)) := by
  rw [lose_normalize_eq threeSeeds_isMinima]
  intro closed
  have lose : ∀ z : Nat × Nat, z ∈ NLose threeSeeds (zeroBase 1) 0 ↔
      ¬ ((0, 3) ≤ z ∨ (1, 1) ≤ z ∨ (3, 0) ≤ z) := fun z => by
    change ¬ Win threeSeeds 0 ((0, 0) + z) ↔ _
    rw [zero_add_pair, threeSeeds_win_iff]
  have l01 : ((0, 1) : Nat × Nat) ∈ NLose threeSeeds (zeroBase 1) 0 := by
    rw [lose]; simp only [Prod.mk_le_mk]; omega
  have l10 : ((1, 0) : Nat × Nat) ∈ NLose threeSeeds (zeroBase 1) 0 := by
    rw [lose]; simp only [Prod.mk_le_mk]; omega
  have := (lose _).1 (closed _ l01 _ l10)
  exact this (Or.inr (Or.inl ⟨le_rfl, le_rfl⟩))

theorem threeSeeds_not_w2At : ¬ W2At threeSeeds 0 := fun w =>
  threeSeeds_not_maxClosed ((w2At_iff_maxClosed_normalize threeSeeds_isMinima
    ⟨(1, 1), (threeSeeds_win_iff _).2 (Or.inr (Or.inl le_rfl))⟩).1 w)

/-! ## Cancelling guard -/

/-- `p → t` consumes and produces `(N,N)`; the origin is the only seed, at `t`. -/
abbrev cancelling : Source :=
  ⟨2, [⟨0, 1, (3, 3), (3, 3)⟩], fun v => if v = 1 then [(0, 0)] else []⟩

theorem cancelling_win_iff (x : Nat × Nat) : Win cancelling 0 x ↔ (3, 3) ≤ x := by
  constructor
  · rintro ⟨d, path, cover⟩
    rcases path.cases_head with same | ⟨_, ⟨e, mem, _, guard, _⟩, _⟩
    · subst same
      obtain ⟨s, mem, _⟩ := cover
      simp at mem
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      subst mem
      exact guard
  · intro guard
    refine win_of_step cancelling (c := (0, x)) (d := (1, x - (3, 3) + (3, 3)))
      ⟨_, List.mem_cons_self, rfl, guard, rfl⟩ (win_of_covers cancelling ?_)
    exact ⟨(0, 0), by simp, ⟨Nat.zero_le _, Nat.zero_le _⟩⟩

/-- The singleton basis is the guard `(N,N)`. -/
theorem cancelling_w2At : W2At cancelling 0 :=
  Or.inr (Or.inl ⟨(3, 3), Set.ext fun x => cancelling_win_iff x⟩)

/-- Zero displacement does not erase the guard. -/
theorem cancelling_origin_loses : ¬ Win cancelling 0 (0, 0) := by
  rw [cancelling_win_iff]
  simp only [Prod.mk_le_mk]
  omega

/-- The same edge without its guard makes the origin win. -/
abbrev unguarded : Source :=
  ⟨2, [⟨0, 1, (0, 0), (0, 0)⟩], fun v => if v = 1 then [(0, 0)] else []⟩

theorem unguarded_origin_wins : Win unguarded 0 (0, 0) :=
  win_of_step unguarded (c := (0, (0, 0))) (d := (1, (0, 0) - (0, 0) + (0, 0)))
    ⟨_, List.mem_cons_self, rfl, le_rfl, rfl⟩
    (win_of_covers unguarded ⟨(0, 0), by simp, ⟨Nat.zero_le _, Nat.zero_le _⟩⟩)

/-- A one-control self-loop with `a = b = (N,N)` and seed `(N,N)`. -/
abbrev selfLoop : Source := ⟨1, [⟨0, 0, (3, 3), (3, 3)⟩], fun _ => [(3, 3)]⟩

theorem selfLoop_win_iff (x : Nat × Nat) : Win selfLoop 0 x ↔ (3, 3) ≤ x := by
  constructor
  · rintro ⟨d, path, s, mem, below⟩
    have stay : ∀ {c f}, Relation.ReflTransGen (Step selfLoop) c f → f.2 = c.2 := by
      intro c f p
      induction p with
      | refl => rfl
      | tail _ step ih =>
        obtain ⟨e, mem, _, guard, rfl⟩ := step
        simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
        subst mem
        rw [← ih]
        simp only [Prod.le_def] at guard
        simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
        omega
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    subst mem
    rw [stay path] at below
    exact below
  · intro h
    exact win_of_covers selfLoop ⟨(3, 3), List.mem_cons_self, h⟩

theorem selfLoop_w2At : W2At selfLoop 0 :=
  Or.inr (Or.inl ⟨(3, 3), Set.ext fun x => selfLoop_win_iff x⟩)

end Minerva.Experiments.FutureEvidence.TwoCounterBackwardBasisExamples

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterBackwardBasisExamples.zeroBase' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterBackwardBasisExamples.zeroBase

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterBackwardBasisExamples.twoSeeds' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterBackwardBasisExamples.twoSeeds

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterBackwardBasisExamples.twoSeeds_win_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterBackwardBasisExamples.twoSeeds_win_iff

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterBackwardBasisExamples.twoSeeds_w2At' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterBackwardBasisExamples.twoSeeds_w2At

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterBackwardBasisExamples.twoSeeds_origin_loses' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterBackwardBasisExamples.twoSeeds_origin_loses

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterBackwardBasisExamples.twoSeeds_isMinima' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterBackwardBasisExamples.twoSeeds_isMinima

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterBackwardBasisExamples.twoSeeds_lose_box' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterBackwardBasisExamples.twoSeeds_lose_box

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterBackwardBasisExamples.threeSeeds' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterBackwardBasisExamples.threeSeeds

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterBackwardBasisExamples.threeSeeds_win_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterBackwardBasisExamples.threeSeeds_win_iff

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterBackwardBasisExamples.threeSeeds_isMinima' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterBackwardBasisExamples.threeSeeds_isMinima

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterBackwardBasisExamples.threeSeeds_not_maxClosed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterBackwardBasisExamples.threeSeeds_not_maxClosed

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterBackwardBasisExamples.threeSeeds_not_w2At' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterBackwardBasisExamples.threeSeeds_not_w2At

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterBackwardBasisExamples.cancelling' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterBackwardBasisExamples.cancelling

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterBackwardBasisExamples.cancelling_win_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterBackwardBasisExamples.cancelling_win_iff

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterBackwardBasisExamples.cancelling_w2At' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterBackwardBasisExamples.cancelling_w2At

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterBackwardBasisExamples.cancelling_origin_loses' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterBackwardBasisExamples.cancelling_origin_loses

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterBackwardBasisExamples.unguarded' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterBackwardBasisExamples.unguarded

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterBackwardBasisExamples.unguarded_origin_wins' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterBackwardBasisExamples.unguarded_origin_wins

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterBackwardBasisExamples.selfLoop' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterBackwardBasisExamples.selfLoop

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterBackwardBasisExamples.selfLoop_win_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterBackwardBasisExamples.selfLoop_win_iff

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterBackwardBasisExamples.selfLoop_w2At' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterBackwardBasisExamples.selfLoop_w2At
