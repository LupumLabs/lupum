import Minerva.Experiments.FutureEvidence.TwoCounterBoxClosure
import Minerva.Experiments.FutureEvidence.TwoCounterBackwardBasisExamples

/-!
# Box closure examples

Capped closures are evaluated by `decide` and compared with proved winning facts.
The unnormalized join family gives a false hit that normalization removes. The
decreasing-edge family shows that a cap above the consumes and the seeds alone
does not make the capped closure complete.
-/

namespace Minerva.Experiments.FutureEvidence.TwoCounterBoxClosureExamples

open TwoCounterBackwardBasis TwoCounterBoxClosure TwoCounterBackwardBasisExamples

/-! ## Existing fixtures -/

theorem twoSeeds_capped :
    cappedHit twoSeeds 3 0 (0, 0) = false ∧ ¬ Win twoSeeds 0 (0, 0) ∧
      cappedHit twoSeeds 3 0 (0, 3) = true ∧ Win twoSeeds 0 (0, 3) :=
  ⟨by decide, twoSeeds_origin_loses, by decide,
    (twoSeeds_win_iff _).2 (Or.inl le_rfl)⟩

theorem threeSeeds_capped :
    cappedHit threeSeeds 3 0 (1, 1) = true ∧ Win threeSeeds 0 (1, 1) ∧
      cappedHit threeSeeds 3 0 (0, 2) = false :=
  ⟨by decide, (threeSeeds_win_iff _).2 (Or.inr (Or.inl le_rfl)), by decide⟩

theorem cancelling_capped :
    cappedHit cancelling 3 0 (0, 0) = false ∧ ¬ Win cancelling 0 (0, 0) ∧
      cappedHit cancelling 3 0 (3, 3) = true ∧ Win cancelling 0 (3, 3) :=
  ⟨by decide, cancelling_origin_loses, by decide, (cancelling_win_iff _).2 le_rfl⟩

theorem unguarded_capped :
    cappedHit unguarded 3 0 (0, 0) = true ∧ Win unguarded 0 (0, 0) :=
  ⟨by decide, unguarded_origin_wins⟩

theorem selfLoop_capped :
    cappedHit selfLoop 3 0 (2, 3) = false ∧ ¬ Win selfLoop 0 (2, 3) ∧
      cappedHit selfLoop 3 0 (3, 3) = true ∧ Win selfLoop 0 (3, 3) := by
  refine ⟨by decide, ?_, by decide, (selfLoop_win_iff _).2 le_rfl⟩
  rw [selfLoop_win_iff]
  simp only [Prod.mk_le_mk]
  omega

/-- Rounds are stored as label lists, so a larger cap stays cheap to evaluate. -/
theorem selfLoop_capped_large :
    cappedHit selfLoop 20 0 (3, 3) = true ∧ cappedHit selfLoop 20 0 (20, 2) = false := by
  decide +kernel

/-! ## Unnormalized join -/

/-- Two zero-consume edges produce `(1,0)` and `(0,1)` into a control with seed `(1,1)`. -/
abbrev joinSrc : Source :=
  ⟨2, [⟨0, 1, (0, 0), (1, 0)⟩, ⟨0, 1, (0, 0), (0, 1)⟩],
    fun v => if v = 1 then [(1, 1)] else []⟩

/-- The true coordinate minima. -/
abbrev joinBase : Fin 2 → Nat × Nat := fun v => if v = 1 then (1, 1) else (0, 0)

private theorem joinSrc_win_one (x : Nat × Nat) (h : Win joinSrc 1 x) : (1, 1) ≤ x := by
  obtain ⟨d, path, cover⟩ := h
  rcases path.cases_head with same | ⟨_, ⟨e, mem, src, _⟩, _⟩
  · subst same
    obtain ⟨s, smem, le⟩ := cover
    simp at smem
    subst smem
    exact le
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl <;> simp at src

private theorem joinSrc_win_zero {x : Nat × Nat} (e : Edge 2)
    (mem : e ∈ joinSrc.edges) (h : (1, 1) ≤ x - e.a + e.b) : Win joinSrc 0 x :=
  win_of_step joinSrc (c := (0, x)) (d := (1, x - e.a + e.b))
    ⟨e, mem, by simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
                rcases mem with rfl | rfl <;> rfl,
      by simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
         rcases mem with rfl | rfl <;> exact ⟨Nat.zero_le _, Nat.zero_le _⟩,
      by simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
         rcases mem with rfl | rfl <;> rfl⟩
    (win_of_covers joinSrc ⟨(1, 1), by simp, h⟩)

/-- `joinBase` is the pair of coordinate minima at both controls. -/
theorem joinSrc_isMinima : ∀ v, IsMinima joinSrc joinBase v := by
  intro v
  by_cases h : v = 1
  · subst h
    exact ⟨fun x hx => joinSrc_win_one x hx, fun _ =>
      ⟨⟨(1, 1), win_of_covers joinSrc ⟨(1, 1), by simp, le_rfl⟩, rfl⟩,
        ⟨(1, 1), win_of_covers joinSrc ⟨(1, 1), by simp, le_rfl⟩, rfl⟩⟩⟩
  · have ne : v.val ≠ 1 := fun e => h (Fin.ext e)
    have lt : v.val < 2 := v.isLt
    have h0 : v = 0 := Fin.ext (by change v.val = 0; omega)
    subst h0
    refine ⟨fun x _ => ⟨Nat.zero_le _, Nat.zero_le _⟩, fun _ => ⟨?_, ?_⟩⟩
    · exact ⟨(0, 1), joinSrc_win_zero ⟨0, 1, (0, 0), (1, 0)⟩ List.mem_cons_self
        (by decide), rfl⟩
    · exact ⟨(1, 0), joinSrc_win_zero ⟨0, 1, (0, 0), (0, 1)⟩
        (List.mem_cons_of_mem _ List.mem_cons_self) (by decide), rfl⟩

/-- The box join of the two arrivals covers the seed: a false hit. -/
theorem joinSrc_false_hit : cappedHit joinSrc 1 0 (0, 0) = true := by decide

theorem joinSrc_origin_loses : ¬ Win joinSrc 0 (0, 0) := by
  rintro ⟨d, path, cover⟩
  rcases path.cases_head with same | ⟨c, ⟨e, mem, _, _, rfl⟩, rest⟩
  · subst same
    obtain ⟨s, mem, _⟩ := cover
    simp at mem
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases rest.cases_head with same | ⟨_, ⟨e', mem', src', _⟩, _⟩
    · subst same
      obtain ⟨s, smem, le⟩ := cover
      rcases mem with rfl | rfl <;>
      · simp at smem
        subst smem
        simp [Prod.le_def] at le
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at mem'
      rcases mem with rfl | rfl <;> rcases mem' with rfl | rfl <;> simp at src'

/-- After normalization both incoming edges are guarded. -/
theorem joinSrc_normalized_guards :
    (normalize joinSrc joinBase).edges.map (·.a) = [(0, 1), (1, 0)] := by decide

/-- After normalization the false hit disappears. -/
theorem joinSrc_normalized_no_hit :
    cappedHit (normalize joinSrc joinBase) 1 (0 : Fin 2) (0, 0) = false := by decide

/-! ## A cap above consumes and seeds is not enough -/

/-- One decreasing edge `0 → 1` consumes `(1,0)`; the seed at `1` is `(1,0)`. -/
abbrev dropSrc : Source :=
  ⟨2, [⟨0, 1, (1, 0), (0, 0)⟩], fun v => if v = 1 then [(1, 0)] else []⟩

/-- With cap `1` the start `(2,0)` is clamped to `(1,0)` and the hit is lost. -/
theorem dropSrc_cap_insufficient :
    (∀ e ∈ dropSrc.edges, e.a ≤ (1, 1)) ∧ (∀ v, ∀ s ∈ dropSrc.seeds v, s ≤ (1, 1)) ∧
      Hit dropSrc 0 (2, 0) ∧ cappedHit dropSrc 1 0 (2, 0) = false := by
  refine ⟨?_, ?_, ?_, by decide⟩
  · intro e mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    subst mem
    decide
  · intro v s mem
    by_cases h : v = 1
    · simp [h] at mem
      subst mem
      decide
    · simp [h] at mem
  · refine ⟨1, (1, 0), ?_, (1, 0), by simp, le_rfl⟩
    exact .transfer (v := 0) (u := (2, 0)) ⟨0, 1, (1, 0), (0, 0)⟩ .init
      List.mem_cons_self rfl (by decide)

/-- A larger cap recovers the hit. -/
theorem dropSrc_cap_two : cappedHit dropSrc 2 0 (2, 0) = true := by decide

end Minerva.Experiments.FutureEvidence.TwoCounterBoxClosureExamples

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterBoxClosureExamples.twoSeeds_capped' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterBoxClosureExamples.twoSeeds_capped

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterBoxClosureExamples.threeSeeds_capped' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterBoxClosureExamples.threeSeeds_capped

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterBoxClosureExamples.cancelling_capped' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterBoxClosureExamples.cancelling_capped

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterBoxClosureExamples.unguarded_capped' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterBoxClosureExamples.unguarded_capped

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterBoxClosureExamples.selfLoop_capped' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterBoxClosureExamples.selfLoop_capped

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterBoxClosureExamples.selfLoop_capped_large' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterBoxClosureExamples.selfLoop_capped_large

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterBoxClosureExamples.joinSrc' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterBoxClosureExamples.joinSrc

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterBoxClosureExamples.joinBase' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterBoxClosureExamples.joinBase

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterBoxClosureExamples.joinSrc_isMinima' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterBoxClosureExamples.joinSrc_isMinima

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterBoxClosureExamples.joinSrc_false_hit' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterBoxClosureExamples.joinSrc_false_hit

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterBoxClosureExamples.joinSrc_origin_loses' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterBoxClosureExamples.joinSrc_origin_loses

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterBoxClosureExamples.joinSrc_normalized_guards' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterBoxClosureExamples.joinSrc_normalized_guards

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterBoxClosureExamples.joinSrc_normalized_no_hit' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterBoxClosureExamples.joinSrc_normalized_no_hit

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterBoxClosureExamples.dropSrc' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterBoxClosureExamples.dropSrc

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterBoxClosureExamples.dropSrc_cap_insufficient' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterBoxClosureExamples.dropSrc_cap_insufficient

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterBoxClosureExamples.dropSrc_cap_two' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterBoxClosureExamples.dropSrc_cap_two
