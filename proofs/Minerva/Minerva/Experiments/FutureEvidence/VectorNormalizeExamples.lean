import Minerva.Experiments.FutureEvidence.VectorBoxInvariantExamples
import Minerva.Experiments.FutureEvidence.VectorNormalize

/-!
# A strict compatible pin in dimension three

 N10 (report lines 527-549; audit O39 S2b). `feed` has two controls and one edge
`0 → 1` that consumes `(1,0,0)` and produces zero. The root has the seeds `(1,0,0)` and
`(0,1,1)`; the target has the three unit vectors as seeds.

The root is W2 and its losing set is not max-closed: `(0,1,0)` and `(0,0,1)` lose and
their join wins. So the root is W only. The target losing set is `{0}`, max-closed, and
the target has three generators, so it is not W2. So the target is M only. The only
edge goes from W to M, which the rule allows. The coordinate minima are zero, so
`win_iff_hit_of_compatible_dim` with `hit_normalize_zero` gives `Win ↔ Hit` at the root
for every start. The pins use explicit cases and `omega`; they use no `decide` on
semantics.
-/

namespace Minerva.Experiments.FutureEvidence.VectorNormalizeExamples

open VectorBoxInvariant VectorBoxInvariantExamples VectorNormalize

private theorem le3 {x y : Vec 3} : x ≤ y ↔ x 0 ≤ y 0 ∧ x 1 ≤ y 1 ∧ x 2 ≤ y 2 := by
  refine ⟨fun h => ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ k => ?_⟩
  obtain ⟨_ | _ | _ | k, hk⟩ := k
  · exact h0
  · exact h1
  · exact h2
  · omega

private theorem vec3_zero (a b c : Nat) : vec3 a b c 0 = a := rfl
private theorem vec3_one (a b c : Nat) : vec3 a b c 1 = b := rfl
private theorem vec3_two (a b c : Nat) : vec3 a b c 2 = c := rfl

/-- One edge `0 → 1` that consumes `(1,0,0)`; seeds `(1,0,0)` and `(0,1,1)` at the root
and the three unit vectors at the target. -/
abbrev feed : Source 3 :=
  ⟨2, [⟨0, 1, vec3 1 0 0, 0⟩],
    fun v => if v = 0 then [vec3 1 0 0, vec3 0 1 1] else [vec3 1 0 0, vec3 0 1 0, vec3 0 0 1]⟩

/-- The target basis is the three unit vectors. -/
theorem feed_win_one (x : Vec 3) : Win feed 1 x ↔ 1 ≤ x 0 ∨ 1 ≤ x 1 ∨ 1 ≤ x 2 := by
  rw [win_iff]
  simp [Covers, le3, vec3_zero, vec3_one, vec3_two]

/-- The root basis is `{(1,0,0), (0,1,1)}`. -/
theorem feed_win_zero (x : Vec 3) : Win feed 0 x ↔ vec3 1 0 0 ≤ x ∨ vec3 0 1 1 ≤ x := by
  rw [win_iff]
  simp only [Covers, List.mem_cons, List.not_mem_nil, or_false, exists_eq_left,
    feed_win_one]
  simp only [le3, Pi.add_apply, Pi.sub_apply, Pi.zero_apply, vec3_zero, vec3_one, vec3_two]
  simp [vec3]
  omega

theorem feed_root_w2 : W2At feed 0 :=
  Or.inr (Or.inr ⟨_, _, Set.ext fun x => feed_win_zero x⟩)

/-- The root losing set is not max-closed. -/
theorem feed_root_not_maxClosed : ¬ MaxClosed (Lose feed 0) := by
  intro closed
  have lose : ∀ x : Vec 3, x ∈ Lose feed 0 ↔ ¬ (vec3 1 0 0 ≤ x ∨ vec3 0 1 1 ≤ x) :=
    fun x => not_congr (feed_win_zero x)
  have h := (lose _).1 (closed (vec3 0 1 0) ((lose _).2 (by
    rw [le3, le3]; simp only [vec3_zero, vec3_one, vec3_two]; omega))
    (vec3 0 0 1) ((lose _).2 (by
    rw [le3, le3]; simp only [vec3_zero, vec3_one, vec3_two]; omega)))
  rw [le3, le3] at h
  simp only [Pi.sup_apply, vec3_zero, vec3_one, vec3_two] at h
  omega

/-- The target losing set is `{0}`, so it is max-closed. -/
theorem feed_target_maxClosed : MaxClosed (Lose feed 1) := by
  intro x hx y hy
  change ¬ Win feed 1 _ at hx hy ⊢
  rw [feed_win_one] at hx hy ⊢
  simp only [Pi.sup_apply]
  omega

/-- The target is not W2: it has three generators. -/
theorem feed_target_not_w2 : ¬ W2At feed 1 := by
  have unit : ∀ x : Vec 3, x ∈ WinSet feed 1 ↔ 1 ≤ x 0 ∨ 1 ≤ x 1 ∨ 1 ≤ x 2 := feed_win_one
  rintro (empty | ⟨p, hp⟩ | ⟨p, q, hpq⟩)
  · have := (unit (vec3 1 0 0)).2 (Or.inl le_rfl)
    rw [empty] at this
    exact this
  · have win : ∀ x, (1 ≤ x 0 ∨ 1 ≤ x 1 ∨ 1 ≤ x 2) ↔ p ≤ x := fun x =>
      (unit x).symm.trans (Set.ext_iff.mp hp x)
    have w0 := (win (vec3 1 0 0)).1 (Or.inl le_rfl)
    have w1 := (win (vec3 0 1 0)).1 (Or.inr (Or.inl le_rfl))
    have l0 := mt (win 0).2
    simp only [le3, vec3_zero, vec3_one, vec3_two, Pi.zero_apply] at w0 w1 l0
    omega
  · have win : ∀ x, (1 ≤ x 0 ∨ 1 ≤ x 1 ∨ 1 ≤ x 2) ↔ p ≤ x ∨ q ≤ x := fun x =>
      (unit x).symm.trans (Set.ext_iff.mp hpq x)
    have w0 := (win (vec3 1 0 0)).1 (Or.inl le_rfl)
    have w1 := (win (vec3 0 1 0)).1 (Or.inr (Or.inl le_rfl))
    have w2 := (win (vec3 0 0 1)).1 (Or.inr (Or.inr le_rfl))
    have l0 := mt (win 0).2
    simp only [le3, vec3_zero, vec3_one, vec3_two, Pi.zero_apply] at w0 w1 w2 l0
    omega

/-- The coordinate minima are zero at both controls. -/
theorem feed_minima (v : Fin feed.n) : IsMinima feed 0 v := by
  refine ⟨fun x _ k => Nat.zero_le _, fun _ i => ?_⟩
  obtain ⟨_ | _ | v, hv⟩ := v
  · obtain ⟨_ | _ | _ | i, hi⟩ := i
    · exact ⟨vec3 0 1 1, (feed_win_zero _).2 (Or.inr le_rfl), rfl⟩
    · exact ⟨vec3 1 0 0, (feed_win_zero _).2 (Or.inl le_rfl), rfl⟩
    · exact ⟨vec3 1 0 0, (feed_win_zero _).2 (Or.inl le_rfl), rfl⟩
    · omega
  · obtain ⟨_ | _ | _ | i, hi⟩ := i
    · exact ⟨vec3 0 1 0, (feed_win_one _).2 (Or.inr (Or.inl le_rfl)), rfl⟩
    · exact ⟨vec3 1 0 0, (feed_win_one _).2 (Or.inl le_rfl), rfl⟩
    · exact ⟨vec3 1 0 0, (feed_win_one _).2 (Or.inl le_rfl), rfl⟩
    · omega
  · have : feed.n = 2 := rfl
    omega

/-- The root is W only, the target is M only, the only edge goes from W to M, and box
hits from the root are exact for every start. -/
theorem feed_exact :
    (W2At feed 0 ∧ ¬ MaxClosed (Lose feed 0)) ∧
      (MaxClosed (Lose feed 1) ∧ ¬ W2At feed 1) ∧ ∀ z, Win feed 0 z ↔ Hit feed 0 z := by
  refine ⟨⟨feed_root_w2, feed_root_not_maxClosed⟩,
    ⟨feed_target_maxClosed, feed_target_not_w2⟩, fun z => ?_⟩
  let tag : Fin feed.n → Bool := fun v => decide (v = 0)
  have h := win_iff_hit_of_compatible_dim (by omega) feed_minima (r := 0) tag
    (fun v _ t => by
      obtain ⟨_ | _ | v, hv⟩ := v
      · exact feed_root_w2
      · simp [tag] at t
      · have : feed.n = 2 := rfl
        omega)
    (fun v _ t => by
      obtain ⟨_ | _ | v, hv⟩ := v
      · simp [tag] at t
      · exact feed_target_maxClosed
      · have : feed.n = 2 := rfl
        omega)
    (fun e mem ts => by
      simp only [List.mem_singleton] at mem
      subst mem
      simp [tag] at ts) z
  rw [hit_normalize_zero] at h
  have e : (0 : Fin feed.n → Vec 3) 0 + z = z := funext fun k => Nat.zero_add (z k)
  rwa [e] at h

end Minerva.Experiments.FutureEvidence.VectorNormalizeExamples

/-- info: 'Minerva.Experiments.FutureEvidence.VectorNormalizeExamples.feed' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorNormalizeExamples.feed

/-- info: 'Minerva.Experiments.FutureEvidence.VectorNormalizeExamples.feed_win_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorNormalizeExamples.feed_win_one

/-- info: 'Minerva.Experiments.FutureEvidence.VectorNormalizeExamples.feed_win_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorNormalizeExamples.feed_win_zero

/-- info: 'Minerva.Experiments.FutureEvidence.VectorNormalizeExamples.feed_root_w2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorNormalizeExamples.feed_root_w2

/-- info: 'Minerva.Experiments.FutureEvidence.VectorNormalizeExamples.feed_root_not_maxClosed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorNormalizeExamples.feed_root_not_maxClosed

/-- info: 'Minerva.Experiments.FutureEvidence.VectorNormalizeExamples.feed_target_maxClosed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorNormalizeExamples.feed_target_maxClosed

/-- info: 'Minerva.Experiments.FutureEvidence.VectorNormalizeExamples.feed_target_not_w2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorNormalizeExamples.feed_target_not_w2

/-- info: 'Minerva.Experiments.FutureEvidence.VectorNormalizeExamples.feed_minima' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorNormalizeExamples.feed_minima

/-- info: 'Minerva.Experiments.FutureEvidence.VectorNormalizeExamples.feed_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorNormalizeExamples.feed_exact
