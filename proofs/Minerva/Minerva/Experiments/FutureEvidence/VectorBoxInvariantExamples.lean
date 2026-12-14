import Minerva.Experiments.FutureEvidence.VectorBoxInvariant

/-!
# Box exactness examples in dimension three

Two pins with three counters, two controls and two zero-consume edges `0 → 1`.

`nonDirected` is the acyclic width-two source report lines 224-240. Its
exact bases are `{(2,0,0), (0,2,3)}` at the root and `{(3,0,0), (0,3,3)}` at the
target, both with disjoint supports. From the root at zero the only arrivals at the
target are `(1,0,0)` and `(0,1,0)`, and no reachable marking dominates both: the
reachable cover is not directed. Box closure derives their join `(1,1,0)`, which loses,
and `win_iff_hit_of_normW2` gives no hit.

`mixed` is the false hit report lines 592-596. The root basis is the three
unit vectors, so its losing set is `{0}` and max-closed. The target is width two. Each
control is thus max-closed or width two, but box closure hits from the root at zero
while the root loses. So the two promises cannot be mixed per control;
`mixed_scc_false_hit` keeps the false hit on a strongly connected source.

The pins use explicit paths and `omega`; they use no `decide` on semantics.
-/

namespace Minerva.Experiments.FutureEvidence.VectorBoxInvariantExamples

open VectorBoxInvariant

/-- A marking with three counters. -/
def vec3 (a b c : Nat) : Vec 3 := fun k => if k.val = 0 then a else if k.val = 1 then b else c

private theorem vec3_zero (a b c : Nat) : vec3 a b c 0 = a := rfl
private theorem vec3_one (a b c : Nat) : vec3 a b c 1 = b := rfl
private theorem vec3_two (a b c : Nat) : vec3 a b c 2 = c := rfl

private theorem le3 {x y : Vec 3} : x ≤ y ↔ x 0 ≤ y 0 ∧ x 1 ≤ y 1 ∧ x 2 ≤ y 2 := by
  refine ⟨fun h => ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ k => ?_⟩
  obtain ⟨_ | _ | _ | k, hk⟩ := k
  · exact h0
  · exact h1
  · exact h2
  · omega

private theorem ext3 {x y : Vec 3} (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) :
    x = y := by
  funext k
  obtain ⟨_ | _ | _ | k, hk⟩ := k
  · exact h0
  · exact h1
  · exact h2
  · omega

/-! ## A width-two source with a cover that is not directed -/

/-- Seeds `(3,0,0)` and `(0,3,3)` at the target; the edges produce `(1,0,0)` and
`(0,1,0)`. -/
abbrev nonDirected : Source 3 :=
  ⟨2, [⟨0, 1, 0, vec3 1 0 0⟩, ⟨0, 1, 0, vec3 0 1 0⟩],
    fun v => if v = 1 then [vec3 3 0 0, vec3 0 3 3] else []⟩

theorem nonDirected_win_one (x : Vec 3) :
    Win nonDirected 1 x ↔ vec3 3 0 0 ≤ x ∨ vec3 0 3 3 ≤ x := by
  rw [win_iff]
  simp [Covers]

theorem nonDirected_win_zero (x : Vec 3) :
    Win nonDirected 0 x ↔ vec3 2 0 0 ≤ x ∨ vec3 0 2 3 ≤ x := by
  rw [win_iff]
  simp only [Covers, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
    exists_eq_left, nonDirected_win_one]
  simp only [le3, Pi.add_apply, Pi.sub_apply, Pi.zero_apply, vec3_zero, vec3_one, vec3_two]
  simp
  omega

private theorem meet_disjoint : vec3 2 0 0 ⊓ vec3 0 2 3 = 0 ∧ vec3 3 0 0 ⊓ vec3 0 3 3 = 0 :=
  ⟨ext3 rfl rfl rfl, ext3 rfl rfl rfl⟩

/-- Both controls are normalized width two. -/
theorem nonDirected_normW2 (v : Fin 2) : NormW2At nonDirected v := by
  obtain ⟨_ | _ | v, hv⟩ := v
  · exact Or.inr (Or.inr ⟨_, _, Set.ext fun x => nonDirected_win_zero x, meet_disjoint.1⟩)
  · exact Or.inr (Or.inr ⟨_, _, Set.ext fun x => nonDirected_win_one x, meet_disjoint.2⟩)
  · omega

/-- From the root at zero the reachable configurations are the start and the two
arrivals. -/
theorem nonDirected_reachable {c : Fin 2 × Vec 3}
    (h : Relation.ReflTransGen (Step nonDirected) (0, 0) c) :
    c = (0, 0) ∨ c = (1, vec3 1 0 0) ∨ c = (1, vec3 0 1 0) := by
  induction h with
  | refl => exact Or.inl rfl
  | tail _ step ih =>
    obtain ⟨e, mem, src, _, rfl⟩ := step
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases ih with rfl | rfl | rfl
    · rcases mem with rfl | rfl
      · refine Or.inr (Or.inl (Prod.ext rfl (ext3 ?_ ?_ ?_))) <;> rfl
      · refine Or.inr (Or.inr (Prod.ext rfl (ext3 ?_ ?_ ?_))) <;> rfl
    · rcases mem with rfl | rfl <;> exact absurd src (by decide)
    · rcases mem with rfl | rfl <;> exact absurd src (by decide)

/-- No reachable configuration at the target dominates both arrivals. -/
theorem nonDirected_not_directed :
    ¬ ∃ y, Relation.ReflTransGen (Step nonDirected) (0, 0) (1, y) ∧
      vec3 1 0 0 ≤ y ∧ vec3 0 1 0 ≤ y := by
  rintro ⟨y, path, h1, h2⟩
  rcases nonDirected_reachable path with h | h | h <;>
    simp only [Prod.mk.injEq] at h
  · exact absurd h.1 (by decide)
  · have := (le3.1 h2).2.1
    rw [h.2] at this
    exact absurd this (by decide)
  · have := (le3.1 h1).1
    rw [h.2] at this
    exact absurd this (by decide)

/-- Box closure derives the join `(1,1,0)` at the target. -/
theorem nonDirected_deriv_join : Deriv nonDirected 0 0 1 (vec3 1 1 0) := by
  have d1 : Deriv nonDirected 0 0 1 (0 - 0 + vec3 1 0 0) :=
    .transfer ⟨0, 1, 0, vec3 1 0 0⟩ .init List.mem_cons_self rfl le_rfl
  have d2 : Deriv nonDirected 0 0 1 (0 - 0 + vec3 0 1 0) :=
    .transfer ⟨0, 1, 0, vec3 0 1 0⟩ .init (List.mem_cons_of_mem _ List.mem_cons_self) rfl le_rfl
  have eq : (0 - 0 + vec3 1 0 0) ⊔ (0 - 0 + vec3 0 1 0) = vec3 1 1 0 :=
    ext3 rfl rfl rfl
  exact eq ▸ d1.join d2

theorem nonDirected_join_loses : ¬ Win nonDirected 1 (vec3 1 1 0) := by
  rw [nonDirected_win_one, le3, le3]
  simp only [vec3_zero, vec3_one, vec3_two]
  omega

theorem nonDirected_origin_loses : ¬ Win nonDirected 0 0 := by
  rw [nonDirected_win_zero, le3, le3]
  simp only [vec3_zero, vec3_one, vec3_two, Pi.zero_apply]
  omega

/-- The theorem applies: box closure from the root at zero does not hit. -/
theorem nonDirected_no_hit : ¬ Hit nonDirected 0 0 := fun h =>
  nonDirected_origin_loses
    ((win_iff_hit_of_normW2 (by omega) (fun v _ => nonDirected_normW2 v) 0).2 h)

/-! ## The mixed promise gives a false hit -/

/-- Seeds `(1,0,0)` and `(0,1,1)` at the target; the edges produce `(0,1,0)` and
`(0,0,1)`. -/
abbrev mixed : Source 3 :=
  ⟨2, [⟨0, 1, 0, vec3 0 1 0⟩, ⟨0, 1, 0, vec3 0 0 1⟩],
    fun v => if v = 1 then [vec3 1 0 0, vec3 0 1 1] else []⟩

theorem mixed_win_one (x : Vec 3) : Win mixed 1 x ↔ vec3 1 0 0 ≤ x ∨ vec3 0 1 1 ≤ x := by
  rw [win_iff]
  simp [Covers]

/-- The root basis is the three unit vectors. -/
theorem mixed_win_zero (x : Vec 3) : Win mixed 0 x ↔ 1 ≤ x 0 ∨ 1 ≤ x 1 ∨ 1 ≤ x 2 := by
  rw [win_iff]
  simp only [Covers, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
    exists_eq_left, mixed_win_one]
  simp only [le3, Pi.add_apply, Pi.sub_apply, Pi.zero_apply, vec3_zero, vec3_one, vec3_two]
  simp
  omega

/-- The root losing set is `{0}`, so it is max-closed. -/
theorem mixed_root_maxClosed : MaxClosed (Lose mixed 0) := by
  intro x hx y hy
  change ¬ Win mixed 0 _ at hx hy ⊢
  rw [mixed_win_zero] at hx hy ⊢
  simp only [Pi.sup_apply]
  omega

/-- The root is not width two. -/
theorem mixed_root_not_normW2 : ¬ NormW2At mixed 0 := by
  have unit : ∀ x : Vec 3, x ∈ WinSet mixed 0 ↔ 1 ≤ x 0 ∨ 1 ≤ x 1 ∨ 1 ≤ x 2 :=
    mixed_win_zero
  rintro (empty | univ | ⟨p, q, hpq, meet⟩)
  · have := (unit (vec3 1 0 0)).2 (Or.inl le_rfl)
    rw [empty] at this
    exact this
  · have := (unit 0).1 (by rw [univ]; trivial)
    simp only [Pi.zero_apply] at this
    omega
  · have win : ∀ x, (1 ≤ x 0 ∨ 1 ≤ x 1 ∨ 1 ≤ x 2) ↔ p ≤ x ∨ q ≤ x := fun x =>
      (unit x).symm.trans (Set.ext_iff.mp hpq x)
    have w0 := (win (vec3 1 0 0)).1 (Or.inl le_rfl)
    have w1 := (win (vec3 0 1 0)).1 (Or.inr (Or.inl le_rfl))
    have w2 := (win (vec3 0 0 1)).1 (Or.inr (Or.inr le_rfl))
    have l0 := mt (win 0).2
    simp only [le3, vec3_zero, vec3_one, vec3_two, Pi.zero_apply] at w0 w1 w2 l0
    omega

theorem mixed_target_normW2 : NormW2At mixed 1 :=
  Or.inr (Or.inr ⟨_, _, Set.ext fun x => mixed_win_one x, ext3 rfl rfl rfl⟩)

/-- The target losing set is not max-closed. -/
theorem mixed_target_not_maxClosed : ¬ MaxClosed (Lose mixed 1) := by
  intro closed
  have lose : ∀ x : Vec 3, x ∈ Lose mixed 1 ↔ ¬ (vec3 1 0 0 ≤ x ∨ vec3 0 1 1 ≤ x) :=
    fun x => not_congr (mixed_win_one x)
  have h := (lose _).1 (closed (vec3 0 1 0) ((lose _).2 (by
    rw [le3, le3]; simp only [vec3_zero, vec3_one, vec3_two]; omega))
    (vec3 0 0 1) ((lose _).2 (by
    rw [le3, le3]; simp only [vec3_zero, vec3_one, vec3_two]; omega)))
  rw [le3, le3] at h
  simp only [Pi.sup_apply, vec3_zero, vec3_one, vec3_two] at h
  omega

theorem mixed_origin_loses : ¬ Win mixed 0 0 := by
  rw [mixed_win_zero]
  simp only [Pi.zero_apply]
  omega

/-- Box closure joins the two arrivals to `(0,1,1)`, which covers a target seed. -/
theorem mixed_hit : Hit mixed 0 0 := by
  have d1 : Deriv mixed 0 0 1 (0 - 0 + vec3 0 1 0) :=
    .transfer ⟨0, 1, 0, vec3 0 1 0⟩ .init List.mem_cons_self rfl le_rfl
  have d2 : Deriv mixed 0 0 1 (0 - 0 + vec3 0 0 1) :=
    .transfer ⟨0, 1, 0, vec3 0 0 1⟩ .init (List.mem_cons_of_mem _ List.mem_cons_self) rfl le_rfl
  refine ⟨1, _, d1.join d2, vec3 0 1 1, by simp, ?_⟩
  rw [le3]
  simp only [Pi.sup_apply, Pi.add_apply, Pi.sub_apply, Pi.zero_apply, vec3_zero, vec3_one,
    vec3_two]
  omega

/-- Each control is max-closed or width two, yet box closure hits while the root loses.
So the two promises are never mixed per control. -/
theorem mixed_false_hit :
    (∀ v, MaxClosed (Lose mixed v) ∨ NormW2At mixed v) ∧ Hit mixed 0 0 ∧ ¬ Win mixed 0 0 := by
  refine ⟨fun v => ?_, mixed_hit, mixed_origin_loses⟩
  obtain ⟨_ | _ | v, hv⟩ := v
  · exact Or.inl mixed_root_maxClosed
  · exact Or.inr mixed_target_normW2
  · have : mixed.n = 2 := rfl
    omega

end Minerva.Experiments.FutureEvidence.VectorBoxInvariantExamples

/-- info: 'Minerva.Experiments.FutureEvidence.VectorBoxInvariantExamples.vec3' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorBoxInvariantExamples.vec3

/-- info: 'Minerva.Experiments.FutureEvidence.VectorBoxInvariantExamples.nonDirected' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorBoxInvariantExamples.nonDirected

/-- info: 'Minerva.Experiments.FutureEvidence.VectorBoxInvariantExamples.nonDirected_win_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorBoxInvariantExamples.nonDirected_win_one

/-- info: 'Minerva.Experiments.FutureEvidence.VectorBoxInvariantExamples.nonDirected_win_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorBoxInvariantExamples.nonDirected_win_zero

/-- info: 'Minerva.Experiments.FutureEvidence.VectorBoxInvariantExamples.nonDirected_normW2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorBoxInvariantExamples.nonDirected_normW2

/-- info: 'Minerva.Experiments.FutureEvidence.VectorBoxInvariantExamples.nonDirected_reachable' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorBoxInvariantExamples.nonDirected_reachable

/-- info: 'Minerva.Experiments.FutureEvidence.VectorBoxInvariantExamples.nonDirected_not_directed' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorBoxInvariantExamples.nonDirected_not_directed

/-- info: 'Minerva.Experiments.FutureEvidence.VectorBoxInvariantExamples.nonDirected_deriv_join' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorBoxInvariantExamples.nonDirected_deriv_join

/-- info: 'Minerva.Experiments.FutureEvidence.VectorBoxInvariantExamples.nonDirected_join_loses' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorBoxInvariantExamples.nonDirected_join_loses

/-- info: 'Minerva.Experiments.FutureEvidence.VectorBoxInvariantExamples.nonDirected_origin_loses' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorBoxInvariantExamples.nonDirected_origin_loses

/-- info: 'Minerva.Experiments.FutureEvidence.VectorBoxInvariantExamples.nonDirected_no_hit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorBoxInvariantExamples.nonDirected_no_hit

/-- info: 'Minerva.Experiments.FutureEvidence.VectorBoxInvariantExamples.mixed' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorBoxInvariantExamples.mixed

/-- info: 'Minerva.Experiments.FutureEvidence.VectorBoxInvariantExamples.mixed_win_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorBoxInvariantExamples.mixed_win_one

/-- info: 'Minerva.Experiments.FutureEvidence.VectorBoxInvariantExamples.mixed_win_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorBoxInvariantExamples.mixed_win_zero

/-- info: 'Minerva.Experiments.FutureEvidence.VectorBoxInvariantExamples.mixed_root_maxClosed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorBoxInvariantExamples.mixed_root_maxClosed

/-- info: 'Minerva.Experiments.FutureEvidence.VectorBoxInvariantExamples.mixed_root_not_normW2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorBoxInvariantExamples.mixed_root_not_normW2

/-- info: 'Minerva.Experiments.FutureEvidence.VectorBoxInvariantExamples.mixed_target_normW2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorBoxInvariantExamples.mixed_target_normW2

/-- info: 'Minerva.Experiments.FutureEvidence.VectorBoxInvariantExamples.mixed_target_not_maxClosed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorBoxInvariantExamples.mixed_target_not_maxClosed

/-- info: 'Minerva.Experiments.FutureEvidence.VectorBoxInvariantExamples.mixed_origin_loses' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorBoxInvariantExamples.mixed_origin_loses

/-- info: 'Minerva.Experiments.FutureEvidence.VectorBoxInvariantExamples.mixed_hit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorBoxInvariantExamples.mixed_hit

/-- info: 'Minerva.Experiments.FutureEvidence.VectorBoxInvariantExamples.mixed_false_hit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorBoxInvariantExamples.mixed_false_hit

/-!
# The mixed false hit breaks the direction rule

 N10 (report lines 527-549; audit O39 S2). In `mixed` the root is not normalized
width two, so a valid tag makes it untagged (M). The target losing set is not
max-closed, so a valid tag makes it tagged (W). Both edges go from the root to the
target, so every tag that satisfies the local premises of `win_iff_hit_of_compatible`
violates its direction premise. The false hit is thus outside the compatible class.
-/

namespace Minerva.Experiments.FutureEvidence.VectorBoxInvariantExamples

open VectorBoxInvariant

/-- Every tag that meets the local premises on the cone of the root has an edge from
an untagged to a tagged control. -/
theorem mixed_false_hit_violates_dir (tag : Fin mixed.n → Bool)
    (w : ∀ v, Reach mixed 0 v → tag v → NormW2At mixed v)
    (m : ∀ v, Reach mixed 0 v → ¬ tag v → MaxClosed (Lose mixed v)) :
    ∃ e ∈ mixed.edges, ¬ tag e.src ∧ tag e.dst := by
  have t0 : ¬ tag 0 := fun h => mixed_root_not_normW2 (w 0 .refl h)
  have r1 : Reach mixed 0 1 := .single ⟨_, List.mem_cons_self, rfl, rfl⟩
  have t1 : tag 1 := by
    by_contra h
    exact mixed_target_not_maxClosed (m 1 r1 h)
  exact ⟨_, List.mem_cons_self, t0, t1⟩

end Minerva.Experiments.FutureEvidence.VectorBoxInvariantExamples

/-- info: 'Minerva.Experiments.FutureEvidence.VectorBoxInvariantExamples.mixed_false_hit_violates_dir' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorBoxInvariantExamples.mixed_false_hit_violates_dir

/-!
# A genuine mixed strongly connected source

 (report lines 719-729; audit G5). `mixedScc` is `mixed` with a return edge from
the target to the root that consumes `(1,0,0)` and produces zero. The control graph is
strongly connected. The new predecessors at the target of the three root basis points
are `(2,0,0)`, `(1,1,0)` and `(1,0,1)`; the seed `(1,0,0)` is below each, so neither
basis changes. The root keeps the basis of the three unit vectors (max-closed losing set
`{0}`, not width two) and the target keeps `{(1,0,0), (0,1,1)}` (width two, losing set
not max-closed). Box closure joins the two arrivals at the target and hits from the root
at zero, while the root loses (`mixed_scc_false_hit`). So a Mixed source need not have
homogeneous strongly connected components, and graph strong connectivity does not
remove the false hit.

The winning sets come from one invariant: the candidate winning sets hold the seeds and
are closed under a backward step along each of the three edges (`mixedScc_win`).
-/

namespace Minerva.Experiments.FutureEvidence.VectorBoxInvariantExamples

open VectorBoxInvariant

/-- `mixed` with a return edge `1 → 0` that consumes `(1,0,0)` and produces zero. -/
abbrev mixedScc : Source 3 :=
  ⟨2, [⟨0, 1, 0, vec3 0 1 0⟩, ⟨0, 1, 0, vec3 0 0 1⟩, ⟨1, 0, vec3 1 0 0, 0⟩],
    fun v => if v = 1 then [vec3 1 0 0, vec3 0 1 1] else []⟩

/-- The candidate winning sets: the unit thresholds at the root, the target basis at the
target. -/
private def good (v : Fin 2) (x : Vec 3) : Prop :=
  (v = 0 → 1 ≤ x 0 ∨ 1 ≤ x 1 ∨ 1 ≤ x 2) ∧ (v = 1 → 1 ≤ x 0 ∨ (1 ≤ x 1 ∧ 1 ≤ x 2))

private theorem good_of_win {c : Fin mixedScc.n × Vec 3} (h : Win mixedScc c.1 c.2) :
    good c.1 c.2 := by
  obtain ⟨f, path, cover⟩ := h
  have key : ∀ {g : Fin mixedScc.n × Vec 3}, Relation.ReflTransGen (Step mixedScc) g f →
      good g.1 g.2 := by
    intro g p
    induction p using Relation.ReflTransGen.head_induction_on with
    | refl =>
      obtain ⟨⟨_ | _ | v, hv⟩, x⟩ := f
      · obtain ⟨s, mem, _⟩ := cover
        simp at mem
      · obtain ⟨s, mem, le⟩ := cover
        have hs : s = vec3 1 0 0 ∨ s = vec3 0 1 1 := by simpa using mem
        have l := le3.1 le
        refine ⟨fun h => by simp [Fin.ext_iff] at h, fun _ => ?_⟩
        dsimp only
        rcases hs with rfl | rfl <;>
          simp only [vec3_zero, vec3_one, vec3_two] at l <;> omega
      · have : mixedScc.n = 2 := rfl
        omega
    | @head a b step _ ih =>
      obtain ⟨e, mem, src, guard, rfl⟩ := step
      obtain ⟨v, x⟩ := a
      change e.src = v at src
      subst src
      obtain ⟨i0, i1⟩ := ih
      have g := le3.1 guard
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl <;> dsimp only at i0 i1 g ⊢
      · have h := i1 rfl
        simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply, vec3_zero, vec3_one,
          vec3_two] at h
        exact ⟨fun _ => by omega, fun h => absurd h (by decide)⟩
      · have h := i1 rfl
        simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply, vec3_zero, vec3_one,
          vec3_two] at h
        exact ⟨fun _ => by omega, fun h => absurd h (by decide)⟩
      · simp only [vec3_zero, vec3_one, vec3_two] at g
        exact ⟨fun h => absurd h (by decide), fun _ => by omega⟩
  exact key path

private theorem win_target_of {x : Vec 3} (h : 1 ≤ x 0 ∨ (1 ≤ x 1 ∧ 1 ≤ x 2)) :
    Win mixedScc 1 x := by
  rcases h with h | ⟨h1, h2⟩
  · exact win_of_covers ⟨vec3 1 0 0, by simp, le3.2 ⟨h, Nat.zero_le _, Nat.zero_le _⟩⟩
  · exact win_of_covers ⟨vec3 0 1 1, by simp, le3.2 ⟨Nat.zero_le _, h1, h2⟩⟩

/-- The winning sets: the three unit thresholds at the root, the basis
`{(1,0,0), (0,1,1)}` at the target. -/
theorem mixedScc_win (x : Vec 3) :
    (Win mixedScc 0 x ↔ 1 ≤ x 0 ∨ 1 ≤ x 1 ∨ 1 ≤ x 2) ∧
      (Win mixedScc 1 x ↔ 1 ≤ x 0 ∨ (1 ≤ x 1 ∧ 1 ≤ x 2)) := by
  refine ⟨⟨fun h => (good_of_win (c := (0, x)) h).1 rfl, fun h => ?_⟩,
    ⟨fun h => (good_of_win (c := (1, x)) h).2 rfl, win_target_of⟩⟩
  have e1 : ⟨0, 1, 0, vec3 0 1 0⟩ ∈ mixedScc.edges := List.mem_cons_self
  have e2 : ⟨0, 1, 0, vec3 0 0 1⟩ ∈ mixedScc.edges :=
    List.mem_cons_of_mem _ List.mem_cons_self
  rcases h with h | h | h
  · refine win_of_step (c := (0, x)) (c' := (1, x - 0 + vec3 0 1 0))
      ⟨_, e1, rfl, fun _ => Nat.zero_le _, rfl⟩ (win_target_of (Or.inl ?_))
    simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply, vec3_zero]
    omega
  · refine win_of_step (c := (0, x)) (c' := (1, x - 0 + vec3 0 0 1))
      ⟨_, e2, rfl, fun _ => Nat.zero_le _, rfl⟩ (win_target_of (Or.inr ⟨?_, ?_⟩)) <;>
    simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply, vec3_one, vec3_two] <;> omega
  · refine win_of_step (c := (0, x)) (c' := (1, x - 0 + vec3 0 1 0))
      ⟨_, e1, rfl, fun _ => Nat.zero_le _, rfl⟩ (win_target_of (Or.inr ⟨?_, ?_⟩)) <;>
    simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply, vec3_one, vec3_two] <;> omega

/-- The root losing set is `{0}`, so it is max-closed. -/
theorem mixedScc_root_maxClosed : MaxClosed (Lose mixedScc 0) := by
  intro x hx y hy
  change ¬ Win mixedScc 0 _ at hx hy ⊢
  rw [(mixedScc_win _).1] at hx hy ⊢
  simp only [Pi.sup_apply]
  omega

/-- The root is not width two. -/
theorem mixedScc_root_not_normW2 : ¬ NormW2At mixedScc 0 := by
  have unit : ∀ x : Vec 3, x ∈ WinSet mixedScc 0 ↔ 1 ≤ x 0 ∨ 1 ≤ x 1 ∨ 1 ≤ x 2 :=
    fun x => (mixedScc_win x).1
  rintro (empty | univ | ⟨p, q, hpq, meet⟩)
  · have := (unit (vec3 1 0 0)).2 (Or.inl le_rfl)
    rw [empty] at this
    exact this
  · have := (unit 0).1 (by rw [univ]; trivial)
    simp only [Pi.zero_apply] at this
    omega
  · have win : ∀ x, (1 ≤ x 0 ∨ 1 ≤ x 1 ∨ 1 ≤ x 2) ↔ p ≤ x ∨ q ≤ x := fun x =>
      (unit x).symm.trans (Set.ext_iff.mp hpq x)
    have w0 := (win (vec3 1 0 0)).1 (Or.inl le_rfl)
    have w1 := (win (vec3 0 1 0)).1 (Or.inr (Or.inl le_rfl))
    have w2 := (win (vec3 0 0 1)).1 (Or.inr (Or.inr le_rfl))
    have l0 := mt (win 0).2
    simp only [le3, vec3_zero, vec3_one, vec3_two, Pi.zero_apply] at w0 w1 w2 l0
    omega

/-- The target is normalized width two. -/
theorem mixedScc_target_normW2 : NormW2At mixedScc 1 := by
  refine Or.inr (Or.inr ⟨vec3 1 0 0, vec3 0 1 1, Set.ext fun x => ?_, ?_⟩)
  · change Win mixedScc 1 x ↔ vec3 1 0 0 ≤ x ∨ vec3 0 1 1 ≤ x
    rw [(mixedScc_win x).2, le3, le3]
    simp only [vec3_zero, vec3_one, vec3_two]
    omega
  · funext k
    obtain ⟨_ | _ | _ | k, hk⟩ := k
    · rfl
    · rfl
    · rfl
    · omega

/-- The target losing set is not max-closed. -/
theorem mixedScc_target_not_maxClosed : ¬ MaxClosed (Lose mixedScc 1) := by
  intro closed
  have lose : ∀ x : Vec 3, x ∈ Lose mixedScc 1 ↔ ¬ (1 ≤ x 0 ∨ (1 ≤ x 1 ∧ 1 ≤ x 2)) :=
    fun x => not_congr (mixedScc_win x).2
  have h := (lose _).1 (closed (vec3 0 1 0) ((lose _).2 (by
    simp only [vec3_zero, vec3_one, vec3_two]; omega))
    (vec3 0 0 1) ((lose _).2 (by
    simp only [vec3_zero, vec3_one, vec3_two]; omega)))
  simp only [Pi.sup_apply, vec3_zero, vec3_one, vec3_two] at h
  omega

/-- Box closure joins the two arrivals to `(0,1,1)`, which covers a target seed. -/
theorem mixedScc_hit : Hit mixedScc 0 0 := by
  have d1 : Deriv mixedScc 0 0 1 (0 - 0 + vec3 0 1 0) :=
    .transfer ⟨0, 1, 0, vec3 0 1 0⟩ .init List.mem_cons_self rfl le_rfl
  have d2 : Deriv mixedScc 0 0 1 (0 - 0 + vec3 0 0 1) :=
    .transfer ⟨0, 1, 0, vec3 0 0 1⟩ .init (List.mem_cons_of_mem _ List.mem_cons_self) rfl le_rfl
  refine ⟨1, _, d1.join d2, vec3 0 1 1, by simp, ?_⟩
  rw [le3]
  simp only [Pi.sup_apply, Pi.add_apply, Pi.sub_apply, Pi.zero_apply, vec3_zero, vec3_one,
    vec3_two]
  omega

/-- The genuine mixed strongly connected source (report line 721). The root and the
target reach each other, the root losing set is max-closed, the target is normalized
width two, and box closure hits from the root at zero while the root loses. -/
theorem mixed_scc_false_hit :
    (Reach mixedScc 0 1 ∧ Reach mixedScc 1 0) ∧ MaxClosed (Lose mixedScc 0) ∧
      NormW2At mixedScc 1 ∧ Hit mixedScc 0 0 ∧ ¬ Win mixedScc 0 0 := by
  refine ⟨⟨.single ⟨_, List.mem_cons_self, rfl, rfl⟩,
    .single ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), rfl, rfl⟩⟩,
    mixedScc_root_maxClosed, mixedScc_target_normW2, mixedScc_hit, ?_⟩
  rw [(mixedScc_win 0).1]
  simp only [Pi.zero_apply]
  omega

/-- Each control has one exclusive type: the root is max-closed and not width two, the
target is width two and not max-closed. -/
theorem mixed_scc_exclusive :
    (MaxClosed (Lose mixedScc 0) ∧ ¬ NormW2At mixedScc 0) ∧
      (NormW2At mixedScc 1 ∧ ¬ MaxClosed (Lose mixedScc 1)) :=
  ⟨⟨mixedScc_root_maxClosed, mixedScc_root_not_normW2⟩,
    ⟨mixedScc_target_normW2, mixedScc_target_not_maxClosed⟩⟩

end Minerva.Experiments.FutureEvidence.VectorBoxInvariantExamples

/-- info: 'Minerva.Experiments.FutureEvidence.VectorBoxInvariantExamples.mixedScc' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorBoxInvariantExamples.mixedScc

/-- info: 'Minerva.Experiments.FutureEvidence.VectorBoxInvariantExamples.mixedScc_win' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorBoxInvariantExamples.mixedScc_win

/-- info: 'Minerva.Experiments.FutureEvidence.VectorBoxInvariantExamples.mixedScc_root_maxClosed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorBoxInvariantExamples.mixedScc_root_maxClosed

/-- info: 'Minerva.Experiments.FutureEvidence.VectorBoxInvariantExamples.mixedScc_root_not_normW2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorBoxInvariantExamples.mixedScc_root_not_normW2

/-- info: 'Minerva.Experiments.FutureEvidence.VectorBoxInvariantExamples.mixedScc_target_normW2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorBoxInvariantExamples.mixedScc_target_normW2

/-- info: 'Minerva.Experiments.FutureEvidence.VectorBoxInvariantExamples.mixedScc_target_not_maxClosed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorBoxInvariantExamples.mixedScc_target_not_maxClosed

/-- info: 'Minerva.Experiments.FutureEvidence.VectorBoxInvariantExamples.mixedScc_hit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorBoxInvariantExamples.mixedScc_hit

/-- info: 'Minerva.Experiments.FutureEvidence.VectorBoxInvariantExamples.mixed_scc_false_hit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorBoxInvariantExamples.mixed_scc_false_hit

/-- info: 'Minerva.Experiments.FutureEvidence.VectorBoxInvariantExamples.mixed_scc_exclusive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorBoxInvariantExamples.mixed_scc_exclusive
