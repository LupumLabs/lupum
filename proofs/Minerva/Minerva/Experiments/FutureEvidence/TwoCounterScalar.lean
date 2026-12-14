import Minerva.Experiments.FutureEvidence.TwoCounterActivation

/-!
# Computed coordinate minima for two-counter sources

The scalar minima (report lines 173-220) and (lines 309-322). `proj₁`
keeps the control graph and the first coordinate of every consume, produce and seed;
the second coordinate is zero. `proj₂` is `proj₁` of the coordinate swap. A projected
win lifts to a full win: along one finite path, the omitted coordinate is chosen above
the finitely many consumes (`win_of_win_proj`). So the scalar threshold of `proj₁` is
the least first coordinate of a winning marking.

In a projected source every `Deriv` label is a reachable marking: the second coordinate
stays zero, and the join of two first coordinates is one of them. So `activatedHit`
decides projected winning with no width promise and no minima premise
(`scalarWins_iff`). At a coreachable control a seed control is graph-reachable, the
reach rounds are stable after `n` rounds, and the projected marking
`(bound S, 0)` wins, with `bound S = T + n * M` (`win_proj_of_bound`). A binary search
over `[0, bound S]` with fuel `Nat.log2 (bound S) + 1` finds the threshold; each probe
calls `activatedHit` once. No loop is bounded by a magnitude.

`minima` replaces the classical `exists_minima` of `TwoCounterBoxClosure`:
`isMinima_minima` proves `IsMinima` at every control. `winB` decides `Win` under the
forward-cone promise. The minima table is a list, so each entry is evaluated once.
-/

namespace Minerva.Experiments.FutureEvidence.TwoCounterScalar

open TwoCounterBackwardBasis TwoCounterActivation

/-! ## Coordinate swap -/

def swapEdge {n : Nat} (e : Edge n) : Edge n := ⟨e.src, e.dst, e.a.swap, e.b.swap⟩

/-- The same controls, edges and seeds with the two coordinates exchanged. -/
def swap (S : Source) : Source :=
  ⟨S.n, S.edges.map swapEdge, fun v => (S.seeds v).map Prod.swap⟩

variable {S : Source}

theorem step_swap {c d : Fin S.n × (Nat × Nat)} (h : Step S c d) :
    Step (swap S) (c.1, c.2.swap) (d.1, d.2.swap) := by
  obtain ⟨e, mem, src, guard, rfl⟩ := h
  exact ⟨swapEdge e, List.mem_map_of_mem mem, src, Prod.swap_le_swap.2 guard, rfl⟩

theorem step_of_step_swap {c d : Fin S.n × (Nat × Nat)} (h : Step (swap S) c d) :
    Step S (c.1, c.2.swap) (d.1, d.2.swap) := by
  obtain ⟨e', mem', src, guard, rfl⟩ := h
  obtain ⟨e, mem, rfl⟩ := List.mem_map.mp mem'
  refine ⟨e, mem, src, ?_, rfl⟩
  simp only [swapEdge, Prod.le_def, Prod.fst_swap, Prod.snd_swap] at guard ⊢
  exact ⟨guard.2, guard.1⟩

theorem win_swap_iff {v : Fin S.n} {x : Nat × Nat} : Win (swap S) v x.swap ↔ Win S v x := by
  constructor
  · rintro ⟨d, path, s', mem', le⟩
    obtain ⟨s, mem, rfl⟩ := List.mem_map.mp mem'
    have p := path.lift (fun c : Fin S.n × (Nat × Nat) => (c.1, c.2.swap))
      (fun _ _ h => step_of_step_swap h)
    simp only [Prod.swap_swap] at p
    exact ⟨(d.1, d.2.swap), p, s, mem, by simpa using Prod.swap_le_swap.2 le⟩
  · rintro ⟨d, path, s, mem, le⟩
    exact ⟨(d.1, d.2.swap), path.lift (fun c : Fin S.n × (Nat × Nat) => (c.1, c.2.swap))
      (fun _ _ h => step_swap h), s.swap, List.mem_map_of_mem mem, Prod.swap_le_swap.2 le⟩

theorem coreachable_swap {v : Fin S.n} : Coreachable (swap S) v ↔ Coreachable S v :=
  ⟨fun ⟨x, h⟩ => ⟨x.swap, win_swap_iff.1 (by simpa using h)⟩,
    fun ⟨x, h⟩ => ⟨x.swap, win_swap_iff.2 h⟩⟩

/-! ## Projection -/

def projEdge {n : Nat} (e : Edge n) : Edge n := ⟨e.src, e.dst, (e.a.1, 0), (e.b.1, 0)⟩

/-- The first coordinate of every consume, produce and seed; the second is zero. -/
def proj₁ (S : Source) : Source :=
  ⟨S.n, S.edges.map projEdge, fun v => (S.seeds v).map fun s => (s.1, 0)⟩

/-- The second coordinate, moved to the first position. -/
def proj₂ (S : Source) : Source := proj₁ (swap S)

theorem step_proj {c d : Fin S.n × (Nat × Nat)} (h : Step S c d) :
    Step (proj₁ S) (c.1, (c.2.1, 0)) (d.1, (d.2.1, 0)) := by
  obtain ⟨e, mem, src, guard, rfl⟩ := h
  refine ⟨projEdge e, List.mem_map_of_mem mem, src, ⟨guard.1, le_rfl⟩, ?_⟩
  simp only [projEdge, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
    true_and]

/-- Project a full winning path. -/
theorem win_proj_of_win {v : Fin S.n} {x : Nat × Nat} (h : Win S v x) :
    Win (proj₁ S) v (x.1, 0) := by
  obtain ⟨d, path, s, mem, le⟩ := h
  exact ⟨(d.1, (d.2.1, 0)), path.lift (fun c : Fin S.n × (Nat × Nat) => (c.1, (c.2.1, 0)))
    (fun _ _ h => step_proj h), (s.1, 0), List.mem_map_of_mem mem, le.1, le_rfl⟩

/-- Lift a projected winning path. The second coordinate is chosen backwards along the
path: at each edge, its consume plus the value that the rest of the path needs. -/
theorem win_of_win_proj {v : Fin S.n} {x : Nat × Nat} (h : Win (proj₁ S) v x) :
    ∃ y, Win S v (x.1, y) := by
  obtain ⟨d, path, cover⟩ := h
  have key : ∀ {c : Fin S.n × (Nat × Nat)}, Relation.ReflTransGen (Step (proj₁ S)) c d →
      ∃ y, Win S c.1 (c.2.1, y) := by
    intro c p
    induction p using Relation.ReflTransGen.head_induction_on with
    | refl =>
      obtain ⟨s', mem', le⟩ := cover
      obtain ⟨s, mem, rfl⟩ := List.mem_map.mp mem'
      exact ⟨s.2, win_of_covers S ⟨s, mem, le.1, le_rfl⟩⟩
    | @head c c' step _ ih =>
      obtain ⟨y', w⟩ := ih
      obtain ⟨e', mem', src, guard, rfl⟩ := step
      obtain ⟨e, mem, rfl⟩ := List.mem_map.mp mem'
      refine ⟨e.a.2 + y', win_of_step S (c := (c.1, (c.2.1, e.a.2 + y')))
        ⟨e, mem, src, ⟨guard.1, Nat.le_add_right _ _⟩, rfl⟩ (win_mono S w ?_)⟩
      simp only [projEdge, Prod.le_def, Prod.fst_add, Prod.snd_add, Prod.fst_sub,
        Prod.snd_sub]
      omega
  exact key path

/-- The second coordinate of a projected marking is irrelevant. -/
theorem win_proj_snd {v : Fin S.n} {z y : Nat} :
    Win (proj₁ S) v (z, y) ↔ Win (proj₁ S) v (z, 0) :=
  ⟨fun h => let ⟨_, w⟩ := win_of_win_proj h; win_proj_of_win w,
    fun h => win_mono _ h ⟨le_rfl, Nat.zero_le _⟩⟩

theorem coreachable_proj {v : Fin S.n} : Coreachable (proj₁ S) v ↔ Coreachable S v :=
  ⟨fun ⟨_, h⟩ => let ⟨_, w⟩ := win_of_win_proj h; ⟨_, w⟩,
    fun ⟨_, h⟩ => ⟨_, win_proj_of_win h⟩⟩

/-! ## Scalar exactness -/

/-- In a source whose second coordinates are zero, a `Deriv` label from a marking with
second coordinate zero is a reachable marking with second coordinate zero. -/
private theorem reach_of_deriv_flat {T : Source} (flat : ∀ e ∈ T.edges, e.a.2 = 0 ∧ e.b.2 = 0)
    {r : Fin T.n} {z : Nat} {v : Fin T.n} {u : Nat × Nat} (d : Deriv T r (z, 0) v u) :
    u.2 = 0 ∧ Relation.ReflTransGen (Step T) (r, (z, 0)) (v, u) := by
  induction d with
  | init => exact ⟨rfl, .refl⟩
  | @transfer v u e _ mem src guard ih =>
    obtain ⟨zero, path⟩ := ih
    refine ⟨?_, path.tail ⟨e, mem, src, guard, rfl⟩⟩
    obtain ⟨a, b⟩ := flat e mem
    simp only [Prod.snd_add, Prod.snd_sub, zero, a, b]
  | @join v u u' _ _ ih ih' =>
    obtain ⟨z1, p1⟩ := ih
    obtain ⟨z2, p2⟩ := ih'
    by_cases le : u.1 ≤ u'.1
    · have eq : u ⊔ u' = u' := by
        simp only [Prod.ext_iff, Prod.fst_sup, Prod.snd_sup, z1, z2]
        omega
      rw [eq]
      exact ⟨z2, p2⟩
    · have eq : u ⊔ u' = u := by
        simp only [Prod.ext_iff, Prod.fst_sup, Prod.snd_sup, z1, z2]
        omega
      rw [eq]
      exact ⟨z1, p1⟩

/-- Projected box hits are exact. No width promise and no minima premise. -/
theorem hit_proj_iff_win {v : Fin S.n} {z : Nat} :
    Hit (proj₁ S) v (z, 0) ↔ Win (proj₁ S) v (z, 0) :=
  ⟨fun ⟨w, u, d, cover⟩ => ⟨(w, u), (reach_of_deriv_flat (fun e mem => by
    obtain ⟨e0, _, rfl⟩ := List.mem_map.mp mem
    exact ⟨rfl, rfl⟩) d).2, cover⟩, hit_of_win⟩

theorem scalarWins_iff {v : Fin S.n} {z : Nat} :
    activatedHit (proj₁ S) v (z, 0) = true ↔ Win (proj₁ S) v (z, 0) :=
  (activatedHit_iff _ _ _).trans hit_proj_iff_win

theorem scalarWins_mono {v : Fin S.n} {z z' : Nat}
    (h : activatedHit (proj₁ S) v (z, 0) = true) (le : z ≤ z') :
    activatedHit (proj₁ S) v (z', 0) = true :=
  scalarWins_iff.2 (win_mono _ (scalarWins_iff.1 h) ⟨le, le_rfl⟩)

/-! ## The threshold range -/

private theorem le_foldr_max {l : List Nat} {x : Nat} (h : x ∈ l) : x ≤ l.foldr max 0 := by
  induction l with
  | nil => cases h
  | cons y l ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_max_left _ _
    · exact le_trans (ih h) (Nat.le_max_right _ _)

variable (S) in
/-- `M`: the largest consume or produce coordinate. -/
def maxStep : Nat := (S.edges.map fun e => max (max e.a.1 e.a.2) (max e.b.1 e.b.2)).foldr max 0

variable (S) in
/-- `T`: the largest seed coordinate. -/
def maxSeed : Nat :=
  ((List.finRange S.n).flatMap fun v => (S.seeds v).map fun s => max s.1 s.2).foldr max 0

variable (S) in
/-- Every finite scalar threshold lies in `[0, bound S]`. -/
def bound : Nat := maxSeed S + S.n * maxStep S

private theorem consume_le {e : Edge S.n} (mem : e ∈ S.edges) : e.a.1 ≤ maxStep S :=
  le_trans (le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))
    (le_foldr_max (List.mem_map_of_mem (f := fun e : Edge S.n =>
      max (max e.a.1 e.a.2) (max e.b.1 e.b.2)) mem))

private theorem seed_le {v : Fin S.n} {s : Nat × Nat} (mem : s ∈ S.seeds v) :
    s.1 ≤ maxSeed S :=
  le_trans (Nat.le_max_left _ _) (le_foldr_max (List.mem_flatMap.2
    ⟨v, List.mem_finRange v, List.mem_map_of_mem (f := fun s : Nat × Nat => max s.1 s.2) mem⟩))

variable (S) in
/-- A seed control is graph-reachable in at most `k` edges. -/
private def Near : Nat → Fin S.n → Prop
  | 0, v => S.seeds v ≠ []
  | k + 1, v => Near k v ∨ ∃ e ∈ S.edges, e.src = v ∧ Near k e.dst

private theorem win_of_near :
    ∀ k v, Near S k v → Win (proj₁ S) v (maxSeed S + k * maxStep S, 0)
  | 0, v, h => by
    obtain ⟨s, mem⟩ := List.exists_mem_of_ne_nil _ h
    refine win_of_covers _ ⟨(s.1, 0), List.mem_map_of_mem mem, ?_, le_rfl⟩
    have := seed_le mem
    change s.1 ≤ maxSeed S + 0 * maxStep S
    omega
  | k + 1, v, Or.inl h =>
    win_mono _ (win_of_near k v h) ⟨Nat.add_le_add_left
      (Nat.mul_le_mul_right _ (Nat.le_succ k)) _, le_rfl⟩
  | k + 1, v, Or.inr ⟨e, mem, src, h⟩ => by
    have w := win_of_near k e.dst h
    have a := consume_le mem
    have succ : (k + 1) * maxStep S = k * maxStep S + maxStep S := Nat.succ_mul k _
    refine win_of_step (proj₁ S) (c := (v, (maxSeed S + (k + 1) * maxStep S, 0)))
      ⟨projEdge e, List.mem_map_of_mem mem, src, ⟨?_, le_rfl⟩, rfl⟩ (win_mono _ w ?_)
    · change e.a.1 ≤ maxSeed S + (k + 1) * maxStep S
      omega
    · simp only [projEdge, Prod.le_def, Prod.fst_add, Prod.snd_add, Prod.fst_sub,
        Prod.snd_sub]
      omega

private theorem near_of_win {v : Fin S.n} {x : Nat × Nat} (h : Win (proj₁ S) v x) :
    ∃ k, Near S k v := by
  obtain ⟨d, path, s', mem', _⟩ := h
  have key : ∀ {c : Fin S.n × (Nat × Nat)}, Relation.ReflTransGen (Step (proj₁ S)) c d →
      ∃ k, Near S k c.1 := by
    intro c p
    induction p using Relation.ReflTransGen.head_induction_on with
    | refl =>
      obtain ⟨s, mem, _⟩ := List.mem_map.mp mem'
      exact ⟨0, List.ne_nil_of_mem mem⟩
    | head step _ ih =>
      obtain ⟨k, hk⟩ := ih
      obtain ⟨e', mem'', src, _, rfl⟩ := step
      obtain ⟨e, mem, rfl⟩ := List.mem_map.mp mem''
      exact ⟨k + 1, Or.inr ⟨e, mem, src, hk⟩⟩
  exact key path

private theorem near_mono {k k' : Nat} (le : k ≤ k') {v : Fin S.n} (h : Near S k v) :
    Near S k' v := by
  induction le with
  | refl => exact h
  | step _ ih => exact Or.inl ih

/-- A chain of predecessors, read backwards from round `K`. -/
private theorem chain {n : Nat} (P : Nat → Fin n → Prop) (E : Nat → Fin n → Prop)
    (back : ∀ k v, P (k + 1) v → ∃ u, P k u ∧ E k u) :
    ∀ K v, P K v → ∃ g : Nat → Fin n, g K = v ∧ ∀ t < K, P t (g t) ∧ E t (g t) := by
  intro K
  induction K with
  | zero => intro v _; exact ⟨fun _ => v, rfl, fun t lt => absurd lt (Nat.not_lt_zero _)⟩
  | succ K ih =>
    intro v h
    obtain ⟨u, pu, eu⟩ := back K v h
    obtain ⟨g, gK, hg⟩ := ih u pu
    refine ⟨fun t => if t = K + 1 then v else g t, by simp, fun t lt => ?_⟩
    have ne : t ≠ K + 1 := by omega
    simp only [ne, if_false]
    rcases Nat.lt_succ_iff_lt_or_eq.mp lt with lt | rfl
    · exact hg t lt
    · rw [gK]
      exact ⟨pu, eu⟩

/-- Pigeonhole: `n + 1` rounds over `n` controls repeat a control. -/
private theorem repeat_control {n : Nat} (g : Nat → Fin n) :
    ∃ p q, p < q ∧ q ≤ n ∧ g p = g q := by
  obtain ⟨x, y, ne, eq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (n + 1) => g i) (by simp)
  have nv : x.val ≠ y.val := fun h => ne (Fin.ext h)
  rcases Nat.lt_or_gt_of_ne nv with lt | lt
  · exact ⟨x, y, lt, Nat.lt_succ_iff.mp y.isLt, eq⟩
  · exact ⟨y, x, lt, Nat.lt_succ_iff.mp x.isLt, eq.symm⟩

/-- The reach rounds are stable after `n` rounds. -/
private theorem near_stable {v : Fin S.n} (h : Near S (S.n + 1) v) : Near S S.n v := by
  by_contra fresh
  let P : Nat → Fin S.n → Prop := fun k v => match k with
    | 0 => True
    | k + 1 => Near S (k + 1) v ∧ ¬ Near S k v
  have back : ∀ k v, P (k + 1) v → ∃ u, P k u ∧ Near S k u := by
    intro k v ⟨now, before⟩
    rcases now with old | ⟨e, mem, src, near⟩
    · exact absurd old before
    refine ⟨e.dst, ?_, near⟩
    cases k with
    | zero => trivial
    | succ k => exact ⟨near, fun old => before (Or.inr ⟨e, mem, src, old⟩)⟩
  obtain ⟨g, gK, hg⟩ := chain P (fun k u => Near S k u) back (S.n + 1) v ⟨h, fresh⟩
  obtain ⟨p, q, lt, le, eq⟩ := repeat_control g
  obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
  have pq := (hg (q' + 1) (by omega)).1
  have fp := (hg p (by omega)).2
  rw [eq] at fp
  exact pq.2 (near_mono (by omega) fp)

private theorem near_le_n : ∀ j {v : Fin S.n}, Near S (S.n + j) v → Near S S.n v
  | 0, _, h => h
  | j + 1, v, h => by
    apply near_stable
    rcases h with old | ⟨e, mem, src, near⟩
    · exact Or.inl (near_le_n j old)
    · exact Or.inr ⟨e, mem, src, near_le_n j near⟩

private theorem near_n {k : Nat} {v : Fin S.n} (h : Near S k v) : Near S S.n v := by
  rcases Nat.le_total k S.n with le | le
  · exact near_mono le h
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le le
    exact near_le_n j h

/-- At a coreachable control the projected marking `(bound S, 0)` wins. -/
theorem win_proj_of_bound {v : Fin S.n} (h : Coreachable (proj₁ S) v) :
    Win (proj₁ S) v (bound S, 0) :=
  let ⟨_, w⟩ := h
  let ⟨_, hk⟩ := near_of_win w
  win_of_near _ _ (near_n hk)

/-! ## Binary search -/

/-- Bisect `[lo, hi]` for at most `fuel` probes; one call of `p` per probe. -/
def bsearch (p : Nat → Bool) : Nat → Nat → Nat → Nat
  | _, hi, 0 => hi
  | lo, hi, fuel + 1 =>
    if lo < hi then
      if p ((lo + hi) / 2) then bsearch p lo ((lo + hi) / 2) fuel
      else bsearch p ((lo + hi) / 2 + 1) hi fuel
    else hi

/-- The least `z ≤ hi` with `p z`, by `Nat.log2 hi + 1` probes at most. -/
def search (p : Nat → Bool) (hi : Nat) : Nat := bsearch p 0 hi (Nat.log2 hi + 1)

private theorem bsearch_spec' {p : Nat → Bool}
    (mono : ∀ z z', p z = true → z ≤ z' → p z' = true) :
    ∀ fuel lo hi, lo ≤ hi → hi - lo < 2 ^ fuel → p hi = true → (∀ z < lo, p z = false) →
      p (bsearch p lo hi fuel) = true ∧ ∀ z, p z = true → bsearch p lo hi fuel ≤ z := by
  intro fuel
  induction fuel with
  | zero =>
    intro lo hi le lt top below
    refine ⟨top, fun z hz => ?_⟩
    simp only [bsearch]
    by_contra small
    have := below z (by simp only [Nat.pow_zero] at lt; omega)
    rw [hz] at this
    cases this
  | succ fuel ih =>
    intro lo hi le lt top below
    have pow : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [Nat.pow_succ, Nat.mul_comm]
    simp only [bsearch]
    split
    · rename_i inner
      split
      · rename_i mid
        exact ih _ _ (by omega) (by omega) mid below
      · rename_i mid
        refine ih _ _ (by omega) (by omega) top fun z lt' => ?_
        cases hz : p z with
        | false => rfl
        | true => exact absurd (mono z _ hz (by omega)) mid
    · refine ⟨top, fun z hz => ?_⟩
      by_contra small
      have := below z (by omega)
      rw [hz] at this
      cases this

/-- `search` returns the least `z` with `p z` when `p` is monotone and `p hi` holds. -/
theorem search_spec {p : Nat → Bool} (mono : ∀ z z', p z = true → z ≤ z' → p z' = true)
    {hi : Nat} (top : p hi = true) :
    p (search p hi) = true ∧ ∀ z, p z = true → search p hi ≤ z :=
  bsearch_spec' mono _ 0 hi (Nat.zero_le _) (by simpa using Nat.lt_log2_self) top
    fun _ lt => absurd lt (Nat.not_lt_zero _)

/-! ## Thresholds -/

variable (S) in
/-- Some marking wins at `v`, as one projected query at the range bound. -/
def coreachableB (v : Fin S.n) : Bool := activatedHit (proj₁ S) v (bound S, 0)

theorem coreachableB_iff {v : Fin S.n} : coreachableB S v = true ↔ Coreachable S v :=
  ⟨fun h => coreachable_proj.1 ⟨_, scalarWins_iff.1 h⟩,
    fun c => scalarWins_iff.2 (win_proj_of_bound (coreachable_proj.2 c))⟩

variable (S) in
/-- The first-coordinate threshold; `none` exactly off the coreachable controls. -/
def threshold₁ (v : Fin S.n) : Option Nat :=
  if coreachableB S v then some (search (fun z => activatedHit (proj₁ S) v (z, 0)) (bound S))
  else none

theorem threshold₁_spec {v : Fin S.n} {μ : Nat} :
    threshold₁ S v = some μ ↔
      Win (proj₁ S) v (μ, 0) ∧ ∀ z, Win (proj₁ S) v (z, 0) → μ ≤ z := by
  unfold threshold₁
  split
  · rename_i top
    have spec := search_spec (fun _ _ h le => scalarWins_mono h le) top
    have least : Win (proj₁ S) v (search (fun z => activatedHit (proj₁ S) v (z, 0))
        (bound S), 0) ∧ ∀ z, Win (proj₁ S) v (z, 0) →
          search (fun z => activatedHit (proj₁ S) v (z, 0)) (bound S) ≤ z :=
      ⟨scalarWins_iff.1 spec.1, fun z w => spec.2 z (scalarWins_iff.2 w)⟩
    constructor
    · rintro ⟨⟩
      exact least
    · intro h
      exact congrArg some (Nat.le_antisymm (least.2 _ h.1) (h.2 _ least.1))
  · rename_i top
    refine ⟨nofun, fun h => absurd ?_ top⟩
    exact scalarWins_iff.2 (win_proj_of_bound ⟨_, h.1⟩)

theorem threshold₁_none_iff {v : Fin S.n} : threshold₁ S v = none ↔ ¬ Coreachable S v := by
  unfold threshold₁
  split
  · rename_i top
    exact ⟨nofun, fun h => absurd (coreachableB_iff.1 top) h⟩
  · rename_i top
    exact ⟨fun _ c => top (coreachableB_iff.2 c), fun _ => rfl⟩

variable (S) in
/-- The second-coordinate threshold, through the swap. -/
def threshold₂ (v : Fin S.n) : Option Nat := threshold₁ (swap S) v

theorem threshold₂_spec {v : Fin S.n} {μ : Nat} :
    threshold₂ S v = some μ ↔
      Win (proj₂ S) v (μ, 0) ∧ ∀ z, Win (proj₂ S) v (z, 0) → μ ≤ z :=
  threshold₁_spec

theorem threshold₂_none_iff {v : Fin S.n} : threshold₂ S v = none ↔ ¬ Coreachable S v :=
  threshold₁_none_iff.trans (not_congr coreachable_swap)

theorem threshold₁_le {v : Fin S.n} {μ : Nat} (h : threshold₁ S v = some μ)
    {x : Nat × Nat} (w : Win S v x) : μ ≤ x.1 :=
  (threshold₁_spec.1 h).2 _ (win_proj_of_win w)

theorem threshold₂_le {v : Fin S.n} {μ : Nat} (h : threshold₂ S v = some μ)
    {x : Nat × Nat} (w : Win S v x) : μ ≤ x.2 :=
  (threshold₂_spec.1 h).2 _ (win_proj_of_win (S := swap S) (win_swap_iff.2 w))

theorem win_of_threshold₁ {v : Fin S.n} {μ : Nat} (h : threshold₁ S v = some μ) :
    ∃ y, Win S v (μ, y) :=
  win_of_win_proj (threshold₁_spec.1 h).1

theorem win_of_threshold₂ {v : Fin S.n} {μ : Nat} (h : threshold₂ S v = some μ) :
    ∃ y, Win S v (y, μ) :=
  let ⟨y, w⟩ := win_of_win_proj (S := swap S) (threshold₂_spec.1 h).1
  ⟨y, (win_swap_iff (x := (y, μ))).1 w⟩

/-! ## Minima -/

variable (S) in
/-- The minima at every control, stored as a list. -/
def minimaTable : List (Nat × Nat) :=
  List.ofFn fun v : Fin S.n => ((threshold₁ S v).getD 0, (threshold₂ S v).getD 0)

/-- Read a stored minima table; absent entries are `(0, 0)`. -/
def lookup {n : Nat} (t : List (Nat × Nat)) (v : Fin n) : Nat × Nat := t.getD v.val (0, 0)

variable (S) in
/-- The computed coordinate minima; `(0, 0)` off the coreachable controls. -/
def minima (v : Fin S.n) : Nat × Nat := lookup (minimaTable S) v

theorem minima_eq (v : Fin S.n) :
    minima S v = ((threshold₁ S v).getD 0, (threshold₂ S v).getD 0) := by
  simp [minima, lookup, minimaTable]

variable (S) in
/-- The computed minima are exact: they replace the classical `exists_minima`. -/
theorem isMinima_minima (v : Fin S.n) : IsMinima S (minima S) v := by
  have some : Coreachable S v →
      ∃ μ₁ μ₂, threshold₁ S v = some μ₁ ∧ threshold₂ S v = some μ₂ := fun c =>
    let ⟨μ₁, h1⟩ := Option.ne_none_iff_exists'.1 fun h => threshold₁_none_iff.1 h c
    let ⟨μ₂, h2⟩ := Option.ne_none_iff_exists'.1 fun h => threshold₂_none_iff.1 h c
    ⟨μ₁, μ₂, h1, h2⟩
  refine ⟨fun x w => ?_, fun c => ?_⟩
  · obtain ⟨μ₁, μ₂, h1, h2⟩ := some ⟨x, w⟩
    rw [minima_eq, h1, h2]
    exact ⟨threshold₁_le h1 w, threshold₂_le h2 w⟩
  · obtain ⟨μ₁, μ₂, h1, h2⟩ := some c
    rw [minima_eq, h1, h2]
    obtain ⟨y₁, w₁⟩ := win_of_threshold₁ h1
    obtain ⟨y₂, w₂⟩ := win_of_threshold₂ h2
    exact ⟨⟨_, w₁, rfl⟩, ⟨_, w₂, rfl⟩⟩

theorem not_win_of_not_le {r : Fin S.n} {x : Nat × Nat} (h : ¬ minima S r ≤ x) :
    ¬ Win S r x :=
  fun w => h ((isMinima_minima S r).1 x w)

/-- Theorem D under the all-control promise, with computed minima. -/
theorem theoremD_computed (w2 : ∀ v, W2At S v) (r : Fin S.n) (z : Nat × Nat) :
    Win S r (minima S r + z) ↔ Hit (normalize S (minima S)) r z :=
  win_iff_hit_of_w2 (isMinima_minima S) w2 r z

/-- Theorem D for one root under the forward-cone promise, with computed minima. -/
theorem theoremD_cone_computed {r : Fin S.n} (cone : ∀ v, Reach S r v → W2At S v)
    (z : Nat × Nat) : Win S r (minima S r + z) ↔ Hit (normalize S (minima S)) r z :=
  win_iff_hit (isMinima_minima S) cone z

/-! ## Membership -/

variable (S) in
/-- Below the minima, `false`; else the activated hit of the normalized source. The
minima table is computed once and read by `lookup`. -/
def winB (r : Fin S.n) (x : Nat × Nat) : Bool :=
  let l : Fin S.n → Nat × Nat := lookup (minimaTable S)
  decide (l r ≤ x) && activatedHit (normalize S l) r (x - l r)

theorem winB_eq (r : Fin S.n) (x : Nat × Nat) :
    winB S r x =
      (decide (minima S r ≤ x) && activatedHit (normalize S (minima S)) r (x - minima S r)) :=
  rfl

/-- Membership under the forward-cone promise. -/
theorem winB_iff {r : Fin S.n} (cone : ∀ v, Reach S r v → W2At S v) {x : Nat × Nat} :
    winB S r x = true ↔ Win S r x := by
  have eq : ∀ l : Nat × Nat, l ≤ x → l + (x - l) = x := fun l le => by
    simp only [Prod.le_def, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.fst_sub,
      Prod.snd_sub] at le ⊢
    omega
  rw [winB_eq]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨le, hit⟩
    have w := (win_iff_activatedHit (isMinima_minima S) cone (x - minima S r)).2 hit
    rwa [eq _ le] at w
  · intro w
    have le := (isMinima_minima S r).1 x w
    refine ⟨le, (win_iff_activatedHit (isMinima_minima S) cone (x - minima S r)).1 ?_⟩
    rwa [eq _ le]

/-- Below the minima the answer is `false` with no promise. -/
theorem winB_eq_false {r : Fin S.n} {x : Nat × Nat} (h : ¬ minima S r ≤ x) :
    winB S r x = false := by
  simp [winB_eq, h]

end Minerva.Experiments.FutureEvidence.TwoCounterScalar

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterScalar.swapEdge' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterScalar.swapEdge

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterScalar.swap' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterScalar.swap

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterScalar.step_swap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterScalar.step_swap

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterScalar.step_of_step_swap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterScalar.step_of_step_swap

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterScalar.win_swap_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterScalar.win_swap_iff

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterScalar.coreachable_swap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterScalar.coreachable_swap

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterScalar.projEdge' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterScalar.projEdge

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterScalar.proj₁' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterScalar.proj₁

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterScalar.proj₂' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterScalar.proj₂

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterScalar.step_proj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterScalar.step_proj

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterScalar.win_proj_of_win' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterScalar.win_proj_of_win

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterScalar.win_of_win_proj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterScalar.win_of_win_proj

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterScalar.win_proj_snd' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterScalar.win_proj_snd

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterScalar.coreachable_proj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterScalar.coreachable_proj

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterScalar.hit_proj_iff_win' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterScalar.hit_proj_iff_win

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterScalar.scalarWins_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterScalar.scalarWins_iff

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterScalar.scalarWins_mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterScalar.scalarWins_mono

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterScalar.maxStep' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterScalar.maxStep

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterScalar.maxSeed' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterScalar.maxSeed

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterScalar.bound' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterScalar.bound

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterScalar.win_proj_of_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterScalar.win_proj_of_bound

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterScalar.bsearch' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterScalar.bsearch

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterScalar.search' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterScalar.search

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterScalar.search_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterScalar.search_spec

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterScalar.coreachableB' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterScalar.coreachableB

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterScalar.coreachableB_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterScalar.coreachableB_iff

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterScalar.threshold₁' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterScalar.threshold₁

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterScalar.threshold₁_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterScalar.threshold₁_spec

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterScalar.threshold₁_none_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterScalar.threshold₁_none_iff

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterScalar.threshold₂' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterScalar.threshold₂

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterScalar.threshold₂_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterScalar.threshold₂_spec

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterScalar.threshold₂_none_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterScalar.threshold₂_none_iff

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterScalar.threshold₁_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterScalar.threshold₁_le

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterScalar.threshold₂_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterScalar.threshold₂_le

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterScalar.win_of_threshold₁' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterScalar.win_of_threshold₁

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterScalar.win_of_threshold₂' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterScalar.win_of_threshold₂

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterScalar.minimaTable' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterScalar.minimaTable

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterScalar.lookup' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterScalar.lookup

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterScalar.minima' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterScalar.minima

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterScalar.minima_eq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterScalar.minima_eq

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterScalar.isMinima_minima' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterScalar.isMinima_minima

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterScalar.not_win_of_not_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterScalar.not_win_of_not_le

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterScalar.theoremD_computed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterScalar.theoremD_computed

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterScalar.theoremD_cone_computed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterScalar.theoremD_cone_computed

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterScalar.winB' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterScalar.winB

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterScalar.winB_eq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterScalar.winB_eq

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterScalar.winB_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterScalar.winB_iff

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterScalar.winB_eq_false' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterScalar.winB_eq_false
