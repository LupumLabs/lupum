import Minerva.Experiments.FutureEvidence.TwoCounterScalar

/-!
# A start-independent path bound for two-counter sources (Theorem B)

Theorem B (report lines 135-160) in the audited form (report lines
221-263). `M = maxStep S` bounds every consume and produce coordinate, `T = maxSeed S`
bounds every seed coordinate, and `n` is the control count. The recurrence is
`F₀ = n - 1`, `Q₁ = T + M F₀`, `F₁ = n Q₁ + F₀`, `Q₂ = T + M F₁` and
`F₂ = n Q₂ Q₂ + F₁`. The edges are not split through private controls: one step
lowers a coordinate by at most `M`, and a coordinate of at least `M` passes every
guard.

`Within step G k c` holds when some path of at most `k` steps from `c` reaches `G`.
The proof has three levels. Level 0 is the control graph: a seed control is within
`n - 1` edges (`graph_short`). Level 1 is `proj₁ S`, where a winning marking has a
covering path of at most `F₁` steps (`within_F₁`). Level 2 is `S` itself
(`within_F₂`). At levels 1 and 2 the path is cut at its first configuration that
covers or leaves the box below `Q`. Inside the box the pigeonhole principle removes
repeated configurations (`within_le`). Outside the box the large coordinate is
dropped: the level below gives a short path, and the same edges lift, because the
dropped coordinate stays at least `T + M r` while `r` steps remain (`lift_graph`,
`lift_fst`, `lift_snd`).

`exists_short_run` states Theorem B for edge words (`Run`); the start marking is never
bounded. `theta w s` is the least marking from which the word `w` is enabled and ends
above `s` (`theta_le_of_run`, `run_theta`). It is at most `T + M |w|` in each
coordinate (`theta_le_H`). So every minimal winning marking is at most `(H S, H S)`
with `H S = T + M F₂` (`minWin_le_H`). No width promise is used. `H S` is a magnitude
bound; no loop runs to it.
-/

namespace Minerva.Experiments.FutureEvidence.TwoCounterPathBound

open TwoCounterBackwardBasis TwoCounterScalar

/-! ## Bounded reach -/

section Within

variable {α : Type} (step : α → α → Prop) (G : α → Prop)

/-- Some path of at most `k` steps from `c` reaches `G`. -/
def Within : Nat → α → Prop
  | 0, c => G c
  | k + 1, c => Within k c ∨ ∃ d, step c d ∧ Within k d

/-- Within `i` steps and not within fewer. -/
private def Fresh (i : Nat) (a : α) : Prop :=
  Within step G i a ∧ ∀ j < i, ¬ Within step G j a

variable {step G}

theorem within_mono {k k' : Nat} (le : k ≤ k') {c : α} (h : Within step G k c) :
    Within step G k' c := by
  induction le with
  | refl => exact h
  | step _ ih => exact Or.inl ih

theorem within_of_path {c d : α} (h : Relation.ReflTransGen step c d) (g : G d) :
    ∃ k, Within step G k c := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0, g⟩
  | head s _ ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨k + 1, Or.inr ⟨_, s, hk⟩⟩

theorem path_of_within : ∀ {k : Nat} {c : α}, Within step G k c →
    ∃ d, Relation.ReflTransGen step c d ∧ G d
  | 0, c, h => ⟨c, .refl, h⟩
  | _ + 1, _, Or.inl h => path_of_within h
  | _ + 1, _, Or.inr ⟨_, s, h⟩ =>
    let ⟨e, p, g⟩ := path_of_within h
    ⟨e, .head s p, g⟩

/-- Concatenation: reach `G` within `k`, then `G'` within `k'` from every `G` point. -/
theorem within_trans {G' : α → Prop} {k k' : Nat} {c : α} (h : Within step G k c)
    (next : ∀ d, G d → Within step G' k' d) : Within step G' (k + k') c := by
  induction k generalizing c with
  | zero => rw [Nat.zero_add]; exact next c h
  | succ k ih =>
    have e : k + 1 + k' = k + k' + 1 := by omega
    rw [e]
    rcases h with h | ⟨d, s, h⟩
    · exact Or.inl (ih h)
    · exact Or.inr ⟨d, s, ih h⟩

private theorem fresh_back {k : Nat} {a : α} (h : Fresh step G (k + 1) a) :
    ∃ b, step a b ∧ Fresh step G k b := by
  obtain ⟨w, below⟩ := h
  rcases w with w | ⟨b, s, w⟩
  · exact absurd w (below k (Nat.lt_succ_self k))
  · exact ⟨b, s, w, fun j lt wb => below (j + 1) (by omega) (Or.inr ⟨b, s, wb⟩)⟩

/-- A chain of fresh points, read backwards from round `K`. -/
private theorem chain : ∀ (K : Nat) (a : α), Fresh step G K a →
    ∃ g : Nat → α, ∀ i ≤ K, Fresh step G i (g i) ∧ Relation.ReflTransGen step a (g i)
  | 0, a, h => ⟨fun _ => a, fun i le => by
      obtain rfl : i = 0 := by omega
      exact ⟨h, .refl⟩⟩
  | K + 1, a, h => by
    obtain ⟨b, s, hb⟩ := fresh_back h
    obtain ⟨g, hg⟩ := chain K b hb
    refine ⟨fun i => if i = K + 1 then a else g i, fun i le => ?_⟩
    by_cases e : i = K + 1
    · subst e
      dsimp only
      rw [if_pos rfl]
      exact ⟨h, .refl⟩
    · dsimp only
      rw [if_neg e]
      obtain ⟨f, p⟩ := hg i (by omega)
      exact ⟨f, .head s p⟩

private theorem fresh_ne {i j : Nat} (lt : i < j) {a b : α} (ha : Fresh step G i a)
    (hb : Fresh step G j b) : a ≠ b :=
  fun e => hb.2 i lt (e ▸ ha.1)

/-- Pigeonhole: if every reachable point that is not in `G` but reaches `G` lies in
`t`, and `t` has at most `K` points, then `K + 1` steps are not necessary. -/
theorem within_stable (t : Finset α) {K : Nat} (card : t.card ≤ K) {c : α}
    (box : ∀ d, Relation.ReflTransGen step c d → (∃ k, Within step G k d) → ¬ G d → d ∈ t)
    (h : Within step G (K + 1) c) : Within step G K c := by
  by_contra fails
  obtain ⟨g, hg⟩ := chain (K + 1) c ⟨h, fun j lt w => fails (within_mono (by omega) w)⟩
  have maps : Set.MapsTo (fun i => g (i + 1)) (Finset.range (K + 1) : Set Nat) t := by
    intro i hi
    have hi : i < K + 1 := Finset.mem_range.1 hi
    obtain ⟨⟨w, below⟩, p⟩ := hg (i + 1) (by omega)
    exact box _ p ⟨_, w⟩ (below 0 (by omega))
  have inj : Set.InjOn (fun i => g (i + 1)) (Finset.range (K + 1) : Set Nat) := by
    intro i hi j hj e
    have hi : i < K + 1 := Finset.mem_range.1 hi
    have hj : j < K + 1 := Finset.mem_range.1 hj
    have e : g (i + 1) = g (j + 1) := e
    by_contra ne
    rcases Nat.lt_or_gt_of_ne ne with lt | lt
    · exact fresh_ne (by omega) (hg (i + 1) (by omega)).1 (hg (j + 1) (by omega)).1 e
    · exact fresh_ne (by omega) (hg (j + 1) (by omega)).1 (hg (i + 1) (by omega)).1 e.symm
  have := Finset.card_le_card_of_injOn _ maps inj
  rw [Finset.card_range] at this
  omega

/-- Pigeonhole when `t` holds every point: `K + 1` steps are not necessary when `t` has
at most `K + 1` points. -/
theorem within_stable_univ (t : Finset α) {K : Nat} (card : t.card ≤ K + 1)
    (all : ∀ d, d ∈ t) {c : α} (h : Within step G (K + 1) c) : Within step G K c := by
  by_contra fails
  obtain ⟨g, hg⟩ := chain (K + 1) c ⟨h, fun j lt w => fails (within_mono (by omega) w)⟩
  have inj : Set.InjOn g (Finset.range (K + 2) : Set Nat) := by
    intro i hi j hj e
    have hi : i < K + 2 := Finset.mem_range.1 hi
    have hj : j < K + 2 := Finset.mem_range.1 hj
    by_contra ne
    rcases Nat.lt_or_gt_of_ne ne with lt | lt
    · exact fresh_ne lt (hg i (by omega)).1 (hg j (by omega)).1 e
    · exact fresh_ne lt (hg j (by omega)).1 (hg i (by omega)).1 e.symm
  have := Finset.card_le_card_of_injOn g (fun i _ => all (g i)) inj
  rw [Finset.card_range] at this
  omega

theorem within_le (t : Finset α) {K : Nat} (card : t.card ≤ K) {c : α}
    (box : ∀ d, Relation.ReflTransGen step c d → (∃ k, Within step G k d) → ¬ G d → d ∈ t)
    {k : Nat} (h : Within step G k c) : Within step G K c := by
  rcases Nat.le_total k K with le | le
  · exact within_mono le h
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le le
    clear le
    induction j with
    | zero => exact h
    | succ j ih => exact ih (within_stable t (K := K + j) (by omega) box h)

theorem within_le_univ (t : Finset α) {K : Nat} (card : t.card ≤ K + 1) (all : ∀ d, d ∈ t)
    {c : α} {k : Nat} (h : Within step G k c) : Within step G K c := by
  rcases Nat.le_total k K with le | le
  · exact within_mono le h
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le le
    clear le
    induction j with
    | zero => exact h
    | succ j ih => exact ih (within_stable_univ t (K := K + j) (by omega) all h)

end Within

/-! ## The recurrence -/

variable (S : Source)

/-- `F₀ = n - 1`: a seed control is within `n - 1` graph edges. -/
def F₀ : Nat := S.n - 1

def Q₁ : Nat := maxSeed S + maxStep S * F₀ S

/-- The level-1 path bound. -/
def F₁ : Nat := S.n * Q₁ S + F₀ S

def Q₂ : Nat := maxSeed S + maxStep S * F₁ S

/-- The level-2 path bound of Theorem B. -/
def F₂ : Nat := S.n * Q₂ S * Q₂ S + F₁ S

/-- The bound on every coordinate of every minimal winning marking. -/
def H : Nat := maxSeed S + maxStep S * F₂ S

/-- A configuration that covers an actual seed of its control. -/
def Cov (d : Fin S.n × (Nat × Nat)) : Prop := Covers S d.1 d.2

/-- A control with an actual seed. -/
def Seeded (v : Fin S.n) : Prop := S.seeds v ≠ []

variable {S}

/-! ## Coefficient bounds -/

private theorem le_foldr_max {l : List Nat} {x : Nat} (h : x ∈ l) : x ≤ l.foldr max 0 := by
  induction l with
  | nil => cases h
  | cons y l ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_max_left _ _
    · exact le_trans (ih h) (Nat.le_max_right _ _)

theorem consume_le {e : Edge S.n} (mem : e ∈ S.edges) :
    e.a.1 ≤ maxStep S ∧ e.a.2 ≤ maxStep S := by
  have : max (max e.a.1 e.a.2) (max e.b.1 e.b.2) ≤ maxStep S :=
    le_foldr_max (List.mem_map_of_mem (f := fun e : Edge S.n =>
    max (max e.a.1 e.a.2) (max e.b.1 e.b.2)) mem)
  exact ⟨le_trans (le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)) this,
    le_trans (le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)) this⟩

theorem seed_le {v : Fin S.n} {s : Nat × Nat} (mem : s ∈ S.seeds v) :
    s.1 ≤ maxSeed S ∧ s.2 ≤ maxSeed S := by
  have : max s.1 s.2 ≤ maxSeed S := le_foldr_max (List.mem_flatMap.2
    ⟨v, List.mem_finRange v, List.mem_map_of_mem (f := fun s : Nat × Nat => max s.1 s.2) mem⟩)
  exact ⟨le_trans (Nat.le_max_left _ _) this, le_trans (Nat.le_max_right _ _) this⟩

theorem maxStep_swap : maxStep (swap S) = maxStep S := by
  simp only [maxStep, swap, List.map_map]
  congr 1
  refine List.map_congr_left fun e _ => ?_
  simp only [Function.comp_apply, swapEdge, Prod.fst_swap, Prod.snd_swap]
  rw [Nat.max_comm e.a.2, Nat.max_comm e.b.2]

theorem maxSeed_swap : maxSeed (swap S) = maxSeed S := by
  simp only [maxSeed, swap, List.map_map]
  congr 1
  refine List.flatMap_congr fun v _ => List.map_congr_left fun s _ => ?_
  simp only [Function.comp_apply, Prod.fst_swap, Prod.snd_swap]
  exact Nat.max_comm _ _

theorem F₁_swap : F₁ (swap S) = F₁ S := by
  unfold F₁ Q₁ F₀
  rw [maxStep_swap, maxSeed_swap]
  rfl

/-! ## Steps -/

private theorem step_of_edge {e : Edge S.n} (mem : e ∈ S.edges) {x y : Nat} (g1 : e.a.1 ≤ x)
    (g2 : e.a.2 ≤ y) :
    Step S (e.src, (x, y)) (e.dst, (x - e.a.1 + e.b.1, y - e.a.2 + e.b.2)) :=
  ⟨e, mem, rfl, ⟨g1, g2⟩, by simp [Prod.ext_iff]⟩

private theorem proj_step {c d : Fin S.n × (Nat × Nat)} (h : Step (proj₁ S) c d) :
    ∃ e ∈ S.edges, e.src = c.1 ∧ e.a.1 ≤ c.2.1 ∧
      d = (e.dst, (c.2.1 - e.a.1 + e.b.1, c.2.2)) := by
  obtain ⟨e', mem', src, guard, rfl⟩ := h
  obtain ⟨e, mem, rfl⟩ := List.mem_map.mp mem'
  refine ⟨e, mem, src, guard.1, Prod.ext rfl (Prod.ext ?_ ?_)⟩ <;> simp [projEdge]

private theorem proj_cov {c : Fin S.n × (Nat × Nat)} (h : Cov (proj₁ S) c) :
    ∃ s ∈ S.seeds c.1, s.1 ≤ c.2.1 := by
  obtain ⟨s', mem', le⟩ := h
  obtain ⟨s, mem, rfl⟩ := List.mem_map.mp mem'
  exact ⟨s, mem, le.1⟩

private theorem swap_step {c d : Fin S.n × (Nat × Nat)} (h : Step (proj₁ (swap S)) c d) :
    ∃ e ∈ S.edges, e.src = c.1 ∧ e.a.2 ≤ c.2.1 ∧
      d = (e.dst, (c.2.1 - e.a.2 + e.b.2, c.2.2)) := by
  obtain ⟨e', mem', src, guard, eq⟩ := proj_step (S := swap S) h
  obtain ⟨e, mem, rfl⟩ := List.mem_map.mp mem'
  exact ⟨e, mem, src, guard, eq⟩

private theorem swap_cov {c : Fin S.n × (Nat × Nat)} (h : Cov (proj₁ (swap S)) c) :
    ∃ s ∈ S.seeds c.1, s.2 ≤ c.2.1 := by
  obtain ⟨s', mem', le⟩ := proj_cov (S := swap S) h
  obtain ⟨s, mem, rfl⟩ := List.mem_map.mp mem'
  exact ⟨s, mem, le⟩

/-- In `proj₁ S` the second coordinate never changes. -/
private theorem snd_of_reach {c d : Fin S.n × (Nat × Nat)}
    (h : Relation.ReflTransGen (Step (proj₁ S)) c d) : d.2.2 = c.2.2 := by
  induction h with
  | refl => rfl
  | tail _ st ih =>
    obtain ⟨e, _, _, _, rfl⟩ := proj_step st
    exact ih

private theorem win_of_within {T : Source} {G : Fin T.n × (Nat × Nat) → Prop}
    (gw : ∀ d, G d → Win T d.1 d.2) {k : Nat} {c : Fin T.n × (Nat × Nat)}
    (h : Within (Step T) G k c) : Win T c.1 c.2 := by
  obtain ⟨d, p, g⟩ := path_of_within h
  obtain ⟨f, q, cov⟩ := gw d g
  exact ⟨f, p.trans q, cov⟩

/-! ## Level 0: the control graph -/

theorem graph_of_win {v : Fin S.n} {x : Nat × Nat} (h : Win (proj₁ S) v x) :
    ∃ k, Within (EdgeRel S) (Seeded S) k v := by
  obtain ⟨d, path, s', mem', _⟩ := h
  refine within_of_path (path.lift Prod.fst fun c d st => ?_) ?_
  · obtain ⟨e, mem, src, _, rfl⟩ := proj_step st
    exact ⟨e, mem, src, rfl⟩
  · obtain ⟨s, mem, rfl⟩ := List.mem_map.mp mem'
    exact List.ne_nil_of_mem mem

/-- A seed control is within `F₀ = n - 1` graph edges. -/
theorem graph_short {k : Nat} {v : Fin S.n} (h : Within (EdgeRel S) (Seeded S) k v) :
    Within (EdgeRel S) (Seeded S) (F₀ S) v := by
  have pos := v.pos
  exact within_le_univ Finset.univ (by rw [Finset.card_fin]; unfold F₀; omega)
    (fun d => Finset.mem_univ d) h

/-- A graph path lifts to `proj₁ S` when the first coordinate is at least `T + M k`. -/
theorem lift_graph : ∀ {k : Nat} {v : Fin S.n}, Within (EdgeRel S) (Seeded S) k v →
    ∀ {x y : Nat}, maxSeed S + maxStep S * k ≤ x →
      Within (Step (proj₁ S)) (Cov (proj₁ S)) k (v, (x, y))
  | 0, v, h, x, y, le => by
    obtain ⟨s, mem⟩ := List.exists_mem_of_ne_nil _ h
    have := (seed_le mem).1
    rw [Nat.mul_zero, Nat.add_zero] at le
    exact (⟨(s.1, 0), List.mem_map_of_mem mem, by omega, Nat.zero_le _⟩ :
      Covers (proj₁ S) v (x, y))
  | k + 1, _, Or.inl h, _, _, le =>
    Or.inl (lift_graph h (le_trans (Nat.add_le_add_left
      (Nat.mul_le_mul_left _ (Nat.le_succ k)) _) le))
  | k + 1, _, Or.inr ⟨_, ⟨e, mem, src, dst⟩, h⟩, x, y, le => by
    subst src
    subst dst
    have a := (consume_le mem).1
    have succ : maxStep S * (k + 1) = maxStep S * k + maxStep S := Nat.mul_succ _ _
    refine Or.inr ⟨(e.dst, (x - e.a.1 + e.b.1, y)), ⟨projEdge e, List.mem_map_of_mem mem,
      rfl, ⟨by change e.a.1 ≤ x; omega, Nat.zero_le _⟩, by simp [projEdge]⟩,
      lift_graph h (by omega)⟩

/-! ## Level 1: one coordinate -/

private def box₁ (S : Source) (Q y : Nat) : List (Fin S.n × (Nat × Nat)) :=
  (List.finRange S.n).flatMap fun v => (List.range Q).map fun x => (v, (x, y))

private def box₂ (S : Source) (Q : Nat) : List (Fin S.n × (Nat × Nat)) :=
  (List.finRange S.n).flatMap fun v =>
    (List.range Q).flatMap fun x => (List.range Q).map fun y => (v, (x, y))

private theorem length_box₁ {Q y : Nat} : (box₁ S Q y).length = S.n * Q := by
  simp [box₁, List.length_flatMap]

private theorem length_box₂ {Q : Nat} : (box₂ S Q).length = S.n * (Q * Q) := by
  simp [box₂, List.length_flatMap]

private theorem mem_box₁ {Q y : Nat} {d : Fin S.n × (Nat × Nat)} (h1 : d.2.1 < Q)
    (h2 : d.2.2 = y) : d ∈ box₁ S Q y := by
  obtain ⟨v, x, z⟩ := d
  change z = y at h2
  subst h2
  exact List.mem_flatMap.2 ⟨v, List.mem_finRange v, List.mem_map.2 ⟨x, List.mem_range.2 h1, rfl⟩⟩

private theorem mem_box₂ {Q : Nat} {d : Fin S.n × (Nat × Nat)} (h1 : d.2.1 < Q)
    (h2 : d.2.2 < Q) : d ∈ box₂ S Q := by
  obtain ⟨v, x, y⟩ := d
  exact List.mem_flatMap.2 ⟨v, List.mem_finRange v, List.mem_flatMap.2
    ⟨x, List.mem_range.2 h1, List.mem_map.2 ⟨y, List.mem_range.2 h2, rfl⟩⟩⟩

/-- The level-1 exit: a winning configuration that covers or has first coordinate at
least `Q₁`. -/
private def Exit₁ (S : Source) (d : Fin S.n × (Nat × Nat)) : Prop :=
  Win (proj₁ S) d.1 d.2 ∧ (Cov (proj₁ S) d ∨ Q₁ S ≤ d.2.1)

/-- Level 1: a winning marking of `proj₁ S` has a covering path of at most `F₁` steps. -/
theorem within_F₁ {v : Fin S.n} {x : Nat × Nat} (h : Win (proj₁ S) v x) :
    Within (Step (proj₁ S)) (Cov (proj₁ S)) (F₁ S) (v, x) := by
  classical
  obtain ⟨d, path, cov⟩ := h
  obtain ⟨k, hk⟩ := within_of_path (G := Exit₁ S) path ⟨⟨d, .refl, cov⟩, Or.inl cov⟩
  have box : ∀ d, Relation.ReflTransGen (Step (proj₁ S)) (v, x) d →
      (∃ k, Within (Step (proj₁ S)) (Exit₁ S) k d) → ¬ Exit₁ S d →
        d ∈ (box₁ S (Q₁ S) x.2).toFinset := by
    intro d p ⟨k, w⟩ out
    have wd := win_of_within (T := proj₁ S) (fun d (e : Exit₁ S d) => e.1) w
    refine List.mem_toFinset.2 (mem_box₁ ?_ (snd_of_reach p))
    by_contra big
    exact out ⟨wd, Or.inr (by omega)⟩
  have card : (box₁ S (Q₁ S) x.2).toFinset.card ≤ S.n * Q₁ S :=
    (List.toFinset_card_le _).trans_eq length_box₁
  refine within_trans (within_le _ card box hk) fun ⟨u, a, b⟩ ⟨wd, e⟩ => ?_
  rcases e with c | big
  · exact within_mono (Nat.zero_le _) c
  · obtain ⟨_, g⟩ := graph_of_win wd
    exact lift_graph (graph_short g) big

/-! ## Level 2: both coordinates -/

/-- A short path of `proj₁ S` lifts to `S` when the second coordinate is at least
`T + M k`. -/
theorem lift_fst : ∀ {k : Nat} {v : Fin S.n} {x z : Nat},
    Within (Step (proj₁ S)) (Cov (proj₁ S)) k (v, (x, z)) →
    ∀ {y : Nat}, maxSeed S + maxStep S * k ≤ y → Within (Step S) (Cov S) k (v, (x, y))
  | 0, v, x, _, h, y, le => by
    obtain ⟨s, mem, hs⟩ := proj_cov h
    have := (seed_le mem).2
    rw [Nat.mul_zero, Nat.add_zero] at le
    exact (⟨s, mem, hs, by omega⟩ : Covers S v (x, y))
  | k + 1, _, _, _, Or.inl h, _, le =>
    Or.inl (lift_fst h (le_trans (Nat.add_le_add_left
      (Nat.mul_le_mul_left _ (Nat.le_succ k)) _) le))
  | k + 1, v, x, z, Or.inr ⟨_, st, h⟩, y, le => by
    obtain ⟨e, mem, src, guard, rfl⟩ := proj_step st
    have src : e.src = v := src
    subst src
    have a := (consume_le mem).2
    have succ : maxStep S * (k + 1) = maxStep S * k + maxStep S := Nat.mul_succ _ _
    exact Or.inr ⟨_, step_of_edge mem guard (by omega), lift_fst h (by omega)⟩

/-- A short path of `proj₁ (swap S)` lifts to `S` when the first coordinate is at least
`T + M k`. -/
theorem lift_snd : ∀ {k : Nat} {v : Fin S.n} {y z : Nat},
    Within (Step (proj₁ (swap S))) (Cov (proj₁ (swap S))) k (v, (y, z)) →
    ∀ {x : Nat}, maxSeed S + maxStep S * k ≤ x → Within (Step S) (Cov S) k (v, (x, y))
  | 0, v, y, _, h, x, le => by
    obtain ⟨s, mem, hs⟩ := swap_cov h
    have := (seed_le mem).1
    rw [Nat.mul_zero, Nat.add_zero] at le
    exact (⟨s, mem, by omega, hs⟩ : Covers S v (x, y))
  | k + 1, _, _, _, Or.inl h, _, le =>
    Or.inl (lift_snd h (le_trans (Nat.add_le_add_left
      (Nat.mul_le_mul_left _ (Nat.le_succ k)) _) le))
  | k + 1, v, y, z, Or.inr ⟨_, st, h⟩, x, le => by
    obtain ⟨e, mem, src, guard, rfl⟩ := swap_step st
    have src : e.src = v := src
    subst src
    have a := (consume_le mem).1
    have succ : maxStep S * (k + 1) = maxStep S * k + maxStep S := Nat.mul_succ _ _
    exact Or.inr ⟨_, step_of_edge mem (by omega) guard, lift_snd h (by omega)⟩

/-- The level-2 exit: a winning configuration that covers or has a coordinate at least
`Q₂`. -/
private def Exit₂ (S : Source) (d : Fin S.n × (Nat × Nat)) : Prop :=
  Win S d.1 d.2 ∧ (Cov S d ∨ Q₂ S ≤ d.2.1 ∨ Q₂ S ≤ d.2.2)

/-- Level 2: a winning marking of `S` has a covering path of at most `F₂` steps. -/
theorem within_F₂ {v : Fin S.n} {x : Nat × Nat} (h : Win S v x) :
    Within (Step S) (Cov S) (F₂ S) (v, x) := by
  classical
  obtain ⟨d, path, cov⟩ := h
  obtain ⟨k, hk⟩ := within_of_path (G := Exit₂ S) path ⟨⟨d, .refl, cov⟩, Or.inl cov⟩
  have box : ∀ d, Relation.ReflTransGen (Step S) (v, x) d →
      (∃ k, Within (Step S) (Exit₂ S) k d) → ¬ Exit₂ S d →
        d ∈ (box₂ S (Q₂ S)).toFinset := by
    intro d _ ⟨k, w⟩ out
    have wd := win_of_within (fun d (e : Exit₂ S d) => e.1) w
    refine List.mem_toFinset.2 (mem_box₂ ?_ ?_) <;> by_contra big <;>
      exact out ⟨wd, Or.inr (by omega)⟩
  have card : (box₂ S (Q₂ S)).toFinset.card ≤ S.n * Q₂ S * Q₂ S := by
    rw [Nat.mul_assoc, ← length_box₂]
    exact List.toFinset_card_le _
  refine within_trans (within_le _ card box hk) fun ⟨u, a, b⟩ ⟨wd, e⟩ => ?_
  rcases e with c | big | big
  · exact within_mono (Nat.zero_le _) c
  · have w1 := within_F₁ (S := swap S) (win_proj_of_win ((win_swap_iff (x := (a, b))).2 wd))
    rw [F₁_swap] at w1
    exact lift_snd w1 big
  · exact lift_fst (within_F₁ (win_proj_of_win wd)) big

/-! ## Edge words -/

variable (S) in
/-- The edge word is enabled from `(v, x)` and ends at `d`. -/
inductive Run : Fin S.n → Nat × Nat → List (Edge S.n) → Fin S.n × (Nat × Nat) → Prop
  | nil (v : Fin S.n) (x : Nat × Nat) : Run v x [] (v, x)
  | cons {v : Fin S.n} {x : Nat × Nat} {e : Edge S.n} {w : List (Edge S.n)}
      {d : Fin S.n × (Nat × Nat)} :
      e ∈ S.edges → e.src = v → e.a ≤ x → Run e.dst (x - e.a + e.b) w d → Run v x (e :: w) d

theorem path_of_run {v : Fin S.n} {x : Nat × Nat} {w : List (Edge S.n)}
    {d : Fin S.n × (Nat × Nat)} (h : Run S v x w d) :
    Relation.ReflTransGen (Step S) (v, x) d := by
  induction h with
  | nil => exact .refl
  | cons mem src guard _ ih => exact .head ⟨_, mem, src, guard, rfl⟩ ih

theorem win_of_run {v : Fin S.n} {x : Nat × Nat} {w : List (Edge S.n)}
    {d : Fin S.n × (Nat × Nat)} (h : Run S v x w d) (cov : Covers S d.1 d.2) : Win S v x :=
  ⟨d, path_of_run h, cov⟩

theorem run_of_within : ∀ {k : Nat} {v : Fin S.n} {x : Nat × Nat},
    Within (Step S) (Cov S) k (v, x) →
      ∃ w d, w.length ≤ k ∧ Run S v x w d ∧ Covers S d.1 d.2
  | 0, v, x, h => ⟨[], (v, x), le_rfl, .nil v x, h⟩
  | _ + 1, _, _, Or.inl h =>
    let ⟨w, d, len, run, cov⟩ := run_of_within h
    ⟨w, d, by omega, run, cov⟩
  | _ + 1, _, _, Or.inr ⟨_, ⟨_, mem, src, guard, rfl⟩, h⟩ =>
    let ⟨w, d, len, run, cov⟩ := run_of_within h
    ⟨_ :: w, d, by rw [List.length_cons]; omega, .cons mem src guard run, cov⟩

/-- Theorem B: every winning marking, of any magnitude, has a covering edge word of at
most `F₂ S` edges. -/
theorem exists_short_run {v : Fin S.n} {x : Nat × Nat} (h : Win S v x) :
    ∃ w d, w.length ≤ F₂ S ∧ Run S v x w d ∧ Covers S d.1 d.2 :=
  run_of_within (within_F₂ h)

theorem win_iff_short_run {v : Fin S.n} {x : Nat × Nat} :
    Win S v x ↔ ∃ w d, w.length ≤ F₂ S ∧ Run S v x w d ∧ Covers S d.1 d.2 :=
  ⟨exists_short_run, fun ⟨_, _, _, run, cov⟩ => win_of_run run cov⟩

/-! ## The threshold of a word -/

/-- The least marking that enables `e` and arrives above `t`. -/
def need {n : Nat} (e : Edge n) (t : Nat × Nat) : Nat × Nat := e.a + (t - e.b)

/-- The threshold of the word `w` for the target `s`: the least marking from which `w`
is enabled and ends above `s`. Each coordinate is the maximum of zero, every prefix
deficit, and `s` minus the total displacement. -/
def theta {n : Nat} (w : List (Edge n)) (s : Nat × Nat) : Nat × Nat := w.foldr need s

theorem theta_le_of_run {v : Fin S.n} {x : Nat × Nat} {w : List (Edge S.n)}
    {d : Fin S.n × (Nat × Nat)} (h : Run S v x w d) {s : Nat × Nat} (le : s ≤ d.2) :
    theta w s ≤ x := by
  induction h with
  | nil => exact le
  | @cons v x e w d _ _ guard _ ih =>
    have ih := ih le
    change e.a + (theta w s - e.b) ≤ x
    simp only [Prod.le_def, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
      at guard ih ⊢
    omega

/-- The word is enabled from every marking above its threshold and ends above `s`. -/
theorem run_above {v : Fin S.n} {x : Nat × Nat} {w : List (Edge S.n)}
    {d : Fin S.n × (Nat × Nat)} (h : Run S v x w d) {s y : Nat × Nat} (le : theta w s ≤ y) :
    ∃ d', Run S v y w d' ∧ d'.1 = d.1 ∧ s ≤ d'.2 := by
  induction h generalizing y with
  | nil v x => exact ⟨(v, y), .nil v y, rfl, le⟩
  | @cons v x e w d mem src _ _ ih =>
    change e.a + (theta w s - e.b) ≤ y at le
    have guard : e.a ≤ y := by
      simp only [Prod.le_def, Prod.fst_add, Prod.snd_add] at le ⊢
      omega
    have le' : theta w s ≤ y - e.a + e.b := by
      simp only [Prod.le_def, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
        at le ⊢
      omega
    obtain ⟨d', run, eq, cov⟩ := ih le'
    exact ⟨d', .cons mem src guard run, eq, cov⟩

theorem run_theta {v : Fin S.n} {x : Nat × Nat} {w : List (Edge S.n)}
    {d : Fin S.n × (Nat × Nat)} (h : Run S v x w d) (s : Nat × Nat) :
    ∃ d', Run S v (theta w s) w d' ∧ d'.1 = d.1 ∧ s ≤ d'.2 :=
  run_above h le_rfl

theorem theta_le {v : Fin S.n} {x : Nat × Nat} {w : List (Edge S.n)}
    {d : Fin S.n × (Nat × Nat)} (h : Run S v x w d) (s : Nat × Nat) :
    theta w s ≤ s + (maxStep S * w.length, maxStep S * w.length) := by
  induction h with
  | nil => simp [theta, Prod.le_def]
  | @cons v x e w d mem _ _ _ ih =>
    have a := consume_le mem
    have succ : maxStep S * (w.length + 1) = maxStep S * w.length + maxStep S :=
      Nat.mul_succ _ _
    change e.a + (theta w s - e.b) ≤ s + (maxStep S * (w.length + 1), _)
    simp only [List.length_cons, Prod.le_def, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
      at ih ⊢
    omega

theorem theta_le_H {v : Fin S.n} {x : Nat × Nat} {w : List (Edge S.n)}
    {d : Fin S.n × (Nat × Nat)} (h : Run S v x w d) {s : Nat × Nat}
    (seed : s ≤ (maxSeed S, maxSeed S)) {R : Nat} (len : w.length ≤ R) :
    theta w s ≤ (maxSeed S + maxStep S * R, maxSeed S + maxStep S * R) := by
  have t := theta_le h s
  have m := Nat.mul_le_mul_left (maxStep S) len
  simp only [Prod.le_def, Prod.fst_add, Prod.snd_add] at t seed ⊢
  omega

/-! ## Minimal generators -/

variable (S) in
/-- A minimal winning marking. -/
def MinWin (v : Fin S.n) (x : Nat × Nat) : Prop :=
  Win S v x ∧ ∀ y, Win S v y → y ≤ x → y = x

/-- Every coordinate of every minimal winning marking is at most `H S`. No width
promise is used. -/
theorem minWin_le_H {v : Fin S.n} {x : Nat × Nat} (h : MinWin S v x) : x ≤ (H S, H S) := by
  obtain ⟨w, d, len, run, s, mem, cov⟩ := exists_short_run h.1
  obtain ⟨d', run', eq, cov'⟩ := run_theta run s
  have win := win_of_run run' ⟨s, eq ▸ mem, cov'⟩
  have eqx := h.2 _ win (theta_le_of_run run cov)
  have bound := theta_le_H run (s := s) (by
    have := seed_le mem
    exact ⟨this.1, this.2⟩) len
  rw [eqx] at bound
  exact bound

end Minerva.Experiments.FutureEvidence.TwoCounterPathBound

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterPathBound.Within' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterPathBound.Within

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterPathBound.within_mono' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterPathBound.within_mono

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterPathBound.within_of_path' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterPathBound.within_of_path

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterPathBound.path_of_within' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterPathBound.path_of_within

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterPathBound.within_trans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterPathBound.within_trans

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterPathBound.within_stable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterPathBound.within_stable

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterPathBound.within_stable_univ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterPathBound.within_stable_univ

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterPathBound.within_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterPathBound.within_le

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterPathBound.within_le_univ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterPathBound.within_le_univ

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterPathBound.F₀' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterPathBound.F₀

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterPathBound.Q₁' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterPathBound.Q₁

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterPathBound.F₁' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterPathBound.F₁

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterPathBound.Q₂' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterPathBound.Q₂

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterPathBound.F₂' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterPathBound.F₂

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterPathBound.H' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterPathBound.H

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterPathBound.Cov' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterPathBound.Cov

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterPathBound.Seeded' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterPathBound.Seeded

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterPathBound.consume_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterPathBound.consume_le

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterPathBound.seed_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterPathBound.seed_le

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterPathBound.maxStep_swap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterPathBound.maxStep_swap

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterPathBound.maxSeed_swap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterPathBound.maxSeed_swap

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterPathBound.F₁_swap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterPathBound.F₁_swap

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterPathBound.graph_of_win' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterPathBound.graph_of_win

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterPathBound.graph_short' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterPathBound.graph_short

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterPathBound.lift_graph' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterPathBound.lift_graph

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterPathBound.within_F₁' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterPathBound.within_F₁

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterPathBound.lift_fst' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterPathBound.lift_fst

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterPathBound.lift_snd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterPathBound.lift_snd

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterPathBound.within_F₂' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterPathBound.within_F₂

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterPathBound.Run' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterPathBound.Run

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterPathBound.path_of_run' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterPathBound.path_of_run

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterPathBound.win_of_run' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterPathBound.win_of_run

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterPathBound.run_of_within' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterPathBound.run_of_within

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterPathBound.exists_short_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterPathBound.exists_short_run

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterPathBound.win_iff_short_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterPathBound.win_iff_short_run

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterPathBound.need' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterPathBound.need

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterPathBound.theta' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterPathBound.theta

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterPathBound.theta_le_of_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterPathBound.theta_le_of_run

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterPathBound.run_above' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterPathBound.run_above

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterPathBound.run_theta' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterPathBound.run_theta

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterPathBound.theta_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterPathBound.theta_le

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterPathBound.theta_le_H' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterPathBound.theta_le_H

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterPathBound.MinWin' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterPathBound.MinWin

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterPathBound.minWin_le_H' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterPathBound.minWin_le_H
