import Mathlib.Data.Nat.Find
import Minerva.Experiments.FutureEvidence.VectorBoxInvariant

/-!
# Normalization of width-two sources in every dimension

Theorem C with `d` counters: translating each
control by a lower bound `l v` of its winning markings gives a source whose winning
sets are the translated winning sets (`win_normalize_iff`). `IsMinima` asks for one
attaining winning marking per coordinate; one marking that attains every minimum need
not exist. Minima exist at every control (`exists_minima`).

`W2At` is width two as a set equation, with no cardinality. Under `IsMinima` the two
generators of a width-two control have disjoint supports after translation
(`w2At_supports_disjoint`), so the normalized source is `NormW2At`
(`normW2At_normalize`). With `win_iff_hit_of_normW2` of `VectorBoxInvariant` this
gives box exactness in original coordinates for width two on the forward cone of
the query (`win_iff_hit_of_w2_dim`, for `2 ≤ d`).

Exactness is per query, not per control, and concerns Boolean seed hits only. The
promise is width two on the whole cone; it is never mixed per control with the
max-closed promise without a direction rule (see `win_iff_hit_of_compatible_dim`). The
minima search, activation, the chart checker, the path bound
and a producer are not part of this file.
-/

namespace Minerva.Experiments.FutureEvidence.VectorNormalize

open VectorBoxInvariant

variable {d : Nat} (S : Source d)

def Coreachable (v : Fin S.n) : Prop := ∃ x, Win S v x

/-- At most two generators. The statement uses no cardinality and no Dickson lemma. -/
def W2At (v : Fin S.n) : Prop :=
  WinSet S v = ∅ ∨ (∃ p, WinSet S v = Set.Ici p) ∨
    (∃ p q, WinSet S v = Set.Ici p ∪ Set.Ici q)

/-- `l v` is a lower bound of the winning set. When the set is nonempty, each
coordinate of `l v` is attained by some winning marking. -/
def IsMinima (l : Fin S.n → Vec d) (v : Fin S.n) : Prop :=
  (∀ x ∈ WinSet S v, l v ≤ x) ∧
    (Coreachable S v → ∀ i, ∃ x ∈ WinSet S v, x i = l v i)

/-! ## Normalization (Theorem C) -/

/-- Truncated form of `h = max 0 (max (a - l v) (-g))`, `g = l v - a + b - l w`. -/
def normConsume {n : Nat} (l : Fin n → Vec d) (e : Edge n d) : Vec d :=
  (e.a - l e.src) ⊔ ((l e.dst + e.a) - (l e.src + e.b))

/-- Truncated form of `h + g`. The value is never truncated. -/
def normProduce {n : Nat} (l : Fin n → Vec d) (e : Edge n d) : Vec d :=
  (normConsume l e + l e.src + e.b) - (e.a + l e.dst)

def normEdge {n : Nat} (l : Fin n → Vec d) (e : Edge n d) : Edge n d :=
  ⟨e.src, e.dst, normConsume l e, normProduce l e⟩

/-- Same controls and edge order; seeds become `max 0 (s - l v)`. -/
def normalize (l : Fin S.n → Vec d) : Source d :=
  ⟨S.n, S.edges.map (normEdge l), fun v => (S.seeds v).map (· - l v)⟩

variable {S}

private theorem step_project {l : Fin S.n → Vec d} {c c' : Fin S.n × Vec d}
    (h : Step (normalize S l) c c') : Step S (c.1, l c.1 + c.2) (c'.1, l c'.1 + c'.2) := by
  obtain ⟨v, x⟩ := c
  obtain ⟨e', mem', src, guard, rfl⟩ := h
  obtain ⟨e, mem, rfl⟩ := List.mem_map.mp mem'
  change e.src = v at src
  subst src
  change normConsume l e ≤ x at guard
  refine ⟨e, mem, rfl, fun k => ?_, ?_⟩
  · have g : normConsume l e k ≤ x k := guard k
    change e.a k ≤ (l e.src + x) k
    simp only [normConsume, Pi.sup_apply, Pi.sub_apply, Pi.add_apply] at g ⊢
    omega
  · refine Prod.ext rfl (funext fun k => ?_)
    have g : normConsume l e k ≤ x k := guard k
    change (l e.dst + (x - normConsume l e + normProduce l e)) k = (l e.src + x - e.a + e.b) k
    simp only [normProduce, normConsume, Pi.sup_apply, Pi.sub_apply, Pi.add_apply] at g ⊢
    omega

/-- Every normalized winning path projects to an original winning path. -/
theorem win_of_win_normalize {l : Fin S.n → Vec d} {v : Fin S.n} {z : Vec d}
    (h : Win (normalize S l) v z) : Win S v (l v + z) := by
  obtain ⟨c, path, s', mem', below⟩ := h
  have lift : ∀ {c f}, Relation.ReflTransGen (Step (normalize S l)) c f →
      Relation.ReflTransGen (Step S) (c.1, l c.1 + c.2) (f.1, l f.1 + f.2) := by
    intro c f p
    induction p with
    | refl => exact .refl
    | tail _ step ih => exact ih.tail (step_project step)
  refine ⟨(c.1, l c.1 + c.2), lift path, ?_⟩
  obtain ⟨s, mem, rfl⟩ := List.mem_map.mp mem'
  refine ⟨s, mem, fun k => ?_⟩
  have b : (s - l c.1) k ≤ c.2 k := below k
  change s k ≤ (l c.1 + c.2) k
  simp only [Pi.sub_apply, Pi.add_apply] at b ⊢
  omega

private theorem win_normalize_of_path {l : Fin S.n → Vec d}
    (hl : ∀ v x, Win S v x → l v ≤ x) {c c' : Fin S.n × Vec d}
    (path : Relation.ReflTransGen (Step S) c c') (cover : Covers S c'.1 c'.2) :
    Win (normalize S l) c.1 (c.2 - l c.1) := by
  induction path using Relation.ReflTransGen.head_induction_on with
  | refl =>
    obtain ⟨s, mem, below⟩ := cover
    refine win_of_covers ⟨s - l c'.1, List.mem_map_of_mem mem, fun k => ?_⟩
    have b : s k ≤ c'.2 k := below k
    change (s - l c'.1) k ≤ (c'.2 - l c'.1) k
    simp only [Pi.sub_apply]
    omega
  | head step rest ih =>
    rename_i c c''
    have wc : Win S c.1 c.2 := ⟨_, Relation.ReflTransGen.head step rest, cover⟩
    have wc' : Win S c''.1 c''.2 := ⟨_, rest, cover⟩
    have lc := hl _ _ wc
    have lc' := hl _ _ wc'
    obtain ⟨v, x⟩ := c
    obtain ⟨e, mem, src, guard, rfl⟩ := step
    change e.src = v at src
    subst src
    refine win_of_step (S := normalize S l) (c := (e.src, x - l e.src))
      (c' := (e.dst, (x - e.a + e.b) - l e.dst))
      ⟨normEdge l e, List.mem_map_of_mem mem, rfl, fun k => ?_, ?_⟩ ih
    · have g : e.a k ≤ x k := guard k
      have l1 : l e.src k ≤ x k := lc k
      have l2 : l e.dst k ≤ (x - e.a + e.b) k := lc' k
      change normConsume l e k ≤ (x - l e.src) k
      simp only [normConsume, Pi.sup_apply, Pi.sub_apply, Pi.add_apply] at l2 ⊢
      omega
    · refine Prod.ext rfl (funext fun k => ?_)
      have g : e.a k ≤ x k := guard k
      have l1 : l e.src k ≤ x k := lc k
      have l2 : l e.dst k ≤ (x - e.a + e.b) k := lc' k
      change (x - e.a + e.b - l e.dst) k =
        (x - l e.src - normConsume l e + normProduce l e) k
      simp only [normProduce, normConsume, Pi.sup_apply, Pi.sub_apply, Pi.add_apply]
        at l2 ⊢
      omega

/-- Theorem C. Only a lower bound on every winning marking is assumed; no width
promise. -/
theorem win_normalize_iff {l : Fin S.n → Vec d} (hl : ∀ v x, Win S v x → l v ≤ x)
    (v : Fin S.n) (z : Vec d) : Win (normalize S l) v z ↔ Win S v (l v + z) := by
  refine ⟨win_of_win_normalize, fun ⟨c, path, cover⟩ => ?_⟩
  have h := win_normalize_of_path hl path cover
  have eq : l v + z - l v = z := funext fun k => by
    simp only [Pi.add_apply, Pi.sub_apply]
    omega
  rwa [eq] at h

theorem reach_of_reach_normalize {l : Fin S.n → Vec d} {r v : Fin S.n}
    (h : Reach (normalize S l) r v) : Reach S r v := by
  induction h with
  | refl => exact .refl
  | tail _ edge ih =>
    obtain ⟨e', mem', src, dst⟩ := edge
    obtain ⟨e, mem, rfl⟩ := List.mem_map.mp mem'
    exact ih.tail ⟨e, mem, src, dst⟩

/-! ## Minima -/

variable (S) in
/-- Coordinate minima exist at every control. -/
theorem exists_minima : ∃ l : Fin S.n → Vec d, ∀ v, IsMinima S l v := by
  classical
  have at_v : ∀ v, ∃ p : Vec d, IsMinima S (fun _ => p) v := fun v => by
    by_cases c : Coreachable S v
    · have h : ∀ i, ∃ k, ∃ x ∈ WinSet S v, x i = k := fun i =>
        let ⟨x, hx⟩ := c; ⟨x i, x, hx, rfl⟩
      exact ⟨fun i => Nat.find (h i),
        fun x hx i => Nat.find_min' (h i) ⟨x, hx, rfl⟩, fun _ i => Nat.find_spec (h i)⟩
    · exact ⟨0, fun x hx => absurd ⟨x, hx⟩ c, fun h => absurd h c⟩
  exact ⟨fun v => Classical.choose (at_v v), fun v => Classical.choose_spec (at_v v)⟩

/-! ## Width two after normalization -/

/-- Under `IsMinima` the translated generators of a width-two control have disjoint
supports. -/
theorem w2At_supports_disjoint {l : Fin S.n → Vec d} {v : Fin S.n} (m : IsMinima S l v)
    {p q : Vec d} (h : WinSet S v = Set.Ici p ∪ Set.Ici q) (i : Fin d) :
    min (p i - l v i) (q i - l v i) = 0 := by
  have win : ∀ y, y ∈ WinSet S v ↔ p ≤ y ∨ q ≤ y := fun y => Set.ext_iff.mp h y
  obtain ⟨x, hx, xi⟩ := m.2 ⟨p, (win p).2 (Or.inl le_rfl)⟩ i
  rcases (win x).1 hx with le | le
  · have : p i ≤ x i := le i
    omega
  · have : q i ≤ x i := le i
    omega

private theorem le_add_iff {p a z : Vec d} : p ≤ a + z ↔ p - a ≤ z :=
  ⟨fun h k => by
    have h' : p k ≤ a k + z k := h k
    change p k - a k ≤ z k
    omega,
  fun h k => by
    have h' : p k - a k ≤ z k := h k
    change p k ≤ a k + z k
    omega⟩

/-- Under `IsMinima` everywhere, a width-two control is normalized width two in the
normalized source. -/
theorem normW2At_normalize {l : Fin S.n → Vec d} (m : ∀ v, IsMinima S l v) {v : Fin S.n}
    (w : W2At S v) : NormW2At (normalize S l) v := by
  have key : ∀ z, z ∈ WinSet (normalize S l) v ↔ l v + z ∈ WinSet S v :=
    win_normalize_iff (fun u x h => (m u).1 x h) v
  rcases w with empty | ⟨p, hp⟩ | ⟨p, q, hpq⟩
  · refine Or.inl (Set.ext fun z => ⟨fun hz => ?_, fun h => h.elim⟩)
    have := (key z).1 hz
    rw [empty] at this
    exact this
  · refine Or.inr (Or.inl (Set.ext fun z => ⟨fun _ => trivial, fun _ => (key z).2 ?_⟩))
    have win : ∀ y, y ∈ WinSet S v ↔ p ≤ y := fun y => Set.ext_iff.mp hp y
    rw [win]
    intro i
    obtain ⟨x, hx, xi⟩ := (m v).2 ⟨p, (win p).2 le_rfl⟩ i
    have h1 : p i ≤ x i := (win x).1 hx i
    change p i ≤ l v i + z i
    omega
  · refine Or.inr (Or.inr ⟨p - l v, q - l v, Set.ext fun z => ?_, funext fun i => ?_⟩)
    · rw [key, hpq]
      change p ≤ l v + z ∨ q ≤ l v + z ↔ p - l v ≤ z ∨ q - l v ≤ z
      rw [le_add_iff, le_add_iff]
    · exact w2At_supports_disjoint (m v) hpq i

/-- Box exactness in original coordinates for width two on the forward cone of the
query, for `2 ≤ d`. Exactness is per query, not per control. The statement is about
Boolean seed hits only. The promise is width two on the whole cone; it is never mixed
per control with the max-closed promise without a direction rule (see
`win_iff_hit_of_compatible_dim`). -/
theorem win_iff_hit_of_w2_dim (hd : 2 ≤ d) {l : Fin S.n → Vec d} (m : ∀ v, IsMinima S l v)
    {r : Fin S.n} (cone : ∀ v, Reach S r v → W2At S v) (z : Vec d) :
    Win S r (l r + z) ↔ Hit (normalize S l) r z := by
  rw [← win_normalize_iff (fun v x h => (m v).1 x h)]
  exact win_iff_hit_of_normW2 hd
    (fun v reach => normW2At_normalize m (cone v (reach_of_reach_normalize reach))) z

end Minerva.Experiments.FutureEvidence.VectorNormalize

/-- info: 'Minerva.Experiments.FutureEvidence.VectorNormalize.Coreachable' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorNormalize.Coreachable

/-- info: 'Minerva.Experiments.FutureEvidence.VectorNormalize.W2At' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorNormalize.W2At

/-- info: 'Minerva.Experiments.FutureEvidence.VectorNormalize.IsMinima' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorNormalize.IsMinima

/-- info: 'Minerva.Experiments.FutureEvidence.VectorNormalize.normConsume' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorNormalize.normConsume

/-- info: 'Minerva.Experiments.FutureEvidence.VectorNormalize.normProduce' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorNormalize.normProduce

/-- info: 'Minerva.Experiments.FutureEvidence.VectorNormalize.normEdge' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorNormalize.normEdge

/-- info: 'Minerva.Experiments.FutureEvidence.VectorNormalize.normalize' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorNormalize.normalize

/-- info: 'Minerva.Experiments.FutureEvidence.VectorNormalize.win_of_win_normalize' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorNormalize.win_of_win_normalize

/-- info: 'Minerva.Experiments.FutureEvidence.VectorNormalize.win_normalize_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorNormalize.win_normalize_iff

/-- info: 'Minerva.Experiments.FutureEvidence.VectorNormalize.reach_of_reach_normalize' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorNormalize.reach_of_reach_normalize

/-- info: 'Minerva.Experiments.FutureEvidence.VectorNormalize.exists_minima' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorNormalize.exists_minima

/-- info: 'Minerva.Experiments.FutureEvidence.VectorNormalize.w2At_supports_disjoint' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorNormalize.w2At_supports_disjoint

/-- info: 'Minerva.Experiments.FutureEvidence.VectorNormalize.normW2At_normalize' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorNormalize.normW2At_normalize

/-- info: 'Minerva.Experiments.FutureEvidence.VectorNormalize.win_iff_hit_of_w2_dim' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorNormalize.win_iff_hit_of_w2_dim

/-!
# Compatible mixed sources in original coordinates

 N10 (report lines 527-549; audit O39 S2b). Theorem C transfers the compatibility
rule of `win_iff_hit_of_compatible` to original coordinates. A W2 control becomes
normalized W2 (`normW2At_normalize`). A max-closed losing set stays max-closed under the
translation by a lower bound of the winning set (`maxClosed_lose_normalize`), because
`l v + (x ⊔ y) = (l v + x) ⊔ (l v + y)`. Normalization keeps the edge graph, so the
direction rule transfers unchanged. `win_iff_hit_of_compatible_dim` is the result, for
`2 ≤ d`.

Translation by zero is the identity on hits (`hit_normalize_zero`), so a pin on a
source with zero minima reads `Win ↔ Hit` on the source itself.
-/

namespace Minerva.Experiments.FutureEvidence.VectorNormalize

open VectorBoxInvariant

variable {d : Nat} {S : Source d}

/-- A max-closed losing set stays max-closed after translation by a lower bound of the
winning set. -/
theorem maxClosed_lose_normalize {l : Fin S.n → Vec d} (hl : ∀ v x, Win S v x → l v ≤ x)
    {v : Fin S.n} (h : MaxClosed (Lose S v)) : MaxClosed (Lose (normalize S l) v) := by
  intro x hx y hy w
  have key := win_normalize_iff hl v
  have eq : l v + (x ⊔ y) = (l v + x) ⊔ (l v + y) := funext fun k => by
    simp only [Pi.add_apply, Pi.sup_apply]
    omega
  refine h _ (fun wx => hx ((key x).2 wx)) _ (fun wy => hy ((key y).2 wy)) ?_
  rw [← eq]
  exact (key _).1 w

/-- Translation by zero keeps every hit. -/
theorem hit_normalize_zero {r : Fin S.n} {z : Vec d} :
    Hit (normalize S 0) r z ↔ Hit S r z := by
  obtain ⟨n, edges, seeds⟩ := S
  have h1 : edges.map (normEdge (0 : Fin n → Vec d)) = edges := by
    refine (List.map_congr_left fun e _ => ?_).trans (List.map_id edges)
    obtain ⟨src, dst, a, b⟩ := e
    simp only [normEdge, normConsume, normProduce, id]
    congr 1 <;> funext k <;> simp only [Pi.sup_apply, Pi.sub_apply, Pi.add_apply,
      Pi.zero_apply] <;> omega
  have h2 : (fun v => (seeds v).map (· - (0 : Fin n → Vec d) v)) = seeds := by
    funext v
    exact (List.map_congr_left fun x _ => funext fun k => Nat.sub_zero (x k)).trans
      (List.map_id _)
  change Hit ⟨n, edges.map (normEdge 0), fun v => (seeds v).map (· - (0 : Fin n → Vec d) v)⟩
    r z ↔ _
  rw [h1, h2]

/-- Box exactness in original coordinates under the one-way compatibility rule, for
`2 ≤ d`. Tagged controls on the cone of `r` are W2, untagged controls have max-closed
losing sets, and no edge goes from an untagged to a tagged control. Exactness is per
query; the statement is about Boolean seed hits only. -/
theorem win_iff_hit_of_compatible_dim (hd : 2 ≤ d) {l : Fin S.n → Vec d}
    (m : ∀ v, IsMinima S l v) {r : Fin S.n} (tag : Fin S.n → Bool)
    (w : ∀ v, Reach S r v → tag v → W2At S v)
    (mc : ∀ v, Reach S r v → ¬ tag v → MaxClosed (Lose S v))
    (dir : ∀ e ∈ S.edges, ¬ tag e.src → ¬ tag e.dst) (z : Vec d) :
    Win S r (l r + z) ↔ Hit (normalize S l) r z := by
  have hl : ∀ v x, Win S v x → l v ≤ x := fun v x h => (m v).1 x h
  rw [← win_normalize_iff hl]
  refine win_iff_hit_of_compatible (S := normalize S l) hd tag
    (fun v reach t => normW2At_normalize m (w v (reach_of_reach_normalize reach) t))
    (fun v reach t => maxClosed_lose_normalize hl (mc v (reach_of_reach_normalize reach) t))
    (fun e' mem' ts => ?_) z
  obtain ⟨e, mem, rfl⟩ := List.mem_map.mp mem'
  exact dir e mem ts

end Minerva.Experiments.FutureEvidence.VectorNormalize

/-- info: 'Minerva.Experiments.FutureEvidence.VectorNormalize.maxClosed_lose_normalize' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorNormalize.maxClosed_lose_normalize

/-- info: 'Minerva.Experiments.FutureEvidence.VectorNormalize.hit_normalize_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorNormalize.hit_normalize_zero

/-- info: 'Minerva.Experiments.FutureEvidence.VectorNormalize.win_iff_hit_of_compatible_dim' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorNormalize.win_iff_hit_of_compatible_dim
