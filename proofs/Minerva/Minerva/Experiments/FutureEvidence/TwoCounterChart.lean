import Minerva.Experiments.FutureEvidence.TwoCounterUniversalOrigin

/-!
# Chart origins check two-counter candidate bases

The chart construction (EXACT2, report lines 437-471) as restates it
(report lines 406-440). A candidate family lists finite generators at every control.
Upper inclusion is two finite checks: every seed and every edge predecessor of a
candidate lies above a candidate. It proves that every winning marking lies above a
candidate (`win_mem_up`). It does not prove the converse.

The chart source has one control per listed pair `(v, c)`. A residual `z` at `(v, c)`
represents the original marking `c + z`. A chart edge for `e : v → w` and the pair
`(c, t)` consumes `h = max(0, a - c, -g)` and produces `h + g`, with
`g = c - a + b - t`; it fires exactly when the original edge fires at `c + z` and
arrives above `t`. Under upper inclusion a listed `c` wins exactly when its chart
origin wins. The universal-origin lemma on the chart then decides exactness with
box queries only: no width promise, no support layers (Theorem F) and no magnitude
bound.
-/

namespace Minerva.Experiments.FutureEvidence.TwoCounterChart

open TwoCounterBackwardBasis TwoCounterActivation TwoCounterUniversalOrigin

variable (S : Source)

/-! ## Candidates and upper inclusion -/

/-- The markings above some listed candidate at `v`. -/
def Up (C : Fin S.n → List (Nat × Nat)) (v : Fin S.n) : Set (Nat × Nat) :=
  {x | ∃ c ∈ C v, c ≤ x}

/-- The least marking that enables `e` and arrives above `t`. -/
def pred {n : Nat} (e : Edge n) (t : Nat × Nat) : Nat × Nat := e.a + (t - e.b)

/-- Seeds and edge predecessors of candidates lie above candidates. -/
def UpperIncl (C : Fin S.n → List (Nat × Nat)) : Prop :=
  (∀ v, ∀ s ∈ S.seeds v, ∃ c ∈ C v, c ≤ s) ∧
    (∀ e ∈ S.edges, ∀ t ∈ C e.dst, ∃ c ∈ C e.src, c ≤ pred e t)

/-- Boolean order on pairs. -/
def leB (x y : Nat × Nat) : Bool := decide (x.1 ≤ y.1) && decide (x.2 ≤ y.2)

/-- Some listed candidate at `v` is below `x`. -/
def upB (C : Fin S.n → List (Nat × Nat)) (v : Fin S.n) (x : Nat × Nat) : Bool :=
  (C v).any fun c => leB c x

/-- The two upper-inclusion checks as list traversals. -/
def upperInclB (C : Fin S.n → List (Nat × Nat)) : Bool :=
  (List.finRange S.n).all (fun v => (S.seeds v).all (upB S C v)) &&
    S.edges.all fun e => (C e.dst).all fun t => upB S C e.src (pred e t)

variable {S}

theorem leB_iff {x y : Nat × Nat} : leB x y = true ↔ x ≤ y := by
  simp [leB, Prod.le_def]

theorem upB_iff {C : Fin S.n → List (Nat × Nat)} {v : Fin S.n} {x : Nat × Nat} :
    upB S C v x = true ↔ x ∈ Up S C v := by
  simp [upB, Up, leB_iff]

theorem upperInclB_iff {C : Fin S.n → List (Nat × Nat)} :
    upperInclB S C = true ↔ UpperIncl S C := by
  simp only [upperInclB, UpperIncl, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
    true_imp_iff, upB_iff, Up, Set.mem_setOf_eq]

/-- A step from `x` through `e` that arrives above `t` starts above `pred e t`. -/
theorem pred_le {n : Nat} {e : Edge n} {x t : Nat × Nat} (guard : e.a ≤ x)
    (h : t ≤ x - e.a + e.b) : pred e t ≤ x := by
  simp only [pred, Prod.le_def, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
    at guard h ⊢
  omega

/-- Upper inclusion puts every winning marking above a candidate (`L ⊆ Up C`). -/
theorem win_mem_up {C : Fin S.n → List (Nat × Nat)} (h : UpperIncl S C) {v : Fin S.n}
    {x : Nat × Nat} (w : Win S v x) : x ∈ Up S C v := by
  obtain ⟨d, path, cover⟩ := w
  have key : ∀ {c : Fin S.n × (Nat × Nat)}, Relation.ReflTransGen (Step S) c d →
      c.2 ∈ Up S C c.1 := by
    intro c p
    induction p using Relation.ReflTransGen.head_induction_on with
    | refl =>
      obtain ⟨s, mem, le⟩ := cover
      obtain ⟨c, hc, le'⟩ := h.1 _ s mem
      exact ⟨c, hc, le_trans le' le⟩
    | head step _ ih =>
      obtain ⟨e, mem, src, guard, rfl⟩ := step
      obtain ⟨t, ht, le⟩ := ih
      obtain ⟨c, hc, le'⟩ := h.2 e mem t ht
      rw [← src]
      exact ⟨c, hc, le_trans le' (pred_le guard le)⟩
  exact key path

/-! ## The chart source -/

variable (S)

/-- One pair `(v, c)` for every listed candidate, in control order then list order. -/
def nodes (C : Fin S.n → List (Nat × Nat)) : List (Fin S.n × (Nat × Nat)) :=
  (List.finRange S.n).flatMap fun v => (C v).map fun c => (v, c)

/-- Chart consume `h = max(0, a - c, t + a - c - b)`, truncated. -/
def chartConsume {n : Nat} (c t : Nat × Nat) (e : Edge n) : Nat × Nat :=
  (e.a - c) ⊔ ((t + e.a) - (c + e.b))

/-- Chart produce `h + g` with `g = c - a + b - t`. The value is never truncated. -/
def chartProduce {n : Nat} (c t : Nat × Nat) (e : Edge n) : Nat × Nat :=
  (chartConsume c t e + c + e.b) - (e.a + t)

/-- One chart edge for every original edge and every pair of listed endpoints. -/
def chartEdges (N : List (Fin S.n × (Nat × Nat))) : List (Edge N.length) :=
  S.edges.flatMap fun e =>
    ((List.finRange N.length).filter fun i => (N.get i).1 = e.src).flatMap fun i =>
      ((List.finRange N.length).filter fun j => (N.get j).1 = e.dst).map fun j =>
        ⟨i, j, chartConsume (N.get i).2 (N.get j).2 e, chartProduce (N.get i).2 (N.get j).2 e⟩

/-- The chart over a node list, with residual seeds `s - c`. -/
def chartOn (N : List (Fin S.n × (Nat × Nat))) : Source :=
  ⟨N.length, chartEdges S N, fun i => (S.seeds (N.get i).1).map (· - (N.get i).2)⟩

/-- The chart source of a candidate family. The node list is built once. -/
def chart (C : Fin S.n → List (Nat × Nat)) : Source := chartOn S (nodes S C)

/-- The pair that a chart control represents. -/
def node (C : Fin S.n → List (Nat × Nat)) (i : Fin (chart S C).n) : Fin S.n × (Nat × Nat) :=
  (nodes S C).get i

variable {S}

theorem mem_nodes {C : Fin S.n → List (Nat × Nat)} {p : Fin S.n × (Nat × Nat)} :
    p ∈ nodes S C ↔ p.2 ∈ C p.1 := by
  obtain ⟨v, c⟩ := p
  simp [nodes]

theorem node_mem (C : Fin S.n → List (Nat × Nat)) (i : Fin (chart S C).n) :
    (node S C i).2 ∈ C (node S C i).1 :=
  mem_nodes.1 (List.get_mem _ _)

theorem exists_node {C : Fin S.n → List (Nat × Nat)} {v : Fin S.n} {c : Nat × Nat}
    (h : c ∈ C v) : ∃ i, node S C i = (v, c) := by
  obtain ⟨i, hi⟩ := List.mem_iff_get.1 ((mem_nodes (C := C) (p := (v, c))).2 h)
  exact ⟨i, hi⟩

private theorem mem_chartEdges {N : List (Fin S.n × (Nat × Nat))} {E : Edge N.length} :
    E ∈ chartEdges S N ↔ ∃ e ∈ S.edges, ∃ i j, (N.get i).1 = e.src ∧ (N.get j).1 = e.dst ∧
      E = ⟨i, j, chartConsume (N.get i).2 (N.get j).2 e,
        chartProduce (N.get i).2 (N.get j).2 e⟩ := by
  simp only [chartEdges, List.mem_flatMap, List.mem_filter, List.mem_map, List.mem_finRange,
    true_and, decide_eq_true_eq]
  constructor
  · rintro ⟨e, mem, i, si, j, dj, rfl⟩
    exact ⟨e, mem, i, j, si, dj, rfl⟩
  · rintro ⟨e, mem, i, j, si, dj, rfl⟩
    exact ⟨e, mem, i, si, j, dj, rfl⟩

/-- The chart guard is the original guard plus arrival above `t`. -/
theorem chartConsume_le_iff {n : Nat} {c t z : Nat × Nat} {e : Edge n} :
    chartConsume c t e ≤ z ↔ e.a ≤ c + z ∧ t ≤ c + z - e.a + e.b := by
  simp only [chartConsume, Prod.le_def, Prod.fst_add, Prod.snd_add, Prod.fst_sub,
    Prod.snd_sub, Prod.fst_sup, Prod.snd_sup]
  omega

/-- The exact chart step: a chart step from `((v, c), z)` to `((w, t), z')` is an
original step from `c + z` through some edge `v → w` that arrives at `t + z'`. -/
theorem chart_step_iff {N : List (Fin S.n × (Nat × Nat))} {i j : Fin N.length}
    {z z' : Nat × Nat} :
    Step (chartOn S N) (i, z) (j, z') ↔ ∃ e ∈ S.edges, (N.get i).1 = e.src ∧
      (N.get j).1 = e.dst ∧ e.a ≤ (N.get i).2 + z ∧
      (N.get j).2 + z' = (N.get i).2 + z - e.a + e.b := by
  constructor
  · rintro ⟨E, mem, src, guard, eq⟩
    obtain ⟨e, emem, i', j', si, dj, rfl⟩ := mem_chartEdges.1 mem
    change i' = i at src
    subst src
    simp only [Prod.mk.injEq] at eq
    obtain ⟨rfl, rfl⟩ := eq
    have g := chartConsume_le_iff.1 guard
    refine ⟨e, emem, si, dj, g.1, ?_⟩
    simp only [chartConsume, chartProduce, Prod.ext_iff, Prod.le_def, Prod.fst_add,
      Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Prod.fst_sup, Prod.snd_sup] at g guard ⊢
    omega
  · rintro ⟨e, emem, si, dj, guard, eq⟩
    have g : chartConsume (N.get i).2 (N.get j).2 e ≤ z :=
      chartConsume_le_iff.2 ⟨guard, by
        rw [← eq]
        simp only [Prod.le_def, Prod.fst_add, Prod.snd_add]
        omega⟩
    refine ⟨_, mem_chartEdges.2 ⟨e, emem, i, j, si, dj, rfl⟩, rfl, g, ?_⟩
    simp only [Prod.mk.injEq, true_and]
    simp only [chartConsume, chartProduce, Prod.ext_iff, Prod.le_def, Prod.fst_add,
      Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Prod.fst_sup, Prod.snd_sup] at g guard eq ⊢
    omega

/-- Chart runs project to original runs. -/
theorem win_of_win_chartOn {N : List (Fin S.n × (Nat × Nat))} {i : Fin N.length}
    {z : Nat × Nat} (h : Win (chartOn S N) i z) :
    Win S (N.get i).1 ((N.get i).2 + z) := by
  obtain ⟨d, path, s', mem', below⟩ := h
  have lift : ∀ {c f : Fin N.length × (Nat × Nat)},
      Relation.ReflTransGen (Step (chartOn S N)) c f →
      Relation.ReflTransGen (Step S) ((N.get c.1).1, (N.get c.1).2 + c.2)
        ((N.get f.1).1, (N.get f.1).2 + f.2) := by
    intro c f p
    induction p with
    | refl => exact .refl
    | tail _ step ih =>
      rename_i b f _
      obtain ⟨e, emem, si, dj, guard, eq⟩ := chart_step_iff.1 step
      refine ih.tail ⟨e, emem, si.symm, guard, ?_⟩
      rw [dj, eq]
  refine ⟨_, lift path, ?_⟩
  obtain ⟨s, mem, rfl⟩ := List.mem_map.1 mem'
  refine ⟨s, mem, ?_⟩
  simp only [Prod.le_def, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] at below ⊢
  omega

/-- Under upper inclusion, original runs from a listed candidate lift to chart runs. -/
theorem win_chartOn_of_win {C : Fin S.n → List (Nat × Nat)} (h : UpperIncl S C)
    {N : List (Fin S.n × (Nat × Nat))} (hN : ∀ w t, t ∈ C w → (w, t) ∈ N)
    {i : Fin N.length} {z : Nat × Nat} (w : Win S (N.get i).1 ((N.get i).2 + z)) :
    Win (chartOn S N) i z := by
  obtain ⟨d, path, cover⟩ := w
  have key : ∀ {a : Fin S.n × (Nat × Nat)}, Relation.ReflTransGen (Step S) a d →
      ∀ (i : Fin N.length) z, (N.get i).1 = a.1 → (N.get i).2 + z = a.2 →
        Win (chartOn S N) i z := by
    intro a p
    induction p using Relation.ReflTransGen.head_induction_on with
    | refl =>
      intro i z h1 h2
      obtain ⟨s, mem, le⟩ := cover
      refine win_of_covers _ ⟨s - (N.get i).2, ?_, ?_⟩
      · exact List.mem_map_of_mem (h1 ▸ mem)
      · rw [← h2] at le
        simp only [Prod.le_def, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
          at le ⊢
        omega
    | head step rest ih =>
      rename_i a a'
      intro i z h1 h2
      have wa' : Win S a'.1 a'.2 := win_of_path S rest cover
      obtain ⟨t, ht, le⟩ := win_mem_up h wa'
      obtain ⟨j, hj⟩ := List.mem_iff_get.1 (hN _ _ ht)
      obtain ⟨e, emem, src, guard, rfl⟩ := step
      have hj1 : (N.get j).1 = e.dst := by rw [hj]
      have hj2 : (N.get j).2 = t := by rw [hj]
      refine win_of_step (chartOn S N) (c := (i, z)) (d := (j, (a.2 - e.a + e.b) - t))
        (chart_step_iff.2 ⟨e, emem, h1.trans src.symm, hj1, h2 ▸ guard, ?_⟩)
        (ih j _ hj1 ?_)
      · rw [hj2, h2]
        simp only [Prod.ext_iff, Prod.le_def, Prod.fst_add, Prod.snd_add, Prod.fst_sub,
          Prod.snd_sub] at le ⊢
        omega
      · rw [hj2]
        simp only [Prod.ext_iff, Prod.le_def, Prod.fst_add, Prod.snd_add, Prod.fst_sub,
          Prod.snd_sub] at le ⊢
        omega
  exact key path i z rfl rfl

private theorem add_zero' (x : Nat × Nat) : x + ((0, 0) : Nat × Nat) = x := by
  simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add, Nat.add_zero, and_self]

/-- Under upper inclusion, a chart origin wins exactly when its candidate wins. -/
theorem win_chart_iff {C : Fin S.n → List (Nat × Nat)} (h : UpperIncl S C)
    (i : Fin (chart S C).n) : Win (chart S C) i (0, 0) ↔ Win S (node S C i).1 (node S C i).2 := by
  constructor
  · intro w
    have := win_of_win_chartOn (N := nodes S C) w
    rwa [add_zero'] at this
  · intro w
    refine win_chartOn_of_win (N := nodes S C) h (fun w t ht => mem_nodes.2 ht) ?_
    rw [add_zero']
    exact w

/-! ## Exact candidates -/

/-- Upper inclusion with every chart origin winning is exactly `WinSet = Up` at every
control. -/
theorem exact_iff {C : Fin S.n → List (Nat × Nat)} :
    UpperIncl S C ∧ (∀ q, Win (chart S C) q (0, 0)) ↔ ∀ v, WinSet S v = Up S C v := by
  constructor
  · rintro ⟨h, all⟩ v
    refine Set.ext fun x => ⟨win_mem_up h, fun ⟨c, hc, le⟩ => ?_⟩
    obtain ⟨i, hi⟩ := exists_node hc
    have := (win_chart_iff h i).1 (all i)
    rw [hi] at this
    exact win_mono S this le
  · intro eq
    have win : ∀ {v x}, x ∈ Up S C v → Win S v x := fun {v x} hx => by
      have : x ∈ WinSet S v := (eq v).symm ▸ hx
      exact this
    have up : ∀ {v x}, Win S v x → x ∈ Up S C v := fun {v x} hx => by
      have : x ∈ WinSet S v := hx
      exact eq v ▸ this
    have h : UpperIncl S C := by
      refine ⟨fun v s mem => up (win_of_covers S ⟨s, mem, le_rfl⟩), fun e mem t ht => ?_⟩
      refine up (win_of_step S (c := (e.src, pred e t)) (d := (e.dst, pred e t - e.a + e.b))
        ⟨e, mem, rfl, ?_, rfl⟩ (win_mono S (win ⟨t, ht, le_rfl⟩) ?_))
      · simp only [pred, Prod.le_def, Prod.fst_add, Prod.snd_add]
        omega
      · simp only [pred, Prod.le_def, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
        omega
    exact ⟨h, fun i => (win_chart_iff h i).2 (win ⟨_, node_mem C i, le_rfl⟩)⟩

variable (S)

/-- Upper inclusion, then the activated closure at every chart origin. -/
def exactCandidate (C : Fin S.n → List (Nat × Nat)) : Bool :=
  upperInclB S C && allOriginsHit (chart S C)

variable {S}

/-- The exact-candidate checker decides `WinSet = Up` at every control, for every
source and every finite candidate family. -/
theorem exactCandidate_iff {C : Fin S.n → List (Nat × Nat)} :
    exactCandidate S C = true ↔ ∀ v, WinSet S v = Up S C v := by
  rw [← exact_iff, exactCandidate, Bool.and_eq_true, upperInclB_iff, allOriginsHit_iff]

/-! ## Canonical form -/

variable (S)

/-- Each list increases strictly in the first coordinate and decreases strictly in the
second. -/
def Canonical (C : Fin S.n → List (Nat × Nat)) : Prop :=
  ∀ v, (C v).Pairwise fun c d => c.1 < d.1 ∧ d.2 < c.2

def canonicalB (C : Fin S.n → List (Nat × Nat)) : Bool :=
  (List.finRange S.n).all fun v => decide ((C v).Pairwise fun c d => c.1 < d.1 ∧ d.2 < c.2)

variable {S}

theorem canonicalB_iff {C : Fin S.n → List (Nat × Nat)} :
    canonicalB S C = true ↔ Canonical S C := by
  simp [canonicalB, Canonical]

/-- Canonical is strict lexicographic order (sorted, no duplicates) together with no
comparable pair (no dominated entry). -/
theorem canonical_iff {C : Fin S.n → List (Nat × Nat)} :
    Canonical S C ↔ ∀ v, (C v).Pairwise fun c d =>
      (c.1 < d.1 ∨ c.1 = d.1 ∧ c.2 < d.2) ∧ ¬ c ≤ d ∧ ¬ d ≤ c := by
  refine forall_congr' fun v => List.Pairwise.iff fun c d => ?_
  simp only [Prod.le_def]
  omega

end Minerva.Experiments.FutureEvidence.TwoCounterChart

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterChart.Up' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterChart.Up

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterChart.pred' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterChart.pred

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterChart.UpperIncl' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterChart.UpperIncl

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterChart.leB' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterChart.leB

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterChart.upB' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterChart.upB

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterChart.upperInclB' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterChart.upperInclB

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterChart.leB_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterChart.leB_iff

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterChart.upB_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterChart.upB_iff

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterChart.upperInclB_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterChart.upperInclB_iff

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterChart.pred_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterChart.pred_le

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterChart.win_mem_up' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterChart.win_mem_up

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterChart.nodes' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterChart.nodes

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterChart.chartConsume' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterChart.chartConsume

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterChart.chartProduce' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterChart.chartProduce

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterChart.chartEdges' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterChart.chartEdges

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterChart.chartOn' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterChart.chartOn

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterChart.chart' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterChart.chart

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterChart.node' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterChart.node

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterChart.mem_nodes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterChart.mem_nodes

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterChart.node_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterChart.node_mem

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterChart.exists_node' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterChart.exists_node

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterChart.chartConsume_le_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterChart.chartConsume_le_iff

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterChart.chart_step_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterChart.chart_step_iff

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterChart.win_of_win_chartOn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterChart.win_of_win_chartOn

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterChart.win_chartOn_of_win' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterChart.win_chartOn_of_win

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterChart.win_chart_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterChart.win_chart_iff

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterChart.exact_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterChart.exact_iff

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterChart.exactCandidate' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterChart.exactCandidate

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterChart.exactCandidate_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterChart.exactCandidate_iff

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterChart.Canonical' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterChart.Canonical

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterChart.canonicalB' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterChart.canonicalB

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterChart.canonicalB_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterChart.canonicalB_iff

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterChart.canonical_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterChart.canonical_iff
