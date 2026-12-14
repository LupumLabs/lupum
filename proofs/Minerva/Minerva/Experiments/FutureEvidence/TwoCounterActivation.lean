import Minerva.Experiments.FutureEvidence.TwoCounterBoxClosure
import Minerva.Experiments.FutureEvidence.TwoCounterMaxPlus

/-!
# Activated box closure for two-counter sources (Theorem E)

The loop Start with the label `z` at `r`, bottom elsewhere, and no
active edge. In each pass, activate every inactive edge whose whole consume vector is
below the current source label. Stop when no edge activates; else close the labels
over the active edges with `maxPlus` (`n` rounds and infinity tags). Activation is
permanent because labels only grow. The fuel is `m + 1` passes of `n` rounds, where
`m` is the edge count; no magnitude bounds a loop. Each phase is one stored `table`,
and `activatedHit` runs the loop once (`activated`).

The result is exact: its downward denotation is the downward closure of the finite
`Deriv` labels (`den_activate`), and it is the least downward-closed `Closed` family
(`den_activate_least`). So `activatedHit` decides `Hit` with no cap and no bound
premise, and under the forward-cone promise it decides `Win`.
-/

namespace Minerva.Experiments.FutureEvidence.TwoCounterActivation

open TwoCounterBackwardBasis TwoCounterBoxClosure TwoCounterMaxPlus

variable {n : Nat}

/-! ## The activation loop -/

/-- Boolean form of `Enabled`: the whole consume vector is below the label. -/
def enabled (e : Edge n) : Label → Bool
  | none => false
  | some U => eleb (.fin e.a.1) U.1 && eleb (.fin e.a.2) U.2

/-- Edges whose activation flag is set. -/
def actEdges (st : List (Edge n × Bool)) : List (Edge n) :=
  (st.filter (·.2)).map (·.1)

/-- Some inactive edge is enabled. -/
def fresh (st : List (Edge n × Bool)) (F : Fin n → Label) : Bool :=
  st.any fun p => !p.2 && enabled p.1 (F p.1.src)

/-- Activate every enabled edge. Flags are never cleared. -/
def grow (st : List (Edge n × Bool)) (F : Fin n → Label) : List (Edge n × Bool) :=
  st.map fun p => (p.1, p.2 || enabled p.1 (F p.1.src))

/-- One closure phase over the active edges: the stored `maxPlus` table. -/
def phase (st : List (Edge n × Bool)) (F : List Label) : List Label :=
  table (actEdges st) (fetch F)

/-- At most `k` passes. A pass with no fresh edge returns its labels. -/
def run : Nat → List (Edge n × Bool) → List Label → List Label
  | 0, _, F => F
  | k + 1, st, F =>
    if fresh st (fetch F) then
      let st' := grow st (fetch F)
      run k st' (phase st' F)
    else F

/-- The label `z` at `r`, bottom elsewhere. -/
def start (r : Fin n) (z : Nat × Nat) : Fin n → Label :=
  fun v => if v = r then some (.fin z.1, .fin z.2) else none

/-- The activated labels, stored as a list. The fuel `m + 1` comes from the edge count
only. -/
def activated (S : Source) (r : Fin S.n) (z : Nat × Nat) : List Label :=
  run (S.edges.length + 1) (S.edges.map fun e => (e, false)) (List.ofFn (start r z))

/-- The activated box closure, read from the stored list. -/
def activate (S : Source) (r : Fin S.n) (z : Nat × Nat) : Fin S.n → Label :=
  fetch (activated S r z)

/-- Some activated label covers an actual seed of its control. The loop runs once; each
control reads its label by lookup. -/
def activatedHit (S : Source) (r : Fin S.n) (z : Nat × Nat) : Bool :=
  let L := activated S r z
  (List.finRange S.n).any fun v =>
    match fetch L v with
    | none => false
    | some U => (S.seeds v).any fun s => eleb (.fin s.1) U.1 && eleb (.fin s.2) U.2

/-! ## Loop invariant -/

theorem enabled_iff {e : Edge n} {L : Label} : enabled e L = true ↔ Enabled e L := by
  rcases L with _ | U
  · simp [enabled, Enabled]
  · simp [enabled, Enabled, ELe]

private theorem mem_actEdges {st : List (Edge n × Bool)} {e : Edge n} :
    e ∈ actEdges st ↔ (e, true) ∈ st := by
  simp only [actEdges, List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨⟨e', b⟩, ⟨mem, hb⟩, rfl⟩
    simp only at hb
    subst hb
    exact mem
  · intro mem
    exact ⟨(e, true), ⟨mem, rfl⟩, rfl⟩

private theorem mem_grow {st : List (Edge n × Bool)} {F : Fin n → Label} {e : Edge n}
    (h : (e, true) ∈ grow st F) : (e, true) ∈ st ∨ enabled e (F e.src) = true := by
  obtain ⟨⟨e', b⟩, mem, eq⟩ := List.mem_map.mp h
  simp only [Prod.mk.injEq, Bool.or_eq_true] at eq
  obtain ⟨rfl, hb⟩ := eq
  rcases hb with rfl | hb
  · exact Or.inl mem
  · exact Or.inr hb

private theorem grow_fst (st : List (Edge n × Bool)) (F : Fin n → Label) :
    (grow st F).map (·.1) = st.map (·.1) := by
  simp [grow]

private theorem count_grow (st : List (Edge n × Bool)) (F : Fin n → Label) :
    st.countP (·.2) ≤ (grow st F).countP (·.2) ∧
      (fresh st F = true → st.countP (·.2) < (grow st F).countP (·.2)) := by
  induction st with
  | nil => simp [fresh]
  | cons p st ih =>
    obtain ⟨le, lt⟩ := ih
    simp only [grow, List.map_cons, List.countP_cons] at le lt ⊢
    simp only [fresh, List.any_cons, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true']
      at lt ⊢
    rcases p with ⟨e, b⟩
    cases b <;> cases enabled e (F e.src) <;> simp_all <;> omega

private theorem stop_active {S : Source} {st : List (Edge S.n × Bool)} {F : Fin S.n → Label}
    (edges : st.map (·.1) = S.edges) (stop : fresh st F = false) {e : Edge S.n}
    (mem : e ∈ S.edges) (en : Enabled e (F e.src)) : e ∈ actEdges st := by
  rw [← edges] at mem
  obtain ⟨⟨e', b⟩, hp, rfl⟩ := List.mem_map.mp mem
  cases b
  · have : fresh st F = true :=
      List.any_eq_true.mpr ⟨_, hp, by
        simp only [Bool.not_false, Bool.true_and]; exact enabled_iff.mpr en⟩
    rw [stop] at this
    cases this
  · exact mem_actEdges.mpr hp

/-- The loop state: flags over the edge list, enabled and closed active edges, labels
dominated by `Deriv`, and the start below the labels. -/
private structure Inv (S : Source) (r : Fin S.n) (z : Nat × Nat) (st : List (Edge S.n × Bool))
    (F : Fin S.n → Label) : Prop where
  edges : st.map (·.1) = S.edges
  active : ∀ e ∈ actEdges st, Enabled e (F e.src)
  closed : ∀ e ∈ actEdges st, XLe (xmove e (F e.src)) (F e.dst)
  dom : ∀ v, Den F v ⊆ Low (fun v => {u | Deriv S r z v u}) v
  init : XLe (start r z r) (F r)

private theorem inv_start (S : Source) (r : Fin S.n) (z : Nat × Nat) :
    Inv S r z (S.edges.map fun e => (e, false)) (start r z) := by
  have none : ∀ e, e ∉ actEdges (S.edges.map fun e => (e, false)) := by
    intro e mem
    obtain ⟨_, _, eq⟩ := List.mem_map.mp (mem_actEdges.mp mem)
    simp at eq
  refine ⟨by simp [Function.comp_def], fun e mem => absurd mem (none e),
    fun e mem => absurd mem (none e), ?_, xle_refl _⟩
  rintro v x ⟨U, eq, h1, h2⟩
  simp only [start] at eq
  split at eq
  · rename_i same
    subst same
    cases eq
    exact ⟨z, .init, ele_fin.1 h1, ele_fin.1 h2⟩
  · cases eq

private theorem inv_phase {S : Source} {r : Fin S.n} {z : Nat × Nat}
    {st : List (Edge S.n × Bool)} {F : List Label} (inv : Inv S r z st (fetch F)) :
    Inv S r z (grow st (fetch F)) (fetch (phase (grow st (fetch F)) F)) := by
  rw [phase, fetch_table]
  have edges : (grow st (fetch F)).map (·.1) = S.edges := (grow_fst _ _).trans inv.edges
  have hA : ∀ e ∈ actEdges (grow st (fetch F)), Enabled e (fetch F e.src) := by
    intro e mem
    rcases mem_grow (mem_actEdges.mp mem) with old | new
    · exact inv.active e (mem_actEdges.mpr old)
    · exact enabled_iff.mp new
  have inS : ∀ e ∈ actEdges (grow st (fetch F)), e ∈ S.edges := by
    intro e mem
    rw [← edges]
    exact List.mem_map.mpr ⟨_, mem_actEdges.mp mem, rfl⟩
  refine ⟨edges, fun e mem => enabled_mono (hA e mem) (base_le_maxPlus _ _ _),
    fun e mem => move_le_maxPlus _ mem, ?_, xle_trans inv.init (base_le_maxPlus _ _ _)⟩
  exact den_maxPlus_subset hA (fun _ _ hu _ hu' => Deriv.join hu hu')
    (fun e mem _ hu guard => Deriv.transfer e hu (inS e mem) rfl guard) inv.dom

private theorem run_spec {S : Source} {r : Fin S.n} {z : Nat × Nat} :
    ∀ (k : Nat) (st : List (Edge S.n × Bool)) (F : List Label), Inv S r z st (fetch F) →
      S.edges.length < st.countP (·.2) + k →
        ∃ st', Inv S r z st' (fetch (run k st F)) ∧ fresh st' (fetch (run k st F)) = false := by
  intro k
  induction k with
  | zero =>
    intro st F inv lt
    have := List.countP_le_length (p := fun p : Edge S.n × Bool => p.2) (l := st)
    have len : st.length = S.edges.length := by rw [← inv.edges, List.length_map]
    omega
  | succ k ih =>
    intro st F inv lt
    unfold run
    split
    · rename_i h
      refine ih _ _ (inv_phase inv) ?_
      have := (count_grow st (fetch F)).2 h
      omega
    · rename_i h
      exact ⟨st, inv, by simpa using h⟩

private theorem activate_spec (S : Source) (r : Fin S.n) (z : Nat × Nat) :
    ∃ st, Inv S r z st (activate S r z) ∧ fresh st (activate S r z) = false := by
  have inv := inv_start S r z
  rw [← fetch_ofFn (start r z)] at inv
  have zero : (S.edges.map fun e => (e, false)).countP (·.2) = 0 := by
    simp [List.countP_map, Function.comp_def]
  exact run_spec _ _ _ inv (by omega)

/-! ## Theorem E -/

/-- Soundness: the activated denotation is a `Closed` family. -/
theorem den_activate_closed (S : Source) (r : Fin S.n) (z : Nat × Nat) :
    Closed S r z (Den (activate S r z)) := by
  obtain ⟨st, inv, stop⟩ := activate_spec S r z
  refine ⟨?_, fun e mem u hu guard => ?_, fun v u hu u' hu' => lden_sup hu hu'⟩
  · refine lden_mono inv.init ?_
    exact ⟨(.fin z.1, .fin z.2), by simp [start], ele_fin.2 le_rfl, ele_fin.2 le_rfl⟩
  · have en : Enabled e (activate S r z e.src) := by
      obtain ⟨U, eq, h1, h2⟩ := hu
      exact ⟨U, eq, ele_trans (ele_fin.2 guard.1) h1, ele_trans (ele_fin.2 guard.2) h2⟩
    exact lden_mono (inv.closed e (stop_active inv.edges stop mem en)) (move_mem_lden hu)

theorem deriv_mem_den {S : Source} {r : Fin S.n} {z : Nat × Nat} {v : Fin S.n}
    {u : Nat × Nat} (d : Deriv S r z v u) : u ∈ Den (activate S r z) v :=
  deriv_le_closed S (den_activate_closed S r z) d

/-- Completeness: every activated label, infinity tags included, is below a `Deriv`
label. -/
theorem den_le_deriv {S : Source} {r : Fin S.n} {z : Nat × Nat} {v : Fin S.n}
    {x : Nat × Nat} (h : x ∈ Den (activate S r z) v) : ∃ u, Deriv S r z v u ∧ x ≤ u := by
  obtain ⟨st, inv, _⟩ := activate_spec S r z
  obtain ⟨u, hu, le⟩ := inv.dom v h
  exact ⟨u, hu, le⟩

/-- Theorem E, supremum form: the activated labels denote exactly the downward closure
of the finite box derivations. -/
theorem den_activate (S : Source) (r : Fin S.n) (z : Nat × Nat) (v : Fin S.n) :
    Den (activate S r z) v = {x | ∃ u, Deriv S r z v u ∧ x ≤ u} :=
  Set.ext fun _ => ⟨den_le_deriv, fun ⟨_, d, le⟩ => lden_down (deriv_mem_den d) le⟩

/-- Theorem E, leastness: the activated denotation lies in every downward-closed
`Closed` family. -/
theorem den_activate_least {S : Source} {r : Fin S.n} {z : Nat × Nat}
    {G : Fin S.n → Set (Nat × Nat)} (h : Closed S r z G)
    (down : ∀ v, ∀ x y, y ∈ G v → x ≤ y → x ∈ G v) (v : Fin S.n) :
    Den (activate S r z) v ⊆ G v := fun _ hx =>
  let ⟨_, d, le⟩ := den_le_deriv hx
  down v _ _ (deriv_le_closed S h d) le

private theorem activatedHit_spec {S : Source} {r : Fin S.n} {z : Nat × Nat} :
    activatedHit S r z = true ↔ ∃ v, ∃ s ∈ S.seeds v, s ∈ Den (activate S r z) v := by
  change (List.finRange S.n).any (fun v => match activate S r z v with
    | none => false
    | some U => (S.seeds v).any fun s => eleb (.fin s.1) U.1 && eleb (.fin s.2) U.2) = true ↔ _
  simp only [List.any_eq_true, List.mem_finRange, true_and]
  apply exists_congr
  intro v
  unfold Den LDen
  cases activate S r z v with
  | none => simp
  | some U => simp [ELe]

/-- The activated hit decides `Hit` exactly, with no cap and no bound premise. -/
theorem activatedHit_iff (S : Source) (r : Fin S.n) (z : Nat × Nat) :
    activatedHit S r z = true ↔ Hit S r z := by
  rw [activatedHit_spec]
  constructor
  · rintro ⟨v, s, mem, hs⟩
    obtain ⟨u, d, le⟩ := den_le_deriv hs
    exact ⟨v, u, d, s, mem, le⟩
  · rintro ⟨v, u, d, s, mem, le⟩
    exact ⟨v, s, mem, lden_down (deriv_mem_den d) le⟩

/-- Theorem D with Theorem E: under the forward-cone promise, the activated closure of
the normalized source decides winning. -/
theorem win_iff_activatedHit {S : Source} {l : Fin S.n → Nat × Nat} (m : ∀ v, IsMinima S l v)
    {r : Fin S.n} (cone : ∀ v, Reach S r v → W2At S v) (z : Nat × Nat) :
    Win S r (l r + z) ↔ activatedHit (normalize S l) r z = true :=
  (win_iff_hit m cone z).trans (activatedHit_iff (normalize S l) r z).symm

/-- Under a bound on every derivable label, the capped closure gives the same answer. -/
theorem activatedHit_eq_cappedHit_of_bounded {S : Source} {r : Fin S.n} {z : Nat × Nat}
    {cap : Nat} (hb : ∀ v u, Deriv S r z v u → u ≤ (cap, cap)) :
    activatedHit S r z = cappedHit S cap r z :=
  Bool.eq_iff_iff.mpr ((activatedHit_iff S r z).trans (cappedHit_iff_of_bounded hb).symm)

end Minerva.Experiments.FutureEvidence.TwoCounterActivation

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterActivation.enabled' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterActivation.enabled

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterActivation.actEdges' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterActivation.actEdges

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterActivation.fresh' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterActivation.fresh

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterActivation.grow' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterActivation.grow

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterActivation.phase' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterActivation.phase

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterActivation.run' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterActivation.run

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterActivation.start' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterActivation.start

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterActivation.activated' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterActivation.activated

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterActivation.activate' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterActivation.activate

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterActivation.activatedHit' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterActivation.activatedHit

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterActivation.enabled_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterActivation.enabled_iff

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterActivation.den_activate_closed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterActivation.den_activate_closed

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterActivation.deriv_mem_den' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterActivation.deriv_mem_den

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterActivation.den_le_deriv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterActivation.den_le_deriv

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterActivation.den_activate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterActivation.den_activate

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterActivation.den_activate_least' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterActivation.den_activate_least

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterActivation.activatedHit_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterActivation.activatedHit_iff

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterActivation.win_iff_activatedHit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterActivation.win_iff_activatedHit

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterActivation.activatedHit_eq_cappedHit_of_bounded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterActivation.activatedHit_eq_cappedHit_of_bounded
