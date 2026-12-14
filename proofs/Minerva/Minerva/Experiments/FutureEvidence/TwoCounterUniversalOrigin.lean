import Minerva.Experiments.FutureEvidence.TwoCounterActivation

/-!
# Universal origin queries for two-counter sources

The universal-origin lemma (report lines 394-404). For every source, with no
width promise and no normalization, every control origin wins exactly when every raw
box query at a control origin hits. One query can be a false hit; the collection of
all origin queries is exact.

The proof uses the additive behavior of guarded steps: a run replayed with an extra
vector `p` ends at its former result plus `p`. Origin reachability is a preorder.
Losing origins are forward closed. A losing control with a least forward set is in a
sink class: each control that its origin reaches returns to it. From such a control
the reachable covers are directed, so their downward closure is a `Closed` family
that holds every box label. A box hit from that origin is then a real win.
-/

namespace Minerva.Experiments.FutureEvidence.TwoCounterUniversalOrigin

open TwoCounterBackwardBasis TwoCounterBoxClosure TwoCounterActivation

variable (S : Source)

/-! ## Exact additive lift -/

/-- An extra vector rides along a step unchanged. -/
theorem step_lift_add {v w : Fin S.n} {u u' : Nat × Nat} (h : Step S (v, u) (w, u'))
    (p : Nat × Nat) : Step S (v, u + p) (w, u' + p) := by
  obtain ⟨e, mem, src, guard, eq⟩ := h
  simp only [Prod.mk.injEq] at eq
  obtain ⟨rfl, rfl⟩ := eq
  simp only [Prod.le_def] at guard
  refine ⟨e, mem, src, ?_, ?_⟩
  · simp only [Prod.le_def, Prod.fst_add, Prod.snd_add]
    omega
  · simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, true_and]
    omega

/-- An extra vector rides along a run unchanged. -/
theorem path_lift_add {v w : Fin S.n} {u u' : Nat × Nat}
    (h : Relation.ReflTransGen (Step S) (v, u) (w, u')) (p : Nat × Nat) :
    Relation.ReflTransGen (Step S) (v, u + p) (w, u' + p) := by
  have gen : ∀ {c d : Fin S.n × (Nat × Nat)}, Relation.ReflTransGen (Step S) c d →
      Relation.ReflTransGen (Step S) (c.1, c.2 + p) (d.1, d.2 + p) := by
    intro c d path
    induction path with
    | refl => exact .refl
    | tail _ step ih => exact ih.tail (step_lift_add S step p)
  exact gen h

private theorem zero_add' (x : Nat × Nat) : ((0, 0) : Nat × Nat) + x = x := by
  simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add, Nat.zero_add, and_self]

/-! ## Origin reachability -/

/-- Some run from the origin at `v` arrives at `w`. -/
def OReach (v w : Fin S.n) : Prop :=
  ∃ y, Relation.ReflTransGen (Step S) (v, (0, 0)) (w, y)

/-- The covers of the arrivals at `w` from the origin at `v`. -/
def Reach0 (v w : Fin S.n) : Set (Nat × Nat) :=
  {x | Relation.ReflTransGen (Step S) (v, (0, 0)) (w, x)}

/-- The downward closure of `Reach0`. -/
def Cov (v w : Fin S.n) : Set (Nat × Nat) :=
  {x | ∃ x' ∈ Reach0 S v w, x ≤ x'}

variable {S}

theorem oreach_refl (v : Fin S.n) : OReach S v v := ⟨(0, 0), .refl⟩

/-- A run that starts at `w` with residual `y` continues as a run from the origin. -/
theorem oreach_trans {u v w : Fin S.n} (h : OReach S u v) (h' : OReach S v w) :
    OReach S u w := by
  obtain ⟨y, p⟩ := h
  obtain ⟨y', p'⟩ := h'
  have q := path_lift_add S p' y
  rw [zero_add'] at q
  exact ⟨y' + y, p.trans q⟩

/-- Losing origins are forward closed: a winning origin ahead makes the start win. -/
theorem win_of_oreach {v w : Fin S.n} (h : OReach S v w) (win : Win S w (0, 0)) :
    Win S v (0, 0) := by
  obtain ⟨y, p⟩ := h
  obtain ⟨d, q, cover⟩ := win_mono S win ⟨Nat.zero_le y.1, Nat.zero_le y.2⟩
  exact ⟨d, p.trans q, cover⟩

/-! ## Sink class -/

open Classical in
/-- The controls that the origin at `v` reaches. -/
noncomputable def forward (v : Fin S.n) : Finset (Fin S.n) :=
  Finset.univ.filter (OReach S v ·)

private theorem mem_forward {v w : Fin S.n} : w ∈ forward v ↔ OReach S v w := by
  classical
  unfold forward
  simp

/-- If some origin loses, a losing origin returns from every control that it reaches. -/
theorem exists_sink (h : ∃ v, ¬ Win S v (0, 0)) :
    ∃ v, ¬ Win S v (0, 0) ∧ ∀ w, OReach S v w → OReach S w v := by
  classical
  have ex : ∃ k, ∃ v, ¬ Win S v (0, 0) ∧ (forward (S := S) v).card = k :=
    let ⟨v, hv⟩ := h; ⟨_, v, hv, rfl⟩
  obtain ⟨v, lose, card⟩ := Nat.find_spec ex
  refine ⟨v, lose, fun w hw => ?_⟩
  by_contra back
  have losew : ¬ Win S w (0, 0) := fun win => lose (win_of_oreach hw win)
  have sub : forward (S := S) w ⊂ forward v := by
    refine Finset.ssubset_iff_subset_ne.2 ⟨fun u hu => ?_, fun eq => ?_⟩
    · exact mem_forward.2 (oreach_trans hw (mem_forward.1 hu))
    · have : v ∈ forward (S := S) w := eq ▸ mem_forward.2 (oreach_refl v)
      exact back (mem_forward.1 this)
  have lt := Finset.card_lt_card sub
  rw [card] at lt
  exact Nat.find_min ex lt ⟨w, losew, rfl⟩

/-! ## Directed covers -/

/-- In a sink class, two arrivals `x` and `y` at `w` are both below a third arrival
`x + r + y`, where `r` is the residual of a return run from the origin at `w`. -/
theorem reach0_directed {v w : Fin S.n} (sink : ∀ w, OReach S v w → OReach S w v)
    {x y : Nat × Nat} (hx : x ∈ Reach0 S v w) (hy : y ∈ Reach0 S v w) :
    ∃ z ∈ Reach0 S v w, x ⊔ y ≤ z := by
  obtain ⟨r, back⟩ := sink w ⟨x, hx⟩
  have p := path_lift_add S back x
  rw [zero_add'] at p
  have q := path_lift_add S (show Relation.ReflTransGen (Step S) (v, (0, 0)) (w, y) from hy)
    (r + x)
  rw [zero_add'] at q
  refine ⟨y + (r + x), (hx.trans p).trans q, ?_⟩
  simp only [Prod.le_def, Prod.fst_sup, Prod.snd_sup, Prod.fst_add, Prod.snd_add]
  omega

/-- In a sink class, the downward cover family is `Closed` for the origin query. -/
theorem cov_closed {v : Fin S.n} (sink : ∀ w, OReach S v w → OReach S w v) :
    Closed S v (0, 0) (Cov S v) := by
  refine ⟨⟨(0, 0), .refl, le_rfl⟩, fun e mem u ⟨x', hx', le⟩ guard => ?_,
    fun w u ⟨x', hx', le⟩ u' ⟨y', hy', le'⟩ => ?_⟩
  · have guard' : e.a ≤ x' := le_trans guard le
    refine ⟨x' - e.a + e.b, Relation.ReflTransGen.tail hx' ⟨e, mem, rfl, guard', rfl⟩, ?_⟩
    simp only [Prod.le_def, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] at le ⊢
    omega
  · obtain ⟨z, hz, above⟩ := reach0_directed sink hx' hy'
    exact ⟨z, hz, le_trans (sup_le_sup le le') above⟩

/-- In a sink class, a box hit from the origin is a win. -/
theorem win_of_hit_sink {v : Fin S.n} (sink : ∀ w, OReach S v w → OReach S w v)
    (h : Hit S v (0, 0)) : Win S v (0, 0) := by
  obtain ⟨w, u, d, s, mem, le⟩ := h
  obtain ⟨x', hx', le'⟩ := deriv_le_closed S (cov_closed sink) d
  exact ⟨(w, x'), hx', s, mem, le_trans le le'⟩

/-! ## The universal-origin lemma -/

/-- Every origin wins exactly when every origin box query hits. No promise on `S`. -/
theorem allOrigins_iff : (∀ v, Win S v (0, 0)) ↔ (∀ v, Hit S v (0, 0)) := by
  refine ⟨fun h v => hit_of_win (h v), fun h => ?_⟩
  by_contra lose
  obtain ⟨v, lv, sink⟩ := exists_sink (not_forall.1 lose)
  exact lv (win_of_hit_sink sink (h v))

/-- Decision form: the activated closure at every origin. -/
theorem allOrigins_iff_activated :
    (∀ v, Win S v (0, 0)) ↔ (∀ v, activatedHit S v (0, 0) = true) := by
  rw [allOrigins_iff]
  exact forall_congr' fun v => (activatedHit_iff S v (0, 0)).symm

variable (S)

/-- The activated closure at every origin, one query per control. -/
def allOriginsHit : Bool :=
  (List.finRange S.n).all fun v => activatedHit S v (0, 0)

variable {S}

theorem allOriginsHit_iff : allOriginsHit S = true ↔ ∀ v, Win S v (0, 0) := by
  rw [allOrigins_iff_activated]
  simp [allOriginsHit]

end Minerva.Experiments.FutureEvidence.TwoCounterUniversalOrigin

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterUniversalOrigin.step_lift_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterUniversalOrigin.step_lift_add

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterUniversalOrigin.path_lift_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterUniversalOrigin.path_lift_add

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterUniversalOrigin.OReach' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterUniversalOrigin.OReach

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterUniversalOrigin.Reach0' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterUniversalOrigin.Reach0

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterUniversalOrigin.Cov' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterUniversalOrigin.Cov

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterUniversalOrigin.oreach_refl' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterUniversalOrigin.oreach_refl

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterUniversalOrigin.oreach_trans' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterUniversalOrigin.oreach_trans

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterUniversalOrigin.win_of_oreach' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterUniversalOrigin.win_of_oreach

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterUniversalOrigin.forward' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterUniversalOrigin.forward

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterUniversalOrigin.exists_sink' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterUniversalOrigin.exists_sink

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterUniversalOrigin.reach0_directed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterUniversalOrigin.reach0_directed

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterUniversalOrigin.cov_closed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterUniversalOrigin.cov_closed

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterUniversalOrigin.win_of_hit_sink' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterUniversalOrigin.win_of_hit_sink

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterUniversalOrigin.allOrigins_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterUniversalOrigin.allOrigins_iff

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterUniversalOrigin.allOrigins_iff_activated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterUniversalOrigin.allOrigins_iff_activated

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterUniversalOrigin.allOriginsHit' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterUniversalOrigin.allOriginsHit

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterUniversalOrigin.allOriginsHit_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterUniversalOrigin.allOriginsHit_iff
