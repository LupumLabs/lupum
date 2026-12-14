import Minerva.Transition.FixedCapHistory
import Minerva.Transition.PairedRowBudget

set_option autoImplicit false

/-! # Finite residuals at a fixed cap

Before any overflow, each state carries its greatest attained past spend.
After an overflow on any alternative, only the concrete support and earlier
source reasons are needed. The saturated case persists even at an empty
selected posterior. Finite carriers are required only for a finite node count.
-/

namespace Minerva.Transition.FixedCapNormal

open TypedExitTesting PairedRowSpend PairedRowBudget FixedCapHistory

universe i
variable {I : Interface.{i}} {v : I.View} {b : Nat} {p : Pricing I}

def Good (b : Nat) (F : Residual I v) : Prop := F.priorWithin ∧ Within F.history b

theorem good_of_withinAfter {F : Residual I v} {a : I.Command v}
    (h : WithinAfter p b F a) : Good b F := by
  have rows := (withinAfter_iff_rows ..).1 h
  refine ⟨rows.1, fun s past hs => ?_⟩
  obtain ⟨o, row⟩ := I.total s a
  obtain ⟨inc, paid⟩ := (p.project s a o).1 row
  exact Nat.le_trans (Nat.le_add_right past inc) (rows.2 s past hs o inc paid)

theorem good_step (F : Residual I v) (a : I.Command v) (r : I.Response a) :
    Good b (step p b F a r) ↔ WithinAfter p b F a :=
  ⟨And.left, fun h => ⟨h, h.2.2 r⟩⟩

/-- The larger side has more endings and more risk. The price order becomes
irrelevant as soon as that side has already exceeded the cap. -/
structure Sub (b : Nat) (F G : Residual I v) : Prop where
  support : ∀ s, (∃ k, F.history s k) → ∃ k, G.history s k
  reason : ∀ z, F.seen z → G.seen z
  costs : Good b G → Good b F ∧ Dominated F.history G.history

theorem Sub.trans {F G K : Residual I v} (fg : Sub b F G) (gk : Sub b G K) : Sub b F K := by
  refine ⟨fun s h => gk.support s (fg.support s h), fun z h => gk.reason z (fg.reason z h), ?_⟩
  intro ok
  obtain ⟨og, domGK⟩ := gk.costs ok
  obtain ⟨of', domFG⟩ := fg.costs og
  refine ⟨of', fun s k h => ?_⟩
  obtain ⟨j, hj, le⟩ := domFG s k h
  obtain ⟨n, hn, le'⟩ := domGK s j hj
  exact ⟨n, hn, Nat.le_trans le le'⟩

theorem Sub.reasonAt {F G : Residual I v} (h : Sub b F G) (a : I.Command v) (z : I.Terminal) :
    ReasonAt F a z → ReasonAt G a z := by
  rintro (old | ⟨s, k, hs, row⟩)
  · exact Or.inl (h.reason z old)
  · obtain ⟨j, hj⟩ := h.support s ⟨k, hs⟩
    exact Or.inr ⟨s, j, hj, row⟩

theorem Sub.withinAfter {F G : Residual I v} (h : Sub b F G) (a : I.Command v) :
    WithinAfter p b G a → WithinAfter p b F a := by
  intro hG
  obtain ⟨gf, dom⟩ := h.costs (good_of_withinAfter hG)
  have rows := (withinAfter_iff_rows ..).1 hG
  apply (withinAfter_iff_rows ..).2
  refine ⟨gf.1, fun s k hs o inc paid => ?_⟩
  obtain ⟨j, hj, le⟩ := dom s k hs
  exact Nat.le_trans (Nat.add_le_add_right le inc) (rows.2 s j hj o inc paid)

theorem Sub.step {F G : Residual I v} (h : Sub b F G) (a : I.Command v) (r : I.Response a) :
    Sub b (FixedCapHistory.step p b F a r) (FixedCapHistory.step p b G a r) := by
  constructor
  · rintro t ⟨_, s, k, inc, hs, row, rfl⟩
    obtain ⟨j, hj⟩ := h.support s ⟨k, hs⟩
    exact ⟨j + inc, s, j, inc, hj, row, rfl⟩
  · exact h.reasonAt a
  · intro good
    have afterG := (good_step ..).1 good
    exact ⟨(good_step ..).2 (h.withinAfter a afterG),
      dominated_advance p (h.costs (good_of_withinAfter afterG)).2 a r⟩

def Variance {T : Type i} (ch : Channel T) (left right : Prop) : Prop :=
  match ch with
  | .verdictTrue | .source _ => left → right
  | .cap => right → left

theorem Sub.query {F G : Residual I v} (h : Sub b F G) (q : Query I v) :
    Variance q.channel (q.Holds p b F) (q.Holds p b G) := by
  induction q with
  | live =>
    rintro ⟨s, k, hs⟩
    exact ⟨s, h.support s ⟨k, hs⟩⟩
  | seen z => exact h.reason z
  | within => exact fun good => (h.costs good).1
  | sourceAt a z => exact h.reasonAt a z
  | withinAfter a => exact h.withinAfter a
  | follow a r q ih => exact ih (h.step a r)

def Same (b : Nat) (F G : Residual I v) : Prop := Sub b F G ∧ Sub b G F

theorem Same.query {F G : Residual I v} (h : Same b F G) (q : Query I v) :
    q.Holds p b F ↔ q.Holds p b G := by
  have fwd := h.1.query (p := p) q
  have rev := h.2.query (p := p) q
  cases eq : q.channel <;> simp only [eq, Variance] at * <;> exact ⟨by assumption, by assumption⟩

theorem Same.step {F G : Residual I v} (h : Same b F G) (a : I.Command v) (r : I.Response a) :
    Same b (FixedCapHistory.step p b F a r) (FixedCapHistory.step p b G a r) :=
  ⟨h.1.step a r, h.2.step a r⟩

/-- In a directional comparison an ending is present on the left and missing
on the right, or the left exceeds a cap that the right passes. -/
def Witness (p : Pricing I) (b : Nat) (F G : Residual I v) (q : Query I v) : Prop :=
  match q.channel with
  | .cap => ¬ q.Holds p b F ∧ q.Holds p b G
  | _ => q.Holds p b F ∧ ¬ q.Holds p b G

theorem witness_of_sub {F G harderL harderR : Residual I v}
    (left : Sub b F harderL) (right : Sub b harderR G) (q : Query I v)
    (hit : Witness p b F G q) : Witness p b harderL harderR q := by
  have L := left.query (p := p) q
  have R := right.query (p := p) q
  unfold Witness at *
  cases eq : q.channel <;> simp only [eq, Variance] at *
  all_goals first
    | exact ⟨L hit.1, fun mem => hit.2 (R mem)⟩
    | exact ⟨fun ok => hit.1 (L ok), R hit.2⟩

/-- The bound makes every nonempty history fiber attain its greatest spend,
even when there is no finite enumeration of rows or concrete histories. -/
noncomputable def boundedPeaks (b : Nat) (H : History I v) : Peaks I b v := by
  classical
  exact fun s =>
    let amounts := Finset.univ.filter fun k : Fin (b+1) => H s k.val
    if h : amounts.Nonempty then some (amounts.max' h) else none

theorem boundedPeaks_maxima (H : History I v) (ok : Within H b) :
    Maxima H (fun s => (boundedPeaks b H s).map Fin.val) := by
  classical
  constructor
  · intro s k found
    obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.1 found
    dsimp only [boundedPeaks] at hj
    split at hj
    · rename_i h
      obtain rfl := Option.some.inj hj
      exact (Finset.mem_filter.1 (Finset.max'_mem _ h)).2
    · cases hj
  · intro s k hk
    let j : Fin (b+1) := ⟨k, Nat.lt_succ_of_le (ok s k hk)⟩
    let amounts := Finset.univ.filter fun n : Fin (b+1) => H s n.val
    have mem : j ∈ amounts := Finset.mem_filter.2 ⟨Finset.mem_univ _, hk⟩
    have ne : amounts.Nonempty := ⟨j, mem⟩
    refine ⟨(amounts.max' ne).val, ?_, Finset.le_max' amounts j mem⟩
    simp only [boundedPeaks, amounts] at *
    rw [dif_pos ne]
    rfl

/-- In the saturated case store only state support. Before saturation the
optional peak also records support, distinguishing a reached zero from absence. -/
abbrev Node (I : Interface.{i}) (b : Nat) (v : I.View) :=
  (I.Terminal → Bool) × ((I.State v → Bool) ⊕ Peaks I b v)

def decode (n : Node I b v) : Residual I v :=
  match n.2 with
  | .inl support => ⟨fun s k => support s = true ∧ k = 0, fun z => n.1 z = true, False⟩
  | .inr peaks => ⟨peaks.history, fun z => n.1 z = true, True⟩

noncomputable def normalize (b : Nat) (F : Residual I v) : Node I b v := by
  classical
  exact (fun z => decide (F.seen z), if Good b F then .inr (boundedPeaks b F.history)
    else .inl (fun s => decide (∃ k, F.history s k)))

theorem normalize_same (F : Residual I v) : Same b F (decode (normalize b F)) := by
  classical
  by_cases good : Good b F
  · let K := boundedPeaks b F.history
    have eqv : Equivalent F.history K.history := maxima_equivalent (boundedPeaks_maxima _ good.2)
    have ok : Within K.history b := fun _ _ h => K.history_le h
    simp only [normalize, if_pos good, decode, decide_eq_true_eq]
    exact ⟨⟨fun s => (equivalent_reached_iff eqv s).1, fun _ => id, fun _ => ⟨good, eqv.1⟩⟩,
      ⟨fun s => (equivalent_reached_iff eqv s).2, fun _ => id, fun _ => ⟨⟨True.intro, ok⟩, eqv.2⟩⟩⟩
  · simp only [normalize, if_neg good, decode, decide_eq_true_eq]
    refine ⟨⟨fun s h => ⟨0, h, rfl⟩, fun _ => id, fun h => h.1.elim⟩,
      ⟨?_, fun _ => id, fun h => (good h).elim⟩⟩
    rintro s ⟨_, h, _⟩
    exact h

private theorem peaks_transfer {H G : History I v} {K L : Peaks I b v}
    (hK : Maxima H (fun s => (K s).map Fin.val))
    (hL : Maxima G (fun s => (L s).map Fin.val)) (dom : Dominated H G)
    (s : I.State v) (x : Fin (b+1)) (atK : K s = some x) :
    ∃ y, L s = some y ∧ x ≤ y := by
  have hx := hK.1 s x (by change (K s).map Fin.val = _; rw [atK]; rfl)
  obtain ⟨k, hk, le⟩ := dom s x hx
  obtain ⟨j, present, le'⟩ := hL.2 s k hk
  obtain ⟨y, atL, rfl⟩ := Option.map_eq_some_iff.1 present
  exact ⟨y, atL, Nat.le_trans le le'⟩

theorem peaks_unique {H G : History I v} {K L : Peaks I b v}
    (hK : Maxima H (fun s => (K s).map Fin.val))
    (hL : Maxima G (fun s => (L s).map Fin.val)) (eqv : Equivalent H G) : K = L := by
  funext s
  cases left : K s with
  | none =>
    cases right : L s with
    | none => rfl
    | some y =>
      obtain ⟨x, hx, _⟩ := peaks_transfer hL hK eqv.2 s y right
      rw [left] at hx
      cases hx
  | some x =>
    obtain ⟨y, right, le⟩ := peaks_transfer hK hL eqv.1 s x left
    obtain ⟨x', left', ge⟩ := peaks_transfer hL hK eqv.2 s y right
    have eq := Option.some.inj (left.symm.trans left')
    subst x'
    rw [right, le_antisymm le ge]

theorem normalize_eq {F G : Residual I v} (h : Same b F G) :
    normalize b F = normalize b G := by
  classical
  have seen : (fun z => decide (F.seen z)) = (fun z => decide (G.seen z)) :=
    funext fun z => by rw [propext ⟨h.1.reason z, h.2.reason z⟩]
  have good : Good b F ↔ Good b G := ⟨fun f => (h.2.costs f).1, fun g => (h.1.costs g).1⟩
  unfold normalize
  rw [seen]
  by_cases hf : Good b F
  · have hg := good.1 hf
    rw [if_pos hf, if_pos hg]
    rw [peaks_unique (boundedPeaks_maxima _ hf.2) (boundedPeaks_maxima _ hg.2)
      ⟨(h.1.costs hg).2, (h.2.costs hf).2⟩]
  · have hg : ¬ Good b G := fun g => hf (good.2 g)
    rw [if_neg hf, if_neg hg]
    have supports : (fun s => decide (∃ k, F.history s k)) = (fun s => decide (∃ k, G.history s k)) :=
      funext fun s => by rw [propext ⟨h.1.support s, h.2.support s⟩]
    rw [supports]

/-- Every node is already in normal form after decoding it, including an
empty support that remembers a previous overrun. -/
theorem normalize_decode (n : Node I b v) : normalize b (decode n) = n := by
  classical
  obtain ⟨seen, bits | K⟩ := n
  · have no : ¬ Good b (decode (b := b) (seen, Sum.inl bits)) := fun h => h.1
    unfold normalize
    rw [if_neg no]
    simp only [decode]
    apply Prod.ext
    · funext z
      simp
    · apply congrArg Sum.inl
      funext s
      simp
  · let F : Residual I v := decode (seen, Sum.inr K)
    have good : Good b F := ⟨True.intro, fun _ _ reached => K.history_le reached⟩
    have exactK : Maxima F.history (fun s => (K s).map Fin.val) :=
      ⟨fun _ _ h => h, fun _ k h => ⟨k, h, Nat.le_refl _⟩⟩
    have eq : boundedPeaks b F.history = K :=
      peaks_unique (boundedPeaks_maxima _ good.2) exactK
        ⟨fun _ k h => ⟨k, h, Nat.le_refl _⟩, fun _ k h => ⟨k, h, Nat.le_refl _⟩⟩
    change normalize b F = (seen, Sum.inr K)
    simp only [normalize, if_pos good, eq]
    refine Prod.ext ?_ rfl
    funext z
    simp [F, decode]

/-- The canonical node identifies precisely mutual support and price
domination, with spend forgotten once both sides have exceeded the threshold.
Contextually equivalent nodes can still retain distinct concrete states. -/
theorem normalize_eq_iff (F G : Residual I v) :
    normalize b F = normalize b G ↔ Same b F G := by
  refine ⟨fun eq => ?_, normalize_eq⟩
  have left := normalize_same (b := b) F
  have right := normalize_same (b := b) G
  rw [← eq] at right
  exact ⟨left.1.trans right.2, right.1.trans left.2⟩

noncomputable def next (p : Pricing I) (n : Node I b v) (a : I.Command v) (r : I.Response a) :
    Node I b (I.next r) := normalize b (step p b (decode n) a r)

theorem normalize_step (F : Residual I v) (a : I.Command v) (r : I.Response a) :
    normalize b (step p b F a r) = next p (normalize b F) a r :=
  normalize_eq ((normalize_same F).step a r)

def Eval (p : Pricing I) (n : Node I b v) (q : Query I v) : Prop := q.Holds p b (decode n)

theorem eval_normalize (F : Residual I v) (q : Query I v) :
    q.Holds p b F ↔ Eval p (normalize b F) q := (normalize_same F).query q

theorem eval_follow (n : Node I b v) (a : I.Command v) (r : I.Response a) (q : Query I (I.next r)) :
    Eval p n (.follow a r q) ↔ Eval p (next p n a r) q := eval_normalize _ q

/-- When any actual alternative has crossed the threshold, the selected
posterior stores only its ordinary reachable support. The earlier failed
cap remains recorded even if there is no delivery of the chosen reply. -/
theorem saturated_step (F : Residual I v) (a : I.Command v) (r : I.Response a)
    (blocked : ¬ WithinAfter p b F a) :
    ∃ bits, (normalize b (step p b F a r)).2 = Sum.inl bits ∧ ∀ t, bits t = true ↔
      ∃ s k, F.history s k ∧ I.row s a (.inl ⟨r, t⟩) := by
  classical
  have bad : ¬ Good b (step p b F a r) := fun h => blocked ((good_step ..).1 h)
  simp only [normalize, if_neg bad, Sum.inl.injEq, exists_eq_left', decide_eq_true_eq]
  intro t
  constructor
  · rintro ⟨_, s, k, inc, h, paid, _⟩
    exact ⟨s, k, h, (p.project ..).2 ⟨inc, paid⟩⟩
  · rintro ⟨s, k, h, row⟩
    obtain ⟨inc, paid⟩ := (p.project ..).1 row
    exact ⟨k + inc, s, k, inc, h, paid, rfl⟩

/-- The semantic successor agrees with the table's existing executable peak
update on every affordable action. The accumulated source reasons use the
same real rows regardless of whether or not this reply was reached. -/
theorem next_affordable (T : Table p) (seen : I.Terminal → Bool) (K : Peaks I b v)
    (a : I.Command v) (r : I.Response a) [DecidableEq (I.Response a)] [DecidableEq (I.State (I.next r))]
    [Hashable (I.State (I.next r))]
    (ok : affordable T K a = true) :
    (next p (seen, .inr K) a r).2 = .inr (advancePeaks T K a r ok) := by
  classical
  let F : Residual I v := decode (seen, Sum.inr K)
  have after : WithinAfter p b F a := (withinAfter_iff_rows ..).2 ⟨True.intro, (affordable_iff ..).1 ok⟩
  have good := (good_step F a r).2 after
  change (normalize b (step p b F a r)).2 = _
  simp only [normalize, if_pos good]
  apply congrArg Sum.inr
  apply peaks_unique (boundedPeaks_maxima _ good.2) (advancePeaks_maxima T K a r ok)
  exact ⟨fun _ k hk => ⟨k, hk, Nat.le_refl _⟩, fun _ k hk => ⟨k, hk, Nat.le_refl _⟩⟩

end Minerva.Transition.FixedCapNormal

/-- info: 'Minerva.Transition.FixedCapNormal.good_of_withinAfter' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapNormal.good_of_withinAfter

/-- info: 'Minerva.Transition.FixedCapNormal.good_step' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapNormal.good_step

/-- info: 'Minerva.Transition.FixedCapNormal.Sub.trans' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapNormal.Sub.trans

/-- info: 'Minerva.Transition.FixedCapNormal.Sub.reasonAt' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapNormal.Sub.reasonAt

/-- info: 'Minerva.Transition.FixedCapNormal.Sub.withinAfter' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapNormal.Sub.withinAfter

/-- info: 'Minerva.Transition.FixedCapNormal.Sub.step' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapNormal.Sub.step

/-- info: 'Minerva.Transition.FixedCapNormal.Sub.query' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapNormal.Sub.query

/-- info: 'Minerva.Transition.FixedCapNormal.Same.query' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapNormal.Same.query

/-- info: 'Minerva.Transition.FixedCapNormal.Same.step' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapNormal.Same.step

/-- info: 'Minerva.Transition.FixedCapNormal.witness_of_sub' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapNormal.witness_of_sub

/-- info: 'Minerva.Transition.FixedCapNormal.boundedPeaks_maxima' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapNormal.boundedPeaks_maxima

/-- info: 'Minerva.Transition.FixedCapNormal.normalize_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapNormal.normalize_same

/-- info: 'Minerva.Transition.FixedCapNormal.peaks_unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapNormal.peaks_unique

/-- info: 'Minerva.Transition.FixedCapNormal.normalize_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapNormal.normalize_eq

/-- info: 'Minerva.Transition.FixedCapNormal.normalize_decode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapNormal.normalize_decode

/-- info: 'Minerva.Transition.FixedCapNormal.normalize_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapNormal.normalize_eq_iff

/-- info: 'Minerva.Transition.FixedCapNormal.normalize_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapNormal.normalize_step

/-- info: 'Minerva.Transition.FixedCapNormal.eval_normalize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapNormal.eval_normalize

/-- info: 'Minerva.Transition.FixedCapNormal.eval_follow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapNormal.eval_follow

/-- info: 'Minerva.Transition.FixedCapNormal.saturated_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapNormal.saturated_step

/-- info: 'Minerva.Transition.FixedCapNormal.next_affordable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapNormal.next_affordable
