import Minerva.Transition.FixedCapNormal

set_option autoImplicit false

/-! # Same-view joins at a fixed cap

The union of two residual families retains every earlier reason. All runs fit
the earlier cap precisely when both families do. Normalization turns this
operation into a least upper bound on canonical nodes of one view.
-/

namespace Minerva.Transition.FixedCapJoin

open TypedExitTesting PairedRowSpend PairedRowBudget FixedCapHistory FixedCapNormal

universe i
variable {I : Interface.{i}} {v : I.View} {b : Nat} {p : Pricing I}

/-- Union all histories and earlier endings. The earlier cap covers both families. -/
def merge (F G : Residual I v) : Residual I v :=
  ⟨fun s k => F.history s k ∨ G.history s k, fun z => F.seen z ∨ G.seen z,
    F.priorWithin ∧ G.priorWithin⟩

theorem good_merge (F G : Residual I v) :
    Good b (merge F G) ↔ Good b F ∧ Good b G := by
  constructor
  · rintro ⟨⟨pF, pG⟩, ok⟩
    exact ⟨⟨pF, fun s k h => ok s k (.inl h)⟩, ⟨pG, fun s k h => ok s k (.inr h)⟩⟩
  · rintro ⟨⟨pF, okF⟩, ⟨pG, okG⟩⟩
    exact ⟨⟨pF, pG⟩, fun s k h => h.elim (okF s k) (okG s k)⟩

theorem sub_merge_left (F G : Residual I v) : Sub b F (merge F G) :=
  ⟨fun _ ⟨k, hk⟩ => ⟨k, .inl hk⟩, fun _ h => .inl h, fun ok =>
    ⟨((good_merge F G).1 ok).1, fun _ k h => ⟨k, .inl h, Nat.le_refl _⟩⟩⟩

theorem sub_merge_right (F G : Residual I v) : Sub b G (merge F G) :=
  ⟨fun _ ⟨k, hk⟩ => ⟨k, .inr hk⟩, fun _ h => .inr h, fun ok =>
    ⟨((good_merge F G).1 ok).2, fun _ k h => ⟨k, .inr h, Nat.le_refl _⟩⟩⟩

theorem merge_sub {F G K : Residual I v} (f : Sub b F K) (g : Sub b G K) :
    Sub b (merge F G) K := by
  refine ⟨?_, fun z h => h.elim (f.reason z) (g.reason z), ?_⟩
  · rintro s ⟨k, (h | h)⟩
    · exact f.support s ⟨k, h⟩
    · exact g.support s ⟨k, h⟩
  · intro ok
    obtain ⟨okF, domF⟩ := f.costs ok
    obtain ⟨okG, domG⟩ := g.costs ok
    exact ⟨(good_merge F G).2 ⟨okF, okG⟩, fun s k h => h.elim (domF s k) (domG s k)⟩

private theorem merge_mono {F G L R : Residual I v} (f : Sub b F L) (g : Sub b G R) :
    Sub b (merge F G) (merge L R) :=
  merge_sub (f.trans (sub_merge_left ..)) (g.trans (sub_merge_right ..))

/-- Reference join on the canonical same-view representation. -/
private noncomputable def referenceJoin (x y : Node I b v) : Node I b v := normalize b (merge (decode x) (decode y))

/-- The support component of either representation, retaining a present zero. -/
def support (x : Node I b v) : I.State v → Bool :=
  match x.2 with
  | .inl bits => bits
  | .inr peaks => fun s => (peaks s).isSome

private theorem support_iff (x : Node I b v) (s : I.State v) :
    support x s = true ↔ ∃ k, (decode x).history s k := by
  obtain ⟨mask, bits | peaks⟩ := x
  · simp [support, decode]
  · cases h : peaks s <;> simp [support, decode, Peaks.history, h]

private theorem decode_seen (x : Node I b v) (z : I.Terminal) :
    (decode x).seen z ↔ x.1 z = true := by
  obtain ⟨mask, bits | peaks⟩ := x <;> rfl

/-- A direct join needs only the two functions at the state or reason being queried.
Affordable inputs use the maximum of present peaks. Any saturated input changes
the result to the union of the support bits. -/
def join (x y : Node I b v) : Node I b v :=
  (fun z => x.1 z || y.1 z, match x.2, y.2 with
    | .inr f, .inr g => .inr fun s => (f s).merge max (g s)
    | _, _ => .inl fun s => support x s || support y s)

private theorem mask_eq (x y : Node I b v) :
    (referenceJoin x y).1 = fun z => x.1 z || y.1 z := by
  classical
  funext z
  apply Bool.eq_iff_iff.mpr
  simp [referenceJoin, normalize, merge, decode_seen]

private theorem saturated_join (x y : Node I b v) (bad : ¬ Good b (merge (decode x) (decode y))) :
    (referenceJoin x y).2 = Sum.inl (fun s => support x s || support y s) := by
  classical
  simp only [referenceJoin, normalize, if_neg bad]
  apply congrArg Sum.inl
  funext s
  apply Bool.eq_iff_iff.mpr
  simp [merge, support_iff, exists_or]

private theorem merged_peaks_maxima (f g : Peaks I b v) :
    Maxima (fun s k => f.history s k ∨ g.history s k)
      (fun s => ((f s).merge max (g s)).map Fin.val) := by
  constructor
  · intro s k h
    change ((f s).merge max (g s)).map Fin.val = some k at h
    rcases Option.merge_eq_or_eq (fun x y : Fin (b+1) => max_choice x y) (f s) (g s)
      with eq | eq
    · rw [eq] at h
      exact Or.inl h
    · rw [eq] at h
      exact Or.inr h
  · intro s k h
    cases hf : f s <;> cases hg : g s <;> simp [Peaks.history, hf, hg] at h ⊢
    · exact h.ge
    · exact h.ge
    · rcases h with h | h
      · exact Or.inl h.ge
      · exact Or.inr h.ge

/-- The executable representation computes the exact semantic join for all inputs,
including empty supports, arbitrary masks and a cap of zero. -/
theorem join_eq_normalize (x y : Node I b v) :
    join x y = normalize b (merge (decode x) (decode y)) := by
  classical
  change join x y = referenceJoin x y
  apply Prod.ext (mask_eq x y).symm
  obtain ⟨mx, bits | f⟩ := x <;> obtain ⟨my, more | g⟩ := y
  · exact (saturated_join (b := b) (mx, Sum.inl bits) (my, Sum.inl more) (fun h => h.1.1)).symm
  · exact (saturated_join (b := b) (mx, Sum.inl bits) (my, Sum.inr g) (fun h => h.1.1)).symm
  · exact (saturated_join (b := b) (mx, Sum.inr f) (my, Sum.inl more) (fun h => h.1.2)).symm
  · let F : Residual I v := merge (decode (mx, Sum.inr f)) (decode (my, Sum.inr g))
    have ok : Good b F := (good_merge ..).2 ⟨⟨True.intro, fun _ _ h => f.history_le h⟩,
      ⟨True.intro, fun _ _ h => g.history_le h⟩⟩
    change Sum.inr _ = (normalize b F).2
    simp only [normalize, if_pos ok, Sum.inr.injEq]
    symm
    apply peaks_unique (boundedPeaks_maxima _ ok.2) (merged_peaks_maxima f g)
    exact ⟨fun _ k h => ⟨k, h, Nat.le_refl _⟩, fun _ k h => ⟨k, h, Nat.le_refl _⟩⟩

theorem normalize_merge (F G : Residual I v) :
    normalize b (merge F G) = join (normalize b F) (normalize b G) := by
  rw [join_eq_normalize]
  exact normalize_eq ⟨merge_mono (normalize_same F).1 (normalize_same G).1,
    merge_mono (normalize_same F).2 (normalize_same G).2⟩

/-- Exactly the affordable empty posterior with empty earlier-reason mask. -/
def bottom (I : Interface.{i}) (b : Nat) (v : I.View) : Node I b v :=
  (fun _ => false, .inr fun _ => none)

/-- The order in this view is the existing directed fixed-cap comparison. -/
abbrev NodeLE (x y : Node I b v) : Prop := Sub b (decode x) (decode y)

theorem nodeLE_refl (x : Node I b v) : NodeLE x x :=
  ⟨fun _ => id, fun _ => id, fun h => ⟨h, fun _ k hk => ⟨k, hk, Nat.le_refl _⟩⟩⟩

theorem nodeLE_antisymm {x y : Node I b v} (h : NodeLE x y) (k : NodeLE y x) : x = y := by
  simpa only [normalize_decode] using normalize_eq ⟨h, k⟩

theorem le_join_left (x y : Node I b v) : NodeLE x (join x y) := by
  rw [join_eq_normalize]
  exact (sub_merge_left ..).trans (normalize_same _).1

theorem le_join_right (x y : Node I b v) : NodeLE y (join x y) := by
  rw [join_eq_normalize]
  exact (sub_merge_right ..).trans (normalize_same _).1

theorem join_le {x y z : Node I b v} (hx : NodeLE x z) (hy : NodeLE y z) :
    NodeLE (join x y) z := by
  rw [join_eq_normalize]
  exact (normalize_same _).2.trans (merge_sub hx hy)

theorem bottom_le (x : Node I b v) : NodeLE (bottom I b v) x := by
  have empty : ∀ s k, ¬ (decode (bottom I b v)).history s k := by
    intro s k
    simp [bottom, decode, Peaks.history]
  exact ⟨fun s ⟨k, hk⟩ => (empty s k hk).elim, fun _ h => Bool.noConfusion h,
    fun _ => ⟨⟨True.intro, fun s k hk => (empty s k hk).elim⟩,
      fun s k hk => (empty s k hk).elim⟩⟩

theorem join_eq_right_iff (x y : Node I b v) :
    join x y = y ↔ Sub b (decode x) (decode y) :=
  ⟨fun h => h ▸ le_join_left x y,
    fun h => nodeLE_antisymm (join_le h (nodeLE_refl y)) (le_join_right x y)⟩

theorem join_comm (x y : Node I b v) : join x y = join y x :=
  nodeLE_antisymm (join_le (le_join_right ..) (le_join_left ..))
    (join_le (le_join_right ..) (le_join_left ..))

theorem join_assoc (x y z : Node I b v) : join (join x y) z = join x (join y z) :=
  nodeLE_antisymm
    (join_le (join_le (le_join_left ..) ((le_join_left y z).trans (le_join_right ..)))
      ((le_join_right y z).trans (le_join_right ..)))
    (join_le ((le_join_left x y).trans (le_join_left ..))
      (join_le ((le_join_right x y).trans (le_join_left ..)) (le_join_right ..)))

theorem join_idem (x : Node I b v) : join x x = x :=
  (join_eq_right_iff x x).2 (nodeLE_refl x)

theorem bottom_join (x : Node I b v) : join (bottom I b v) x = x :=
  (join_eq_right_iff _ x).2 (bottom_le x)

theorem join_bottom (x : Node I b v) : join x (bottom I b v) = x :=
  (join_comm ..).trans (bottom_join x)

/-- The semilattice in a single view, with the exact directed comparison as its order.
Use it as a local instance when working with lattice notation on this carrier. -/
abbrev semilatticeSup (I : Interface.{i}) (b : Nat) (v : I.View) : SemilatticeSup (Node I b v) where
  le := NodeLE
  le_refl := nodeLE_refl
  le_trans _ _ _ h k := h.trans k
  le_antisymm _ _ := nodeLE_antisymm
  sup := join
  le_sup_left := le_join_left
  le_sup_right := le_join_right
  sup_le _ _ _ := join_le

abbrev orderBot (I : Interface.{i}) (b : Nat) (v : I.View) :
    letI := semilatticeSup I b v
    OrderBot (Node I b v) := by
  letI := semilatticeSup I b v
  exact { bot := bottom I b v, bot_le := bottom_le }

theorem live_merge (F G : Residual I v) :
    Live (merge F G).history ↔ Live F.history ∨ Live G.history := by
  constructor
  · rintro ⟨s, k, (h | h)⟩
    · exact .inl ⟨s, k, h⟩
    · exact .inr ⟨s, k, h⟩
  · rintro (⟨s, k, h⟩ | ⟨s, k, h⟩)
    · exact ⟨s, k, .inl h⟩
    · exact ⟨s, k, .inr h⟩

theorem reasonAt_merge (F G : Residual I v) (a : I.Command v) (z : I.Terminal) :
    ReasonAt (merge F G) a z ↔ ReasonAt F a z ∨ ReasonAt G a z := by
  constructor
  · rintro ((h | h) | ⟨s, k, (hs | hs), row⟩)
    · exact .inl (.inl h)
    · exact .inr (.inl h)
    · exact .inl (.inr ⟨s, k, hs, row⟩)
    · exact .inr (.inr ⟨s, k, hs, row⟩)
  · exact fun h => h.elim ((sub_merge_left (b := 0) F G).reasonAt a z)
      ((sub_merge_right (b := 0) F G).reasonAt a z)

theorem withinAfter_merge (F G : Residual I v) (a : I.Command v) :
    WithinAfter p b (merge F G) a ↔ WithinAfter p b F a ∧ WithinAfter p b G a := by
  constructor
  · exact fun h => ⟨(sub_merge_left F G).withinAfter a h, (sub_merge_right F G).withinAfter a h⟩
  · rintro ⟨f, g⟩
    obtain ⟨pF, rowsF⟩ := (withinAfter_iff_rows ..).1 f
    obtain ⟨pG, rowsG⟩ := (withinAfter_iff_rows ..).1 g
    exact (withinAfter_iff_rows ..).2 ⟨⟨pF, pG⟩, fun s k h =>
      h.elim (rowsF s k) (rowsG s k)⟩

theorem step_merge (F G : Residual I v) (a : I.Command v) (r : I.Response a) :
    step p b (merge F G) a r = merge (step p b F a r) (step p b G a r) := by
  unfold step merge
  congr 1
  · funext t j
    apply propext
    constructor
    · rintro ⟨s, k, inc, (h | h), row, eq⟩
      · exact .inl ⟨s, k, inc, h, row, eq⟩
      · exact .inr ⟨s, k, inc, h, row, eq⟩
    · rintro (⟨s, k, inc, h, row, eq⟩ | ⟨s, k, inc, h, row, eq⟩)
      · exact ⟨s, k, inc, .inl h, row, eq⟩
      · exact ⟨s, k, inc, .inr h, row, eq⟩
  · exact funext fun z => propext (reasonAt_merge F G a z)
  · exact propext (withinAfter_merge F G a)

/-- All declared replies, including empty posteriors, preserve joins into their own next view. -/
theorem next_join (x y : Node I b v) (a : I.Command v) (r : I.Response a) :
    next p (join x y) a r = join (next p x a r) (next p y a r) := by
  rw [join_eq_normalize x y, ← normalize_step, step_merge, normalize_merge]
  rfl

/-- Possible verdicts and reasons combine by disjunction, and safety by conjunction. -/
def combine {T : Type i} (c : Channel T) (l r : Prop) : Prop :=
  match c with
  | .cap => l ∧ r
  | _ => l ∨ r

theorem holds_merge (q : Query I v) (F G : Residual I v) :
    q.Holds p b (merge F G) ↔ combine q.channel (q.Holds p b F) (q.Holds p b G) := by
  induction q with
  | live => exact live_merge F G
  | seen z => rfl
  | within => exact good_merge F G
  | sourceAt a z => exact reasonAt_merge F G a z
  | withinAfter a => exact withinAfter_merge F G a
  | follow a r q ih =>
    change q.Holds p b (step p b (merge F G) a r) ↔ _
    rw [step_merge]
    exact ih _ _

/-- The value of an arbitrary typed query, including a last-command probe. -/
theorem eval_join (q : Query I v) (x y : Node I b v) :
    Eval p (join x y) q ↔ combine q.channel (Eval p x q) (Eval p y q) := by
  rw [join_eq_normalize]
  exact (eval_normalize (merge (decode x) (decode y)) q).symm.trans (holds_merge q ..)

/-- Orient every observed bit upwards by reporting a cap failure on the cap channel. -/
def Bit (p : Pricing I) (x : Node I b v) (q : Query I v) : Prop :=
  match q.channel with
  | .cap => ¬ Eval p x q
  | _ => Eval p x q

theorem bit_join (q : Query I v) (x y : Node I b v) :
    Bit p (join x y) q ↔ Bit p x q ∨ Bit p y q := by
  classical
  have h := eval_join (p := p) q x y
  unfold Bit
  cases hc : q.channel <;> simp only [hc, combine] at h <;> simp only [h, not_and_or]

/-- Agreement through a declared query depth is compatible with joining equations in the view. -/
def AgreeThrough (p : Pricing I) (d : Nat) (x y : Node I b v) : Prop :=
  ∀ q : Query I v, q.depth ≤ d → (Eval p x q ↔ Eval p y q)

theorem agreeThrough_join {d : Nat} {x x' y y' : Node I b v}
    (hx : AgreeThrough p d x x') (hy : AgreeThrough p d y y') :
    AgreeThrough p d (join x y) (join x' y') := by
  intro q hq
  rw [eval_join, eval_join, propext (hx q hq), propext (hy q hq)]

private theorem bit_congr_iff (q : Query I v) (x y : Node I b v) :
    (Bit p x q ↔ Bit p y q) ↔ (Eval p x q ↔ Eval p y q) := by
  cases h : q.channel <;> simp [Bit, h, not_iff_not]

/-- Directed observational inclusion through any horizon can be supplied as an equation
of the joined endpoint with the right endpoint at the same horizon. -/
theorem bit_inclusion_iff_agreeThrough (d : Nat) (x y : Node I b v) :
    (∀ q : Query I v, q.depth ≤ d → Bit p x q → Bit p y q) ↔ AgreeThrough p d (join x y) y := by
  constructor
  · intro included q hq
    apply (bit_congr_iff q _ _).1
    rw [bit_join]
    exact ⟨fun h => h.elim (included q hq) id, Or.inr⟩
  · intro agree q hq hx
    exact ((bit_congr_iff q _ _).2 (agree q hq)).1 ((bit_join q x y).2 (.inl hx))

/-- Every finite branching client also observes unions, for either verdict, every earlier
or new source ending, and the all-run safety condition. -/
theorem client_join {d : Nat} (c : Client I d v) (x y : Node I b v) :
    (∀ t, Possible (decode (join x y)).history c (.verdict t) ↔
      Possible (decode x).history c (.verdict t) ∨ Possible (decode y).history c (.verdict t)) ∧
    (∀ z, Source (decode (join x y)) c z ↔ Source (decode x) c z ∨ Source (decode y) c z) ∧
    (Fits p b (decode (join x y)) c ↔ Fits p b (decode x) c ∧ Fits p b (decode y) c) := by
  let F := decode x
  let G := decode y
  have transfer : ClientAgree p b (merge F G) (decode (join x y)) c := by
    rw [join_eq_normalize]
    exact Agree.client p b c _ _ (fun q => eval_normalize _ q)
  have ends (e : Ending I.Terminal) :
      Possible (merge F G).history c e ↔ Possible F.history c e ∨ Possible G.history c e := by
    constructor
    · rintro ⟨s, k, (hs | hs), run⟩
      · exact .inl ⟨s, k, hs, run⟩
      · exact .inr ⟨s, k, hs, run⟩
    · rintro (⟨s, k, hs, run⟩ | ⟨s, k, hs, run⟩)
      · exact ⟨s, k, .inl hs, run⟩
      · exact ⟨s, k, .inr hs, run⟩
  refine ⟨fun t => (transfer.1 t).symm.trans (ends _), fun z => (transfer.2.1 z).symm.trans ?_,
    transfer.2.2.symm.trans ?_⟩
  · simp only [Source, ends]
    change (F.seen z ∨ G.seen z) ∨ _ ↔ _
    tauto
  · constructor
    · rintro ⟨⟨pF, pG⟩, safe⟩
      exact ⟨⟨pF, fun s k h => safe s k (.inl h)⟩, ⟨pG, fun s k h => safe s k (.inr h)⟩⟩
    · rintro ⟨⟨pF, f⟩, ⟨pG, g⟩⟩
      exact ⟨⟨pF, pG⟩, fun s k h => h.elim (f s k) (g s k)⟩

/-- Even a declared but undelivered reply keeps the affordable, reason-free empty
family empty. This is literal equality in the next view. -/
theorem next_bottom (a : I.Command v) (r : I.Response a) :
    next p (bottom I b v) a r = bottom I b (I.next r) := by
  have eq : step p b (decode (bottom I b v)) a r = decode (bottom I b (I.next r)) := by
    unfold step
    congr 1
    · funext s k
      simp [advance, bottom, decode, Peaks.history]
    · funext z
      simp [ReasonAt, LocalReason, bottom, decode, Peaks.history]
    · apply propext
      rw [withinAfter_iff_rows]
      simp [bottom, decode, Peaks.history]
  exact (congrArg (normalize b) eq).trans (normalize_decode _)

/-- The bottom residual fails every possible-ending test and passes every safety test,
at arbitrary query depth. -/
theorem eval_bottom (q : Query I v) : Eval p (bottom I b v) q ↔ q.channel = .cap := by
  induction q with
  | live => simp [Eval, Query.Holds, Live, Query.channel, bottom, decode, Peaks.history]
  | seen z => simp [Eval, Query.Holds, Query.channel, bottom, decode]
  | within => simp [Eval, Query.Holds, Within, Query.channel, bottom, decode, Peaks.history]
  | sourceAt a z =>
    simp [Eval, Query.Holds, ReasonAt, LocalReason, Query.channel, bottom, decode, Peaks.history]
  | withinAfter a =>
    simp [Eval, Query.Holds, withinAfter_iff_rows, Query.channel, bottom, decode, Peaks.history]
  | follow a r q ih =>
    rw [eval_follow, next_bottom]
    exact ih

theorem not_bit_bottom (q : Query I v) : ¬ Bit p (bottom I b v) q := by
  cases h : q.channel <;> simp [Bit, eval_bottom, h]

/-- Empty support can still fail the present cap query, even when no earlier
reason is set. It cannot be the join identity. -/
theorem saturated_empty_control (p : Pricing I) (b : Nat) (v : I.View) :
    let x : Node I b v := (fun _ => false, .inl fun _ => false)
    ¬ Eval p x .live ∧ ¬ Eval p x .within ∧ Eval p (bottom I b v) .within ∧ x ≠ bottom I b v := by
  dsimp only
  refine ⟨?_, fun h => h.1, ⟨True.intro, ?_⟩, by simp [bottom]⟩
  · rintro ⟨s, k, h, _⟩
    exact Bool.noConfusion h
  · intro s k h
    simp [bottom, decode, Peaks.history] at h

/-- An affordable empty posterior with a recorded reason remains distinct from bottom. -/
theorem prior_reason_control (p : Pricing I) (b : Nat) (v : I.View) (mask : I.Terminal → Bool)
    (z : I.Terminal) (hz : mask z = true) :
    let x : Node I b v := (mask, .inr fun _ => none)
    ¬ Eval p x .live ∧ Eval p x (.seen z) ∧ ¬ Eval p (bottom I b v) (.seen z) ∧
      x ≠ bottom I b v := by
  dsimp only
  refine ⟨?_, hz, fun h => Bool.noConfusion h, ?_⟩
  · rintro ⟨s, k, h⟩
    simp [decode, Peaks.history] at h
  · intro eq
    have same := congrArg (fun n : Node I b v => n.1 z) eq
    change mask z = false at same
    exact Bool.noConfusion (hz.symm.trans same)

end Minerva.Transition.FixedCapJoin

/-- info: 'Minerva.Transition.FixedCapJoin.merge' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapJoin.merge

/-- info: 'Minerva.Transition.FixedCapJoin.good_merge' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapJoin.good_merge

/-- info: 'Minerva.Transition.FixedCapJoin.sub_merge_left' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapJoin.sub_merge_left

/-- info: 'Minerva.Transition.FixedCapJoin.sub_merge_right' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapJoin.sub_merge_right

/-- info: 'Minerva.Transition.FixedCapJoin.merge_sub' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapJoin.merge_sub

/-- info: 'Minerva.Transition.FixedCapJoin.support' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapJoin.support

/-- info: 'Minerva.Transition.FixedCapJoin.join' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapJoin.join

/-- info: 'Minerva.Transition.FixedCapJoin.join_eq_normalize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapJoin.join_eq_normalize

/-- info: 'Minerva.Transition.FixedCapJoin.normalize_merge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapJoin.normalize_merge

/-- info: 'Minerva.Transition.FixedCapJoin.bottom' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapJoin.bottom

/-- info: 'Minerva.Transition.FixedCapJoin.NodeLE' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapJoin.NodeLE

/-- info: 'Minerva.Transition.FixedCapJoin.nodeLE_refl' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapJoin.nodeLE_refl

/-- info: 'Minerva.Transition.FixedCapJoin.nodeLE_antisymm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapJoin.nodeLE_antisymm

/-- info: 'Minerva.Transition.FixedCapJoin.le_join_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapJoin.le_join_left

/-- info: 'Minerva.Transition.FixedCapJoin.le_join_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapJoin.le_join_right

/-- info: 'Minerva.Transition.FixedCapJoin.join_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapJoin.join_le

/-- info: 'Minerva.Transition.FixedCapJoin.bottom_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapJoin.bottom_le

/-- info: 'Minerva.Transition.FixedCapJoin.join_eq_right_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapJoin.join_eq_right_iff

/-- info: 'Minerva.Transition.FixedCapJoin.join_comm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapJoin.join_comm

/-- info: 'Minerva.Transition.FixedCapJoin.join_assoc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapJoin.join_assoc

/-- info: 'Minerva.Transition.FixedCapJoin.join_idem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapJoin.join_idem

/-- info: 'Minerva.Transition.FixedCapJoin.bottom_join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapJoin.bottom_join

/-- info: 'Minerva.Transition.FixedCapJoin.join_bottom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapJoin.join_bottom

/-- info: 'Minerva.Transition.FixedCapJoin.semilatticeSup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapJoin.semilatticeSup

/-- info: 'Minerva.Transition.FixedCapJoin.orderBot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapJoin.orderBot

/-- info: 'Minerva.Transition.FixedCapJoin.live_merge' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapJoin.live_merge

/-- info: 'Minerva.Transition.FixedCapJoin.reasonAt_merge' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapJoin.reasonAt_merge

/-- info: 'Minerva.Transition.FixedCapJoin.withinAfter_merge' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapJoin.withinAfter_merge

/-- info: 'Minerva.Transition.FixedCapJoin.step_merge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapJoin.step_merge

/-- info: 'Minerva.Transition.FixedCapJoin.next_join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapJoin.next_join

/-- info: 'Minerva.Transition.FixedCapJoin.combine' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapJoin.combine

/-- info: 'Minerva.Transition.FixedCapJoin.holds_merge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapJoin.holds_merge

/-- info: 'Minerva.Transition.FixedCapJoin.eval_join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapJoin.eval_join

/-- info: 'Minerva.Transition.FixedCapJoin.Bit' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapJoin.Bit

/-- info: 'Minerva.Transition.FixedCapJoin.bit_join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapJoin.bit_join

/-- info: 'Minerva.Transition.FixedCapJoin.AgreeThrough' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapJoin.AgreeThrough

/-- info: 'Minerva.Transition.FixedCapJoin.agreeThrough_join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapJoin.agreeThrough_join

/-- info: 'Minerva.Transition.FixedCapJoin.bit_inclusion_iff_agreeThrough' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapJoin.bit_inclusion_iff_agreeThrough

/-- info: 'Minerva.Transition.FixedCapJoin.client_join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapJoin.client_join

/-- info: 'Minerva.Transition.FixedCapJoin.next_bottom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapJoin.next_bottom

/-- info: 'Minerva.Transition.FixedCapJoin.eval_bottom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapJoin.eval_bottom

/-- info: 'Minerva.Transition.FixedCapJoin.not_bit_bottom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapJoin.not_bit_bottom

/-- info: 'Minerva.Transition.FixedCapJoin.saturated_empty_control' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapJoin.saturated_empty_control

/-- info: 'Minerva.Transition.FixedCapJoin.prior_reason_control' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapJoin.prior_reason_control
