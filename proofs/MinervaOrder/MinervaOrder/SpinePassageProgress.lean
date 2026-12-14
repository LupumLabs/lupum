import MinervaOrder.SpineProgress
import MinervaOrder.SpinePassage

/-!
# Progress through one terminal handoff

Universal claims quantify over every actual sender outcome and its receiver.
The handoff is the only outgoing transition from an upstream terminal.
-/

namespace MinervaOrder.Spine.Passage

variable {S A R B O : Type*} {T : LTS S A} {U : LTS R B}
  {observe : S → O} {receive : O → R}

private theorem downstream_reach_factor {o : O} {s : R} {v : State S O R}
    (h : (system T U observe receive).Reach (.downstream o s) v) :
    ∃ t, v = .downstream o t ∧ U.Reach s t := by
  induction h with
  | refl => exact ⟨s, rfl, LTS.Reach.refl _ _⟩
  | tail _ hm ih =>
    obtain ⟨t, rfl, ht⟩ := ih
    obtain ⟨a, ha⟩ := hm
    cases ha with
    | downstream hs => exact ⟨_, rfl, ht.tail hs⟩

private theorem upstream_reach_factor {s : S} {v : State S O R}
    (h : (system T U observe receive).Reach (.upstream s) v) :
    match v with
    | .upstream t => T.Reach s t
    | .downstream _ _ => True := by
  induction h with
  | refl => exact LTS.Reach.refl _ _
  | tail _ hm ih =>
    obtain ⟨a, ha⟩ := hm
    cases ha with
    | upstream hs => exact ih.tail hs
    | handoff => trivial
    | downstream => trivial

theorem downstream_hasCompletion_iff (o : O) (s : R) :
    (system T U observe receive).HasCompletion (.downstream o s) ↔ U.HasCompletion s := by
  constructor
  · rintro ⟨v, hv, ht⟩
    obtain ⟨t, rfl, hst⟩ := downstream_reach_factor hv
    exact ⟨t, hst, (downstream_terminal_iff o t).mp ht⟩
  · rintro ⟨t, hst, ht⟩
    exact ⟨.downstream o t, reach_downstream o hst, (downstream_terminal_iff o t).mpr ht⟩

theorem downstream_futureMay_iff (o : O) (s : R) :
    (system T U observe receive).FutureMay (.downstream o s) ↔ U.FutureMay s := by
  constructor
  · intro h t ht
    exact (downstream_hasCompletion_iff o t).mp (h (reach_downstream o ht))
  · intro h v hv
    obtain ⟨t, rfl, ht⟩ := downstream_reach_factor hv
    exact (downstream_hasCompletion_iff o t).mpr (h ht)

theorem futureMay_iff (s : S) :
    (system T U observe receive).FutureMay (.upstream s) ↔
      T.FutureMay s ∧ ∀ o ∈ T.outcomes observe s, U.FutureMay (receive o) := by
  constructor
  · intro h
    constructor
    · intro t ht
      obtain ⟨o, ho, _⟩ := (hasCompletion_iff t).mp (h (reach_upstream ht))
      obtain ⟨z, hz, hterm, _⟩ := ho
      exact ⟨z, hz, hterm⟩
    · intro o ho
      obtain ⟨z, hz, hterm, rfl⟩ := ho
      have hand := (reach_upstream (U := U) (observe := observe) (receive := receive) hz).tail
        (.handoff hterm)
      apply (downstream_futureMay_iff _ _).mp
      intro v hv
      exact h (hand.trans hv)
  · rintro ⟨hA, hB⟩ v hv
    cases v with
    | upstream t =>
      have ht : T.Reach s t := upstream_reach_factor hv
      obtain ⟨z, hz, hterm⟩ := hA ht
      apply (hasCompletion_iff t).mpr
      exact ⟨observe z, ⟨z, hz, hterm, rfl⟩,
        hB _ ⟨z, ht.trans hz, hterm, rfl⟩ (LTS.Reach.refl _ _)⟩
    | downstream o t =>
      obtain ⟨z, hz, hterm, ho, ht⟩ := (reach_downstream_iff s o t).mp hv
      exact (downstream_hasCompletion_iff o t).mpr (hB o ⟨z, hz, hterm, ho⟩ ht)

theorem downstream_mustComplete_iff (o : O) (s : R) :
    (system T U observe receive).MustComplete (.downstream o s) ↔ U.MustComplete s := by
  constructor
  · exact LTS.mustComplete_of_map (U := system T U observe receive) (State.downstream o)
      (fun _ _ ⟨b, hb⟩ => ⟨Label.downstream b, Step.downstream hb⟩)
  · intro hs
    induction hs with
    | intro s _ ih =>
      refine Acc.intro (State.downstream o s) ?_
      rintro v ⟨a, ha⟩
      cases ha with
      | downstream ht => exact ih _ ⟨_, ht⟩

theorem mustComplete_iff (s : S) :
    (system T U observe receive).MustComplete (.upstream s) ↔
      T.MustComplete s ∧ ∀ o ∈ T.outcomes observe s, U.MustComplete (receive o) := by
  constructor
  · intro h
    constructor
    · exact LTS.mustComplete_of_map (U := system T U observe receive) State.upstream
        (fun _ _ ⟨a, ha⟩ => ⟨Label.upstream a, Step.upstream ha⟩) h
    · rintro o ⟨z, hz, hterm, rfl⟩
      exact (downstream_mustComplete_iff _ _).mp
        (h.reach ((reach_upstream hz).tail (.handoff hterm)))
  · rintro ⟨hA, hB⟩
    induction hA with
    | intro s _ ih =>
      refine Acc.intro (State.upstream s) ?_
      rintro v ⟨a, ha⟩
      cases ha with
      | upstream ht =>
        apply ih _ ⟨_, ht⟩
        intro o ho
        exact hB o (LTS.outcomes_shrink (LTS.Reach.single ht) ho)
      | handoff ht =>
        exact (downstream_mustComplete_iff _ _).mpr
          (hB _ ⟨s, LTS.Reach.refl _ _, ht, rfl⟩)

end MinervaOrder.Spine.Passage

/-- info: 'MinervaOrder.Spine.Passage.downstream_hasCompletion_iff' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Spine.Passage.downstream_hasCompletion_iff

/-- info: 'MinervaOrder.Spine.Passage.downstream_futureMay_iff' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Spine.Passage.downstream_futureMay_iff

/-- info: 'MinervaOrder.Spine.Passage.futureMay_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.Passage.futureMay_iff

/-- info: 'MinervaOrder.Spine.Passage.downstream_mustComplete_iff' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Spine.Passage.downstream_mustComplete_iff

/-- info: 'MinervaOrder.Spine.Passage.mustComplete_iff' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Spine.Passage.mustComplete_iff
