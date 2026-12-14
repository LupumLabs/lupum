import MinervaOrder.OutcomePublication

/-!
# Sequential island passage

A terminal upstream state hands its observation to the receiver exactly once.
Downstream transitions preserve that observation and cannot resume upstream
work. The completed-path factorization retains the intermediate value.
-/

namespace MinervaOrder.Spine.Passage

variable {S A R B O P : Type*}

inductive State (S O R : Type*)
  | upstream (state : S)
  | downstream (input : O) (state : R)

inductive Label (A B : Type*)
  | upstream (label : A)
  | handoff
  | downstream (label : B)

inductive Step (T : LTS S A) (U : LTS R B) (observe : S → O) (receive : O → R) :
    State S O R → Label A B → State S O R → Prop
  | upstream {s t a} (step : T.step s a t) :
      Step T U observe receive (.upstream s) (.upstream a) (.upstream t)
  | handoff {s} (terminal : T.Terminal s) :
      Step T U observe receive (.upstream s) .handoff
        (.downstream (observe s) (receive (observe s)))
  | downstream {o s t b} (step : U.step s b t) :
      Step T U observe receive (.downstream o s) (.downstream b) (.downstream o t)

def system (T : LTS S A) (U : LTS R B) (observe : S → O) (receive : O → R) :
    LTS (State S O R) (Label A B) := ⟨Step T U observe receive⟩

/-- No receiver observation exists before handoff. Terminal executions exclude `none`. -/
def output (observe : R → P) : State S O R → Option P
  | .upstream _ => none
  | .downstream _ s => some (observe s)

/-- Keep intermediate and final observations together when claims depend on correlation. -/
def jointOutput (observe : R → P) : State S O R → Option (O × P)
  | .upstream _ => none
  | .downstream o s => some (o, observe s)

variable {T : LTS S A} {U : LTS R B} {observe : S → O} {receive : O → R}

theorem upstream_not_terminal (s : S) :
    ¬(system T U observe receive).Terminal (.upstream s) := by
  intro h
  have hs : T.Terminal s := fun a t ht => h _ _ (.upstream ht)
  exact h _ _ (.handoff hs)

theorem downstream_terminal_iff (o : O) (s : R) :
    (system T U observe receive).Terminal (.downstream o s) ↔ U.Terminal s := by
  constructor
  · intro h b t ht
    exact h _ _ (.downstream ht)
  · intro h a t ht
    cases ht with
    | downstream ht => exact h _ _ ht

theorem reach_upstream {s t : S} (h : T.Reach s t) :
    (system T U observe receive).Reach (.upstream s) (.upstream t) := by
  induction h with
  | refl => exact LTS.Reach.refl _ _
  | tail _ hm ih =>
    obtain ⟨a, ha⟩ := hm
    exact ih.tail (.upstream ha)

theorem reach_downstream (o : O) {s t : R} (h : U.Reach s t) :
    (system T U observe receive).Reach (.downstream o s) (.downstream o t) := by
  induction h with
  | refl => exact LTS.Reach.refl _ _
  | tail _ hm ih =>
    obtain ⟨a, ha⟩ := hm
    exact ih.tail (.downstream ha)

private theorem reach_factor {s : S} {v : State S O R}
    (h : (system T U observe receive).Reach (.upstream s) v) :
    match v with
    | .upstream t => T.Reach s t
    | .downstream o t =>
        ∃ z, T.Reach s z ∧ T.Terminal z ∧ observe z = o ∧ U.Reach (receive o) t := by
  induction h with
  | refl => exact LTS.Reach.refl _ _
  | tail _ hm ih =>
    obtain ⟨a, ha⟩ := hm
    cases ha with
    | upstream ht => exact ih.tail ht
    | handoff ht => exact ⟨_, ih, ht, rfl, LTS.Reach.refl _ _⟩
    | downstream ht =>
      obtain ⟨z, hz, hterm, ho, hr⟩ := ih
      exact ⟨z, hz, hterm, ho, hr.tail ht⟩

/-- Factorization and assembly use actual component executions with the same handoff value. -/
theorem reach_downstream_iff (s : S) (o : O) (t : R) :
    (system T U observe receive).Reach (.upstream s) (.downstream o t) ↔
      ∃ z, T.Reach s z ∧ T.Terminal z ∧ observe z = o ∧ U.Reach (receive o) t := by
  refine ⟨reach_factor, ?_⟩
  rintro ⟨z, hz, hterm, rfl, ht⟩
  exact ((reach_upstream hz).tail (.handoff hterm)).trans (reach_downstream _ ht)

theorem completed_iff (s : S) (o : O) (t : R) :
    ((system T U observe receive).Reach (.upstream s) (.downstream o t) ∧
      (system T U observe receive).Terminal (.downstream o t)) ↔
      o ∈ T.outcomes observe s ∧ U.Reach (receive o) t ∧ U.Terminal t := by
  rw [reach_downstream_iff, downstream_terminal_iff]
  constructor
  · rintro ⟨⟨z, hz, hterm, ho, ht⟩, hU⟩
    exact ⟨⟨z, hz, hterm, ho⟩, ht, hU⟩
  · rintro ⟨⟨z, hz, hterm, ho⟩, ht, hU⟩
    exact ⟨⟨z, hz, hterm, ho, ht⟩, hU⟩

theorem hasCompletion_iff (s : S) :
    (system T U observe receive).HasCompletion (.upstream s) ↔
      ∃ a ∈ T.outcomes observe s, U.HasCompletion (receive a) := by
  constructor
  · rintro ⟨v, hv, ht⟩
    cases v with
    | upstream _ => exact False.elim (upstream_not_terminal _ ht)
    | downstream a t =>
      obtain ⟨ha, hr, hU⟩ := (completed_iff s a t).mp ⟨hv, ht⟩
      exact ⟨a, ha, t, hr, hU⟩
  · rintro ⟨a, ha, t, hr, ht⟩
    exact ⟨.downstream a t, (completed_iff s a t).mpr ⟨ha, hr, ht⟩⟩

theorem mem_joint_outcomes_iff (observeB : R → P) (s : S) (a : O) (b : P) :
    some (a, b) ∈ (system T U observe receive).outcomes (jointOutput observeB) (.upstream s) ↔
      a ∈ T.outcomes observe s ∧ b ∈ U.outcomes observeB (receive a) := by
  constructor
  · rintro ⟨v, hv, ht, ho⟩
    cases v with
    | upstream _ => exact False.elim (upstream_not_terminal _ ht)
    | downstream o t =>
      have heq : o = a ∧ observeB t = b := by simpa [jointOutput] using ho
      rcases heq with ⟨rfl, hb⟩
      obtain ⟨ha, hr, hU⟩ := (completed_iff s o t).mp ⟨hv, ht⟩
      exact ⟨ha, t, hr, hU, hb⟩
  · rintro ⟨ha, t, hr, ht, hb⟩
    obtain ⟨hv, hterm⟩ := (completed_iff s a t).mpr ⟨ha, hr, ht⟩
    exact ⟨.downstream a t, hv, hterm, congrArg (fun b => some (a, b)) hb⟩

theorem outcomes_eq (observeB : R → P) (s : S) :
    (system T U observe receive).outcomes (output observeB) (.upstream s) =
      some '' (⋃ a ∈ T.outcomes observe s, U.outcomes observeB (receive a)) := by
  ext o
  simp only [Set.mem_image, Set.mem_iUnion]
  constructor
  · rintro ⟨v, hv, ht, ho⟩
    cases v with
    | upstream _ => exact False.elim (upstream_not_terminal _ ht)
    | downstream a t =>
      obtain ⟨ha, hr, hU⟩ := (completed_iff s a t).mp ⟨hv, ht⟩
      exact ⟨observeB t, ⟨a, ha, t, hr, hU, rfl⟩, ho⟩
  · rintro ⟨b, ⟨a, ha, t, hr, ht, hb⟩, rfl⟩
    obtain ⟨hv, hterm⟩ := (completed_iff s a t).mpr ⟨ha, hr, ht⟩
    exact ⟨.downstream a t, hv, hterm, congrArg some hb⟩

theorem none_not_mem_outcomes (observeB : R → P) (s : S) :
    none ∉ (system T U observe receive).outcomes (output observeB) (.upstream s) := by
  rw [outcomes_eq]
  rintro ⟨_, _, h⟩
  cases h

theorem outcomesFrom_eq (observeB : R → P) (seeds : Set S) :
    (system T U observe receive).outcomesFrom (output observeB) (State.upstream '' seeds) =
      some '' (⋃ a ∈ T.outcomesFrom observe seeds, U.outcomes observeB (receive a)) := by
  ext o
  simp only [LTS.outcomesFrom, Set.mem_setOf_eq, Set.mem_image, Set.mem_iUnion]
  constructor
  · rintro ⟨_, ⟨s, hs, rfl⟩, ho⟩
    rw [outcomes_eq] at ho
    obtain ⟨b, hb, rfl⟩ := ho
    obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hb
    obtain ⟨ha, hb⟩ := Set.mem_iUnion.mp ha
    exact ⟨b, ⟨a, ⟨s, hs, ha⟩, hb⟩, rfl⟩
  · rintro ⟨b, ⟨a, ⟨s, hs, ha⟩, hb⟩, rfl⟩
    refine ⟨.upstream s, ⟨s, hs, rfl⟩, ?_⟩
    rw [outcomes_eq]
    exact ⟨b, Set.mem_iUnion.mpr ⟨a, Set.mem_iUnion.mpr ⟨ha, hb⟩⟩, rfl⟩

theorem coversFrom (observeB : R → P) (seeds : Set S)
    (allowedA : Set O) (allowedB : O → Set P)
    (hA : T.outcomesFrom observe seeds ⊆ allowedA)
    (hB : ∀ a ∈ allowedA, U.Covers observeB (receive a) (allowedB a)) :
    (system T U observe receive).outcomesFrom (output observeB) (State.upstream '' seeds) ⊆
      some '' (⋃ a ∈ allowedA, allowedB a) := by
  rw [outcomesFrom_eq]
  rintro _ ⟨b, hb, rfl⟩
  obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hb
  obtain ⟨ha, hb⟩ := Set.mem_iUnion.mp ha
  exact ⟨b, Set.mem_iUnion.mpr ⟨a, Set.mem_iUnion.mpr ⟨hA ha, hB a (hA ha) hb⟩⟩, rfl⟩

theorem bound_stable (observeB : R → P) (allowed : Set (Option P)) :
    Stable SeedRefines (fun seeds =>
      (system T U observe receive).outcomesFrom (output observeB) (State.upstream '' seeds) ⊆
        allowed) := by
  intro seeds refined h hs
  exact (LTS.outcomesFrom_mono (Set.image_mono h)).trans hs

end MinervaOrder.Spine.Passage

/-- info: 'MinervaOrder.Spine.Passage.upstream_not_terminal' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Spine.Passage.upstream_not_terminal

/-- info: 'MinervaOrder.Spine.Passage.downstream_terminal_iff' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Spine.Passage.downstream_terminal_iff

/-- info: 'MinervaOrder.Spine.Passage.reach_upstream' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Spine.Passage.reach_upstream

/-- info: 'MinervaOrder.Spine.Passage.reach_downstream' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Spine.Passage.reach_downstream

/-- info: 'MinervaOrder.Spine.Passage.reach_downstream_iff' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Spine.Passage.reach_downstream_iff

/-- info: 'MinervaOrder.Spine.Passage.completed_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.Passage.completed_iff

/-- info: 'MinervaOrder.Spine.Passage.hasCompletion_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.Passage.hasCompletion_iff

/-- info: 'MinervaOrder.Spine.Passage.mem_joint_outcomes_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.Passage.mem_joint_outcomes_iff

/-- info: 'MinervaOrder.Spine.Passage.outcomes_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.Passage.outcomes_eq

/-- info: 'MinervaOrder.Spine.Passage.none_not_mem_outcomes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.Passage.none_not_mem_outcomes

/-- info: 'MinervaOrder.Spine.Passage.outcomesFrom_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.Passage.outcomesFrom_eq

/-- info: 'MinervaOrder.Spine.Passage.coversFrom' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.Passage.coversFrom

/-- info: 'MinervaOrder.Spine.Passage.bound_stable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.Passage.bound_stable
