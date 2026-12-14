import MinervaOrder.Spine

/-!
# Exact completed observations

Outcomes retain equality of observations, with no ambient outcome order.
Coverage and realizability are independent inclusions; neither supplies a
terminal execution. Seed families preserve uncertainty about fixed inputs.
-/

namespace MinervaOrder.Spine

variable {S A O : Type*}

namespace LTS

def outcomes (T : LTS S A) (observe : S → O) (s : S) : Set O :=
  {o | ∃ z, T.Reach s z ∧ T.Terminal z ∧ observe z = o}

def Covers (T : LTS S A) (observe : S → O) (s : S) (allowed : Set O) : Prop :=
  T.outcomes observe s ⊆ allowed

def Realizes (T : LTS S A) (observe : S → O) (s : S) (declared : Set O) : Prop :=
  declared ⊆ T.outcomes observe s

/-- Existence of a finite completed execution, without a fairness or all-run claim. -/
def HasCompletion (T : LTS S A) (s : S) : Prop :=
  ∃ z, T.Reach s z ∧ T.Terminal z

variable {T : LTS S A} {observe : S → O} {s t : S}

theorem outcomes_eq_iff (allowed : Set O) :
    T.outcomes observe s = allowed ↔ T.Covers observe s allowed ∧
      T.Realizes observe s allowed :=
  Set.Subset.antisymm_iff

theorem outcomes_nonempty_iff : (T.outcomes observe s).Nonempty ↔ T.HasCompletion s := by
  constructor
  · rintro ⟨_, z, hsz, hz, _⟩
    exact ⟨z, hsz, hz⟩
  · rintro ⟨z, hsz, hz⟩
    exact ⟨observe z, z, hsz, hz, rfl⟩

theorem outcomes_shrink (hst : T.Reach s t) :
    T.outcomes observe t ⊆ T.outcomes observe s := by
  rintro o ⟨z, htz, hz, ho⟩
  exact ⟨z, hst.trans htz, hz, ho⟩

theorem covers_persistent (T : LTS S A) (observe : S → O) (allowed : Set O) :
    T.Persistent (fun s => T.Covers observe s allowed) :=
  fun _ _ hst hs => (outcomes_shrink hst).trans hs

def outcomesFrom (T : LTS S A) (observe : S → O) (seeds : Set S) : Set O :=
  {o | ∃ s ∈ seeds, o ∈ T.outcomes observe s}

theorem outcomesFrom_eq_iUnion (seeds : Set S) :
    T.outcomesFrom observe seeds = ⋃ s ∈ seeds, T.outcomes observe s := by
  ext o
  simp [outcomesFrom]

theorem outcomesFrom_singleton (s : S) :
    T.outcomesFrom observe {s} = T.outcomes observe s := by
  ext o
  simp [outcomesFrom]

theorem outcomesFrom_empty : T.outcomesFrom observe ∅ = ∅ := by
  ext o
  simp [outcomesFrom]

theorem outcomesFrom_mono {seeds refined : Set S} (h : refined ⊆ seeds) :
    T.outcomesFrom observe refined ⊆ T.outcomesFrom observe seeds := by
  rintro o ⟨s, hs, ho⟩
  exact ⟨s, h hs, ho⟩

/-- The seed witness remains paired with its completed observation. -/
theorem outcomesFrom_eq_image {seeds : Set S} {result : S → O}
    (h : ∀ s ∈ seeds, T.outcomes observe s = {result s}) :
    T.outcomesFrom observe seeds = result '' seeds := by
  ext o
  constructor
  · rintro ⟨s, hs, ho⟩
    exact ⟨s, hs, (h s hs ▸ ho : o ∈ ({result s} : Set O)).symm⟩
  · rintro ⟨s, hs, rfl⟩
    exact ⟨s, hs, (h s hs).symm ▸ Set.mem_singleton (result s)⟩

theorem outcomesFrom_nonempty_iff (seeds : Set S) :
    (T.outcomesFrom observe seeds).Nonempty ↔ ∃ s ∈ seeds, T.HasCompletion s := by
  constructor
  · rintro ⟨o, s, hs, ho⟩
    exact ⟨s, hs, outcomes_nonempty_iff.mp ⟨o, ho⟩⟩
  · rintro ⟨s, hs, hc⟩
    obtain ⟨o, ho⟩ := (outcomes_nonempty_iff (observe := observe)).mpr hc
    exact ⟨o, s, hs, ho⟩

end LTS

/-- Soundness and outgoing completeness transport both directions of exactness. -/
theorem Closed.outcomes_eq {T : LTS S A} (C : Closed T) (observe : S → O)
    (i : Fin C.size) :
    C.table.outcomes (observe ∘ C.decode) i = T.outcomes observe (C.decode i) := by
  ext o
  constructor
  · rintro ⟨j, hij, hj, ho⟩
    exact ⟨C.decode j, (C.reach_iff i _).mpr ⟨j, hij, rfl⟩,
      (C.bisimulation.terminal_iff rfl).mp hj, ho⟩
  · rintro ⟨z, hiz, hz, ho⟩
    obtain ⟨j, hij, rfl⟩ := (C.reach_iff i z).mp hiz
    exact ⟨j, hij, (C.bisimulation.terminal_iff rfl).mpr hz, ho⟩

theorem Closed.outcomesFrom_eq {T : LTS S A} (C : Closed T) (observe : S → O)
    (seeds : Set (Fin C.size)) :
    C.table.outcomesFrom (observe ∘ C.decode) seeds =
      T.outcomesFrom observe (C.decode '' seeds) := by
  ext o
  constructor
  · rintro ⟨i, hi, ho⟩
    exact ⟨C.decode i, ⟨i, hi, rfl⟩, (C.outcomes_eq observe i) ▸ ho⟩
  · rintro ⟨_, ⟨i, hi, rfl⟩, ho⟩
    exact ⟨i, hi, (C.outcomes_eq observe i).symm ▸ ho⟩

end MinervaOrder.Spine

/-- info: 'MinervaOrder.Spine.LTS.outcomes_eq_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.LTS.outcomes_eq_iff

/-- info: 'MinervaOrder.Spine.LTS.outcomes_nonempty_iff' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Spine.LTS.outcomes_nonempty_iff

/-- info: 'MinervaOrder.Spine.LTS.outcomes_shrink' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Spine.LTS.outcomes_shrink

/-- info: 'MinervaOrder.Spine.LTS.covers_persistent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.LTS.covers_persistent

/-- info: 'MinervaOrder.Spine.LTS.outcomesFrom_eq_iUnion' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.LTS.outcomesFrom_eq_iUnion

/-- info: 'MinervaOrder.Spine.LTS.outcomesFrom_singleton' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.LTS.outcomesFrom_singleton

/-- info: 'MinervaOrder.Spine.LTS.outcomesFrom_empty' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.LTS.outcomesFrom_empty

/-- info: 'MinervaOrder.Spine.LTS.outcomesFrom_mono' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Spine.LTS.outcomesFrom_mono

/-- info: 'MinervaOrder.Spine.LTS.outcomesFrom_eq_image' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.LTS.outcomesFrom_eq_image

/-- info: 'MinervaOrder.Spine.LTS.outcomesFrom_nonempty_iff' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Spine.LTS.outcomesFrom_nonempty_iff

/-- info: 'MinervaOrder.Spine.Closed.outcomes_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.Closed.outcomes_eq

/-- info: 'MinervaOrder.Spine.Closed.outcomesFrom_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.Closed.outcomesFrom_eq
