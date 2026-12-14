import MinervaOrder.SpinePassage
import MinervaOrder.OutcomeExamples
import MinervaOrder.FrozenImport
import MinervaOrder.HoareExtension

/-!
# Publishing across unresolved alternatives

The receiver computes `a + 1` in one strict step. Positivity is certified for
the whole alternative family and persists under learning and execution.
Changing a shared import can invalidate the old frozen-system bound.
-/

namespace MinervaOrder.Spine.PassageExamples

open OutcomeExamples

def receiverAction (_ : Unit) : Bool × ℕ → Bool × ℕ
  | (false, n) => (true, n + 1)
  | (true, n) => (true, n)

def receiver : LTS (Bool × ℕ) Unit := FairClosure.strict receiverAction

def receive (a : ℕ) : Bool × ℕ := (false, a)

theorem receiver_certificate :
    MinervaOrder.FairClosure.NormalForm.Certificate receiverAction (receiverAction ()) where
  fixed s hs := hs ()
  action i s := by rcases s with ⟨done, n⟩; cases done <;> rfl

theorem receiver_outcomes (a : ℕ) : receiver.outcomes Prod.snd (receive a) = {a + 1} := by
  apply receiver_certificate.outcomes_of_completion
  refine ⟨(true, a + 1), LTS.Reach.single (a := ()) ?_, ?_⟩
  · exact ⟨by simp [receiverAction, receive], rfl⟩
  · intro i t ht
    exact ht.1 rfl

def passage (eager : Bool) :=
  Passage.system (importedSystem eager) receiver observe receive

def starts (inputs : Finset (Fin 2)) :
    Set (Passage.State (MinervaOrder.SignedEnvelope.Box ![1, 2, 1]) ℕ (Bool × ℕ)) :=
  Passage.State.upstream '' (seed '' (↑inputs : Set (Fin 2)))

def results (inputs : Finset (Fin 2)) : Finset ℕ :=
  (alternatives inputs).biUnion (fun a => {a + 1})

theorem joint_outcome_iff (eager : Bool) (p : Fin 2) (a b : ℕ) :
    some (a, b) ∈ (passage eager).outcomes (Passage.jointOutput Prod.snd)
      (.upstream (seed p)) ↔ a = p.val ∧ b = a + 1 := by
  rw [passage, Passage.mem_joint_outcomes_iff, seed_outcome_iff, receiver_outcomes]
  rfl

theorem results_exact (eager : Bool) (inputs : Finset (Fin 2)) :
    (passage eager).outcomesFrom (Passage.output Prod.snd) (starts inputs) =
      some '' (↑(results inputs) : Set ℕ) := by
  change (Passage.system _ _ _ _).outcomesFrom _ (Passage.State.upstream '' _) = _
  rw [Passage.outcomesFrom_eq, alternatives_exact]
  ext o
  simp [receiver_outcomes, results]

theorem two_results (eager : Bool) :
    (passage eager).outcomesFrom (Passage.output Prod.snd) (starts {0, 1}) =
      {some 1, some 2} := by
  rw [results_exact]
  ext o
  simp [results, alternatives, eq_comm]

theorem results_must_positive (inputs : Finset (Fin 2)) :
    MustSpecification.Must (results inputs) (fun b => 0 < b) := by
  apply (MustSpecification.must_biUnion (alternatives inputs) (fun a => {a + 1})
    (fun b => 0 < b)).mpr
  intro a _ b hb
  have heq : b = a + 1 := Finset.mem_singleton.mp hb
  omega

/-- The bound is established before either input is selected. -/
theorem positive_bound (eager : Bool) (inputs : Finset (Fin 2)) :
    (passage eager).outcomesFrom (Passage.output Prod.snd) (starts inputs) ⊆
      some '' {b : ℕ | 0 < b} := by
  have hA : (importedSystem eager).outcomesFrom observe (seed '' (↑inputs : Set (Fin 2))) ⊆
      (↑(alternatives inputs) : Set ℕ) := by rw [alternatives_exact]
  have bound := Passage.coversFrom (T := importedSystem eager) (U := receiver)
    (observe := observe) (receive := receive) Prod.snd _ _ (fun a => {a + 1}) hA
    (fun a _ => by change receiver.outcomes _ _ ⊆ _; rw [receiver_outcomes])
  rintro o ho
  obtain ⟨b, hb, rfl⟩ := bound ho
  have hm : b ∈ results inputs := by simpa [results] using hb
  exact ⟨b, results_must_positive inputs b hm, rfl⟩

theorem positive_after_learning (eager : Bool) {inputs refined : Finset (Fin 2)}
    (h : refined ⊆ inputs) :
    (passage eager).outcomesFrom (Passage.output Prod.snd) (starts refined) ⊆
      some '' {b : ℕ | 0 < b} :=
  Passage.bound_stable (T := importedSystem eager) (U := receiver)
    (observe := observe) (receive := receive) Prod.snd _
    (Set.image_mono h) (positive_bound eager inputs)

theorem positive_during_execution (eager : Bool) (p : Fin 2)
    {t : Passage.State _ ℕ (Bool × ℕ)}
    (h : (passage eager).Reach (.upstream (seed p)) t) :
    (passage eager).Covers (Passage.output Prod.snd) t (some '' {b : ℕ | 0 < b}) := by
  apply LTS.covers_persistent _ _ _ h
  intro o ho
  apply positive_bound eager {p}
  exact ⟨.upstream (seed p), ⟨seed p, ⟨p, by simp, rfl⟩, rfl⟩, ho⟩

theorem learned_one (eager : Bool) :
    SeedRefines (starts {0, 1}) (starts {1}) ∧
      (passage eager).outcomesFrom (Passage.output Prod.snd) (starts {1}) = {some 2} := by
  constructor
  · exact Set.image_mono (Set.image_mono (by simp))
  · rw [results_exact]
    norm_num [results, alternatives]

theorem realizability_not_stable (eager : Bool) :
    ¬Stable SeedRefines (fun seeds =>
      ({some 1, some 2} : Set (Option ℕ)) ⊆
        (passage eager).outcomesFrom (Passage.output Prod.snd) seeds) := by
  intro h
  have hi : ({some 1, some 2} : Set (Option ℕ)) ⊆
      (passage eager).outcomesFrom (Passage.output Prod.snd) (starts {0, 1}) := by
    rw [two_results]
  have hj := h (learned_one eager).1 hi
  have bad := hj (show some 1 ∈ ({some 1, some 2} : Set (Option ℕ)) by simp)
  rw [(learned_one eager).2] at bad
  simp at bad

section ChangedImport

open MinervaOrder.SignedEnvelope

def frozenSystem : LTS (Box ![1, 2]) (Fin 2) :=
  FairClosure.strict (unit (FrozenImport.xy 0))

theorem frozen_bound : frozenSystem.Covers (fun s => s.1 0)
    (FrozenImport.projectXY FrozenImport.seed) {1} := by
  rintro o ⟨z, _, ht, ho⟩
  have hf := (FairClosure.commonFixed_iff_terminal _ z).mpr ht
  have hz := (commonFixed_unit_iff (FrozenImport.xy_certificate 0).inflationary z).mp hf
  have hd := (FrozenImport.xy_certificate 0).fixed_iff z |>.mp hz
  have hlo : 1 ≤ z.1 0 := hd 0
  have hhi : z.1 0 ≤ 1 := z.2 0
  change o = 1
  exact ho.symm.trans (Nat.le_antisymm hhi hlo)

/-- Shared-import interleaving admits a result excluded by the original frozen bound. -/
theorem linked_invalidates_bound :
    ¬(FairClosure.strict (unit FrozenImport.linked)).Covers (fun s => s.1 0)
      FrozenImport.seed {1} := by
  intro h
  have hr : MinervaOrder.FairClosure.Reduces (unit FrozenImport.linked)
      FrozenImport.seed FrozenImport.revoked := by
    have heq : MinervaOrder.FairClosure.stepWord (unit FrozenImport.linked)
        [1, 2, 1] FrozenImport.seed = FrozenImport.revoked := by decide
    rw [← heq]
    exact MinervaOrder.FairClosure.reduces_stepWord _ _ _
  have ht : (FairClosure.strict (unit FrozenImport.linked)).Terminal FrozenImport.revoked :=
    (FairClosure.commonFixed_iff_terminal _ _).mp (by decide)
  have ho := h ⟨FrozenImport.revoked, hr, ht, rfl⟩
  exact (by decide : (0 : ℕ) ≠ 1) ho

end ChangedImport

end MinervaOrder.Spine.PassageExamples

/-- info: 'MinervaOrder.Spine.PassageExamples.receiver_certificate' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Spine.PassageExamples.receiver_certificate

/-- info: 'MinervaOrder.Spine.PassageExamples.receiver_outcomes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.PassageExamples.receiver_outcomes

/-- info: 'MinervaOrder.Spine.PassageExamples.joint_outcome_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.PassageExamples.joint_outcome_iff

/-- info: 'MinervaOrder.Spine.PassageExamples.results_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.PassageExamples.results_exact

/-- info: 'MinervaOrder.Spine.PassageExamples.two_results' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.PassageExamples.two_results

/-- info: 'MinervaOrder.Spine.PassageExamples.results_must_positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.PassageExamples.results_must_positive

/-- info: 'MinervaOrder.Spine.PassageExamples.positive_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.PassageExamples.positive_bound

/-- info: 'MinervaOrder.Spine.PassageExamples.positive_after_learning' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.PassageExamples.positive_after_learning

/-- info: 'MinervaOrder.Spine.PassageExamples.positive_during_execution' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.PassageExamples.positive_during_execution

/-- info: 'MinervaOrder.Spine.PassageExamples.learned_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.PassageExamples.learned_one

/-- info: 'MinervaOrder.Spine.PassageExamples.realizability_not_stable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.PassageExamples.realizability_not_stable

/-- info: 'MinervaOrder.Spine.PassageExamples.frozen_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.PassageExamples.frozen_bound

/-- info: 'MinervaOrder.Spine.PassageExamples.linked_invalidates_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.PassageExamples.linked_invalidates_bound
