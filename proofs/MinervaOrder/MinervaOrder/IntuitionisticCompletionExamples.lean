import MinervaOrder.IntuitionisticCertificates

/-!
# Completion boundaries

A closed root can still have a pending descendant. Two admissible completions
then disagree about negation while preserving every discovered atomic value.
-/

namespace MinervaOrder.Intuitionistic.CompletionExamples

abbrev p : Formula Unit := .atom ()

def chain (n : ℕ) : Spine.LTS (Fin n) Unit where
  step w _ v := w.val + 1 = v.val

private theorem chain_reach_le {n : ℕ} {w v : Fin n} (h : (chain n).Reach w v) :
    w.val ≤ v.val := by
  induction h with
  | refl => exact le_rfl
  | @tail v z _ move ih =>
    obtain ⟨_, edge⟩ := move
    change v.val + 1 = z.val at edge
    omega

def chainModel (n threshold : ℕ) : Model (SpineFrame.World (chain n)) Unit :=
  SpineFrame.model (chain n) (fun _ w => threshold ≤ w.val)
    (fun _ _ _ reachable truth => le_trans truth (chain_reach_le reachable))

def partialChain : Exploration (Fin 2) Unit where
  system := chain 2
  model := chainModel 2 2
  closed w := w.val = 0

def extended : Completion partialChain where
  World := Fin 3
  system := chain 3
  model := chainModel 3 2
  embed := ⟨Fin.castLE (show 2 ≤ 3 by decide),
    fun _ _ h => Fin.ext (congrArg (fun v : Fin 3 => v.val) h)⟩
  steps h := h
  atoms _ _ := Iff.rfl
  closed w hw v edge := by
    change w.val = 0 at hw
    change w.val + 1 = v.val at edge
    refine ⟨1, ?_, ?_⟩
    · change w.val + 1 = 1
      omega
    · apply Fin.ext
      change 1 = v.val
      omega

private theorem prefix_not_atom (w : Fin 2) : ¬partialChain.model.Forces ⟨w⟩ p := by
  change ¬2 ≤ w.val
  omega

private theorem root_to_future : (chain 3).Reach 0 2 :=
  Spine.LTS.Reach.tail (Spine.LTS.Reach.single (show (chain 3).step 0 () 1 from rfl))
    (show (chain 3).step 1 () 2 from rfl)

theorem closed_root_disagrees_on_negation :
    partialChain.closed 0 ∧ partialChain.minimal.Forces 0 p.neg ∧ ¬extended.Forces 0 p.neg := by
  refine ⟨rfl, ?_, ?_⟩
  · intro ⟨v⟩ _ atom
    exact prefix_not_atom v atom
  · intro negation
    exact negation ⟨(2 : Fin 3)⟩ root_to_future (show 2 ≤ (2 : Fin 3).val from le_rfl)

theorem root_cone_is_open : ¬partialChain.ClosedCone 0 := by
  intro closed
  have impossible := closed 1
    (Spine.LTS.Reach.single (show partialChain.system.step 0 () 1 from rfl))
  exact Nat.one_ne_zero impossible

theorem premature_closure_rejects_extension :
    ¬(∀ w : Fin 2, ∀ v : Fin 3, (chain 3).step (Fin.castLE (by decide) w) () v →
      ∃ k : Fin 2, (chain 2).step w () k ∧ Fin.castLE (by decide) k = v) := by
  intro closed
  obtain ⟨k, _, equal⟩ := closed 1 2 rfl
  have impossible := congrArg (fun v : Fin 3 => v.val) equal
  change k.val = 2 at impossible
  omega

theorem no_negation_certificate : ¬Evidence partialChain 0 p .negationForced :=
  fun evidence => closed_root_disagrees_on_negation.2.2 (evidence.sound extended)

theorem no_nonforcing_negation_certificate : ¬Evidence partialChain 0 p.neg .notForced :=
  fun evidence => evidence.sound partialChain.minimal closed_root_disagrees_on_negation.2.1

theorem positive_nonforcing : Evidence partialChain 0 p .notForced :=
  .positive_not_forced (.atom ()) (prefix_not_atom 0)

theorem identity_without_closure : Evidence partialChain 0 (.imp p p) .forced :=
  .deduction (Derives.identity ∅ p) (fun _ h => False.elim h)

theorem nested_implication_failure : Evidence partialChain 0 (.imp (.imp p p) p) .notForced :=
  .implication_failure (Relation.ReflTransGen.refl) identity_without_closure positive_nonforcing

def delayed : Exploration (Fin 3) Unit where
  system := chain 3
  model := chainModel 3 2
  closed _ := False

theorem neither_without_closure (C : Completion delayed) :
    ¬C.Forces 0 p ∧ ¬C.Forces 0 p.neg := by
  apply Evidence.neither (P := delayed) (w := 0) (φ := p) ?_ ?_ C
  · exact .positive_not_forced (.atom ()) (show ¬2 ≤ (0 : Fin 3).val by decide)
  · exact .implication_failure root_to_future
      (.positive_forced (.atom ()) (show 2 ≤ (2 : Fin 3).val from le_rfl))
      (.positive_not_forced .bot id)

def cycle : Exploration Bool Unit where
  system := ⟨fun w _ v => v = !w⟩
  model := ⟨fun _ => ⊥⟩
  closed _ := True

theorem cycle_forcing_agrees (C : Completion cycle) (w : Bool) (φ : Formula Unit) :
    C.Forces w φ ↔ cycle.model.Forces ⟨w⟩ φ :=
  C.forces_iff_of_closed_cone (fun _ _ => trivial) φ

theorem cycle_identities_preserved (C : Completion cycle) : C.embed false ≠ C.embed true :=
  fun h => Bool.false_ne_true (C.embed.injective h)

end MinervaOrder.Intuitionistic.CompletionExamples

/-- info: 'MinervaOrder.Intuitionistic.CompletionExamples.closed_root_disagrees_on_negation' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.CompletionExamples.closed_root_disagrees_on_negation

/-- info: 'MinervaOrder.Intuitionistic.CompletionExamples.root_cone_is_open' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.CompletionExamples.root_cone_is_open

/-- info: 'MinervaOrder.Intuitionistic.CompletionExamples.premature_closure_rejects_extension' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.CompletionExamples.premature_closure_rejects_extension

/-- info: 'MinervaOrder.Intuitionistic.CompletionExamples.no_negation_certificate' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.CompletionExamples.no_negation_certificate

/-- info: 'MinervaOrder.Intuitionistic.CompletionExamples.no_nonforcing_negation_certificate' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.CompletionExamples.no_nonforcing_negation_certificate

/-- info: 'MinervaOrder.Intuitionistic.CompletionExamples.positive_nonforcing' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.CompletionExamples.positive_nonforcing

/-- info: 'MinervaOrder.Intuitionistic.CompletionExamples.identity_without_closure' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.CompletionExamples.identity_without_closure

/-- info: 'MinervaOrder.Intuitionistic.CompletionExamples.nested_implication_failure' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.CompletionExamples.nested_implication_failure

/-- info: 'MinervaOrder.Intuitionistic.CompletionExamples.neither_without_closure' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.CompletionExamples.neither_without_closure

/-- info: 'MinervaOrder.Intuitionistic.CompletionExamples.cycle_forcing_agrees' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.CompletionExamples.cycle_forcing_agrees

/-- info: 'MinervaOrder.Intuitionistic.CompletionExamples.cycle_identities_preserved' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.CompletionExamples.cycle_identities_preserved
