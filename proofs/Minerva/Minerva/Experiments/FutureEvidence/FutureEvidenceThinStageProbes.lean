import Minerva.Experiments.FutureEvidence.FutureEvidenceThinStage
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Fixed-signature probes for Stage thinness

At one world with a carrier of size `n + 1`, all Boolean patterns occur as rows of the
same union skeleton. Each query shifts its coordinate to zero, applies a map that tests
for zero, and takes the union with a false return.

A reusable summary that supports the thinness decision for these contexts has at least
`2^(n + 1)` states. The two maps are shared across all tests. Their explicit tables have
`2(n + 1)` entries, with a single identity action per diagram. This is a word-count
comparison for indexed codes. Binary index encodings can require more bits. Each test
uses at most `n` shift nodes in addition to the observer, return, and union. The
state bound concerns a single reusable summary, independent of which test is selected.
Any data the decision can read through summary references counts toward its state.
-/

namespace Minerva.Experiments.FutureEvidence.ThinStageProbes

open CategoryTheory
open MinervaOrder.FutureEvidence
open DiscardChart ThinMonad ThinStage

abbrev world : PUnit.{1} := PUnit.unit

abbrev inputDiagram (n : Nat) : PUnit.{1} ⥤ Type where
  obj _ := Fin (n + 1)
  map _ := 𝟙 _

abbrev outputDiagram : PUnit.{1} ⥤ Type where
  obj _ := Bool
  map _ := 𝟙 _

abbrev Pattern (n : Nat) := Fin (n + 1) → Bool

abbrev InputTerm (n : Nat) := Term (inputDiagram n) world

abbrev OutputTerm := Term outputDiagram world

/-- The first shared table rotates the input carrier by one. -/
def shiftMap (n : Nat) : inputDiagram n ⟶ inputDiagram n where
  app _ := ↾fun i : Fin (n + 1) => finRotate (n + 1) i
  naturality _ _ _ := rfl

/-- The second shared table observes whether an input is zero. -/
def zeroObserver (n : Nat) : inputDiagram n ⟶ outputDiagram where
  app _ := ↾fun i : Fin (n + 1) => decide (i = 0)
  naturality _ _ _ := rfl

/-- Each slot is filled with a return or zero, without altering the union skeleton. -/
private def fillSlots {n : Nat} (bits : Pattern n) : List (Fin (n + 1)) → InputTerm n
  | [] => .zero
  | i :: rest => .union (if bits i then .ret i else .zero) (fillSlots bits rest)

/-- The union skeleton has a slot for every input code in carrier order. -/
def realize {n : Nat} (bits : Pattern n) : InputTerm n :=
  fillSlots bits (List.finRange (n + 1))

private theorem fillSlots_wf {n : Nat} (bits : Pattern n) (slots : List (Fin (n + 1))) :
    WF (fillSlots bits slots) := by
  induction slots with
  | nil => trivial
  | cons i rest ih =>
    change WF (if bits i then (Term.ret i : InputTerm n) else Term.zero) ∧ _
    exact ⟨by cases bits i <;> trivial, ih⟩

theorem realize_wf {n : Nat} (bits : Pattern n) : WF (realize bits) :=
  fillSlots_wf bits _

private theorem mem_fillSlots_iff {n : Nat} (bits : Pattern n) (slots : List (Fin (n + 1)))
    {d : PUnit.{1}} (f : world ⟶ d) (a : Fin (n + 1)) :
    a ∈ (denote (fillSlots bits slots)).app f ↔ bits a = true ∧ a ∈ slots := by
  induction slots with
  | nil =>
    change a ∈ (Behavior.empty : Behavior (inputDiagram n) world).app f ↔ _
    simp [Behavior.empty]
  | cons i rest ih =>
    have slot :
        a ∈ (denote (if bits i then (Term.ret i : InputTerm n) else Term.zero)).app f ↔
          bits a = true ∧ a = i := by
      by_cases h : bits i = true
      · rw [if_pos h]
        change a ∈ (Behavior.pure (B := inputDiagram n) i).app f ↔ _
        rw [Behavior.pure_app_mem]
        change a = i ↔ _
        constructor
        · rintro rfl
          exact ⟨h, rfl⟩
        · exact And.right
      · rw [if_neg h]
        change a ∈ (Behavior.empty : Behavior (inputDiagram n) world).app f ↔ _
        simp only [Behavior.empty, Finset.notMem_empty, false_iff]
        rintro ⟨equal, rfl⟩
        exact h equal
    change a ∈ ((denote _).union (denote (fillSlots bits rest))).app f ↔ _
    rw [CurrentGenerated.mem_union_iff, slot, ih, List.mem_cons, and_or_left]

theorem mem_realize_iff {n : Nat} (bits : Pattern n) {d : PUnit.{1}} (f : world ⟶ d)
    (i : Fin (n + 1)) :
    i ∈ (denote (realize bits)).app f ↔ bits i = true := by
  rw [realize, mem_fillSlots_iff]
  simp

/-- All layers use the very same shift table. -/
def shifted {n : Nat} : Nat → InputTerm n → InputTerm n
  | 0, e => e
  | k + 1, e => .map (shiftMap n) (shifted k e)

private theorem shifted_wf {n : Nat} (k : Nat) {e : InputTerm n} (wf : WF e) :
    WF (shifted k e) := by
  induction k with
  | zero => exact wf
  | succ _ ih => exact ih

open Function in
private theorem mem_shifted_iff {n : Nat} (k : Nat) (e : InputTerm n) {d : PUnit.{1}}
    (f : world ⟶ d) (a : Fin (n + 1)) :
    a ∈ (denote (shifted k e)).app f ↔
      ∃ x ∈ (denote e).app f, (finRotate (n + 1) : Fin (n + 1) → Fin (n + 1))^[k] x = a := by
  induction k generalizing a with
  | zero => simp [shifted]
  | succ k ih =>
    change a ∈ ((denote (shifted k e)).map (shiftMap n)).app f ↔ _
    rw [CurrentGenerated.mem_map_iff]
    constructor
    · rintro ⟨y, hy, same⟩
      obtain ⟨x, hx, rfl⟩ := (ih y).mp hy
      change finRotate (n + 1) _ = a at same
      exact ⟨x, hx, by simpa only [Function.iterate_succ_apply'] using same⟩
    · rintro ⟨x, hx, same⟩
      refine ⟨_, (ih _).mpr ⟨x, hx, rfl⟩, ?_⟩
      change finRotate (n + 1) _ = a
      simpa only [Function.iterate_succ_apply'] using same

/-- The observation without an added false value. -/
def observe {n : Nat} (i : Fin (n + 1)) (e : InputTerm n) : OutputTerm :=
  .map (zeroObserver n) (shifted (-i).val e)

/-- The query context probes the presence of one code by a Boolean conflict. -/
def probe {n : Nat} (i : Fin (n + 1)) (e : InputTerm n) : OutputTerm :=
  .union (.ret false) (observe i e)

theorem probe_wf {n : Nat} (i : Fin (n + 1)) {e : InputTerm n} (wf : WF e) :
    WF (probe i e) :=
  ⟨trivial, shifted_wf _ wf⟩

theorem true_mem_observe_iff {n : Nat} (i : Fin (n + 1)) (e : InputTerm n)
    {d : PUnit.{1}} (f : world ⟶ d) :
    true ∈ (denote (observe i e)).app f ↔ i ∈ (denote e).app f := by
  change true ∈ ((denote (shifted (-i).val e)).map (zeroObserver n)).app f ↔ _
  rw [CurrentGenerated.mem_map_iff]
  constructor
  · rintro ⟨a, ha, test⟩
    have ha0 : a = (0 : Fin (n + 1)) := of_decide_eq_true test
    subst a
    obtain ⟨x, hx, same⟩ := (mem_shifted_iff _ e f _).mp ha
    rw [← finCycle_eq_finRotate_iterate, finCycle_apply] at same
    have xi : x = i := add_right_cancel (same.trans (add_neg_cancel i).symm)
    exact xi ▸ hx
  · intro hi
    refine ⟨0, (mem_shifted_iff _ e f _).mpr ⟨i, hi, ?_⟩, rfl⟩
    rw [← finCycle_eq_finRotate_iterate, finCycle_apply, add_neg_cancel]

theorem false_mem_probe {n : Nat} (i : Fin (n + 1)) (e : InputTerm n)
    {d : PUnit.{1}} (f : world ⟶ d) :
    false ∈ (denote (probe i e)).app f :=
  (CurrentGenerated.mem_union_iff _ _ _ _).mpr
    (Or.inl ((Behavior.pure_app_mem _ _ _).mpr rfl))

theorem true_mem_probe_iff {n : Nat} (i : Fin (n + 1)) (e : InputTerm n)
    {d : PUnit.{1}} (f : world ⟶ d) :
    true ∈ (denote (probe i e)).app f ↔ i ∈ (denote e).app f := by
  change true ∈ ((Behavior.pure false).union (denote (observe i e))).app f ↔ _
  rw [CurrentGenerated.mem_union_iff, Behavior.pure_app_mem, true_mem_observe_iff]
  simp

/-- Thinness of the probe is exactly absence of the chosen code. -/
theorem probe_thin_iff {n : Nat} (i : Fin (n + 1)) (e : InputTerm n) :
    Thin (denote (probe i e)) ↔ i ∉ (denote e).app (𝟙 world) := by
  constructor
  · intro thin hit
    exact Bool.false_ne_true
      (thin_unique thin (false_mem_probe i e _) ((true_mem_probe_iff i e _).mpr hit))
  · intro absent d f
    cases d
    have same : f = 𝟙 world := Subsingleton.elim _ _
    subst f
    apply Finset.card_le_one.mpr
    have onlyFalse : ∀ b : Bool, b ∈ (denote (probe i e)).app (𝟙 world) → b = false := by
      intro b member
      cases b with
      | false => rfl
      | true => exact (absent ((true_mem_probe_iff i e _).mp member)).elim
    intro a ha b hb
    exact (onlyFalse a ha).trans (onlyFalse b hb).symm

theorem probe_realize_thin_iff {n : Nat} (i : Fin (n + 1)) (bits : Pattern n) :
    Thin (denote (probe i (realize bits))) ↔ bits i = false := by
  rw [probe_thin_iff, mem_realize_iff]
  exact Iff.of_eq (Bool.not_eq_true _)

/-- The whole test family distinguishes exactly the Stage denotations at this input type. -/
theorem same_probes_iff_same_denotation {n : Nat} (e e' : InputTerm n) :
    (∀ i : Fin (n + 1), Thin (denote (probe i e)) ↔ Thin (denote (probe i e'))) ↔
      denote e = denote e' := by
  constructor
  · intro tested
    apply Behavior.ext_mem
    intro d f i
    cases d
    have same : f = 𝟙 world := Subsingleton.elim _ _
    subst f
    exact not_iff_not.mp ((probe_thin_iff i e).symm.trans
      ((tested i).trans (probe_thin_iff i e')))
  · intro same i
    rw [probe_thin_iff, probe_thin_iff, same]

universe v

/-- On the fixed family, the decision may use the selected test and the reusable summary. -/
def ExactProbeSummary {n : Nat} {State : Type v} (summarize : InputTerm n → State)
    (decideProbe : Fin (n + 1) → State → Bool) : Prop :=
  ∀ (i : Fin (n + 1)) (bits : Pattern n),
    decideProbe i (summarize (realize bits)) = true ↔ Thin (denote (probe i (realize bits)))

theorem summary_injective {n : Nat} {State : Type v} {summarize : InputTerm n → State}
    {decideProbe : Fin (n + 1) → State → Bool}
    (exactness : ExactProbeSummary summarize decideProbe) :
    Function.Injective (fun bits : Pattern n => summarize (realize bits)) := by
  intro x y same
  change summarize (realize x) = summarize (realize y) at same
  funext i
  have tested : x i = false ↔ y i = false := by
    rw [← probe_realize_thin_iff, ← probe_realize_thin_iff,
      ← exactness i x, ← exactness i y, same]
  cases hx : x i <;> cases hy : y i <;> simp_all

/-- The number of summary states is at least the number of independent bit patterns. -/
theorem summary_states {n : Nat} {State : Type v} [Fintype State]
    {summarize : InputTerm n → State} {decideProbe : Fin (n + 1) → State → Bool}
    (exactness : ExactProbeSummary summarize decideProbe) :
    2 ^ (n + 1) ≤ Fintype.card State := by
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective _ (summary_injective exactness)

/-- A fixed-width Boolean encoding of a reusable summary needs at least one bit per slot. -/
theorem summary_bits {n k : Nat} {summarize : InputTerm n → (Fin k → Bool)}
    {decideProbe : Fin (n + 1) → (Fin k → Bool) → Bool}
    (exactness : ExactProbeSummary summarize decideProbe) :
    n + 1 ≤ k :=
  (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : Nat))).mp
    (by simpa [Fintype.card_fun] using summary_states exactness)

/-- Exact row membership gives a fixed-width summary attaining the state bound. -/
noncomputable def membershipPattern {n : Nat} (e : InputTerm n) : Pattern n :=
  fun i => decide (i ∈ (denote e).app (𝟙 world))

theorem membershipPattern_exact {n : Nat} :
    ExactProbeSummary (@membershipPattern n) (fun i bits => !(bits i)) := by
  intro i bits
  rw [probe_thin_iff]
  simp [membershipPattern]

/-- The bit pattern with exactly the selected slot filled. -/
def singletonPattern {n : Nat} (i : Fin (n + 1)) : Pattern n :=
  fun j => decide (j = i)

private theorem denote_realize_singleton {n : Nat} (i : Fin (n + 1)) :
    denote (realize (singletonPattern i)) = Behavior.pure i := by
  apply Behavior.ext_mem
  intro d f j
  rw [mem_realize_iff, Behavior.pure_app_mem]
  change decide (j = i) = true ↔ j = i
  exact decide_eq_true_iff

private theorem denote_unshifted_singleton {n : Nat} (i : Fin (n + 1)) (nonzero : i ≠ 0) :
    denote (Term.map (zeroObserver n) (realize (singletonPattern i))) =
      Behavior.pure false := by
  change (denote (realize (singletonPattern i))).map (zeroObserver n) = _
  rw [denote_realize_singleton, Behavior.map_pure]
  change Behavior.pure (B := outputDiagram) (c := world) (decide (i = 0)) = _
  simp [nonzero]

open Function in
private theorem denote_shifted_singleton {n : Nat} (i : Fin (n + 1)) (k : Nat) :
    denote (shifted k (realize (singletonPattern i))) =
      Behavior.pure ((finRotate (n + 1) : Fin (n + 1) → Fin (n + 1))^[k] i) := by
  induction k with
  | zero => exact denote_realize_singleton i
  | succ k ih =>
    change (denote (shifted k (realize (singletonPattern i)))).map (shiftMap n) = _
    rw [ih, Behavior.map_pure, Function.iterate_succ_apply']
    rfl

/-- Without the baseline false return, a hit on a singleton still yields a singleton. -/
theorem observe_without_baseline {n : Nat} (i : Fin (n + 1)) :
    denote (observe i (realize (singletonPattern i))) = Behavior.pure true := by
  change (denote (shifted (-i).val (realize (singletonPattern i)))).map (zeroObserver n) = _
  rw [denote_shifted_singleton, Behavior.map_pure, ← finCycle_eq_finRotate_iterate,
    finCycle_apply, add_neg_cancel]
  rfl

/-- The baseline turns the selected singleton's positive observation into a conflict. -/
theorem baseline_false_separates_singleton {n : Nat} (i : Fin (n + 1)) :
    Thin (denote (observe i (realize (singletonPattern i)))) ∧
      ¬ Thin (denote (probe i (realize (singletonPattern i)))) := by
  constructor
  · rw [observe_without_baseline]
    exact thin_pure _
  · rw [probe_realize_thin_iff]
    simp [singletonPattern]

/-- Equal cardinality, equal root thinness, and equal complete unshifted observations
can all hold for two inputs that the same probe distinguishes. -/
theorem coarse_summary_counterexample :
    let e := realize (singletonPattern (1 : Fin 3))
    let e' := realize (singletonPattern (2 : Fin 3))
    ((denote e).app (𝟙 world)).card = ((denote e').app (𝟙 world)).card ∧
    Thin (denote e) ∧ Thin (denote e') ∧
    denote (Term.map (zeroObserver 2) e) = denote (Term.map (zeroObserver 2) e') ∧
    ¬ Thin (denote (probe 1 e)) ∧ Thin (denote (probe 1 e')) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [denote_realize_singleton, denote_realize_singleton]
    simp [Behavior.pure_current]
  · rw [denote_realize_singleton]
    exact thin_pure _
  · rw [denote_realize_singleton]
    exact thin_pure _
  · rw [denote_unshifted_singleton _ (by decide), denote_unshifted_singleton _ (by decide)]
  · rw [probe_realize_thin_iff]
    decide
  · rw [probe_realize_thin_iff]
    decide

end Minerva.Experiments.FutureEvidence.ThinStageProbes

/-- info: 'Minerva.Experiments.FutureEvidence.ThinStageProbes.mem_realize_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinStageProbes.mem_realize_iff

/-- info: 'Minerva.Experiments.FutureEvidence.ThinStageProbes.probe_realize_thin_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinStageProbes.probe_realize_thin_iff

/-- info: 'Minerva.Experiments.FutureEvidence.ThinStageProbes.same_probes_iff_same_denotation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinStageProbes.same_probes_iff_same_denotation

/-- info: 'Minerva.Experiments.FutureEvidence.ThinStageProbes.summary_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinStageProbes.summary_injective

/-- info: 'Minerva.Experiments.FutureEvidence.ThinStageProbes.summary_states' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinStageProbes.summary_states

/-- info: 'Minerva.Experiments.FutureEvidence.ThinStageProbes.summary_bits' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinStageProbes.summary_bits

/-- info: 'Minerva.Experiments.FutureEvidence.ThinStageProbes.membershipPattern_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinStageProbes.membershipPattern_exact

/-- info: 'Minerva.Experiments.FutureEvidence.ThinStageProbes.observe_without_baseline' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinStageProbes.observe_without_baseline

/-- info: 'Minerva.Experiments.FutureEvidence.ThinStageProbes.baseline_false_separates_singleton' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinStageProbes.baseline_false_separates_singleton

/-- info: 'Minerva.Experiments.FutureEvidence.ThinStageProbes.coarse_summary_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinStageProbes.coarse_summary_counterexample
