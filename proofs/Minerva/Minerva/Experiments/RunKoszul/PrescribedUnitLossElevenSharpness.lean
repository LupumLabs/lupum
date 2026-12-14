import Minerva.Experiments.RunKoszul.PrescribedUnitLossExamples
import Mathlib.Tactic.FinCases

/-!
# Sharpness at exactly eleven contextual names

Prepending seven locked zero-weight names to the four-generator marker
history preserves the body declarations. A cut containing the hidden
body name must contain the locked prefix. The four contextual body units
remain freely selectable among those cuts, and the same raised append
remains blocked.
-/

namespace Minerva.Experiments.RunKoszul.PrescribedUnitLossElevenSharpness

open EndingCells EndingCells.LiveHiding EndingCells.PrefixReachability
open scoped BigOperators

abbrev State := PrescribedUnitLossExamples.State
abbrev BodyEvent := PrescribedUnitLossExamples.Event
abbrev Event := Sum (Fin 7) BodyEvent

def weight : Event → State
  | .inl _ => 0
  | .inr event => MinimalLossExamples.weight event

private def declaration (state : State) : Event → Event → Prop
  | .inr left, .inr right => PrescribedUnitLossExamples.automaton.declared state left right
  | _, _ => False

/-- Every pair involving a locked name has a false declaration at every state. -/
def automaton : Automaton State Event where
  step state name := some (state + weight name)
  declared := declaration
  symmetric := by
    intro state left right licensed
    cases left <;> cases right <;> first
    | exact False.elim licensed
    | exact PrescribedUnitLossExamples.automaton.symmetric licensed
  irreflexive := by
    intro state event licensed
    cases event with
    | inl _ => exact licensed
    | inr event => exact PrescribedUnitLossExamples.automaton.irreflexive state event licensed
  square := by
    intro state left right _
    refine ⟨state + weight left + weight right, rfl, ?_⟩
    change some (state + weight right + weight left) = some (state + weight left + weight right)
    rw [add_right_comm state (weight right) (weight left)]

instance declarationDecision (state : State) :
    (left right : Event) → Decidable (automaton.declared state left right)
  | .inr left, .inr right => PrescribedUnitLossExamples.declarationDecision state left right
  | .inl _, _ => isFalse id
  | .inr _, .inl _ => isFalse id

theorem translation : ActsByTranslations automaton weight := fun _ _ => rfl

/-- Admission holds at every residue, including instances involving any locked name. -/
theorem inverse_at (state : State) : InverseCubeAt automaton state := by
  intro left middle right upper
  cases left with
  | inl _ => exact False.elim upper.1
  | inr left =>
    cases right with
    | inl _ => exact False.elim upper.1
    | inr right =>
      cases middle with
      | inl _ =>
        obtain ⟨_, _, impossible⟩ := upper.2.1
        exact False.elim impossible
      | inr middle => exact PrescribedUnitLossExamples.inverse_at state left middle right upper

theorem inverse : InverseCube automaton 2 := fun run => inverse_at run.target

abbrev hidden : Event := Sum.inr PrescribedUnitLossExamples.hidden
abbrev pairUnit : Event := Sum.inr PrescribedUnitLossExamples.pairUnit
abbrev marker : Event := Sum.inr MinimalLossExamples.marker

theorem hidden_weight : weight hidden = 1 := PrescribedUnitLossExamples.hidden_weight

theorem prescribed_mask : ∀ state : State, automaton.declared state pairUnit marker ↔ state ≠ 1 :=
  PrescribedUnitLossExamples.prescribed_mask

private def runOf (word : List Event) : Run automaton 2 :=
  ⟨word, 2 + (word.map weight).sum, execute_of_translations translation 2 word⟩

private def lockedWord : List Event := (List.finRange 7).map Sum.inl

private def visibleWord : List Event :=
  lockedWord ++ [Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3, pairUnit]

private def residualSeed : Run automaton 2 := runOf (visibleWord ++ [marker])
private def seed : Run automaton 2 := runOf (residualSeed.word ++ [hidden])

def residual : RunClass automaton 2 := RunClass.ofRun residualSeed
def total : RunClass automaton 2 := RunClass.ofRun seed

theorem terminal : Snoc residual hidden total := Snoc.of_word residualSeed seed rfl
theorem distinct : Distinct total := distinct_of_word (run := seed) (by decide)
theorem history_length : total.length = 14 := by decide

def locked : Finset Event := lockedWord.toFinset
def units : Finset Event := PrescribedUnitLossExamples.reference.map Function.Embedding.inr
def reference : Finset Event := locked ∪ units

theorem reference_card : reference.card = 11 := by decide
theorem units_card : units.card = 4 := by decide

private theorem locked_disjoint_units : Disjoint locked units := by decide

private theorem hidden_not_locked : hidden ∉ locked := by decide

private theorem flip_preserves_locked_prefix {left right : Run automaton 2}
    (flip : Flip automaton 2 left right) (frozen : lockedWord <+: left.word) :
    lockedWord <+: right.word := by
  cases flip with
  | swap head a b tail license leftWord rightWord =>
    have before : head.word <+: left.word := ⟨a :: b :: tail, leftWord.symm⟩
    have after : head.word <+: right.word := ⟨b :: a :: tail, rightWord.symm⟩
    have enough : lockedWord.length ≤ head.word.length := by
      by_contra! short
      have throughA : head.word ++ [a] <+: left.word :=
        ⟨b :: tail, by simp [leftWord, List.append_assoc]⟩
      have throughLength : (head.word ++ [a]).length ≤ lockedWord.length := by
        simpa only [List.length_append, List.length_singleton] using Nat.succ_le_of_lt short
      have inLocked := List.prefix_of_prefix_length_le throughA frozen throughLength
      have member : a ∈ lockedWord := inLocked.sublist.subset (by simp)
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp member
      exact license
    exact (List.prefix_of_prefix_length_le frozen before enough).trans after

private theorem locked_prefix_of_representative {run : Run automaton 2}
    (represents : RunClass.ofRun run = total) : lockedWord <+: run.word := by
  have path : Flips automaton 2 seed run := RunClass.eq_iff_flips.mp represents.symm
  clear represents
  have base : lockedWord <+: seed.word := ⟨[Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3,
    pairUnit, marker, hidden], rfl⟩
  induction path with
  | refl => exact base
  | tail _ step ih => exact flip_preserves_locked_prefix step ih

/-- The hidden face makes all locked names compulsory in any feasible
enclosure, including enclosures outside the chosen reference. -/
theorem locked_subset_of_feasible {J : Finset Event}
    (feasible : FeasibleContext total residual hidden J pairUnit marker) : locked ⊆ J := by
  obtain ⟨_, context⟩ := feasible
  have cut : IsCut total (insert hidden J) :=
    context.raisedNames ▸ context.raisedPrefix.isCut distinct
  obtain ⟨run, initial, suffix, represents, _, names, split⟩ := cut
  have frozen := locked_prefix_of_representative represents
  have initialPrefix : initial <+: run.word := ⟨suffix, split.symm⟩
  have hiddenIn : hidden ∈ initial :=
    List.mem_toFinset.mp (names.symm ▸ Finset.mem_insert_self hidden J)
  have enough : lockedWord.length ≤ initial.length := by
    by_contra! short
    have hiddenFrozen := (List.prefix_of_prefix_length_le initialPrefix frozen short.le).sublist.subset
      hiddenIn
    exact hidden_not_locked (List.mem_toFinset.mpr hiddenFrozen)
  have present := (List.prefix_of_prefix_length_le frozen initialPrefix enough).sublist.subset
  intro x hx
  have inFace : x ∈ insert hidden J :=
    names ▸ List.mem_toFinset.mpr (present (List.mem_toFinset.mp hx))
  exact (Finset.mem_insert.mp inFace).resolve_left (fun equal => hidden_not_locked (equal ▸ hx))

private theorem residual_cut {K : Finset Event} (trace : List Nat)
    (checked : checkTrace residualSeed (distinctPrefixTest K) trace = true) :
    IsCut residual K :=
  (hasTarget_distinctPrefix_iff residualSeed K).mp (checkTrace_sound checked)

private theorem concrete_cut {K : Finset Event} (trace : List Nat)
    (checked : checkTrace seed (distinctPrefixTest K) trace = true) :
    IsCut total K :=
  (hasTarget_distinctPrefix_iff seed K).mp (checkTrace_sound checked)

private theorem reference_square : ActualSquare residual reference pairUnit marker where
  distinct := by decide
  leftFresh := by decide
  rightFresh := by decide
  base := residual_cut [] (by decide)
  left := residual_cut [] (by decide)
  right := residual_cut [11] (by decide)
  top := residual_cut [] (by decide)

-- Swap within the body at the same positions as the marker control, after the seven locked names.
private def raisedTrace : List Nat := [11, 12, 11]

private theorem reference_raised : IsCut total (insert hidden reference) :=
  concrete_cut raisedTrace (by decide)

theorem reference_feasible : FeasibleContext total residual hidden reference pairUnit marker :=
  (PairFaceEnvelope.feasible_iff inverse distinct terminal reference_square Finset.Subset.rfl).mpr
    ⟨⟨Finset.Subset.rfl, reference_square.top⟩, reference_raised⟩

private theorem erase_unit_feasible {x : Event} (inside : x ∈ units) :
    FeasibleContext total residual hidden (reference.erase x) pairUnit marker := by
  have included := Finset.erase_subset x reference
  apply (PairFaceEnvelope.feasible_iff inverse distinct terminal reference_square included).mpr
  obtain ⟨unit, inBody, rfl⟩ := Finset.mem_map.mp inside
  fin_cases unit
  · exact ⟨⟨included, residual_cut [7, 8, 9, 10, 11] (by decide)⟩,
      concrete_cut (raisedTrace ++ [7, 8, 9, 10]) (by decide)⟩
  · exact ⟨⟨included, residual_cut [8, 9, 10, 11] (by decide)⟩,
      concrete_cut (raisedTrace ++ [8, 9, 10]) (by decide)⟩
  · exact ⟨⟨included, residual_cut [9, 10, 11] (by decide)⟩,
      concrete_cut (raisedTrace ++ [9, 10]) (by decide)⟩
  · exact ⟨⟨included, residual_cut [10, 11] (by decide)⟩,
      concrete_cut (raisedTrace ++ [10]) (by decide)⟩
  · exact ((by decide : (4 : BodyEvent) ∉ PrescribedUnitLossExamples.reference) inBody).elim
  · exact ((by decide : (5 : BodyEvent) ∉ PrescribedUnitLossExamples.reference) inBody).elim
  · exact ((by decide : (6 : BodyEvent) ∉ PrescribedUnitLossExamples.reference) inBody).elim

/-- Below the reference, the four body units are independently selectable
once the locked names are present. -/
theorem feasible_iff_of_subset {J : Finset Event} (sub : J ⊆ reference) :
    FeasibleContext total residual hidden J pairUnit marker ↔ locked ⊆ J := by
  refine ⟨locked_subset_of_feasible, ?_⟩
  intro padded
  have removable : reference \ J ⊆ contextExtremes total residual hidden reference pairUnit marker := by
    intro x hx
    obtain ⟨inside, absent⟩ := Finset.mem_sdiff.mp hx
    have unit := (Finset.mem_union.mp inside).resolve_left (fun frozen => absent (padded frozen))
    exact mem_contextExtremes.mpr ⟨inside, erase_unit_feasible unit⟩
  have remaining := reference_feasible.sdiff_extremes inverse distinct terminal removable
  rwa [Finset.sdiff_sdiff_eq_self sub] at remaining

private theorem zero_state_iff {J : Finset Event} (sub : J ⊆ reference)
    (feasible : FeasibleContext total residual hidden J pairUnit marker) :
    (2 : State) + (∑ x ∈ J, weight x) = 0 ↔ J = reference := by
  have padded := locked_subset_of_feasible feasible
  have split : J = locked ∪ (J ∩ units) := by
    apply Finset.Subset.antisymm _ (Finset.union_subset padded Finset.inter_subset_left)
    intro x hx
    rcases Finset.mem_union.mp (sub hx) with inLocked | inUnits
    · exact Finset.mem_union_left _ inLocked
    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hx, inUnits⟩)
  have state :
      (2 : State) + (∑ x ∈ J, weight x) = 2 + ((J ∩ units).card : State) := by
    calc
      _ = 2 + (∑ x ∈ locked ∪ (J ∩ units), weight x) :=
        congrArg (fun names => (2 : State) + (∑ x ∈ names, weight x)) split
      _ = _ := by
        have disjoint := locked_disjoint_units.mono_right (Finset.inter_subset_right : J ∩ units ⊆ units)
        have zero : ∀ x ∈ locked, weight x = 0 := by decide
        have one : ∀ x ∈ units, weight x = 1 := by decide
        rw [Finset.sum_union disjoint, Finset.sum_eq_zero zero, zero_add,
          Finset.sum_congr rfl (fun x hx => one x (Finset.mem_inter.mp hx).2)]
        simp [nsmul_eq_mul]
  have count := Finset.card_le_card (Finset.inter_subset_right : J ∩ units ⊆ units)
  rw [units_card] at count
  have residue : ∀ n : Fin 5, (2 : State) + (n.val : State) = 0 ↔ n.val = 4 := by decide
  rw [state, residue ⟨(J ∩ units).card, Nat.lt_succ_of_le count⟩]
  constructor
  · intro full
    change (J ∩ units).card = 4 at full
    have allUnits := Finset.eq_of_subset_of_card_le
      (Finset.inter_subset_right : J ∩ units ⊆ units) (by rw [units_card, full])
    calc
      J = locked ∪ (J ∩ units) := split
      _ = reference := by rw [allUnits]; rfl
  · rintro rfl
    change ((locked ∪ units) ∩ units).card = 4
    rw [Finset.inter_eq_right.mpr Finset.subset_union_right, units_card]

theorem reference_zero : (2 : State) + (∑ x ∈ reference, weight x) = 0 :=
  (zero_state_iff Finset.Subset.rfl reference_feasible).mpr rfl

theorem reference_minimal {J : Finset Event} (proper : J ⊂ reference)
    (feasible : FeasibleContext total residual hidden J pairUnit marker) :
    (2 : State) + (∑ x ∈ J, weight x) ≠ 0 :=
  fun zero => proper.ne ((zero_state_iff proper.subset feasible).mp zero)

/-- A global generator must specify every body unit. The locked prefix
belongs to every feasible enclosure already. -/
theorem closure_to_reference {X : Finset Event} :
    ContextClosure total residual hidden pairUnit marker X reference ↔
      X ⊆ reference ∧ units ⊆ X := by
  constructor
  · intro closure
    refine ⟨closure.contains, ?_⟩
    intro unit inUnits
    by_contra absent
    have within := Finset.subset_erase.mpr ⟨closure.contains, absent⟩
    have forces := closure.least (erase_unit_feasible inUnits) within
    exact Finset.notMem_erase unit reference (forces (Finset.mem_union_right _ inUnits))
  · rintro ⟨inside, includes⟩
    exact ⟨reference_feasible, inside, fun _ enclosure covers =>
      Finset.union_subset (locked_subset_of_feasible enclosure) (includes.trans covers)⟩

theorem units_generate : ContextClosure total residual hidden pairUnit marker units reference :=
  closure_to_reference.mpr ⟨Finset.subset_union_right, Finset.Subset.rfl⟩

theorem generator_card_lower {X : Finset Event}
    (closure : ContextClosure total residual hidden pairUnit marker X reference) : 4 ≤ X.card :=
  units_card ▸ Finset.card_le_card (closure_to_reference.mp closure).2

-- The raised target leaves the marker last, which requires its omitted swap with the hidden unit.
private theorem no_raised_unit : ¬ IsCut total (insert hidden (insert pairUnit reference)) := by
  intro cut
  have names : occurrences total = insert marker (insert hidden (insert pairUnit reference)) :=
    by decide
  have step : Append total marker (insert hidden (insert pairUnit reference)) (occurrences total) :=
    ⟨cut, (Prefix.refl total).isCut distinct, by decide, names⟩
  obtain ⟨before, after, _, afterPrefix, _, afterNames, append⟩ := step.snoc inverse distinct
  have same := Prefix.eq_of_occurrences inverse distinct afterPrefix (Prefix.refl total) afterNames
  have markerTerminal : Snoc before marker total := same ▸ append
  let base := runOf visibleWord
  have split : seed.word = base.word ++ marker :: [hidden] := rfl
  have blocked : terminalSweep automaton marker base.target [hidden] = none := by decide
  have markerFresh : marker ∉ [hidden] := by
    simpa only [List.mem_singleton] using (by decide : marker ≠ hidden)
  exact (terminalSweep_eq_none_iff inverse split).mp blocked
    ((occurrenceEndable_iff_ending split).mpr ⟨markerFresh, before, markerTerminal⟩)

/-- The residual append preserves the name of the event and would retain
the hidden occurrence on the raised side. -/
theorem pair_unit_obstruction : EdgeObstruction total residual hidden reference pairUnit :=
  ⟨by decide, ⟨reference_square.base, reference_square.left, reference_square.leftFresh, rfl⟩,
    reference_raised, no_raised_unit⟩

/-- One admitted history has a minimal feasible zero of exactly eleven
names and least generator size four, together with a named blocked append. -/
theorem exact_eleven_rank_four :
    InverseCube automaton 2 ∧ Distinct total ∧ Snoc residual hidden total ∧
      weight hidden = 1 ∧ (∀ state, automaton.declared state pairUnit marker ↔ state ≠ 1) ∧
      reference.card = 11 ∧ FeasibleContext total residual hidden reference pairUnit marker ∧
      (2 : State) + (∑ x ∈ reference, weight x) = 0 ∧
      (∀ ⦃J⦄, J ⊂ reference → FeasibleContext total residual hidden J pairUnit marker →
        (2 : State) + (∑ x ∈ J, weight x) ≠ 0) ∧
      (∃ X, X.card = 4 ∧ ContextClosure total residual hidden pairUnit marker X reference) ∧
      (∀ ⦃X⦄, ContextClosure total residual hidden pairUnit marker X reference → 4 ≤ X.card) ∧
      EdgeObstruction total residual hidden reference pairUnit :=
  ⟨inverse, distinct, terminal, hidden_weight, prescribed_mask, reference_card, reference_feasible,
    reference_zero, fun _ => reference_minimal, ⟨units, units_card, units_generate⟩,
    fun _ => generator_card_lower, pair_unit_obstruction⟩

example : ¬ ContextClosure total residual hidden pairUnit marker ∅ reference :=
  fun closure => (by decide : ¬ 4 ≤ (∅ : Finset Event).card) (generator_card_lower closure)

example : ¬ ContextClosure total residual hidden pairUnit marker {Sum.inr 0} reference :=
  fun closure => (by decide : ¬ 4 ≤ ({Sum.inr 0} : Finset Event).card) (generator_card_lower closure)

example : ¬ ContextClosure total residual hidden pairUnit marker
    {Sum.inr 0, Sum.inr 1, Sum.inr 2} reference :=
  fun closure => (by decide : ¬ 4 ≤ ({Sum.inr 0, Sum.inr 1, Sum.inr 2} : Finset Event).card)
    (generator_card_lower closure)

-- The four-name generator has state zero as a subset, while its hidden face requires the locked prefix.
example : (2 : State) + (∑ x ∈ units, weight x) = 0 ∧
    ¬ FeasibleContext total residual hidden units pairUnit marker :=
  ⟨by decide, fun feasible => (by decide : ¬ locked ⊆ units) (locked_subset_of_feasible feasible)⟩

end Minerva.Experiments.RunKoszul.PrescribedUnitLossElevenSharpness

/--
info: 'Minerva.Experiments.RunKoszul.PrescribedUnitLossElevenSharpness.inverse_at' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.PrescribedUnitLossElevenSharpness.inverse_at

/--
info: 'Minerva.Experiments.RunKoszul.PrescribedUnitLossElevenSharpness.exact_eleven_rank_four' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.PrescribedUnitLossElevenSharpness.exact_eleven_rank_four
