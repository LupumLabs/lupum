import MinervaOrder.CommunicationHistory
import MinervaOrder.HistoryFibers
import MinervaOrder.CommunicationBaseline
import MinervaOrder.CommunicationOrder
import Mathlib.Data.List.Permutation

/-!
# Two independently activated communication blocks

The selected matching is fixed. Serial executions have equal exact ledgers;
the displayed interleaving offers and loses competing Pairs.
-/

namespace MinervaOrder.CommunicationHistory.FiberExamples

inductive Boundary
  | a | x | b | y
  deriving DecidableEq, Fintype

open Boundary

def blocks : Configuration Bool Bool Boundary Unit where
  outputSubject _ := ()
  inputSubject _ := ()
  outputBirth o := some (if o then b else a)
  inputBirth i := some (if i then b else a)
  selected
    | x => some (false, false)
    | y => some (true, true)
    | _ => none
  prerequisites _ := ∅
  complementary := by decide
  output_once := by decide
  input_once := by decide

def leftWord : List Boundary := [a, x, b, y]
def rightWord : List Boundary := [b, y, a, x]
def interleaved : List Boundary := [a, b, x, y]

def serialLedger : Ledger blocks :=
  {.offer (.pair false false) (some a),
   .offer (.site (.inl false)) (some a), .offer (.site (.inr false)) (some a),
   .offer (.pair true true) (some b),
   .offer (.site (.inl true)) (some b), .offer (.site (.inr true)) (some b)}

def serialResult : Finset Boundary × Ledger blocks := (Finset.univ, serialLedger)

theorem serial_replays :
    blocks.replay leftWord blocks.initial = some serialResult ∧
    blocks.replay rightWord blocks.initial = some serialResult := by
  constructor <;> decide

theorem interleaved_replay :
    blocks.replay interleaved blocks.initial = some (Finset.univ,
      serialLedger ∪ {.offer (.pair false true) (some b),
        .offer (.pair true false) (some b), .lost (.pair false true) x,
        .lost (.pair true false) x}) := by decide

theorem intermediate_frontiers :
    blocks.available {a} = {.pair false false, .site (.inl false), .site (.inr false)} ∧
    blocks.available {a, x} = ∅ ∧
    blocks.available {a, b} = Finset.univ ∧
    blocks.available {a, b, x} =
      {.pair true true, .site (.inl true), .site (.inr true)} := by decide

def Complete (word : List Boundary) : Prop :=
  word.Perm leftWord ∧ (blocks.replay word blocks.initial).isSome

instance (word : List Boundary) : Decidable (Complete word) :=
  inferInstanceAs (Decidable (_ ∧ _))

theorem complete_iff (word : List Boundary) : Complete word ↔
    word ∈ [leftWord, [a, b, x, y], [a, b, y, x],
      [b, a, x, y], [b, a, y, x], rightWord] := by
  have table : (leftWord.permutations'.filter fun w =>
      (blocks.replay w blocks.initial).isSome).toFinset =
      {leftWord, [a, b, x, y], [a, b, y, x], [b, a, x, y], [b, a, y, x], rightWord} := by
    decide
  have hmem := congrArg (word ∈ ·) table
  simpa [Complete, List.mem_permutations', List.mem_filter] using Iff.of_eq hmem

theorem serial_fiber_iff (word : List Boundary) (legal : Complete word) :
    blocks.replay word blocks.initial = some serialResult ↔
      word = leftWord ∨ word = rightWord := by
  have hw := (complete_iff word).mp legal
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem no_poset_fiber :
    ¬∃ r : Boundary → Boundary → Prop, ∀ word, Complete word →
      (blocks.replay word blocks.initial = some serialResult ↔
        HistoryFibers.Respects r word) := by
  apply HistoryFibers.no_order_fiber Complete (fun w => blocks.replay w blocks.initial)
    (some serialResult) leftWord rightWord interleaved
  · decide
  · decide
  · decide
  · exact serial_replays.1
  · exact serial_replays.2
  · decide
  · decide

private theorem left_swap_cases (word : List Boundary)
    (swap : FiberConnectivity.AdjSwap leftWord word) :
    word = [x, a, b, y] ∨ word = interleaved ∨ word = [a, x, y, b] := by
  obtain ⟨pre, c, d, post, hp, hw⟩ := swap
  cases pre with
  | nil =>
    simp only [leftWord, List.nil_append, List.cons.injEq] at hp
    obtain ⟨rfl, rfl, rfl⟩ := hp
    exact Or.inl hw
  | cons e pre =>
    cases pre with
    | nil =>
      simp only [leftWord, List.cons_append, List.nil_append, List.cons.injEq] at hp
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hp
      exact Or.inr (Or.inl hw)
    | cons f pre =>
      cases pre with
      | nil =>
        simp only [leftWord, List.cons_append, List.nil_append, List.cons.injEq] at hp
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hp
        exact Or.inr (Or.inr hw)
      | cons g pre =>
        have length := congrArg List.length hp
        simp only [leftWord, List.length_cons, List.length_nil, List.length_append] at length
        omega

def EqualSwap (word other : List Boundary) : Prop :=
  FiberConnectivity.AdjSwap word other ∧
    blocks.replay word blocks.initial = blocks.replay other blocks.initial ∧
    (blocks.replay word blocks.initial).isSome

theorem equal_swap_symm {word other : List Boundary} (h : EqualSwap word other) :
    EqualSwap other word := by
  obtain ⟨⟨pre, c, d, post, hw, ho⟩, heq, hex⟩ := h
  exact ⟨⟨pre, d, c, post, ho, hw⟩, heq.symm, heq ▸ hex⟩

theorem no_serial_neighbor (word : List Boundary) : ¬EqualSwap leftWord word := by
  rintro ⟨swap, equal, _⟩
  rcases left_swap_cases word swap with rfl | rfl | rfl
  all_goals revert equal; decide

theorem equal_ledgers_disconnected :
    blocks.replay leftWord blocks.initial = blocks.replay rightWord blocks.initial ∧
    ¬Relation.ReflTransGen EqualSwap leftWord rightWord := by
  refine ⟨serial_replays.1.trans serial_replays.2.symm, ?_⟩
  intro path
  have isolated : ∀ word, Relation.ReflTransGen EqualSwap leftWord word → word = leftWord := by
    intro word h
    induction h with
    | refl => rfl
    | tail _ step ih => exact False.elim (no_serial_neighbor _ (ih ▸ step))
  exact (by decide : rightWord ≠ leftWord) (isolated rightWord path)

end MinervaOrder.CommunicationHistory.FiberExamples

namespace MinervaOrder.CommunicationHistory.FirstArrivalExamples

def assembly : Configuration Bool Unit (Fin 3) Unit where
  outputSubject _ := ()
  inputSubject _ := ()
  outputBirth o := some (if o then 1 else 0)
  inputBirth _ := none
  selected _ := none
  prerequisites _ := ∅
  complementary := by decide
  output_once := by decide
  input_once := by decide

def ledger : Ledger assembly :=
  {.offer (.pair false ()) (some 0), .offer (.site (.inl false)) (some 0),
   .offer (.pair true ()) (some 1), .offer (.site (.inl true)) (some 1),
   .offer (.site (.inr ())) (some 0)}

theorem positive_merge :
    assembly.replay [0, 1, 2] assembly.initial = some (Finset.univ, ledger) ∧
    assembly.replay [0, 2, 1] assembly.initial = some (Finset.univ, ledger) ∧
    assembly.replay [2, 0, 1] assembly.initial = some (Finset.univ, ledger) := by decide

theorem full_ledger_first_fiber (word : List (Fin 3)) (hw : word.Perm [0, 1, 2]) :
    assembly.replay word assembly.initial = some (Finset.univ, ledger) ↔
      HistoryFibers.first word {0, 1} = some 0 := by
  have checked : ∀ w ∈ ([0, 1, 2] : List (Fin 3)).permutations',
      assembly.replay w assembly.initial = some (Finset.univ, ledger) ↔
        HistoryFibers.first w {0, 1} = some 0 := by decide
  exact checked word (List.mem_permutations'.mpr hw)

end MinervaOrder.CommunicationHistory.FirstArrivalExamples

namespace MinervaOrder.CommunicationHistory.DrainingExamples

def assembly : Configuration Bool Bool Bool Unit where
  outputSubject _ := ()
  inputSubject _ := ()
  outputBirth _ := none
  inputBirth _ := none
  selected b := some (b, b)
  prerequisites _ := ∅
  complementary := by decide
  output_once := by decide
  input_once := by decide

theorem loss_attribution :
    assembly.replay [false, true] assembly.initial = some (Finset.univ,
      assembly.initialLedger ∪ {.lost (.pair false true) false, .lost (.pair true false) false}) ∧
    assembly.replay [true, false] assembly.initial = some (Finset.univ,
      assembly.initialLedger ∪ {.lost (.pair false true) true, .lost (.pair true false) true}) := by
  decide

theorem unconsumed_sites_survive :
    assembly.available {false} =
      {.pair true true, .site (.inl true), .site (.inr true)} := by decide

theorem different_ledgers :
    assembly.replay [false, true] assembly.initial ≠
      assembly.replay [true, false] assembly.initial := by decide

end MinervaOrder.CommunicationHistory.DrainingExamples

/-- info: 'MinervaOrder.CommunicationHistory.FiberExamples.serial_replays' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.FiberExamples.serial_replays

/-- info: 'MinervaOrder.CommunicationHistory.FiberExamples.interleaved_replay' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.FiberExamples.interleaved_replay

/-- info: 'MinervaOrder.CommunicationHistory.FiberExamples.intermediate_frontiers' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.FiberExamples.intermediate_frontiers

/-- info: 'MinervaOrder.CommunicationHistory.FiberExamples.complete_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.FiberExamples.complete_iff

/-- info: 'MinervaOrder.CommunicationHistory.FiberExamples.serial_fiber_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.FiberExamples.serial_fiber_iff

/-- info: 'MinervaOrder.CommunicationHistory.FiberExamples.no_poset_fiber' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.FiberExamples.no_poset_fiber

/-- info: 'MinervaOrder.CommunicationHistory.FiberExamples.equal_swap_symm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.FiberExamples.equal_swap_symm

/-- info: 'MinervaOrder.CommunicationHistory.FiberExamples.no_serial_neighbor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.FiberExamples.no_serial_neighbor

/-- info: 'MinervaOrder.CommunicationHistory.FiberExamples.equal_ledgers_disconnected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.FiberExamples.equal_ledgers_disconnected

/-- info: 'MinervaOrder.CommunicationHistory.FirstArrivalExamples.positive_merge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.FirstArrivalExamples.positive_merge

/-- info: 'MinervaOrder.CommunicationHistory.FirstArrivalExamples.full_ledger_first_fiber' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.FirstArrivalExamples.full_ledger_first_fiber

/-- info: 'MinervaOrder.CommunicationHistory.DrainingExamples.loss_attribution' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.DrainingExamples.loss_attribution

/-- info: 'MinervaOrder.CommunicationHistory.DrainingExamples.unconsumed_sites_survive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.DrainingExamples.unconsumed_sites_survive

/-- info: 'MinervaOrder.CommunicationHistory.DrainingExamples.different_ledgers' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.DrainingExamples.different_ledgers

namespace MinervaOrder.CommunicationHistory.BaselineCertificateExamples

private def families : Unit → Finset (Fin 3) := fun _ => {0, 1}

theorem checked_positive_merge :
    (Baseline.check families (fun _ => 0) [0, 1, 2]).isSome ∧
    (Baseline.check families (fun _ => 0) [0, 2, 1]).isSome ∧
    (Baseline.check families (fun _ => 0) [2, 0, 1]).isSome := by decide

theorem rejected_representatives :
    Baseline.check families (fun _ => 1) [0, 1, 2] = none ∧
    Baseline.check families (fun _ => 2) [0, 1, 2] = none ∧
    Baseline.check families (fun _ => 0) [0, 1, 1, 2] = none ∧
    Baseline.check families (fun _ => 0) [0, 1] = none := by decide

theorem rejected_forged_ledgers :
    Baseline.checkLedger families ∅ (fun _ => 0) [0, 1, 2] = none ∧
    Baseline.checkLedger families
      (insert (.lost (.site (.inr ())) 1) (Baseline.record families [0, 1, 2]))
      (fun _ => 0) [0, 1, 2] = none ∧
    Baseline.checkLedger families
      ((Baseline.record families [0, 1, 2]).erase (.offer (.site (.inr ())) (some 0)))
      (fun _ => 0) [0, 1, 2] = none := by decide

end MinervaOrder.CommunicationHistory.BaselineCertificateExamples

namespace MinervaOrder.CommunicationHistory.PhysicalOrderExamples

open FiberExamples FiberExamples.Boundary

private def orderedBlocks : Configuration Bool Bool Boundary Unit :=
  { blocks with prerequisites e := if e = b then {x} else ∅ }

theorem explicit_prerequisite_orders_birth :
    (orderedBlocks.replay leftWord orderedBlocks.initial).isSome ∧
    orderedBlocks.replay rightWord orderedBlocks.initial = none ∧
    orderedBlocks.replay interleaved orderedBlocks.initial = none := by decide

private def selfDependent : Configuration Bool Bool Boundary Unit :=
  { blocks with prerequisites e := if e = a then {a} else ∅ }

theorem self_dependency_rejects :
    HistoryFibers.Respects (fun p q => p ∈ selfDependent.predecessors q) leftWord ∧
    ¬∃ word : List Boundary, (∀ e, e ∈ word) ∧
      (selfDependent.replay word selfDependent.initial).isSome := by
  refine ⟨?_, ?_⟩
  · unfold HistoryFibers.Respects
    decide
  · rw [selfDependent.complete_run_exists_iff]
    intro acyclic
    exact acyclic a (.single (by decide))

private def cyclic : Configuration Bool Bool Boundary Unit :=
  { blocks with prerequisites
      | a => {y}
      | b => {x}
      | _ => ∅ }

theorem cyclic_dependencies_reject :
    ¬∃ word : List Boundary, (∀ e, e ∈ word) ∧
      (cyclic.replay word cyclic.initial).isSome := by
  rw [cyclic.complete_run_exists_iff]
  intro acyclic
  have ax : cyclic.PhysicalBefore a x := .single (by decide)
  have xb : cyclic.PhysicalBefore x b := .single (by decide)
  have by_ : cyclic.PhysicalBefore b y := .single (by decide)
  have ya : cyclic.PhysicalBefore y a := .single (by decide)
  exact acyclic a (ax.trans (xb.trans (by_.trans ya)))

private def lateBirth : Configuration Bool Bool Boundary Unit :=
  { blocks with outputBirth o := some (if o then b else x) }

theorem consuming_birth_rejects :
    ¬∃ word : List Boundary, (∀ e, e ∈ word) ∧
      (lateBirth.replay word lateBirth.initial).isSome := by
  rw [lateBirth.complete_run_exists_iff]
  intro acyclic
  exact acyclic x (.single (by decide))

end MinervaOrder.CommunicationHistory.PhysicalOrderExamples

/-- info: 'MinervaOrder.CommunicationHistory.BaselineCertificateExamples.checked_positive_merge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.BaselineCertificateExamples.checked_positive_merge

/-- info: 'MinervaOrder.CommunicationHistory.BaselineCertificateExamples.rejected_representatives' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.BaselineCertificateExamples.rejected_representatives

/-- info: 'MinervaOrder.CommunicationHistory.BaselineCertificateExamples.rejected_forged_ledgers' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.BaselineCertificateExamples.rejected_forged_ledgers

/-- info: 'MinervaOrder.CommunicationHistory.PhysicalOrderExamples.explicit_prerequisite_orders_birth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.PhysicalOrderExamples.explicit_prerequisite_orders_birth

/-- info: 'MinervaOrder.CommunicationHistory.PhysicalOrderExamples.self_dependency_rejects' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.PhysicalOrderExamples.self_dependency_rejects

/-- info: 'MinervaOrder.CommunicationHistory.PhysicalOrderExamples.cyclic_dependencies_reject' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.PhysicalOrderExamples.cyclic_dependencies_reject

/-- info: 'MinervaOrder.CommunicationHistory.PhysicalOrderExamples.consuming_birth_rejects' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.PhysicalOrderExamples.consuming_birth_rejects
