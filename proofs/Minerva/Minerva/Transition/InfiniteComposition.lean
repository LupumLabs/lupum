import Minerva.Transition.InfiniteLifting

set_option autoImplicit false

/-! Infinite composition uses the exact first lifted recording and its threaded
memory. Numeric modulus composition is data; its certificates are separate. -/

namespace Minerva.Transition.InfiniteComposition

open MinervaOrder.Spine InfiniteRecording

universe u v w x y z q r l

/-- Compose supplied numeric bounds without inspecting any proof or execution. -/
def composeModulus (first second : Nat → Nat) (k : Nat) : Nat := first (second k)

variable {C : Type u} {A : Type v} {D : Type w} {B : Type x} {E : Type y} {G : Type z}
  {M : Type q} {N : Type r} {O : Type l}
  {concrete : LTS C A} {initial : C} {run : concrete.InfiniteRun initial}
  (recording : Recording run) (first : FragmentSelector C A D B M)
  (second : FragmentSelector D B E G N) (initialMiddle : D) (initialFirst : M)
  (firstProductive : InfiniteLifting.Productive recording first initialMiddle initialFirst)
  {middle : LTS D B} {relatedFirst : C → D → M → Prop}
  {observeConcrete : A → List O} {observeMiddle : B → List O}
  (lawfulFirst : first.Lawful concrete middle relatedFirst observeConcrete observeMiddle)
  (reachedFirst : relatedFirst initial initialMiddle initialFirst)
  (initialFinal : E) (initialSecond : N)

/-- The entire composite reply is the second fold over this exact lifted prefix. -/
theorem selected_compose (n : Nat) :
    recording.selected (first.compose second) initialFinal
      (CompositionMemory.mk initialMiddle initialFirst initialSecond : CompositionMemory D M N) n =
      let head := recording.selected first initialMiddle initialFirst n
      let tail := (InfiniteLifting.outputRecording recording first initialMiddle initialFirst
        firstProductive lawfulFirst reachedFirst).selected second initialFinal initialSecond
          head.edges.length
      ⟨tail.edges, ⟨RecordedEdges.finish initialMiddle head.edges, head.memory, tail.memory⟩⟩ := by
  change (first.compose second).run (recording.prefix n) initialFinal
    (CompositionMemory.mk initialMiddle initialFirst initialSecond : CompositionMemory D M N) = _
  rw [FragmentSelector.run_compose]
  have exactPrefix := InfiniteLifting.prefix_exact recording first initialMiddle initialFirst
    firstProductive lawfulFirst reachedFirst n
  dsimp only [Recording.selected, FragmentSelector.run] at exactPrefix
  dsimp only [Recording.selected, FragmentSelector.run]
  rw [exactPrefix]

/-- Full selected edge counts compose on the same intermediate recording. -/
theorem length_compose (n : Nat) :
    (recording.selected (first.compose second) initialFinal
      (CompositionMemory.mk initialMiddle initialFirst initialSecond : CompositionMemory D M N)
        n).edges.length =
      ((InfiniteLifting.outputRecording recording first initialMiddle initialFirst firstProductive
        lawfulFirst reachedFirst).selected second initialFinal initialSecond
        (recording.selected first initialMiddle initialFirst n).edges.length).edges.length := by
  rw [selected_compose recording first second initialMiddle initialFirst firstProductive
    lawfulFirst reachedFirst initialFinal initialSecond n]

/-- Two supplied bounds certify their raw numeric composition. -/
theorem modulus_enough (muFirst muSecond : Nat → Nat)
    (firstEnough : ∀ k, k ≤
      (recording.selected first initialMiddle initialFirst (muFirst k)).edges.length)
    (secondEnough : ∀ k, k ≤
      ((InfiniteLifting.outputRecording recording first initialMiddle initialFirst firstProductive
        lawfulFirst reachedFirst).selected second initialFinal initialSecond (muSecond k)).edges.length)
    (k : Nat) :
    k ≤ (recording.selected (first.compose second) initialFinal
      (CompositionMemory.mk initialMiddle initialFirst initialSecond : CompositionMemory D M N)
        (composeModulus muFirst muSecond k)).edges.length := by
  rw [length_compose recording first second initialMiddle initialFirst firstProductive
    lawfulFirst reachedFirst initialFinal initialSecond]
  exact (secondEnough k).trans
    (InfiniteLifting.selected_edges_length_mono
      (InfiniteLifting.outputRecording recording first initialMiddle initialFirst firstProductive
        lawfulFirst reachedFirst) second initialFinal initialSecond
      (muSecond k) (recording.selected first initialMiddle initialFirst
        (muFirst (muSecond k))).edges.length (firstEnough (muSecond k)))

/-- Productivity of the second matcher concerns the actual first output and initialization. -/
theorem productive
    (secondProductive : InfiniteLifting.Productive
      (InfiniteLifting.outputRecording recording first initialMiddle initialFirst firstProductive
        lawfulFirst reachedFirst) second initialFinal initialSecond) :
    InfiniteLifting.Productive recording (first.compose second) initialFinal
      (CompositionMemory.mk initialMiddle initialFirst initialSecond : CompositionMemory D M N) := by
  intro k
  obtain ⟨j, enoughSecond⟩ := secondProductive k
  obtain ⟨n, enoughFirst⟩ := firstProductive j
  refine ⟨n, ?_⟩
  rw [length_compose recording first second initialMiddle initialFirst firstProductive
    lawfulFirst reachedFirst initialFinal initialSecond]
  exact enoughSecond.trans
    (InfiniteLifting.selected_edges_length_mono
      (InfiniteLifting.outputRecording recording first initialMiddle initialFirst firstProductive
        lawfulFirst reachedFirst) second initialFinal initialSecond
      j _ enoughFirst)

variable
  (secondProductive : InfiniteLifting.Productive
    (InfiniteLifting.outputRecording recording first initialMiddle initialFirst firstProductive
      lawfulFirst reachedFirst) second initialFinal initialSecond)

include secondProductive

/-- Direct and successive lifting copy exactly the same label and reached-state pair. -/
theorem lifted_edge_eq (k : Nat) :
    InfiniteLifting.edge recording (first.compose second) initialFinal
      (CompositionMemory.mk initialMiddle initialFirst initialSecond : CompositionMemory D M N)
      (productive recording first second initialMiddle initialFirst firstProductive lawfulFirst
        reachedFirst initialFinal initialSecond secondProductive) k =
      InfiniteLifting.edge
        (InfiniteLifting.outputRecording recording first initialMiddle initialFirst firstProductive
          lawfulFirst reachedFirst) second initialFinal initialSecond secondProductive k := by
  obtain ⟨n, enough⟩ :=
    (productive recording first second initialMiddle initialFirst firstProductive lawfulFirst
      reachedFirst initialFinal initialSecond secondProductive) (k + 1)
  have bound : k <
      (recording.selected (first.compose second) initialFinal
        (CompositionMemory.mk initialMiddle initialFirst initialSecond : CompositionMemory D M N)
          n).edges.length := by omega
  have same := congrArg FragmentReply.edges
    (selected_compose recording first second initialMiddle initialFirst firstProductive lawfulFirst
      reachedFirst initialFinal initialSecond n)
  dsimp only at same
  have secondBound : k <
      ((InfiniteLifting.outputRecording recording first initialMiddle initialFirst firstProductive
        lawfulFirst reachedFirst).selected second initialFinal initialSecond
        (recording.selected first initialMiddle initialFirst n).edges.length).edges.length := by
    rw [← same]
    exact bound
  rw [InfiniteLifting.edge_eq_selected recording (first.compose second) initialFinal
    (CompositionMemory.mk initialMiddle initialFirst initialSecond : CompositionMemory D M N)
    (productive recording first second initialMiddle initialFirst firstProductive lawfulFirst
      reachedFirst initialFinal initialSecond secondProductive) n k bound,
    InfiniteLifting.edge_eq_selected
      (InfiniteLifting.outputRecording recording first initialMiddle initialFirst firstProductive
        lawfulFirst reachedFirst) second initialFinal initialSecond secondProductive
      (recording.selected first initialMiddle initialFirst n).edges.length k secondBound]
  have indexed := congrArg (fun edges : RecordedEdges E G => edges[k]?) same
  rw [List.getElem?_eq_getElem bound, List.getElem?_eq_getElem secondBound] at indexed
  exact Option.some.inj indexed

variable {abstract : LTS E G} {relatedSecond : D → E → N → Prop}
  {observeAbstract : G → List O}
  (lawfulSecond : second.Lawful middle abstract relatedSecond observeMiddle observeAbstract)
  (reachedSecond : relatedSecond initialMiddle initialFinal initialSecond)

include lawfulSecond reachedSecond

/-- Labels agree at every output position, independently of either index-search presentation. -/
theorem lifted_label_eq (k : Nat) :
    (InfiniteLifting.outputRecording recording (first.compose second) initialFinal
      (CompositionMemory.mk initialMiddle initialFirst initialSecond : CompositionMemory D M N)
      (productive recording first second initialMiddle initialFirst firstProductive lawfulFirst
        reachedFirst initialFinal initialSecond secondProductive)
      (lawfulFirst.compose lawfulSecond) (And.intro reachedFirst reachedSecond)).label k =
      (InfiniteLifting.outputRecording
        (InfiniteLifting.outputRecording recording first initialMiddle initialFirst firstProductive
          lawfulFirst reachedFirst) second initialFinal initialSecond secondProductive
        lawfulSecond reachedSecond).label k :=
  congrArg Prod.fst
    (lifted_edge_eq recording first second initialMiddle initialFirst firstProductive lawfulFirst
      reachedFirst initialFinal initialSecond secondProductive k)

/-- State zero and every subsequent reached state agree pointwise. -/
theorem lifted_state_eq (k : Nat) :
    (InfiniteLifting.lift recording (first.compose second) initialFinal
      (CompositionMemory.mk initialMiddle initialFirst initialSecond : CompositionMemory D M N)
      (productive recording first second initialMiddle initialFirst firstProductive lawfulFirst
        reachedFirst initialFinal initialSecond secondProductive)
      (lawfulFirst.compose lawfulSecond) ⟨reachedFirst, reachedSecond⟩).state k =
      (InfiniteLifting.lift
        (InfiniteLifting.outputRecording recording first initialMiddle initialFirst firstProductive
          lawfulFirst reachedFirst) second initialFinal initialSecond secondProductive
        lawfulSecond reachedSecond).state k := by
  cases k with
  | zero => rfl
  | succ k =>
      exact congrArg Prod.snd
        (lifted_edge_eq recording first second initialMiddle initialFirst firstProductive lawfulFirst
          reachedFirst initialFinal initialSecond secondProductive k)

/-- All finite raw output prefixes agree, including prefixes inside an expanded fragment. -/
theorem lifted_prefix_eq (k : Nat) :
    (InfiniteLifting.outputRecording recording (first.compose second) initialFinal
      (CompositionMemory.mk initialMiddle initialFirst initialSecond : CompositionMemory D M N)
      (productive recording first second initialMiddle initialFirst firstProductive lawfulFirst
        reachedFirst initialFinal initialSecond secondProductive)
      (lawfulFirst.compose lawfulSecond) (And.intro reachedFirst reachedSecond)).edges k =
      (InfiniteLifting.outputRecording
        (InfiniteLifting.outputRecording recording first initialMiddle initialFirst firstProductive
          lawfulFirst reachedFirst) second initialFinal initialSecond secondProductive
        lawfulSecond reachedSecond).edges k := by
  induction k with
  | zero => rw [Recording.edges_zero, Recording.edges_zero]
  | succ k ih =>
      rw [Recording.edges_succ, Recording.edges_succ, ih,
        lifted_label_eq recording first second initialMiddle initialFirst firstProductive lawfulFirst
          reachedFirst initialFinal initialSecond secondProductive lawfulSecond reachedSecond k,
        lifted_state_eq recording first second initialMiddle initialFirst firstProductive lawfulFirst
          reachedFirst initialFinal initialSecond secondProductive lawfulSecond reachedSecond (k + 1)]

end Minerva.Transition.InfiniteComposition

/-- info: 'Minerva.Transition.InfiniteComposition.composeModulus' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.InfiniteComposition.composeModulus

/-- info: 'Minerva.Transition.InfiniteComposition.selected_compose' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.InfiniteComposition.selected_compose

/-- info: 'Minerva.Transition.InfiniteComposition.length_compose' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.InfiniteComposition.length_compose

/-- info: 'Minerva.Transition.InfiniteComposition.modulus_enough' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.InfiniteComposition.modulus_enough

/-- info: 'Minerva.Transition.InfiniteComposition.productive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.InfiniteComposition.productive

/-- info: 'Minerva.Transition.InfiniteComposition.lifted_edge_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.InfiniteComposition.lifted_edge_eq

/-- info: 'Minerva.Transition.InfiniteComposition.lifted_label_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.InfiniteComposition.lifted_label_eq

/-- info: 'Minerva.Transition.InfiniteComposition.lifted_state_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.InfiniteComposition.lifted_state_eq

/-- info: 'Minerva.Transition.InfiniteComposition.lifted_prefix_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.InfiniteComposition.lifted_prefix_eq
