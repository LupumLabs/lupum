import Minerva.Transition.InfiniteRecording
import Mathlib.Data.Nat.Find

set_option autoImplicit false

/-!
Constructive T2 for one supplied recording and one fixed fragment selector.
Transition productivity bounds search over computed finite selected lengths.
Every output label and reached state is copied from a selected raw edge list.
The output uses the existing `LTS.InfiniteRun` and its supplied `Recording`.
No observation productivity, fairness, maximality, or native divergence is asserted.
-/

namespace Minerva.Transition

open MinervaOrder.Spine

universe u v w x q l

namespace InfiniteLifting

open InfiniteRecording

variable {C : Type u} {A : Type v} {D : Type w} {B : Type x} {M : Type q}
  {concrete : LTS C A} {initial : C} {run : concrete.InfiniteRun initial}

variable (recording : Recording run) (selector : FragmentSelector C A D B M)
  (initialAbstract : D) (initialMemory : M)

/-- Selected transition counts are unbounded; invisible transitions still count. -/
def Productive : Prop :=
  ∀ k, ∃ n, k ≤ (recording.selected selector initialAbstract initialMemory n).edges.length

variable (productive : Productive recording selector initialAbstract initialMemory)

/-- Decidable length search computes the first selected prefix reaching the requested width. -/
def leastAdequate (k : Nat) : Nat := Nat.find (productive k)

theorem leastAdequate_spec (k : Nat) :
    k ≤ (recording.selected selector initialAbstract initialMemory
      (leastAdequate recording selector initialAbstract initialMemory productive k)).edges.length :=
  Nat.find_spec (productive k)

theorem leastAdequate_minimal (k n : Nat)
    (earlier : n < leastAdequate recording selector initialAbstract initialMemory productive k) :
    ¬ k ≤ (recording.selected selector initialAbstract initialMemory n).edges.length :=
  Nat.find_min (productive k) earlier

theorem selected_edges_take_of_le (n m : Nat) (order : n ≤ m) :
    (recording.selected selector initialAbstract initialMemory m).edges.take
      (recording.selected selector initialAbstract initialMemory n).edges.length =
    (recording.selected selector initialAbstract initialMemory n).edges := by
  obtain ⟨delta, rfl⟩ := Nat.exists_eq_add_of_le order
  exact recording.selected_edges_take_add selector initialAbstract initialMemory n delta

theorem selected_edges_length_mono (n m : Nat) (order : n ≤ m) :
    (recording.selected selector initialAbstract initialMemory n).edges.length ≤
      (recording.selected selector initialAbstract initialMemory m).edges.length := by
  calc
    _ = ((recording.selected selector initialAbstract initialMemory m).edges.take
        (recording.selected selector initialAbstract initialMemory n).edges.length).length :=
      (congrArg List.length
        (selected_edges_take_of_le recording selector initialAbstract initialMemory n m order)).symm
    _ ≤ _ := List.length_take_le' _ _

theorem selected_getElem_eq_of_le (n m : Nat) (order : n ≤ m) (k : Nat)
    (bound : k < (recording.selected selector initialAbstract initialMemory n).edges.length) :
    (recording.selected selector initialAbstract initialMemory n).edges[k] =
      (recording.selected selector initialAbstract initialMemory m).edges[k]'(Nat.lt_of_lt_of_le bound
        (selected_edges_length_mono recording selector initialAbstract initialMemory n m order)) := by
  have after := Nat.lt_of_lt_of_le bound
    (selected_edges_length_mono recording selector initialAbstract initialMemory n m order)
  have same := congrArg (fun edges : RecordedEdges D B => edges[k]?)
    (selected_edges_take_of_le recording selector initialAbstract initialMemory n m order)
  rw [List.getElem?_take_of_lt bound, List.getElem?_eq_getElem after,
    List.getElem?_eq_getElem bound] at same
  exact (Option.some.inj same).symm

/-- The k-th output edge is data from the least selected prefix containing it. -/
def edge (k : Nat) : B × D :=
  (recording.selected selector initialAbstract initialMemory
    (leastAdequate recording selector initialAbstract initialMemory productive (k + 1))).edges[k]'
      (Nat.lt_of_lt_of_le (Nat.lt_succ_self k)
        (leastAdequate_spec recording selector initialAbstract initialMemory productive (k + 1)))

/-- Any selected prefix containing this index supplies exactly the same edge data. -/
theorem edge_eq_selected (n k : Nat)
    (bound : k < (recording.selected selector initialAbstract initialMemory n).edges.length) :
    edge recording selector initialAbstract initialMemory productive k =
      (recording.selected selector initialAbstract initialMemory n).edges[k] := by
  have chosenBound := Nat.lt_of_lt_of_le (Nat.lt_succ_self k)
    (leastAdequate_spec recording selector initialAbstract initialMemory productive (k + 1))
  unfold edge
  rcases Nat.le_total
      (leastAdequate recording selector initialAbstract initialMemory productive (k + 1)) n with
    before | after
  · exact selected_getElem_eq_of_le recording selector initialAbstract initialMemory _ n before k chosenBound
  · exact (selected_getElem_eq_of_le recording selector initialAbstract initialMemory n _ after k bound).symm

/-- State zero is the supplied start; later states are copied reached states. -/
def state : Nat → D
  | 0 => initialAbstract
  | k + 1 => (edge recording selector initialAbstract initialMemory productive k).2

theorem state_eq_finish_take (n k : Nat)
    (bound : k ≤ (recording.selected selector initialAbstract initialMemory n).edges.length) :
    state recording selector initialAbstract initialMemory productive k =
      RecordedEdges.finish initialAbstract
        ((recording.selected selector initialAbstract initialMemory n).edges.take k) := by
  cases k with
  | zero => rfl
  | succ k =>
      change (edge recording selector initialAbstract initialMemory productive k).2 = _
      rw [edge_eq_selected recording selector initialAbstract initialMemory productive n k (by omega)]
      exact (RecordedEdges.finish_take_succ initialAbstract _ k (by omega)).symm

variable {O : Type l} {abstract : LTS D B} {related : C → D → M → Prop}
  {observeConcrete : A → List O} {observeAbstract : B → List O}
  (lawful : selector.Lawful concrete abstract related observeConcrete observeAbstract)
  (reached : related initial initialAbstract initialMemory)

include lawful reached in
/-- T1 validity certifies the stored k-th edge; no label is extracted from `Move` or `Path`. -/
theorem step (k : Nat) :
    abstract.step (state recording selector initialAbstract initialMemory productive k)
      (edge recording selector initialAbstract initialMemory productive k).1
      (state recording selector initialAbstract initialMemory productive (k + 1)) := by
  let n := leastAdequate recording selector initialAbstract initialMemory productive (k + 1)
  have enough : k + 1 ≤ (recording.selected selector initialAbstract initialMemory n).edges.length :=
    leastAdequate_spec recording selector initialAbstract initialMemory productive (k + 1)
  have legal := (recording.selected_lawful lawful reached n).1
  rw [state_eq_finish_take recording selector initialAbstract initialMemory productive n k (by omega)]
  change abstract.step _ (edge recording selector initialAbstract initialMemory productive k).1
    (edge recording selector initialAbstract initialMemory productive k).2
  rw [edge_eq_selected recording selector initialAbstract initialMemory productive n k (by omega)]
  exact RecordedEdges.step_getElem initialAbstract _ legal k (by omega)

/-- A productive selected trajectory is an instance of the existing canonical infinite-run carrier. -/
def lift : abstract.InfiniteRun initialAbstract where
  state := state recording selector initialAbstract initialMemory productive
  start := rfl
  next k := ⟨(edge recording selector initialAbstract initialMemory productive k).1,
    step recording selector initialAbstract initialMemory productive lawful reached k⟩

/-- The lifted run retains the same explicitly computed labels and specific legal edges. -/
def outputRecording : Recording
    (lift recording selector initialAbstract initialMemory productive lawful reached) where
  label k := (edge recording selector initialAbstract initialMemory productive k).1
  step k := step recording selector initialAbstract initialMemory productive lawful reached k

theorem output_edges_take (n k : Nat)
    (bound : k ≤ (recording.selected selector initialAbstract initialMemory n).edges.length) :
    (outputRecording recording selector initialAbstract initialMemory productive lawful reached).edges k =
      (recording.selected selector initialAbstract initialMemory n).edges.take k := by
  induction k with
  | zero => rw [Recording.edges_zero]; rfl
  | succ k ih =>
      rw [Recording.edges_succ, ih (by omega)]
      change _ ++ [((edge recording selector initialAbstract initialMemory productive k).1,
        (edge recording selector initialAbstract initialMemory productive k).2)] = _
      rw [edge_eq_selected recording selector initialAbstract initialMemory productive n k (by omega)]
      exact (List.take_succ_eq_append_getElem (by omega)).symm

/-- T2 exact data identity for every original selected prefix, including empty fragments. -/
theorem prefix_exact (n : Nat) :
    RecordedEdges.ofExecution
      ((outputRecording recording selector initialAbstract initialMemory productive lawful reached).prefix
        (recording.selected selector initialAbstract initialMemory n).edges.length) =
      (recording.selected selector initialAbstract initialMemory n).edges := by
  change (outputRecording recording selector initialAbstract initialMemory productive lawful reached).edges _ = _
  rw [output_edges_take recording selector initialAbstract initialMemory productive lawful reached n _ (Nat.le_refl _),
    List.take_length]

theorem prefix_endpoint (n : Nat) :
    (lift recording selector initialAbstract initialMemory productive lawful reached).state
      (recording.selected selector initialAbstract initialMemory n).edges.length =
      RecordedEdges.finish initialAbstract
        (recording.selected selector initialAbstract initialMemory n).edges := by
  change state recording selector initialAbstract initialMemory productive _ = _
  rw [state_eq_finish_take recording selector initialAbstract initialMemory productive n _ (Nat.le_refl _),
    List.take_length]

/-- The lifted prefix retains the reached relation, reply memory, and complete flattened observations. -/
theorem prefix_correspondence (n : Nat) :
    let reply := recording.selected selector initialAbstract initialMemory n
    related (run.state n)
      ((lift recording selector initialAbstract initialMemory productive lawful reached).state reply.edges.length)
      reply.memory ∧
    (recording.prefix n).word.flatMap observeConcrete =
      ((outputRecording recording selector initialAbstract initialMemory productive lawful reached).prefix
        reply.edges.length).word.flatMap observeAbstract := by
  dsimp only
  have t1 := recording.selected_lawful lawful reached n
  refine ⟨?_, ?_⟩
  · rw [prefix_endpoint recording selector initialAbstract initialMemory productive lawful reached n]
    exact t1.2.1
  · have words := congrArg RecordedEdges.word
      (prefix_exact recording selector initialAbstract initialMemory productive lawful reached n)
    rw [RecordedEdges.ofExecution_word] at words
    exact t1.2.2.trans (congrArg (fun labels : List B => labels.flatMap observeAbstract) words).symm

end InfiniteLifting
end Minerva.Transition

/-- info: 'Minerva.Transition.InfiniteLifting.Productive' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.InfiniteLifting.Productive

/-- info: 'Minerva.Transition.InfiniteLifting.leastAdequate' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.InfiniteLifting.leastAdequate

/-- info: 'Minerva.Transition.InfiniteLifting.leastAdequate_spec' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.InfiniteLifting.leastAdequate_spec

/-- info: 'Minerva.Transition.InfiniteLifting.leastAdequate_minimal' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.InfiniteLifting.leastAdequate_minimal

/-- info: 'Minerva.Transition.InfiniteLifting.selected_edges_take_of_le' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.InfiniteLifting.selected_edges_take_of_le

/-- info: 'Minerva.Transition.InfiniteLifting.selected_edges_length_mono' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.InfiniteLifting.selected_edges_length_mono

/-- info: 'Minerva.Transition.InfiniteLifting.selected_getElem_eq_of_le' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.InfiniteLifting.selected_getElem_eq_of_le

/-- info: 'Minerva.Transition.InfiniteLifting.edge' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.InfiniteLifting.edge

/-- info: 'Minerva.Transition.InfiniteLifting.edge_eq_selected' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.InfiniteLifting.edge_eq_selected

/-- info: 'Minerva.Transition.InfiniteLifting.state' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.InfiniteLifting.state

/-- info: 'Minerva.Transition.InfiniteLifting.state_eq_finish_take' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.InfiniteLifting.state_eq_finish_take

/-- info: 'Minerva.Transition.InfiniteLifting.step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.InfiniteLifting.step

/-- info: 'Minerva.Transition.InfiniteLifting.lift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.InfiniteLifting.lift

/-- info: 'Minerva.Transition.InfiniteLifting.outputRecording' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.InfiniteLifting.outputRecording

/-- info: 'Minerva.Transition.InfiniteLifting.output_edges_take' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.InfiniteLifting.output_edges_take

/-- info: 'Minerva.Transition.InfiniteLifting.prefix_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.InfiniteLifting.prefix_exact

/-- info: 'Minerva.Transition.InfiniteLifting.prefix_endpoint' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.InfiniteLifting.prefix_endpoint

/-- info: 'Minerva.Transition.InfiniteLifting.prefix_correspondence' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.InfiniteLifting.prefix_correspondence
