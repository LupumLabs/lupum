import Minerva.Transition.Composition
import MinervaOrder.SpineProgress

/-!
# Labelled recordings of one infinite state stream

`Recording` supplies labels and their specific legal edges for an existing
`LTS.InfiniteRun`; it neither chooses labels from `Move` nor stores another
state stream. A fixed fragment selector retains its earlier raw replies when
the recording grows. Its existing all-legal-edge `Lawful` contract proves T1
for every recorded finite prefix, with no additional admission predicate.

These are finite-prefix contracts. They do not flatten an infinite sequence of
fragments or assert productivity, fairness, maximality, or native divergence.
-/

namespace Minerva.Transition.InfiniteRecording

open MinervaOrder.Spine

universe u v w x q l

/-- Supplied labelled edges of the existing, canonical state stream. -/
structure Recording {C : Type u} {A : Type v} {concrete : LTS C A} {initial : C}
    (run : concrete.InfiniteRun initial) where
  label : Nat → A
  step : ∀ n, concrete.step (run.state n) (label n) (run.state (n + 1))

namespace Recording

variable {C : Type u} {A : Type v} {concrete : LTS C A} {initial : C}
  {run : concrete.InfiniteRun initial}

/-- One supplied edge, with both endpoints taken directly from `run.state`. -/
def edge (recording : Recording run) (n : Nat) :
    Execution concrete (run.state n) (run.state (n + 1)) :=
  .cons (recording.label n) (recording.step n) (.nil _)

/-- The first `n` labelled edges, retaining the given initial state. -/
def «prefix» (recording : Recording run) : (n : Nat) →
    Execution concrete initial (run.state n)
  | 0 => Eq.mp (congrArg (fun first => Execution concrete first (run.state 0)) run.start)
      (.nil (run.state 0))
  | n + 1 => (recording.prefix n).append (recording.edge n)

/-- A finite segment uses the same stream, starting at the supplied index. -/
def segment (recording : Recording run) (start : Nat) : (length : Nat) →
    Execution concrete (run.state start) (run.state (start + length))
  | 0 => .nil _
  | length + 1 => (recording.segment start length).append (recording.edge (start + length))

private theorem execution_append_nil {first last : C}
    (execution : Execution concrete first last) :
    execution.append (.nil last) = execution := by
  induction execution with
  | nil => rfl
  | cons event legal rest ih =>
      exact congrArg (Execution.cons event legal) ih

private theorem ofExecution_cast_first {first middle last : C} (equal : first = middle)
    (execution : Execution concrete first last) :
    RecordedEdges.ofExecution
        (Eq.mp (congrArg (fun state => Execution concrete state last) equal) execution) =
      RecordedEdges.ofExecution execution := by
  cases equal
  rfl

theorem edge_edges (recording : Recording run) (n : Nat) :
    RecordedEdges.ofExecution (recording.edge n) =
      [(recording.label n, run.state (n + 1))] := rfl

theorem prefix_succ (recording : Recording run) (n : Nat) :
    recording.prefix (n + 1) = (recording.prefix n).append (recording.edge n) := rfl

theorem prefix_add (recording : Recording run) (n length : Nat) :
    recording.prefix (n + length) =
      (recording.prefix n).append (recording.segment n length) := by
  induction length with
  | zero => exact (execution_append_nil (recording.prefix n)).symm
  | succ length ih =>
      change (recording.prefix (n + length)).append (recording.edge (n + length)) =
        (recording.prefix n).append
          ((recording.segment n length).append (recording.edge (n + length)))
      rw [ih, Execution.append_assoc]

/-- Raw edges preserve each supplied label and its exact reached state. -/
def edges (recording : Recording run) (n : Nat) : RecordedEdges C A :=
  RecordedEdges.ofExecution (recording.prefix n)

theorem edges_zero (recording : Recording run) : recording.edges 0 = [] := by
  unfold edges «prefix»
  exact ofExecution_cast_first run.start (.nil (run.state 0))

theorem edges_succ (recording : Recording run) (n : Nat) :
    recording.edges (n + 1) =
      recording.edges n ++ [(recording.label n, run.state (n + 1))] := by
  exact RecordedEdges.ofExecution_append (recording.prefix n) (recording.edge n)

theorem edges_add (recording : Recording run) (n length : Nat) :
    recording.edges (n + length) =
      recording.edges n ++ RecordedEdges.ofExecution (recording.segment n length) := by
  unfold edges
  rw [prefix_add, RecordedEdges.ofExecution_append]

theorem edges_finish (recording : Recording run) (n : Nat) :
    RecordedEdges.finish initial (recording.edges n) = run.state n :=
  RecordedEdges.ofExecution_finish (recording.prefix n)

theorem edges_valid (recording : Recording run) (n : Nat) :
    RecordedEdges.Valid concrete initial (recording.edges n) :=
  RecordedEdges.ofExecution_valid (recording.prefix n)

theorem edges_length (recording : Recording run) (n : Nat) :
    (recording.edges n).length = n := by
  induction n with
  | zero => rw [edges_zero]; rfl
  | succ n ih =>
      rw [edges_succ, List.length_append, ih]
      rfl

theorem edges_take_add (recording : Recording run) (n length : Nat) :
    (recording.edges (n + length)).take (recording.edges n).length = recording.edges n := by
  rw [edges_add]
  simp only [List.take_left]

variable {D : Type w} {B : Type x} {M : Type q} {O : Type l}

/-- Fold one fixed matcher over the supplied finite prefix. -/
def selected (recording : Recording run) (selector : FragmentSelector C A D B M)
    (state : D) (memory : M) (n : Nat) : FragmentReply D B M :=
  selector.run (recording.prefix n) state memory

theorem selected_zero (recording : Recording run) (selector : FragmentSelector C A D B M)
    (state : D) (memory : M) : recording.selected selector state memory 0 = ⟨[], memory⟩ := by
  change selector.runEdges initial (recording.edges 0) state memory = _
  rw [edges_zero]
  rfl

theorem selected_add (recording : Recording run) (selector : FragmentSelector C A D B M)
    (state : D) (memory : M) (n length : Nat) :
    recording.selected selector state memory (n + length) =
      (recording.selected selector state memory n).append
        (selector.run (recording.segment n length)
          (RecordedEdges.finish state (recording.selected selector state memory n).edges)
          (recording.selected selector state memory n).memory) := by
  unfold selected
  rw [prefix_add, FragmentSelector.run_append]

theorem selected_succ (recording : Recording run) (selector : FragmentSelector C A D B M)
    (state : D) (memory : M) (n : Nat) :
    recording.selected selector state memory (n + 1) =
      (recording.selected selector state memory n).append
        (selector.reply (run.state n)
          (RecordedEdges.finish state (recording.selected selector state memory n).edges)
          (recording.selected selector state memory n).memory
          (recording.label n) (run.state (n + 1))) := by
  unfold selected
  rw [prefix_succ, FragmentSelector.run_append]
  simp only [edge, FragmentSelector.run, RecordedEdges.ofExecution, FragmentSelector.runEdges,
    FragmentReply.append, List.append_nil]

theorem selected_edges_succ (recording : Recording run)
    (selector : FragmentSelector C A D B M) (state : D) (memory : M) (n : Nat) :
    (recording.selected selector state memory (n + 1)).edges =
      (recording.selected selector state memory n).edges ++
        (selector.reply (run.state n)
          (RecordedEdges.finish state (recording.selected selector state memory n).edges)
          (recording.selected selector state memory n).memory
          (recording.label n) (run.state (n + 1))).edges := by
  rw [selected_succ]
  rfl

/-- Extension retains exact raw replies, including unobserved edges. -/
theorem selected_edges_take_add (recording : Recording run)
    (selector : FragmentSelector C A D B M) (state : D) (memory : M) (n length : Nat) :
    (recording.selected selector state memory (n + length)).edges.take
        (recording.selected selector state memory n).edges.length =
      (recording.selected selector state memory n).edges := by
  rw [selected_add]
  exact List.take_left

/-- T1: all prefixes are certified by the existing all-legal-edge matcher law. -/
theorem selected_lawful (recording : Recording run)
    {selector : FragmentSelector C A D B M} {abstract : LTS D B}
    {related : C → D → M → Prop} {observeConcrete : A → List O}
    {observeAbstract : B → List O}
    (lawful : selector.Lawful concrete abstract related observeConcrete observeAbstract)
    {state : D} {memory : M} (initialRelated : related initial state memory) (n : Nat) :
    let reply := recording.selected selector state memory n
    RecordedEdges.Valid abstract state reply.edges ∧
      related (run.state n) (RecordedEdges.finish state reply.edges) reply.memory ∧
      (recording.prefix n).word.flatMap observeConcrete =
        (RecordedEdges.word reply.edges).flatMap observeAbstract :=
  lawful.run (recording.prefix n) initialRelated

theorem selected_path (recording : Recording run)
    {selector : FragmentSelector C A D B M} {abstract : LTS D B}
    {related : C → D → M → Prop} {observeConcrete : A → List O}
    {observeAbstract : B → List O}
    (lawful : selector.Lawful concrete abstract related observeConcrete observeAbstract)
    {state : D} {memory : M} (initialRelated : related initial state memory) (n : Nat) :
    let reply := recording.selected selector state memory n
    abstract.Path (RecordedEdges.word reply.edges) state
      (RecordedEdges.finish state reply.edges) :=
  RecordedEdges.path (recording.selected_lawful lawful initialRelated n).1

end Recording
end Minerva.Transition.InfiniteRecording

/-- info: 'Minerva.Transition.InfiniteRecording.Recording' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.InfiniteRecording.Recording

/-- info: 'Minerva.Transition.InfiniteRecording.Recording.mk' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.InfiniteRecording.Recording.mk

/-- info: 'Minerva.Transition.InfiniteRecording.Recording.label' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.InfiniteRecording.Recording.label

/-- info: 'Minerva.Transition.InfiniteRecording.Recording.step' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.InfiniteRecording.Recording.step

/-- info: 'Minerva.Transition.InfiniteRecording.Recording.edge' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.InfiniteRecording.Recording.edge

/-- info: 'Minerva.Transition.InfiniteRecording.Recording.prefix' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.InfiniteRecording.Recording.prefix

/-- info: 'Minerva.Transition.InfiniteRecording.Recording.segment' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.InfiniteRecording.Recording.segment

/-- info: 'Minerva.Transition.InfiniteRecording.Recording.edge_edges' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.InfiniteRecording.Recording.edge_edges

/-- info: 'Minerva.Transition.InfiniteRecording.Recording.prefix_succ' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.InfiniteRecording.Recording.prefix_succ

/-- info: 'Minerva.Transition.InfiniteRecording.Recording.prefix_add' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.InfiniteRecording.Recording.prefix_add

/-- info: 'Minerva.Transition.InfiniteRecording.Recording.edges' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.InfiniteRecording.Recording.edges

/-- info: 'Minerva.Transition.InfiniteRecording.Recording.edges_zero' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.InfiniteRecording.Recording.edges_zero

/-- info: 'Minerva.Transition.InfiniteRecording.Recording.edges_succ' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.InfiniteRecording.Recording.edges_succ

/-- info: 'Minerva.Transition.InfiniteRecording.Recording.edges_add' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.InfiniteRecording.Recording.edges_add

/-- info: 'Minerva.Transition.InfiniteRecording.Recording.edges_finish' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.InfiniteRecording.Recording.edges_finish

/-- info: 'Minerva.Transition.InfiniteRecording.Recording.edges_valid' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.InfiniteRecording.Recording.edges_valid

/-- info: 'Minerva.Transition.InfiniteRecording.Recording.edges_length' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.InfiniteRecording.Recording.edges_length

/-- info: 'Minerva.Transition.InfiniteRecording.Recording.edges_take_add' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.InfiniteRecording.Recording.edges_take_add

/-- info: 'Minerva.Transition.InfiniteRecording.Recording.selected' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.InfiniteRecording.Recording.selected

/-- info: 'Minerva.Transition.InfiniteRecording.Recording.selected_zero' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.InfiniteRecording.Recording.selected_zero

/-- info: 'Minerva.Transition.InfiniteRecording.Recording.selected_add' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.InfiniteRecording.Recording.selected_add

/-- info: 'Minerva.Transition.InfiniteRecording.Recording.selected_succ' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.InfiniteRecording.Recording.selected_succ

/-- info: 'Minerva.Transition.InfiniteRecording.Recording.selected_edges_succ' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.InfiniteRecording.Recording.selected_edges_succ

/-- info: 'Minerva.Transition.InfiniteRecording.Recording.selected_edges_take_add' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.InfiniteRecording.Recording.selected_edges_take_add

/-- info: 'Minerva.Transition.InfiniteRecording.Recording.selected_lawful' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.InfiniteRecording.Recording.selected_lawful

/-- info: 'Minerva.Transition.InfiniteRecording.Recording.selected_path' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.InfiniteRecording.Recording.selected_path
