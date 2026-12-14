import Minerva.Process.Scoped.CompletionSemantics
import Minerva.Process.Scoped.Substitution
import Minerva.Process.Scoped.Support
import Minerva.Process.Scoped.Zipper

/-!
# Occurrence accounting for completion ports

Each declared producer and consumer is pending or retired exactly once. Pending
syntax splits into exposed heads and suspended continuations. Retirement records
an actual rendezvous. Membership supplies occurrence budgets; all-path subject
safety supplies exact pair association. Neither asserts native completion or
eventual progress.
-/

namespace Minerva.Process.Scoped.Completion

open Minerva.Process

/-- The designated endpoints occur in the admitted source syntax. -/
def OccurrencesPresent {k : ℕ} (ports : Ports k) (source : Scoped.Source) : Prop :=
  ∀ i, Scoped.Prefix.output (ports i).producer ∈ source.process.prefixes ∧
    Scoped.Prefix.input (ports i).consumer ∈ source.process.prefixes

theorem Valid.occurrences_present {k : ℕ} {ports : Ports k} {source : Scoped.Source}
    (valid : Valid ports source) : OccurrencesPresent ports source :=
  valid.2.2.2.1

/-- Pending occurrences below active heads. -/
def suspended (state : Scoped.State) : Multiset Scoped.Prefix :=
  state.prefixes - state.frontier

/-- All designated consuming occurrences have retired in the modeled episode. -/
def Collected {k : ℕ} (ports : Ports k) (state : Scoped.State) : Prop :=
  ∀ i, Scoped.Prefix.input (ports i).consumer ∉ state.prefixes

private theorem frontier_le_prefixes (state : Scoped.State) :
    state.frontier ≤ state.prefixes := by
  unfold Scoped.State.frontier Scoped.State.prefixes
  induction state.active using Multiset.induction_on with
  | empty => simp
  | @cons closure active ih =>
    simp only [Multiset.map_cons, Multiset.cons_bind]
    cases closure <;> simp only [Scoped.Closure.head, Scoped.Closure.prefixes, Multiset.cons_add]
    all_goals exact Multiset.cons_le_cons _ (le_trans ih (Multiset.le_add_left _ _))

theorem frontier_suspended (state : Scoped.State) :
    state.frontier + suspended state = state.prefixes := by
  simpa only [suspended, add_comm] using Multiset.sub_add_cancel (frontier_le_prefixes state)

private theorem abstract_extend_substitution {n m : ℕ} (sub : Fin n → Fin m)
    (env : SubjectEnvironment m) (value : Option Scoped.Origin) :
    env.extend value ∘ Scoped.liftSubstitution sub =
      SubjectEnvironment.extend (env ∘ sub) value := by
  funext i
  refine Fin.cases rfl (fun _ => rfl) i

/-- Normalize indices against the same resolved interface, including input binders. -/
theorem SafeProcess.substitute_iff {k n m : ℕ} (ports : Ports k) (process : Scoped.Process n)
    (sub : Fin n → Fin m) (env : SubjectEnvironment m) :
    SafeProcess ports (process.substitute sub) env ↔ SafeProcess ports process (env ∘ sub) := by
  induction process generalizing m <;>
    simp_all [Scoped.Process.substitute, SafeProcess, abstract_extend_substitution]

theorem Valid.run_safe {k : ℕ} {ports : Ports k} {source : Scoped.Source}
    (valid : Valid ports source) {after : Scoped.State} {word : List Scoped.Action}
    (path : Scoped.system.Path word source.initial after) : State.Safe ports after :=
  path_safe path (Source.initial_safe source valid)

private theorem occurrence_pending_retired (source : Scoped.Source)
    {after : Scoped.State} {word : List Scoped.Action}
    (path : Scoped.system.Path word source.initial after) (occurrence : Scoped.Prefix)
    (present : occurrence ∈ source.process.prefixes) :
    after.prefixes.count occurrence + (Scoped.consumed word).count occurrence = 1 := by
  have balance : after.prefixes + Scoped.consumed word = source.process.prefixes := by
    simpa only [Scoped.Source.initial, Scoped.expose_prefixes] using Scoped.path_prefixes path
  simpa only [Multiset.count_add] using
    (congrArg (Multiset.count occurrence) balance).trans
      (Multiset.count_eq_one_of_mem source.prefixes_unique present)

theorem OccurrencesPresent.pending_retired {k : ℕ} {ports : Ports k} {source : Scoped.Source}
    (present : OccurrencesPresent ports source) {after : Scoped.State} {word : List Scoped.Action}
    (path : Scoped.system.Path word source.initial after) (i : Fin k) :
    after.prefixes.count (.output (ports i).producer) +
        (Scoped.consumed word).count (.output (ports i).producer) = 1 ∧
      after.prefixes.count (.input (ports i).consumer) +
        (Scoped.consumed word).count (.input (ports i).consumer) = 1 := by
  exact ⟨occurrence_pending_retired source path _ (present i).1,
    occurrence_pending_retired source path _ (present i).2⟩

theorem Valid.pending_retired {k : ℕ} {ports : Ports k} {source : Scoped.Source}
    (valid : Valid ports source) {after : Scoped.State} {word : List Scoped.Action}
    (path : Scoped.system.Path word source.initial after) (i : Fin k) :
    after.prefixes.count (.output (ports i).producer) +
        (Scoped.consumed word).count (.output (ports i).producer) = 1 ∧
      after.prefixes.count (.input (ports i).consumer) +
        (Scoped.consumed word).count (.input (ports i).consumer) = 1 :=
  valid.occurrences_present.pending_retired path i

theorem OccurrencesPresent.consumer_budget {k : ℕ} {ports : Ports k} {source : Scoped.Source}
    (present : OccurrencesPresent ports source) {after : Scoped.State} {word : List Scoped.Action}
    (path : Scoped.system.Path word source.initial after) (i : Fin k) :
    after.frontier.count (.input (ports i).consumer) +
        (suspended after).count (.input (ports i).consumer) +
        (Scoped.consumed word).count (.input (ports i).consumer) = 1 := by
  have split := congrArg (Multiset.count (.input (ports i).consumer)) (frontier_suspended after)
  simp only [Multiset.count_add] at split
  rw [split]
  exact (present.pending_retired path i).2

theorem Valid.consumer_budget {k : ℕ} {ports : Ports k} {source : Scoped.Source}
    (valid : Valid ports source) {after : Scoped.State} {word : List Scoped.Action}
    (path : Scoped.system.Path word source.initial after) (i : Fin k) :
    after.frontier.count (.input (ports i).consumer) +
        (suspended after).count (.input (ports i).consumer) +
        (Scoped.consumed word).count (.input (ports i).consumer) = 1 :=
  valid.occurrences_present.consumer_budget path i

theorem OccurrencesPresent.producer_budget {k : ℕ} {ports : Ports k} {source : Scoped.Source}
    (present : OccurrencesPresent ports source) {after : Scoped.State} {word : List Scoped.Action}
    (path : Scoped.system.Path word source.initial after) (i : Fin k) :
    after.frontier.count (.output (ports i).producer) +
        (suspended after).count (.output (ports i).producer) +
        (Scoped.consumed word).count (.output (ports i).producer) = 1 := by
  have split := congrArg (Multiset.count (.output (ports i).producer)) (frontier_suspended after)
  simp only [Multiset.count_add] at split
  rw [split]
  exact (present.pending_retired path i).1

theorem Valid.producer_budget {k : ℕ} {ports : Ports k} {source : Scoped.Source}
    (valid : Valid ports source) {after : Scoped.State} {word : List Scoped.Action}
    (path : Scoped.system.Path word source.initial after) (i : Fin k) :
    after.frontier.count (.output (ports i).producer) +
        (suspended after).count (.output (ports i).producer) +
        (Scoped.consumed word).count (.output (ports i).producer) = 1 :=
  valid.occurrences_present.producer_budget path i

private theorem path_port_counts {k : ℕ} {ports : Ports k}
    {before after : Scoped.State} {word : List Scoped.Action}
    (path : Scoped.system.Path word before after)
    (safe : ∀ {priorWord : List Scoped.Action} {state : Scoped.State},
      Scoped.system.Path priorWord before state → State.SubjectSafe ports state) (i : Fin k) :
    word.count (.communicate (ports i).producer (ports i).consumer) =
        (Scoped.consumed word).count (.output (ports i).producer) ∧
      word.count (.communicate (ports i).producer (ports i).consumer) =
        (Scoped.consumed word).count (.input (ports i).consumer) := by
  induction path with
  | nil => simp [Scoped.consumed]
  | @cons action before middle after word first rest ih =>
    have later := ih (fun path => safe (.cons first path))
    cases action with
    | silent id => simpa [Scoped.consumed, Scoped.Action.consumed] using later
    | communicate output input =>
      have pair := Step.subject_safe_pair first (safe (.nil _)) i
      by_cases named : output = (ports i).producer
      · have consumer := pair.mp named
        subst output input
        simpa [Scoped.consumed, Scoped.Action.consumed] using later
      · have other : input ≠ (ports i).consumer := fun h => named (pair.mpr h)
        simpa [Scoped.consumed, Scoped.Action.consumed, named, other, Ne.symm named,
          Ne.symm other] using later

/-- Counts retain exact designated pair association, not just total retirement. -/
theorem Source.SubjectSafe.rendezvous_count {k : ℕ} {ports : Ports k} {source : Scoped.Source}
    (safe : Source.SubjectSafe ports source) {after : Scoped.State} {word : List Scoped.Action}
    (path : Scoped.system.Path word source.initial after) (i : Fin k) :
    word.count (.communicate (ports i).producer (ports i).consumer) =
        (Scoped.consumed word).count (.output (ports i).producer) ∧
      word.count (.communicate (ports i).producer (ports i).consumer) =
        (Scoped.consumed word).count (.input (ports i).consumer) ∧
      word.count (.communicate (ports i).producer (ports i).consumer) ≤ 1 := by
  have counts := path_port_counts path safe i
  have budget := Multiset.nodup_iff_count_le_one.mp (source.run_invariants path).2.1
    (.output (ports i).producer)
  rw [← counts.1] at budget
  exact ⟨counts.1, counts.2, budget⟩

theorem Valid.rendezvous_count {k : ℕ} {ports : Ports k} {source : Scoped.Source}
    (valid : Valid ports source) {after : Scoped.State} {word : List Scoped.Action}
    (path : Scoped.system.Path word source.initial after) (i : Fin k) :
    word.count (.communicate (ports i).producer (ports i).consumer) =
        (Scoped.consumed word).count (.output (ports i).producer) ∧
      word.count (.communicate (ports i).producer (ports i).consumer) =
        (Scoped.consumed word).count (.input (ports i).consumer) ∧
      word.count (.communicate (ports i).producer (ports i).consumer) ≤ 1 :=
  Source.SubjectSafe.rendezvous_count valid.subject_safe path i

theorem Source.SubjectSafe.port_retired_iff {k : ℕ} {ports : Ports k} {source : Scoped.Source}
    (safe : Source.SubjectSafe ports source) {after : Scoped.State} {word : List Scoped.Action}
    (path : Scoped.system.Path word source.initial after) (i : Fin k) :
    Scoped.Prefix.output (ports i).producer ∈ Scoped.consumed word ↔
      Scoped.Prefix.input (ports i).consumer ∈ Scoped.consumed word := by
  have counts := safe.rendezvous_count path i
  rw [← Multiset.count_pos, ← Multiset.count_pos, ← counts.1, ← counts.2.1]

theorem Valid.port_retired_iff {k : ℕ} {ports : Ports k} {source : Scoped.Source}
    (valid : Valid ports source) {after : Scoped.State} {word : List Scoped.Action}
    (path : Scoped.system.Path word source.initial after) (i : Fin k) :
    Scoped.Prefix.output (ports i).producer ∈ Scoped.consumed word ↔
      Scoped.Prefix.input (ports i).consumer ∈ Scoped.consumed word :=
  Source.SubjectSafe.port_retired_iff valid.subject_safe path i

/-- Retired producer occurrences cannot perform any further raw communication. -/
theorem Source.no_replay (source : Scoped.Source) {after : Scoped.State} {word : List Scoped.Action}
    (path : Scoped.system.Path word source.initial after) (output : Scoped.OutputId)
    (retired : Scoped.Prefix.output output ∈ Scoped.consumed word)
    (input : Scoped.InputId) (next : Scoped.State) :
    ¬ Scoped.Step after (.communicate output input) next := by
  intro step
  have pending : Scoped.Prefix.output output ∈ after.prefixes :=
    step.consumed_subset (by simp [Scoped.Action.consumed])
  exact Multiset.disjoint_left.mp (source.run_invariants path).2.2.1 pending retired

theorem Valid.no_replay {k : ℕ} {ports : Ports k} {source : Scoped.Source}
    (_valid : Valid ports source) {after : Scoped.State} {word : List Scoped.Action}
    (path : Scoped.system.Path word source.initial after) (i : Fin k)
    (retired : Scoped.Prefix.output (ports i).producer ∈ Scoped.consumed word)
    (input : Scoped.InputId) (next : Scoped.State) :
    ¬ Scoped.Step after (.communicate (ports i).producer input) next :=
  Source.no_replay source path (ports i).producer retired input next

theorem Source.SubjectSafe.collected_iff {k : ℕ} {ports : Ports k} {source : Scoped.Source}
    (safe : Source.SubjectSafe ports source)
    (present : ∀ i, Scoped.Prefix.input (ports i).consumer ∈ source.process.prefixes)
    {after : Scoped.State} {word : List Scoped.Action}
    (path : Scoped.system.Path word source.initial after) :
    Collected ports after ↔
      ∀ i, word.count (.communicate (ports i).producer (ports i).consumer) = 1 := by
  constructor
  · intro collected i
    have absent := (Multiset.count_eq_zero.mpr (collected i))
    have budget := occurrence_pending_retired source path _ (present i)
    have count := (safe.rendezvous_count path i).2.1
    omega
  · intro counts i
    have budget := occurrence_pending_retired source path _ (present i)
    have count := (safe.rendezvous_count path i).2.1
    apply Multiset.count_eq_zero.mp
    have executed := counts i
    omega

theorem Valid.collected_iff {k : ℕ} {ports : Ports k} {source : Scoped.Source}
    (valid : Valid ports source) {after : Scoped.State} {word : List Scoped.Action}
    (path : Scoped.system.Path word source.initial after) :
    Collected ports after ↔
      ∀ i, word.count (.communicate (ports i).producer (ports i).consumer) = 1 :=
  Source.SubjectSafe.collected_iff valid.subject_safe
    (fun i => (valid.occurrences_present i).2) path

/-- Partitioning preserves the independent subject-safety and name-knowledge facts. -/
theorem Valid.zipper_run_safe {k : ℕ} {ports : Ports k} {source : Scoped.Source}
    (valid : Valid ports source) {before after : Scoped.Zipper.Cut} {events : List Scoped.Zipper.Event}
    (initial : before.erase = source.initial)
    (path : Scoped.Zipper.system.Path events before after) :
    State.Safe ports after.erase ∧ after.erase.Known := by
  have raw := Scoped.Zipper.erase_path path
  rw [initial] at raw
  exact ⟨valid.run_safe raw, source.run_known raw⟩

end Minerva.Process.Scoped.Completion

/-- info: 'Minerva.Process.Scoped.Completion.Valid.occurrences_present' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Completion.Valid.occurrences_present

/-- info: 'Minerva.Process.Scoped.Completion.OccurrencesPresent.pending_retired' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Completion.OccurrencesPresent.pending_retired

/-- info: 'Minerva.Process.Scoped.Completion.OccurrencesPresent.consumer_budget' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Completion.OccurrencesPresent.consumer_budget

/-- info: 'Minerva.Process.Scoped.Completion.OccurrencesPresent.producer_budget' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Completion.OccurrencesPresent.producer_budget

/-- info: 'Minerva.Process.Scoped.Completion.Source.SubjectSafe.rendezvous_count' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Completion.Source.SubjectSafe.rendezvous_count

/-- info: 'Minerva.Process.Scoped.Completion.Source.SubjectSafe.port_retired_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Completion.Source.SubjectSafe.port_retired_iff

/-- info: 'Minerva.Process.Scoped.Completion.Source.no_replay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Completion.Source.no_replay

/-- info: 'Minerva.Process.Scoped.Completion.Source.SubjectSafe.collected_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Completion.Source.SubjectSafe.collected_iff

/-- info: 'Minerva.Process.Scoped.Completion.frontier_suspended' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Completion.frontier_suspended

/-- info: 'Minerva.Process.Scoped.Completion.SafeProcess.substitute_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Completion.SafeProcess.substitute_iff

/-- info: 'Minerva.Process.Scoped.Completion.Valid.run_safe' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Completion.Valid.run_safe

/-- info: 'Minerva.Process.Scoped.Completion.Valid.pending_retired' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Completion.Valid.pending_retired

/-- info: 'Minerva.Process.Scoped.Completion.Valid.consumer_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Completion.Valid.consumer_budget

/-- info: 'Minerva.Process.Scoped.Completion.Valid.producer_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Completion.Valid.producer_budget

/-- info: 'Minerva.Process.Scoped.Completion.Valid.rendezvous_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Completion.Valid.rendezvous_count

/-- info: 'Minerva.Process.Scoped.Completion.Valid.port_retired_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Completion.Valid.port_retired_iff

/-- info: 'Minerva.Process.Scoped.Completion.Valid.no_replay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Completion.Valid.no_replay

/-- info: 'Minerva.Process.Scoped.Completion.Valid.collected_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Completion.Valid.collected_iff

/-- info: 'Minerva.Process.Scoped.Completion.Valid.zipper_run_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Completion.Valid.zipper_run_safe
