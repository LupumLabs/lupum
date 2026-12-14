import Minerva.Process.Scoped.CompletionAdmission

/-!
# Preservation of checked completion subjects

Active closures check their actual head subject and every dormant continuation.
An input continuation is checked for an arbitrary received name, then refined
to the sender's actual payload during communication. Safety is preserved by
every raw reduction; no additional premise is inserted into the reduction rule.
Designated producer and consumer labels therefore meet on their declared origin.
-/

namespace Minerva.Process.Scoped.Completion

open Minerva.Process

/-- Concrete heads retain the conservative check for every input continuation. -/
def Closure.Safe {k : ℕ} (ports : Ports k) : Scoped.Closure → Prop
  | .silent _ body env => SafeProcess ports body (SubjectEnvironment.concrete env)
  | .output id subject _ body env =>
      AllowedSubject ports (.output id) (some (env subject)) ∧
        SafeProcess ports body (SubjectEnvironment.concrete env)
  | .input id subject body env =>
      AllowedSubject ports (.input id) (some (env subject)) ∧
        SafeProcess ports body ((SubjectEnvironment.concrete env).extend none)

/-- Each active closure satisfies the checked subject discipline. -/
def State.Safe {k : ℕ} (ports : Ports k) (state : Scoped.State) : Prop :=
  ∀ closure ∈ state.active, Closure.Safe ports closure

theorem State.safe_merge_iff {k : ℕ} (ports : Ports k) (left right : Scoped.State) :
    State.Safe ports (left.merge right) ↔ State.Safe ports left ∧ State.Safe ports right := by
  constructor
  · intro safe
    exact ⟨fun closure member => safe closure (Multiset.mem_add.mpr (Or.inl member)),
      fun closure member => safe closure (Multiset.mem_add.mpr (Or.inr member))⟩
  · rintro ⟨leftSafe, rightSafe⟩ closure member
    rcases Multiset.mem_add.mp member with member | member
    · exact leftSafe closure member
    · exact rightSafe closure member

theorem State.safe_pending_iff {k : ℕ} (ports : Ports k) (closure : Scoped.Closure) :
    State.Safe ports (Scoped.State.pending closure) ↔ Closure.Safe ports closure := by
  simp [State.Safe, Scoped.State.pending]

theorem expose_safe {k n : ℕ} (ports : Ports k) (process : Scoped.Process n)
    (env : Scoped.Environment n) (safe : SafeProcess ports process (SubjectEnvironment.concrete env)) :
    State.Safe ports (Scoped.expose process env) := by
  induction process with
  | zero => simp [State.Safe, Scoped.expose]
  | parallel left right ihLeft ihRight =>
    exact (State.safe_merge_iff ports _ _).mpr ⟨ihLeft env safe.1, ihRight env safe.2⟩
  | restrict origin body ih =>
    exact ih (env.extend origin)
      (by simpa only [SafeProcess, SubjectEnvironment.concrete_extend] using safe)
  | silent id body ih => exact (State.safe_pending_iff ports _).mpr safe
  | output id subject payload body ih => exact (State.safe_pending_iff ports _).mpr safe
  | input id subject body ih => exact (State.safe_pending_iff ports _).mpr safe

/-- The existing raw input rule refines its unknown slot to the actual payload. -/
theorem Step.safe {k : ℕ} {ports : Ports k} {before after : Scoped.State} {action : Scoped.Action}
    (step : Scoped.Step before action after) (safe : State.Safe ports before) :
    State.Safe ports after := by
  cases step with
  | silent id body env frame =>
    have active : SafeProcess ports body (SubjectEnvironment.concrete env) ∧ State.Safe ports frame := by
      simpa only [State.safe_merge_iff, State.safe_pending_iff, Closure.Safe] using safe
    exact (State.safe_merge_iff ports _ _).mpr ⟨expose_safe ports body env active.1, active.2⟩
  | communicate output input subject payload receiver left right sender recipient frame matching =>
    have active : Closure.Safe ports (.output output subject payload left sender) ∧
        Closure.Safe ports (.input input receiver right recipient) ∧ State.Safe ports frame := by
      simpa only [State.safe_merge_iff, State.safe_pending_iff, and_assoc] using safe
    have received : SafeProcess ports right
        (SubjectEnvironment.concrete (recipient.extend (sender payload))) := by
      rw [SubjectEnvironment.concrete_extend]
      exact active.2.1.2.refine
        (SubjectEnvironment.received_refines (SubjectEnvironment.concrete recipient) (sender payload))
    exact (State.safe_merge_iff ports _ _).mpr
      ⟨(State.safe_merge_iff ports _ _).mpr
        ⟨expose_safe ports left sender active.1.2,
          expose_safe ports right (recipient.extend (sender payload)) received⟩, active.2.2⟩

theorem path_safe {k : ℕ} {ports : Ports k} {before after : Scoped.State} {word : List Scoped.Action}
    (path : Scoped.system.Path word before after) (safe : State.Safe ports before) :
    State.Safe ports after := by
  induction path with
  | nil => exact safe
  | cons first _ ih => exact ih (Step.safe first safe)

theorem Source.initial_safe {k : ℕ} {ports : Ports k} (source : Scoped.Source)
    (valid : Valid ports source) : State.Safe ports source.initial := by
  have empty : SubjectEnvironment.concrete (Fin.elim0 : Scoped.Environment 0) = Fin.elim0 := by
    funext i
    exact Fin.elim0 i
  exact expose_safe ports source.process Fin.elim0 (by simpa only [empty] using valid.2.2.2.2)

theorem AllowedSubject.output_subject_iff {k : ℕ} {ports : Ports k} {output : Scoped.OutputId}
    {subject : Scoped.Origin} (allowed : AllowedSubject ports (.output output) (some subject)) (i : Fin k) :
    output = (ports i).producer ↔ subject = (ports i).origin := by
  constructor
  · intro named
    exact Option.some.inj ((allowed i).2 (Or.inl (congrArg Scoped.Prefix.output named)))
  · intro equal
    rcases (allowed i).1 (Or.inr (congrArg some equal)) with named | impossible
    · exact Scoped.Prefix.output.inj named
    · cases impossible

theorem AllowedSubject.input_subject_iff {k : ℕ} {ports : Ports k} {input : Scoped.InputId}
    {subject : Scoped.Origin} (allowed : AllowedSubject ports (.input input) (some subject)) (i : Fin k) :
    input = (ports i).consumer ↔ subject = (ports i).origin := by
  constructor
  · intro named
    exact Option.some.inj ((allowed i).2 (Or.inr (congrArg Scoped.Prefix.input named)))
  · intro equal
    rcases (allowed i).1 (Or.inr (congrArg some equal)) with impossible | named
    · cases impossible
    · exact Scoped.Prefix.input.inj named

/-- Every raw communication uses the designated pair together or neither label. -/
theorem Step.completion_pair {k : ℕ} {ports : Ports k} {before after : Scoped.State}
    {output : Scoped.OutputId} {input : Scoped.InputId}
    (step : Scoped.Step before (.communicate output input) after)
    (safe : State.Safe ports before) (i : Fin k) :
    output = (ports i).producer ↔ input = (ports i).consumer := by
  cases step with
  | communicate output input subject payload receiver left right sender recipient frame matching =>
    have active : Closure.Safe ports (.output output subject payload left sender) ∧
        Closure.Safe ports (.input input receiver right recipient) ∧ State.Safe ports frame := by
      simpa only [State.safe_merge_iff, State.safe_pending_iff, and_assoc] using safe
    rw [AllowedSubject.output_subject_iff active.1.1 i, AllowedSubject.input_subject_iff active.2.1.1 i, matching]

/-- Witness the actual raw heads and their common subject, including completion matches. -/
theorem Step.completion_subject {k : ℕ} {ports : Ports k} {before after : Scoped.State}
    {output : Scoped.OutputId} {input : Scoped.InputId}
    (step : Scoped.Step before (.communicate output input) after)
    (safe : State.Safe ports before) :
    ∃ n m, ∃ subject payload : Fin n, ∃ receiver : Fin m,
      ∃ left : Scoped.Process n, ∃ right : Scoped.Process (m + 1),
        ∃ sender : Scoped.Environment n, ∃ recipient : Scoped.Environment m,
          Scoped.Closure.output output subject payload left sender ∈ before.active ∧
          Scoped.Closure.input input receiver right recipient ∈ before.active ∧
          sender subject = recipient receiver ∧
          ∀ i, (output = (ports i).producer ∨ input = (ports i).consumer) →
            sender subject = (ports i).origin := by
  cases step with
  | communicate output input subject payload receiver left right sender recipient frame matching =>
    have active : Closure.Safe ports (.output output subject payload left sender) ∧
        Closure.Safe ports (.input input receiver right recipient) ∧ State.Safe ports frame := by
      simpa only [State.safe_merge_iff, State.safe_pending_iff, and_assoc] using safe
    refine ⟨_, _, subject, payload, receiver, left, right, sender, recipient, ?_, ?_, matching, ?_⟩
    · simp [Scoped.State.merge, Scoped.State.pending]
    · simp [Scoped.State.merge, Scoped.State.pending]
    · intro i named
      rcases named with producer | consumer
      · exact (AllowedSubject.output_subject_iff active.1.1 i).mp producer
      · exact matching.trans ((AllowedSubject.input_subject_iff active.2.1.1 i).mp consumer)

end Minerva.Process.Scoped.Completion

/-- info: 'Minerva.Process.Scoped.Completion.State.safe_merge_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Completion.State.safe_merge_iff

/-- info: 'Minerva.Process.Scoped.Completion.State.safe_pending_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Completion.State.safe_pending_iff

/-- info: 'Minerva.Process.Scoped.Completion.expose_safe' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Completion.expose_safe

/-- info: 'Minerva.Process.Scoped.Completion.Step.safe' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Completion.Step.safe

/-- info: 'Minerva.Process.Scoped.Completion.path_safe' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Completion.path_safe

/-- info: 'Minerva.Process.Scoped.Completion.Source.initial_safe' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Completion.Source.initial_safe

/-- info: 'Minerva.Process.Scoped.Completion.Step.completion_pair' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Completion.Step.completion_pair

/-- info: 'Minerva.Process.Scoped.Completion.Step.completion_subject' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Completion.Step.completion_subject

/-- info: 'Minerva.Process.Scoped.Completion.AllowedSubject.output_subject_iff' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Completion.AllowedSubject.output_subject_iff
/-- info: 'Minerva.Process.Scoped.Completion.AllowedSubject.input_subject_iff' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Completion.AllowedSubject.input_subject_iff
