import Minerva.Process.Scoped.CompletionFlowAdmission
import Minerva.Process.Scoped.CompletionSemantics

set_option autoImplicit false

/-!
# Preservation of finite origin flow

Active closures retain bounds for their captured names and every dormant
continuation. Every raw matching pair carries its actual payload through the
output and input inclusions. The resulting closed-source subject contract does
not change reduction or assert progress.
-/

namespace Minerva.Process.Scoped.Completion.Flow

open Minerva.Process

/-- The actual captured environment inhabits bounds checked for the full head. -/
def ClosureSafe {k : ℕ} (ports : Ports k) (envelope : Envelope) : Scoped.Closure → Prop
  | .silent id body actual =>
      ∃ bound, Matches actual bound ∧ ProcessSafe ports envelope (.silent id body) bound
  | .output id subject payload body actual =>
      ∃ bound, Matches actual bound ∧
        ProcessSafe ports envelope (.output id subject payload body) bound
  | .input id subject body actual =>
      ∃ bound, Matches actual bound ∧ ProcessSafe ports envelope (.input id subject body) bound

/-- Every active closure uses the same frozen flow tables and completion profile. -/
def StateSafe {k : ℕ} (ports : Ports k) (envelope : Envelope) (state : Scoped.State) : Prop :=
  ∀ closure ∈ state.active, ClosureSafe ports envelope closure

theorem stateSafe_merge_iff {k : ℕ} (ports : Ports k) (envelope : Envelope)
    (left right : Scoped.State) :
    StateSafe ports envelope (left.merge right) ↔
      StateSafe ports envelope left ∧ StateSafe ports envelope right := by
  constructor
  · intro safe
    exact ⟨fun closure member => safe closure (Multiset.mem_add.mpr (Or.inl member)),
      fun closure member => safe closure (Multiset.mem_add.mpr (Or.inr member))⟩
  · rintro ⟨leftSafe, rightSafe⟩ closure member
    rcases Multiset.mem_add.mp member with member | member
    · exact leftSafe closure member
    · exact rightSafe closure member

theorem stateSafe_pending_iff {k : ℕ} (ports : Ports k) (envelope : Envelope)
    (closure : Scoped.Closure) :
    StateSafe ports envelope (Scoped.State.pending closure) ↔
      ClosureSafe ports envelope closure := by
  simp [StateSafe, Scoped.State.pending]

theorem expose_safe {k n : ℕ} (ports : Ports k) (envelope : Envelope)
    (process : Scoped.Process n) (actual : Scoped.Environment n) (bound : BoundEnvironment n)
    (matched : Matches actual bound) (safe : ProcessSafe ports envelope process bound) :
    StateSafe ports envelope (Scoped.expose process actual) := by
  induction process with
  | zero => simp [StateSafe, Scoped.expose]
  | parallel left right ihLeft ihRight =>
      exact (stateSafe_merge_iff ports envelope _ _).mpr
        ⟨ihLeft actual bound matched safe.1, ihRight actual bound matched safe.2⟩
  | restrict origin body ih =>
      change StateSafe ports envelope (Scoped.expose body (actual.extend origin))
      exact ih (actual.extend origin) (bound.extend {origin})
        (matches_extend matched (Finset.mem_singleton_self origin)) safe
  | silent id body ih =>
      exact (stateSafe_pending_iff ports envelope _).mpr ⟨bound, matched, safe⟩
  | output id subject payload body ih =>
      exact (stateSafe_pending_iff ports envelope _).mpr ⟨bound, matched, safe⟩
  | input id subject body ih =>
      exact (stateSafe_pending_iff ports envelope _).mpr ⟨bound, matched, safe⟩

/-- Preservation uses the actual common subject, without choosing a partner in advance. -/
theorem step_safe {k : ℕ} {ports : Ports k} {envelope : Envelope}
    {before after : Scoped.State} {action : Scoped.Action}
    (step : Scoped.Step before action after) (safe : StateSafe ports envelope before) :
    StateSafe ports envelope after := by
  cases step with
  | silent id body actual frame =>
      have active : ClosureSafe ports envelope (.silent id body actual) ∧
          StateSafe ports envelope frame := by
        simpa only [stateSafe_merge_iff, stateSafe_pending_iff] using safe
      obtain ⟨bound, matched, bodySafe⟩ := active.1
      exact (stateSafe_merge_iff ports envelope _ _).mpr
        ⟨expose_safe ports envelope body actual bound matched bodySafe, active.2⟩
  | communicate output input subject payload receiver left right sender recipient frame matching =>
      have active : ClosureSafe ports envelope (.output output subject payload left sender) ∧
          ClosureSafe ports envelope (.input input receiver right recipient) ∧
          StateSafe ports envelope frame := by
        simpa only [stateSafe_merge_iff, stateSafe_pending_iff, and_assoc] using safe
      obtain ⟨senderBound, senderMatched, senderSafe⟩ := active.1
      obtain ⟨recipientBound, recipientMatched, recipientSafe⟩ := active.2.1
      have carried : sender payload ∈ envelope.messageBound (sender subject) :=
        senderSafe.2.1 (sender subject) (senderMatched subject) (senderMatched payload)
      have received : sender payload ∈ envelope.inputBound input :=
        recipientSafe.2.1 (recipient receiver) (recipientMatched receiver)
          (matching ▸ carried)
      exact (stateSafe_merge_iff ports envelope _ _).mpr
        ⟨(stateSafe_merge_iff ports envelope _ _).mpr
          ⟨expose_safe ports envelope left sender senderBound senderMatched senderSafe.2.2,
            expose_safe ports envelope right (recipient.extend (sender payload))
              (recipientBound.extend (envelope.inputBound input))
              (matches_extend recipientMatched received) recipientSafe.2.2⟩,
          active.2.2⟩

theorem path_safe {k : ℕ} {ports : Ports k} {envelope : Envelope}
    {before after : Scoped.State} {word : List Scoped.Action}
    (path : Scoped.system.Path word before after) (safe : StateSafe ports envelope before) :
    StateSafe ports envelope after := by
  induction path with
  | nil => exact safe
  | cons first _ ih => exact ih (step_safe first safe)

theorem Valid.initial_safe {k : ℕ} {ports : Ports k} {source : Scoped.Source}
    {envelope : Envelope} (valid : Valid ports source envelope) :
    StateSafe ports envelope source.initial := by
  have matched : Matches (Fin.elim0 : Scoped.Environment 0) (Fin.elim0 : BoundEnvironment 0) :=
    fun i => Fin.elim0 i
  exact expose_safe ports envelope source.process Fin.elim0 Fin.elim0 matched valid.process_safe

theorem StateSafe.subject_safe {k : ℕ} {ports : Ports k} {envelope : Envelope}
    {state : Scoped.State} (safe : StateSafe ports envelope state) :
    Completion.State.SubjectSafe ports state := by
  intro offer member
  obtain ⟨closure, active, rfl⟩ := Scoped.State.mem_offers.mp member
  have checked := safe closure active
  cases closure with
  | silent => trivial
  | output id subject payload body actual =>
      obtain ⟨bound, matched, checked⟩ := checked
      exact checked.1 (actual subject) (matched subject)
  | input id subject body actual =>
      obtain ⟨bound, matched, checked⟩ := checked
      exact checked.1 (actual subject) (matched subject)

/-- A checked envelope supplies the existing subject contract along every raw path. -/
theorem Valid.subject_safe {k : ℕ} {ports : Ports k} {source : Scoped.Source}
    {envelope : Envelope} (valid : Valid ports source envelope) :
    Completion.Source.SubjectSafe ports source := by
  intro word after path
  exact (path_safe path valid.initial_safe).subject_safe

theorem VerifiedEnvelope.subject_safe {source : Scoped.Source} {k : ℕ} {ports : Ports k}
    (verified : VerifiedEnvelope source ports) : Completion.Source.SubjectSafe ports source :=
  verified.valid.subject_safe

end Minerva.Process.Scoped.Completion.Flow

/-- info: 'Minerva.Process.Scoped.Completion.Flow.stateSafe_merge_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Completion.Flow.stateSafe_merge_iff

/-- info: 'Minerva.Process.Scoped.Completion.Flow.stateSafe_pending_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Completion.Flow.stateSafe_pending_iff

/-- info: 'Minerva.Process.Scoped.Completion.Flow.expose_safe' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Completion.Flow.expose_safe

/-- info: 'Minerva.Process.Scoped.Completion.Flow.step_safe' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Completion.Flow.step_safe

/-- info: 'Minerva.Process.Scoped.Completion.Flow.path_safe' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Completion.Flow.path_safe

/-- info: 'Minerva.Process.Scoped.Completion.Flow.Valid.initial_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Completion.Flow.Valid.initial_safe

/-- info: 'Minerva.Process.Scoped.Completion.Flow.StateSafe.subject_safe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Completion.Flow.StateSafe.subject_safe

/-- info: 'Minerva.Process.Scoped.Completion.Flow.Valid.subject_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Completion.Flow.Valid.subject_safe

/-- info: 'Minerva.Process.Scoped.Completion.Flow.VerifiedEnvelope.subject_safe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Completion.Flow.VerifiedEnvelope.subject_safe
