import Minerva.Process.Scoped.CompletionSafety
import Minerva.Process.Scoped.Offers

set_option autoImplicit false

/-!
# Subject roles along raw completion paths

Resolved current offers obey the protected subject association, including offers
that cannot communicate. A source satisfies this contract at every raw reachable
state. Current head safety alone does not constrain newly exposed continuations.
The conservative checked judgment remains a sufficient source contract.
-/

namespace Minerva.Process.Scoped.Completion

open Minerva.Process

/-- Every resolved head uses its protected subject role exactly. -/
def State.SubjectSafe {k : ℕ} (ports : Ports k) (state : Scoped.State) : Prop :=
  ∀ offer ∈ state.offers,
    match offer with
    | .silent _ => True
    | .output id subject _ => AllowedSubject ports (.output id) (some subject)
    | .input id subject => AllowedSubject ports (.input id) (some subject)

/-- All raw reachable heads obey the subject contract, without altering raw reduction. -/
def Source.SubjectSafe {k : ℕ} (ports : Ports k) (source : Scoped.Source) : Prop :=
  ∀ {word : List Scoped.Action} {after : Scoped.State},
    Scoped.system.Path word source.initial after → State.SubjectSafe ports after

theorem State.SubjectSafe.output {k : ℕ} {ports : Ports k} {state : Scoped.State}
    (safe : State.SubjectSafe ports state) {output : Scoped.OutputId}
    {subject payload : Scoped.Origin}
    (member : Scoped.Offer.output output subject payload ∈ state.offers) :
    AllowedSubject ports (.output output) (some subject) :=
  safe _ member

theorem State.SubjectSafe.input {k : ℕ} {ports : Ports k} {state : Scoped.State}
    (safe : State.SubjectSafe ports state) {input : Scoped.InputId} {subject : Scoped.Origin}
    (member : Scoped.Offer.input input subject ∈ state.offers) :
    AllowedSubject ports (.input input) (some subject) :=
  safe _ member

theorem State.subject_safe_merge_iff {k : ℕ} (ports : Ports k)
    (left right : Scoped.State) :
    State.SubjectSafe ports (left.merge right) ↔
      State.SubjectSafe ports left ∧ State.SubjectSafe ports right := by
  constructor
  · intro safe
    constructor
    · intro offer member
      apply safe offer
      rw [Scoped.State.offers_merge]
      exact Finset.mem_union.mpr (Or.inl member)
    · intro offer member
      apply safe offer
      rw [Scoped.State.offers_merge]
      exact Finset.mem_union.mpr (Or.inr member)
  · rintro ⟨leftSafe, rightSafe⟩ offer member
    rw [Scoped.State.offers_merge] at member
    rcases Finset.mem_union.mp member with member | member
    · exact leftSafe offer member
    · exact rightSafe offer member

theorem State.Safe.subject_safe {k : ℕ} {ports : Ports k} {state : Scoped.State}
    (safe : State.Safe ports state) : State.SubjectSafe ports state := by
  intro offer member
  obtain ⟨closure, active, rfl⟩ := Scoped.State.mem_offers.mp member
  have checked := safe closure active
  cases closure with
  | silent => trivial
  | output => exact checked.1
  | input => exact checked.1

theorem Valid.subject_safe {k : ℕ} {ports : Ports k} {source : Scoped.Source}
    (valid : Valid ports source) : Source.SubjectSafe ports source := by
  intro word after path
  exact (path_safe path (Source.initial_safe source valid)).subject_safe

/-- A raw rendezvous witnesses a common resolved subject and its exact port association. -/
theorem Step.subject_safe_subject {k : ℕ} {ports : Ports k} {before after : Scoped.State}
    {output : Scoped.OutputId} {input : Scoped.InputId}
    (step : Scoped.Step before (.communicate output input) after)
    (safe : State.SubjectSafe ports before) :
    ∃ subject payload,
      Scoped.Offer.output output subject payload ∈ before.offers ∧
      Scoped.Offer.input input subject ∈ before.offers ∧
      ∀ i, (output = (ports i).producer ∨ input = (ports i).consumer) →
        subject = (ports i).origin := by
  cases step with
  | communicate output input subject payload receiver left right sender recipient frame matching =>
    have outputMember : Scoped.Offer.output output (sender subject) (sender payload) ∈
        (((Scoped.State.pending (.output output subject payload left sender)).merge
          (Scoped.State.pending (.input input receiver right recipient))).merge frame).offers := by
      simp [Scoped.State.offers, Scoped.State.merge, Scoped.State.pending, Scoped.Closure.offer]
    have inputMember : Scoped.Offer.input input (sender subject) ∈
        (((Scoped.State.pending (.output output subject payload left sender)).merge
          (Scoped.State.pending (.input input receiver right recipient))).merge frame).offers := by
      simp [Scoped.State.offers, Scoped.State.merge, Scoped.State.pending, Scoped.Closure.offer, matching]
    refine ⟨sender subject, sender payload, outputMember, inputMember, ?_⟩
    intro i named
    rcases named with producer | consumer
    · exact (AllowedSubject.output_subject_iff (safe.output outputMember) i).mp producer
    · exact (AllowedSubject.input_subject_iff (safe.input inputMember) i).mp consumer

/-- Each raw communication uses both designated endpoints or neither one. -/
theorem Step.subject_safe_pair {k : ℕ} {ports : Ports k} {before after : Scoped.State}
    {output : Scoped.OutputId} {input : Scoped.InputId}
    (step : Scoped.Step before (.communicate output input) after)
    (safe : State.SubjectSafe ports before) (i : Fin k) :
    output = (ports i).producer ↔ input = (ports i).consumer := by
  obtain ⟨subject, payload, outputMember, inputMember, _⟩ := Step.subject_safe_subject step safe
  rw [AllowedSubject.output_subject_iff (safe.output outputMember) i,
    AllowedSubject.input_subject_iff (safe.input inputMember) i]

end Minerva.Process.Scoped.Completion

/-- info: 'Minerva.Process.Scoped.Completion.State.SubjectSafe.output' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Completion.State.SubjectSafe.output

/-- info: 'Minerva.Process.Scoped.Completion.State.SubjectSafe.input' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Completion.State.SubjectSafe.input

/-- info: 'Minerva.Process.Scoped.Completion.State.subject_safe_merge_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Completion.State.subject_safe_merge_iff

/-- info: 'Minerva.Process.Scoped.Completion.State.Safe.subject_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Completion.State.Safe.subject_safe

/-- info: 'Minerva.Process.Scoped.Completion.Valid.subject_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Completion.Valid.subject_safe

/-- info: 'Minerva.Process.Scoped.Completion.Step.subject_safe_subject' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Completion.Step.subject_safe_subject

/-- info: 'Minerva.Process.Scoped.Completion.Step.subject_safe_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Completion.Step.subject_safe_pair
