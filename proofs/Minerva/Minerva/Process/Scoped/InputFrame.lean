import Minerva.Process.Scoped.Basic

/-!
# A control prefix among dormant receivers

An input-only frame cannot reduce by itself. One output chooses exactly one
compatible receiver; one silent prefix advances without disturbing the frame.
The equations retain the complete continuations and allocation history.
-/

namespace Minerva.Process.Scoped

def InputsOnly (closures : Multiset Closure) : Prop :=
  ∀ closure ∈ closures, ∃ (n : ℕ) (id : InputId) (subject : Fin n)
    (body : Process (n + 1)) (env : Environment n),
      closure = .input id subject body env

namespace InputsOnly

variable {inputs : Multiset Closure} (only : InputsOnly inputs)

include only

private theorem not_silent {n : ℕ} (id : SilentId) (body : Process n)
    (env : Environment n) : Closure.silent id body env ∉ inputs := by
  intro member
  obtain ⟨_, _, _, _, _, impossible⟩ := only _ member
  cases impossible

private theorem not_output {n : ℕ} (id : OutputId) (subject payload : Fin n)
    (body : Process n) (env : Environment n) :
    Closure.output id subject payload body env ∉ inputs := by
  intro member
  obtain ⟨_, _, _, _, _, impossible⟩ := only _ member
  cases impossible

theorem terminal (allocated : Multiset Origin) :
    system.Terminal ⟨inputs, allocated⟩ := by
  intro action next step
  generalize equation : (⟨inputs, allocated⟩ : State) = before at step
  cases step with
  | silent id body env frame =>
      apply only.not_silent id body env
      rw [show inputs = _ from congrArg State.active equation]
      simp [State.pending, State.merge]
  | communicate output input subject payload receiver left right sender recipient frame compatible =>
      apply only.not_output output subject payload left sender
      rw [show inputs = _ from congrArg State.active equation]
      simp [State.pending, State.merge]

theorem silent_step_iff {n : ℕ} (id : SilentId) (body : Process n)
    (env : Environment n) (allocated : Multiset Origin) (action : Action) (next : State) :
    Step ⟨.silent id body env ::ₘ inputs, allocated⟩ action next ↔
      action = .silent id ∧ next = (expose body env).merge ⟨inputs, allocated⟩ := by
  constructor
  · intro step
    generalize equation : (⟨.silent id body env ::ₘ inputs, allocated⟩ : State) = before at step
    cases step with
    | silent actual continuation environment frame =>
        have member : Closure.silent actual continuation environment ∈
            .silent id body env ::ₘ inputs := by
          rw [show .silent id body env ::ₘ inputs = _ from congrArg State.active equation]
          simp [State.pending, State.merge]
        rcases Multiset.mem_cons.mp member with same | impossible
        · cases same
          have frameEq : frame = ⟨inputs, allocated⟩ := by
            cases frame
            simp_all [State.pending, State.merge]
          exact ⟨rfl, by rw [frameEq]⟩
        · exact False.elim (only.not_silent _ _ _ impossible)
    | communicate output input subject payload receiver left right sender recipient frame compatible =>
        have member : Closure.output output subject payload left sender ∈
            .silent id body env ::ₘ inputs := by
          rw [show .silent id body env ::ₘ inputs = _ from congrArg State.active equation]
          simp [State.pending, State.merge]
        exact False.elim (only.not_output _ _ _ _ _ (by simpa using member))
  · rintro ⟨rfl, rfl⟩
    simpa [State.pending, State.merge] using Step.silent id body env ⟨inputs, allocated⟩

theorem output_step_iff {n : ℕ} (output : OutputId) (subject payload : Fin n)
    (left : Process n) (sender : Environment n) (allocated : Multiset Origin)
    (action : Action) (next : State) :
    Step ⟨.output output subject payload left sender ::ₘ inputs, allocated⟩ action next ↔
      ∃ (m : ℕ) (input : InputId) (receiver : Fin m) (right : Process (m + 1))
        (recipient : Environment m) (rest : Multiset Closure),
        inputs = .input input receiver right recipient ::ₘ rest ∧
        sender subject = recipient receiver ∧ action = .communicate output input ∧
        next = ((expose left sender).merge
          (expose right (recipient.extend (sender payload)))).merge ⟨rest, allocated⟩ := by
  constructor
  · intro step
    generalize equation :
      (⟨.output output subject payload left sender ::ₘ inputs, allocated⟩ : State) = before at step
    cases step with
    | silent id body env frame =>
        have member : Closure.silent id body env ∈
            .output output subject payload left sender ::ₘ inputs := by
          rw [show .output output subject payload left sender ::ₘ inputs = _ from
            congrArg State.active equation]
          simp [State.pending, State.merge]
        exact False.elim (only.not_silent _ _ _ (by simpa using member))
    | communicate out inp subj value recv l r send receive frame matchChannels =>
        have member : Closure.output out subj value l send ∈
            .output output subject payload left sender ::ₘ inputs := by
          rw [show .output output subject payload left sender ::ₘ inputs = _ from
            congrArg State.active equation]
          simp [State.pending, State.merge]
        rcases Multiset.mem_cons.mp member with same | impossible
        · cases same
          have active : inputs = .input inp recv r receive ::ₘ frame.active := by
            simpa [State.pending, State.merge] using congrArg State.active equation
          have origins : allocated = frame.allocated := by
            simpa [State.pending, State.merge] using congrArg State.allocated equation
          exact ⟨_, inp, recv, r, receive, frame.active, active, matchChannels, rfl,
            by cases frame; simp_all⟩
        · exact False.elim (only.not_output _ _ _ _ _ impossible)
  · rintro ⟨m, input, receiver, right, recipient, rest, rfl, compatible, rfl, rfl⟩
    simpa [State.pending, State.merge] using
      Step.communicate output input subject payload receiver left right sender recipient
        ⟨rest, allocated⟩ compatible

end InputsOnly

end Minerva.Process.Scoped

/-- info: 'Minerva.Process.Scoped.InputsOnly.terminal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.InputsOnly.terminal

/-- info: 'Minerva.Process.Scoped.InputsOnly.silent_step_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.InputsOnly.silent_step_iff

/-- info: 'Minerva.Process.Scoped.InputsOnly.output_step_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.InputsOnly.output_step_iff
