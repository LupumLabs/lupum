import Minerva.Verification.KripkeQuiver.Terminal
import Minerva.Verification.KripkeQuiver.RootedWord

/-! Actual endpoint classification retains rooted execution evidence.
    Policy refusal classifies a reachable modeled terminal, not native deadlock. -/

namespace Minerva.Verification.KripkeQuiver

open Aeneas Aeneas.Std Result
open minerva

variable {M F S Action E R : Type} {V A CAP : Std.Usize}

/-- The exact rooted word and its actual endpoint verdict remain associated. -/
structure RootedTerminalWitness (MI : kripke.Model M S Action E)
    (AE : core.cmp.Eq Action) (FI : kripke.Final F S R)
    (view : View M S Action E V A) (finality : F)
    (source requested initialInspections : Std.Usize) (word : Slice Std.Usize)
    (root : potentia.quiver.Vertex S V A) (execution : Execution M S Action E V A CAP)
    (verdict : kripke_quiver.Terminal R) : Prop where
  rooted : RootedWordWitness MI view source requested initialInspections word root execution
  classified : kripke_quiver.ClosedView.terminal_at MI AE FI view execution.path.target finality =
    ok (some verdict)
  endpoint : ∃ state, view.quiver.vertices.val[execution.path.target.val]? = some state ∧
    Kripke.Reachable MI view.model state ∧ TerminalMeaning MI FI view.model finality state verdict

/-- Complete admission gives meaning to the verdict at the actual returned path target. -/
theorem rooted_terminal_witness (MI : kripke.Model M S Action E)
    (AE : core.cmp.Eq Action) (FI : kripke.Final F S R)
    (view : View M S Action E V A) (finality : F) (rowInspections : Std.Usize)
    (admitted : AdmissionWitness MI view rowInspections)
    (source requested initialInspections : Std.Usize) (word : Slice Std.Usize)
    (root : potentia.quiver.Vertex S V A) (execution : Execution M S Action E V A CAP)
    (rooted : RootedWordWitness MI view source requested initialInspections word root execution)
    (verdict : kripke_quiver.Terminal R)
    (returned : kripke_quiver.ClosedView.terminal_at MI AE FI view execution.path.target finality =
      ok (some verdict)) :
    RootedTerminalWitness MI AE FI view finality source requested initialInspections word root
      execution verdict := by
  obtain ⟨_, state, _, stateRead, _, _, _, _, reachable⟩ := rooted.endpoints
  exact ⟨rooted, returned, state, stateRead, reachable,
    terminal_at_semantic MI AE FI view finality rowInspections admitted execution.path.target state
      verdict stateRead returned⟩

/-- A normal nonfinal verdict retains reachability, terminality and the exact policy refusal. -/
theorem RootedTerminalWitness.nonfinal (MI : kripke.Model M S Action E)
    (AE : core.cmp.Eq Action) (FI : kripke.Final F S R)
    (view : View M S Action E V A) (finality : F)
    (source requested initialInspections : Std.Usize) (word : Slice Std.Usize)
    (root : potentia.quiver.Vertex S V A) (execution : Execution M S Action E V A CAP) (refusal : R)
    (witness : RootedTerminalWitness MI AE FI view finality source requested initialInspections word
      root execution (.NonFinal refusal)) :
    ∃ state, view.quiver.vertices.val[execution.path.target.val]? = some state ∧
      Kripke.Reachable MI view.model state ∧ (Kripke.enumerated MI view.model).Terminal state ∧
      FI.accepts finality state = ok (.Err refusal) := by
  obtain ⟨state, stateRead, reachable, terminal, refused⟩ := witness.endpoint
  exact ⟨state, stateRead, reachable, terminal, refused⟩

/-- A normal final verdict retains reachability, terminality and exact policy acceptance. -/
theorem RootedTerminalWitness.final (MI : kripke.Model M S Action E)
    (AE : core.cmp.Eq Action) (FI : kripke.Final F S R)
    (view : View M S Action E V A) (finality : F)
    (source requested initialInspections : Std.Usize) (word : Slice Std.Usize)
    (root : potentia.quiver.Vertex S V A) (execution : Execution M S Action E V A CAP)
    (witness : RootedTerminalWitness MI AE FI view finality source requested initialInspections word
      root execution .Final) :
    ∃ state, view.quiver.vertices.val[execution.path.target.val]? = some state ∧
      Kripke.Reachable MI view.model state ∧ (Kripke.enumerated MI view.model).Terminal state ∧
      Kripke.Accepts FI finality state := by
  obtain ⟨state, stateRead, reachable, terminal, accepted⟩ := witness.endpoint
  exact ⟨state, stateRead, reachable, terminal, accepted⟩

end Minerva.Verification.KripkeQuiver

/-- info: 'Minerva.Verification.KripkeQuiver.rooted_terminal_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.rooted_terminal_witness

/-- info: 'Minerva.Verification.KripkeQuiver.RootedTerminalWitness.nonfinal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.RootedTerminalWitness.nonfinal

/-- info: 'Minerva.Verification.KripkeQuiver.RootedTerminalWitness.final' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.RootedTerminalWitness.final
