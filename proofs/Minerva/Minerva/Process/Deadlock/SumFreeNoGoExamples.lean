import Minerva.Process.Deadlock.SumFreeNoGo
import Minerva.Process.Deadlock.TryEncoding

/-!
# Sum-free no-go exhibits

Pins for `Deadlock.SumFreeNoGo`: the sibling contrast. In `Scoped.InputChoice` a
`choice` step discards one alternative (`Step.prefixes_discard`), so the counting law
of the sum-free calculus fails there.

* The `TryEncoding` of `W2` reaches `TokensOnly` states by runs of lengths 3 and 4.
  The success run discards the failure guard; the failure run discards the success
  guard. So `TryEncoding.bisimulation` with `final_iff` does what
  `w2_no_tokensOnly_encoding` refuses to every sum-free state.
* Hence the sibling form of `tokensOnly_length` is false.

These are semantic witnesses, not claims about a Rust source program.
-/

namespace Minerva.Process.Deadlock.SumFreeNoGoExamples

open MinervaOrder.Spine
open Minerva.Process.Scoped.InputChoice
open Minerva.Process.Deadlock.SumFreeNoGo

/-- The encoded root of `W2` reaches `TokensOnly` states by runs of lengths 3 and 4. -/
theorem w2_encode_runs :
    ∃ σ₃ σ₄ v₃ v₄, system.Path v₃ (expose (TryEncoding.encode W2) Fin.elim0) σ₃ ∧
      TokensOnly σ₃ ∧ v₃.length = 3 ∧
      system.Path v₄ (expose (TryEncoding.encode W2) Fin.elim0) σ₄ ∧
      TokensOnly σ₄ ∧ v₄.length = 4 := by
  have hb := TryEncoding.bisimulation (idx := Fin.val) (TryEncoding.channels_origin 1) w2_wf
  have hr := TryEncoding.represents_encode W2
  obtain ⟨⟨s₃, p₃, -, f₃⟩, ⟨s₄, p₄, -, f₄⟩⟩ := w2_final_runs
  obtain ⟨σ₃, q₃, r₃⟩ := hb.1.path hr (path_relabel (fun _ => ()) p₃)
  obtain ⟨σ₄, q₄, r₄⟩ := hb.1.path hr (path_relabel (fun _ => ()) p₄)
  obtain ⟨v₃, k₃, l₃⟩ := path_of_relabel q₃
  obtain ⟨v₄, k₄, l₄⟩ := path_of_relabel q₄
  exact ⟨σ₃, σ₄, v₃, v₄, k₃, (TryEncoding.final_iff r₃).mp f₃, by simpa using l₃,
    k₄, (TryEncoding.final_iff r₄).mp f₄, by simpa using l₄⟩

/-- The counting law fails in the sibling: runs from one state to `TokensOnly` states
can differ in length. -/
theorem inputChoice_tokensOnly_length_fails :
    ¬∀ {σ σ₁ σ₂ : State} {w₁ w₂ : List Scoped.Action}, system.Path w₁ σ σ₁ →
      system.Path w₂ σ σ₂ → TokensOnly σ₁ → TokensOnly σ₂ → w₁.length = w₂.length := by
  intro h
  obtain ⟨_, _, _, _, k₃, t₃, l₃, k₄, t₄, l₄⟩ := w2_encode_runs
  have := h k₃ k₄ t₃ t₄
  omega

end Minerva.Process.Deadlock.SumFreeNoGoExamples

/-- info: 'Minerva.Process.Deadlock.SumFreeNoGoExamples.w2_encode_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SumFreeNoGoExamples.w2_encode_runs

/-- info: 'Minerva.Process.Deadlock.SumFreeNoGoExamples.inputChoice_tokensOnly_length_fails' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SumFreeNoGoExamples.inputChoice_tokensOnly_length_fails
