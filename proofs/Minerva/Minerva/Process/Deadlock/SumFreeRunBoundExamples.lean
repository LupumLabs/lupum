import Minerva.Process.Deadlock.SumFreeRunBound

/-!
# The run-bound example

Pin for `SumFreeRunBound`. The source RB has r → f with f final and r → x → y with y
terminal and not final. It passes the counting law (one final run, of length 1) and fails the
run bound (a run of length 2), so no sum-free state realizes it under `TokensOnly`
(`rb_not_realized`).

These are semantic witnesses, not claims about a Rust source program.
-/

namespace Minerva.Process.Deadlock.SumFreeNoGoExamples

open MinervaOrder.Spine
open Minerva.Process.Deadlock.SumFreeNoGo

/-- The run-bound example: r → f with f final, r → x → y with y terminal. -/
inductive RB
  | r | f | x | y
  deriving DecidableEq

/-- The steps of RB. -/
inductive RBStep : RB → Unit → RB → Prop
  | rf : RBStep .r () .f
  | rx : RBStep .r () .x
  | xy : RBStep .x () .y

/-- RB as a transition system. -/
def rbSystem : LTS RB Unit := ⟨RBStep⟩

/-- It satisfies the counting law (one final run, length 1) and is not realized: no
state of the sum-free calculus is erased-bisimilar to its root with `TokensOnly` agreeing
at terminal pairs. -/
theorem rb_not_realized (σ : Scoped.State) :
    ¬∃ R, Bisimulation (rbSystem.relabel fun _ => ()) (Scoped.system.relabel fun _ => ()) R ∧
      (∀ p q, R p q → rbSystem.Terminal p →
        (p = RB.f ↔ Encoding.TokensOnly q)) ∧ R RB.r σ := by
  rintro ⟨R, hb, agree, hr⟩
  have tf : rbSystem.Terminal RB.f := by
    intro a q h
    cases h
  have h₁ : rbSystem.Path [()] RB.r RB.f := LTS.Path.cons RBStep.rf (LTS.Path.nil _)
  have h₂ : rbSystem.Path [(), ()] RB.r RB.y :=
    LTS.Path.cons RBStep.rx (LTS.Path.cons RBStep.xy (LTS.Path.nil _))
  have := realized_run_bound (final := fun p => p = RB.f) tokensOnly_noResidue hb agree hr
    h₁ tf rfl h₂
  simp at this

end Minerva.Process.Deadlock.SumFreeNoGoExamples

/-- info: 'Minerva.Process.Deadlock.SumFreeNoGoExamples.rb_not_realized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SumFreeNoGoExamples.rb_not_realized
