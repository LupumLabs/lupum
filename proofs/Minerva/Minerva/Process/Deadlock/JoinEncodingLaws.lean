import Minerva.Process.Deadlock.JoinEncoding

/-!
# Mixed wait laws for encoded processes

Exact step correspondence carries executions in both directions. Completion
linearity and balanced guards are needed for cycle diagnosis, not for encoding
or the bisimulation itself. These laws relate models, not Rust source programs.
-/

namespace Minerva.Process.Deadlock.JoinEncoding

open MinervaOrder.Spine
open Minerva.Process.Scoped (Origin expose)
open Minerva.Process.Deadlock.Encoding (TokensOnly)

section Reach

variable {L Θ : Type*} [DecidableEq L] [DecidableEq Θ] [Fintype L] [Fintype Θ]
  {ch : L ⊕ Θ → Origin} {P : Θ → List (Join.Op L Θ)}

/-- Every model execution has a related scoped execution. -/
theorem Represents.reach {s s' : Join.State L Θ} {σ : Scoped.State}
    (hr : Represents ch P s σ) (h : Join.system.Reach s s') :
    ∃ σ', Scoped.system.Reach σ σ' ∧ Represents ch P s' σ' := by
  induction h with
  | refl => exact ⟨σ, LTS.Reach.refl _ σ, hr⟩
  | tail _ hm ih =>
    obtain ⟨σ₁, hσ₁, hr₁⟩ := ih
    obtain ⟨i, hi⟩ := hm
    obtain ⟨a, σ₂, hσ₂, hr₂⟩ := hr₁.forward hi
    exact ⟨σ₂, hσ₁.tail hσ₂, hr₂⟩

/-- Under valid releases, every scoped execution has a related model execution. -/
theorem Represents.reach_back (hch : Function.Injective ch) (wf : Join.WF P)
    {s : Join.State L Θ} {σ σ' : Scoped.State} (hr : Represents ch P s σ)
    (h : Scoped.system.Reach σ σ') :
    ∃ s', Join.system.Reach s s' ∧ Represents ch P s' σ' := by
  have h' := (LTS.relabel_reach_iff Scoped.system (fun _ => ()) σ σ').mpr h
  obtain ⟨s', hs', hr'⟩ := (bisimulation hch wf).2.reach hr h'
  exact ⟨s', (LTS.relabel_reach_iff Join.system (fun _ => ()) s s').mp hs', hr'⟩

end Reach

section Laws

variable {k m : ℕ} {P : Fin m → List (Join.Op (Fin k) (Fin m))}

/-- The encoded system is deadlock free exactly when no reachable mixed cycle exists. -/
theorem encode_deadlockFree_iff_no_waitCycle (wf : Join.WF P) (bal : Join.Balanced P)
    (lin : Join.JoinLinear P) :
    DeadlockFree Scoped.system TokensOnly (expose (encode P) Fin.elim0) ↔
      Join.system.interior (fun t => ¬Join.WaitCycle t) (Join.root P) :=
  (deadlockFree_encode_iff wf).symm.trans (Join.deadlockFree_iff_no_waitCycle wf bal lin)

/-- Every reachable stuck encoded state represents a reachable mixed wait cycle. -/
theorem encode_stuck_waitCycle (wf : Join.WF P) (bal : Join.Balanced P)
    (lin : Join.JoinLinear P) {σ : Scoped.State}
    (hσ : Scoped.system.Reach (expose (encode P) Fin.elim0) σ)
    (hstuck : Stuck Scoped.system TokensOnly σ) :
    ∃ s, Join.system.Reach (Join.root P) s ∧ Represents resourceOrigin P s σ ∧
      Join.WaitCycle s := by
  obtain ⟨s, hs, hr⟩ := (represents_encode P).reach_back
    (resourceOrigin_injective (k := k) (m := m)) wf hσ
  refine ⟨s, hs, hr, Join.stuck_waitCycle wf bal lin hs ?_⟩
  exact (stuck_iff (resourceOrigin_injective (k := k) (m := m)) wf hr).mpr hstuck

end Laws

end Minerva.Process.Deadlock.JoinEncoding

/-- info: 'Minerva.Process.Deadlock.JoinEncoding.Represents.reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.JoinEncoding.Represents.reach

/-- info: 'Minerva.Process.Deadlock.JoinEncoding.Represents.reach_back' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.JoinEncoding.Represents.reach_back

/-- info: 'Minerva.Process.Deadlock.JoinEncoding.encode_deadlockFree_iff_no_waitCycle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.JoinEncoding.encode_deadlockFree_iff_no_waitCycle

/-- info: 'Minerva.Process.Deadlock.JoinEncoding.encode_stuck_waitCycle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.JoinEncoding.encode_stuck_waitCycle
