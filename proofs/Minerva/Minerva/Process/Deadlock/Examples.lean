import Minerva.Process.Deadlock.Basic

/-!
# Designation and composition exhibits

Small carriers show which premises of `Deadlock.Basic` are necessary. These are
semantic witnesses, not claims about a Rust source program.
-/

namespace Minerva.Process.Deadlock.Examples

open MinervaOrder.Spine

/-- One state and no step. -/
abbrev halt : LTS (Fin 1) Unit := ⟨fun _ _ _ => False⟩

/-- One state with a self-loop. -/
abbrev spin : LTS (Fin 1) Unit := ⟨fun _ _ _ => True⟩

/-- A self-loop at `0` and an exit to the terminal state `1`. -/
abbrev exit : LTS (Fin 2) Unit := ⟨fun p _ _ => p = 0⟩

private theorem halt_terminal : halt.Terminal 0 := fun _ _ h => h

private theorem spin_deadlockFree : DeadlockFree spin (fun _ => False) 0 :=
  fun t _ hterm => hterm () t trivial

/-- One bisimulation, two designations: transport needs agreement on the designation. -/
theorem designation_is_needed :
    Bisimulation halt halt Eq ∧ DeadlockFree halt (fun _ => True) 0 ∧
      ¬DeadlockFree halt (fun _ => False) 0 :=
  ⟨bisimulation_eq halt, fun _ _ _ => trivial, fun h => h (LTS.Reach.refl halt 0) halt_terminal⟩

/-- Deadlock freedom of the simulating system does not pass to the simulated system. -/
theorem simulation_does_not_reflect :
    Simulation halt spin (fun _ _ => True) ∧ DeadlockFree spin (fun _ => False) 0 ∧
      ¬DeadlockFree halt (fun _ => False) 0 :=
  ⟨fun _ _ _ _ _ h => h.elim, spin_deadlockFree,
    fun h => h (LTS.Reach.refl halt 0) halt_terminal⟩

/-- Deadlock freedom of the simulated system does not pass to the simulating system. -/
theorem simulation_does_not_preserve :
    Simulation spin exit (fun _ q => q = 0) ∧ DeadlockFree spin (fun _ => False) 0 ∧
      ¬DeadlockFree exit (fun _ => False) 0 := by
  refine ⟨fun _ q hq _ _ _ => ⟨0, hq, rfl⟩, spin_deadlockFree, fun h => ?_⟩
  exact h (LTS.Reach.single (show exit.step 0 () 1 from rfl))
    (fun _ _ (h : (1 : Fin 2) = 0) => absurd h (by decide))

/-- Deadlock freedom without `MustComplete` gives no final completion. -/
theorem divergence_without_completion :
    DeadlockFree spin (fun _ => False) 0 ∧ ¬spin.MustComplete 0 ∧
      ¬spin.interior (HasFinalCompletion spin (fun _ => False)) 0 := by
  refine ⟨spin_deadlockFree, ?_, fun h => ?_⟩
  · have never : ∀ x, spin.MustComplete x → False := by
      intro x hx
      unfold LTS.MustComplete at hx
      induction hx with
      | intro x _ ih => exact ih x ⟨(), trivial⟩
    exact never 0
  · obtain ⟨_, _, _, hfalse⟩ := h (LTS.Reach.refl spin 0)
    exact hfalse

/-- Labels: `0` output on `a`, `1` input on `a`, `2` silent, `3` input on `b`. -/
abbrev sendA : LTS (Fin 2) (Fin 4) := ⟨fun p c q => p = 0 ∧ c = 0 ∧ q = 1⟩

/-- A receiver on the other channel. -/
abbrev receiveB : LTS (Fin 2) (Fin 4) := ⟨fun p c q => p = 0 ∧ c = 3 ∧ q = 1⟩

/-- Output on `a` meets input on `a` in a silent step. -/
abbrev handshake : Fin 4 → Fin 4 → Option (Fin 4)
  | 0, 1 => some 2
  | _, _ => none

/-- The closed product: synchronized silent steps only. -/
abbrev closedProduct : LTS (Fin 2 × Fin 2) (Fin 4) :=
  ⟨fun x c y => c = 2 ∧ (sync sendA receiveB handshake).step x c y⟩

/-- Both components are done. -/
abbrev bothDone (x : Fin 2 × Fin 2) : Prop := x.1 = 1 ∧ x.2 = 1

private theorem component_deadlockFree {T : LTS (Fin 2) (Fin 4)} {c : Fin 4}
    (hstep : T.step 0 c 1) : DeadlockFree T (· = 1) 0 := by
  intro t _ hterm
  by_contra hne
  have ht : t = 0 := by omega
  exact hterm c 1 (ht ▸ hstep)

/-- Restriction to synchronized labels breaks composition: each component and the
unrestricted product are deadlock free, but the closed product is stuck at its root.
In the other direction, `MinervaOrder.Spine.Counter.closed_components_open_product`
concerns terminality on silent labels only: two components with no silent step
synchronize into a silent step. Those components are not `Stuck`. -/
theorem restriction_creates_deadlock :
    DeadlockFree sendA (· = 1) 0 ∧ DeadlockFree receiveB (· = 1) 0 ∧
      DeadlockFree (sync sendA receiveB handshake) bothDone (0, 0) ∧
      Stuck closedProduct bothDone (0, 0) ∧ ¬DeadlockFree closedProduct bothDone (0, 0) := by
  have hsend : DeadlockFree sendA (· = 1) 0 := component_deadlockFree ⟨rfl, rfl, rfl⟩
  have hreceive : DeadlockFree receiveB (· = 1) 0 := component_deadlockFree ⟨rfl, rfl, rfl⟩
  have hstuck : Stuck closedProduct bothDone (0, 0) := by
    refine ⟨?_, by decide⟩
    rintro c ⟨x, y⟩ ⟨rfl, hstep⟩
    rcases hstep with ⟨⟨_, h, _⟩, _⟩ | ⟨⟨_, h, _⟩, _⟩ | ⟨a, b, hab, ⟨_, rfl, _⟩, ⟨_, rfl, _⟩⟩
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact absurd hab (by decide)
  exact ⟨hsend, hreceive, deadlockFree_sync handshake hsend hreceive, hstuck,
    fun h => hstuck.2 (h (LTS.Reach.refl closedProduct (0, 0)) hstuck.1)⟩

end Minerva.Process.Deadlock.Examples

/-- info: 'Minerva.Process.Deadlock.Examples.designation_is_needed' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Examples.designation_is_needed

/-- info: 'Minerva.Process.Deadlock.Examples.simulation_does_not_reflect' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Examples.simulation_does_not_reflect

/-- info: 'Minerva.Process.Deadlock.Examples.simulation_does_not_preserve' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Examples.simulation_does_not_preserve

/-- info: 'Minerva.Process.Deadlock.Examples.divergence_without_completion' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Examples.divergence_without_completion

/-- info: 'Minerva.Process.Deadlock.Examples.restriction_creates_deadlock' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Examples.restriction_creates_deadlock
