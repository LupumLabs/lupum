import Minerva.Process.Passage.Basic
import MinervaOrder.SpineProgress

/-!
# Final states and deadlock freedom

A final designation is a predicate on states. It marks the terminal states that
count as completion. A stuck state is terminal and not final. Deadlock freedom
from a root is the interior of "terminal implies final": every reachable state
is final or has a step. Passage acceptance is one designation (`accepted`).

The designation is data beside the step relation. A bisimulation transports
stuckness and deadlock freedom when related terminal states agree on the
designation. Under `MustComplete`, deadlock freedom is the final refinement of
`FutureMay`. The unrestricted `sync` product keeps deadlock freedom under the
conjunctive designation; a product restricted to synchronized labels can lose
it (`Examples.restriction_creates_deadlock`).

These are model-level theorems over `MinervaOrder.Spine.LTS`. They make no
claim about a Rust source program.
-/

namespace Minerva.Process.Deadlock

open MinervaOrder.Spine

variable {S S' A B O R : Type*}

/-- Terminal and not final. -/
def Stuck (T : LTS S A) (final : S → Prop) (s : S) : Prop :=
  T.Terminal s ∧ ¬final s

/-- Every terminal state reachable from the root is final. -/
def DeadlockFree (T : LTS S A) (final : S → Prop) (s : S) : Prop :=
  ∀ ⦃t⦄, T.Reach s t → T.Terminal t → final t

/-- A final terminal state is reachable. The final refinement of `HasCompletion`. -/
def HasFinalCompletion (T : LTS S A) (final : S → Prop) (s : S) : Prop :=
  ∃ z, T.Reach s z ∧ T.Terminal z ∧ final z

/-- Passage acceptance as a final designation. -/
def accepted (accept : S → Option O) (s : S) : Prop :=
  (accept s).isSome

variable {T : LTS S A} {final : S → Prop} {s t : S}

/-- Deadlock freedom is the interior of "terminal implies final". -/
theorem deadlockFree_iff_interior :
    DeadlockFree T final s ↔ T.interior (fun t => T.Terminal t → final t) s :=
  Iff.rfl

/-- The progress form: every reachable state is final or has a step. -/
theorem deadlockFree_iff_progress :
    DeadlockFree T final s ↔ ∀ ⦃t⦄, T.Reach s t → final t ∨ ∃ a u, T.step t a u := by
  constructor
  · intro h t ht
    by_cases hterm : T.Terminal t
    · exact Or.inl (h ht hterm)
    · right
      simpa only [LTS.Terminal, not_forall, not_not] using hterm
  · intro h t ht hterm
    rcases h ht with hfinal | ⟨a, u, hu⟩
    · exact hfinal
    · exact absurd hu (hterm a u)

/-- Deadlock freedom is the absence of a reachable stuck state. -/
theorem deadlockFree_iff_not_closure_stuck :
    DeadlockFree T final s ↔ ¬T.closure (Stuck T final) s := by
  rw [LTS.not_closure_iff]
  constructor
  · rintro h t ht ⟨hterm, hnot⟩
    exact hnot (h ht hterm)
  · intro h t ht hterm
    by_contra hnot
    exact h ht ⟨hterm, hnot⟩

/-- Deadlock freedom persists along reachability. -/
theorem DeadlockFree.reach (h : DeadlockFree T final s) (hst : T.Reach s t) :
    DeadlockFree T final t :=
  fun _ htu hu => h (hst.trans htu) hu

/-- A rejected terminal sender is exactly a stuck sender under `accepted`. -/
theorem stuck_accepted_iff {U : LTS R B} (accept : S → Option O) (receive : O → R) (s : S) :
    Stuck T (accepted accept) s ↔ (Passage.system T U accept receive).Terminal (.upstream s) := by
  simp [Passage.upstream_terminal_iff, Stuck, accepted]

/-! ## Transport -/

section Transport

variable {U : LTS S' A} {R : S → S' → Prop} {final' : S' → Prop}

/-- Stuckness transports when related terminal states agree on the designation. -/
theorem bisimulation_stuck_iff (h : Bisimulation T U R)
    (agree : ∀ p q, R p q → T.Terminal p → (final p ↔ final' q)) {p : S} {q : S'}
    (hpq : R p q) : Stuck T final p ↔ Stuck U final' q := by
  constructor
  · rintro ⟨hp, hnot⟩
    exact ⟨(h.terminal_iff hpq).mp hp, fun hq => hnot ((agree p q hpq hp).mpr hq)⟩
  · rintro ⟨hq, hnot⟩
    have hp := (h.terminal_iff hpq).mpr hq
    exact ⟨hp, fun hp' => hnot ((agree p q hpq hp).mp hp')⟩

/-- Deadlock freedom transports under the same agreement. -/
theorem bisimulation_deadlockFree_iff (h : Bisimulation T U R)
    (agree : ∀ p q, R p q → T.Terminal p → (final p ↔ final' q)) {p : S} {q : S'}
    (hpq : R p q) : DeadlockFree T final p ↔ DeadlockFree U final' q := by
  refine h.interior_iff (fun p q hpq => ?_) hpq
  constructor
  · intro hp hq
    have hp' := (h.terminal_iff hpq).mpr hq
    exact (agree p q hpq hp').mp (hp hp')
  · intro hq hp
    exact (agree p q hpq hp).mpr (hq ((h.terminal_iff hpq).mp hp))

end Transport

/-! ## Progress -/

/-- The trivial designation recovers `HasCompletion`. -/
theorem hasFinalCompletion_true_iff :
    HasFinalCompletion T (fun _ => True) s ↔ T.HasCompletion s := by
  constructor
  · rintro ⟨z, hz, hterm, -⟩
    exact ⟨z, hz, hterm⟩
  · rintro ⟨z, hz, hterm⟩
    exact ⟨z, hz, hterm, trivial⟩

private theorem eq_of_terminal_reach (hs : T.Terminal s) (h : T.Reach s t) : t = s := by
  induction h with
  | refl => rfl
  | tail _ hm ih =>
    subst ih
    exact absurd hm hs.not_move

/-- A final completion from every reachable state implies deadlock freedom. -/
theorem deadlockFree_of_interior_hasFinalCompletion
    (h : T.interior (HasFinalCompletion T final) s) : DeadlockFree T final s := by
  intro t ht hterm
  obtain ⟨z, hz, -, hfinal⟩ := h ht
  exact eq_of_terminal_reach hterm hz ▸ hfinal

/-- Under `MustComplete`, deadlock freedom is exactly a final completion from every
reachable state. With the trivial designation this is `MustComplete.futureMay`. -/
theorem deadlockFree_iff_interior_hasFinalCompletion (hs : T.MustComplete s) :
    DeadlockFree T final s ↔ T.interior (HasFinalCompletion T final) s := by
  refine ⟨fun h t ht => ?_, deadlockFree_of_interior_hasFinalCompletion⟩
  obtain ⟨z, hz, hterm⟩ := (hs.reach ht).hasCompletion
  exact ⟨z, hz, hterm, h (ht.trans hz) hterm⟩

/-! ## Unrestricted synchronization -/

section Sync

variable {U : LTS S' A} {final' : S' → Prop} {comm : A → A → Option A}

private theorem sync_reach {p : S} {q : S'} {x : S × S'}
    (h : (sync T U comm).Reach (p, q) x) : T.Reach p x.1 ∧ U.Reach q x.2 := by
  induction h with
  | refl => exact ⟨LTS.Reach.refl T p, LTS.Reach.refl U q⟩
  | tail _ hm ih =>
    obtain ⟨c, hc⟩ := hm
    rcases hc with ⟨hT, hU⟩ | ⟨hU, hT⟩ | ⟨a, b, -, hT, hU⟩
    · exact ⟨ih.1.tail hT, hU ▸ ih.2⟩
    · exact ⟨hT ▸ ih.1, ih.2.tail hU⟩
    · exact ⟨ih.1.tail hT, ih.2.tail hU⟩

private theorem sync_terminal {x : S × S'} (h : (sync T U comm).Terminal x) :
    T.Terminal x.1 ∧ U.Terminal x.2 :=
  ⟨fun a p hp => h a (p, x.2) (Or.inl ⟨hp, rfl⟩),
    fun a q hq => h a (x.1, q) (Or.inr (Or.inl ⟨hq, rfl⟩))⟩

/-- Interleaving cannot block: deadlock freedom composes through `sync` under the
conjunctive designation. A product restricted to synchronized labels can be stuck
(`Examples.restriction_creates_deadlock`). In the other direction,
`MinervaOrder.Spine.Counter.closed_components_open_product` concerns terminality on
silent labels only: two components with no silent step synchronize into a silent step.
Those components are not `Stuck`. -/
theorem deadlockFree_sync (comm : A → A → Option A) {p : S} {q : S'}
    (hT : DeadlockFree T final p) (hU : DeadlockFree U final' q) :
    DeadlockFree (sync T U comm) (fun x => final x.1 ∧ final' x.2) (p, q) := by
  intro x hx hterm
  obtain ⟨hp, hq⟩ := sync_reach hx
  obtain ⟨hx₁, hx₂⟩ := sync_terminal hterm
  exact ⟨hT hp hx₁, hU hq hx₂⟩

end Sync

end Minerva.Process.Deadlock

/-- info: 'Minerva.Process.Deadlock.deadlockFree_iff_interior' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.deadlockFree_iff_interior

/-- info: 'Minerva.Process.Deadlock.deadlockFree_iff_progress' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.deadlockFree_iff_progress

/-- info: 'Minerva.Process.Deadlock.deadlockFree_iff_not_closure_stuck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.deadlockFree_iff_not_closure_stuck

/-- info: 'Minerva.Process.Deadlock.DeadlockFree.reach' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.DeadlockFree.reach

/-- info: 'Minerva.Process.Deadlock.stuck_accepted_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.stuck_accepted_iff

/-- info: 'Minerva.Process.Deadlock.bisimulation_stuck_iff' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.bisimulation_stuck_iff

/-- info: 'Minerva.Process.Deadlock.bisimulation_deadlockFree_iff' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.bisimulation_deadlockFree_iff

/-- info: 'Minerva.Process.Deadlock.hasFinalCompletion_true_iff' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.hasFinalCompletion_true_iff

/-- info: 'Minerva.Process.Deadlock.deadlockFree_of_interior_hasFinalCompletion' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.deadlockFree_of_interior_hasFinalCompletion

/-- info: 'Minerva.Process.Deadlock.deadlockFree_iff_interior_hasFinalCompletion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.deadlockFree_iff_interior_hasFinalCompletion

/-- info: 'Minerva.Process.Deadlock.deadlockFree_sync' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.deadlockFree_sync
