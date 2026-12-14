import MinervaOrder.OccurrenceHistory
import MinervaOrder.SpineChecked

/-!
# Checking scoped occurrence tables

The transition enumerator derives targets and ledgers from the fixed context.
Acceptance turns every decoded node into a reachable history and represents
every history exactly once. A certificate never supplies its own semantics.
-/

namespace MinervaOrder.OccurrenceHistory.Checked

open Spine

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {h : ι → ℕ}

def enumerator (C : Context h) : Spine.Checked.Enumerator (observed C) where
  successors := fun q => (available C q.1).image fun e =>
    (e, advance C q.1 e.coordinate, update C q.2 q.1 e (advance C q.1 e.coordinate))
  exact := by
    intro q e r
    simp only [Finset.mem_image, available, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨u, hu, heq⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      exact ⟨⟨hu, rfl⟩, rfl⟩
    · rintro ⟨⟨he, hs⟩, hL⟩
      exact ⟨e, he, congrArg (Prod.mk e) (Prod.ext hs (by simpa only [hs] using hL.symm))⟩

abbrev Candidate (C : Context h) (n : ℕ) :=
  Spine.Checked.Candidate (State C × Ledger C) (Increment C) n

abbrev Accepted {C : Context h} {n : ℕ} (raw : Candidate C n) :=
  Spine.Checked.Accepted (enumerator C) (initial C) raw

def check {C : Context h} {n : ℕ} (raw : Candidate C n) (limits : Spine.Checked.Limits) :=
  Spine.Checked.check (enumerator C) (initial C) raw limits

namespace Accepted

variable {C : Context h} {n : ℕ} {raw : Candidate C n}

def history (checked : Accepted raw) (i : Fin (n + 1)) : History C :=
  ⟨raw.decode i, checked.decoded_reachable i⟩

theorem history_injective (checked : Accepted raw) : Function.Injective checked.history := by
  intro i j heq
  exact checked.unique i j (congrArg Subtype.val heq)

theorem history_surjective (checked : Accepted raw) : Function.Surjective checked.history := by
  intro q
  have hq : (observed C).Reach (raw.decode 0) q.1 := by
    simpa only [checked.initial_eq] using q.2
  obtain ⟨i, _, hi⟩ := ((Spine.Checked.Accepted.presentation checked).reach_iff (0 : Fin (n + 1)) q.1).mp hq
  exact ⟨i, Subtype.ext hi⟩

/-- Node identity is the full selected history, including the offer/loss ledger. -/
noncomputable def equivalence (checked : Accepted raw) : Fin (n + 1) ≃ History C :=
  Equiv.ofBijective checked.history ⟨checked.history_injective, checked.history_surjective⟩

def presentation (checked : Accepted raw) : Closed (History.transition C) where
  size := n + 1
  decode := checked.history
  out := raw.out
  sound := (Spine.Checked.Accepted.presentation checked).sound
  complete := by
    intro i e q hs
    obtain ⟨j, hj, heq⟩ := (Spine.Checked.Accepted.presentation checked).complete i e q.1 hs
    exact ⟨j, hj, Subtype.ext heq⟩

theorem step_iff (checked : Accepted raw) (i j : Fin (n + 1)) (e : Increment C) :
    (e, j) ∈ raw.out i ↔ (History.transition C).step (checked.history i) e (checked.history j) := by
  constructor
  · exact (Spine.Checked.Accepted.presentation checked).sound i e j
  · intro hs
    obtain ⟨k, hk, heq⟩ := (Spine.Checked.Accepted.presentation checked).complete i e (raw.decode j) hs
    exact checked.unique k j heq ▸ hk

end Accepted

end MinervaOrder.OccurrenceHistory.Checked

/-- info: 'MinervaOrder.OccurrenceHistory.Checked.Accepted.history_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OccurrenceHistory.Checked.Accepted.history_injective

/-- info: 'MinervaOrder.OccurrenceHistory.Checked.Accepted.history_surjective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OccurrenceHistory.Checked.Accepted.history_surjective

/-- info: 'MinervaOrder.OccurrenceHistory.Checked.Accepted.step_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OccurrenceHistory.Checked.Accepted.step_iff
