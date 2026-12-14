import Petri.Firing
import MinervaOrder.PetriSacrum

/-! Generated row traversal realizes ordinary firing under explicit row agreement. -/

namespace Petri

open Aeneas Aeneas.Std Result
open minerva.metis.petri
open MinervaOrder.PetriNet

theorem enabled_iff (marking pre : Slice Std.U64)
    (width : pre.val.length = marking.val.length)
    {A : Type*} (net : Net (Fin marking.val.length) A) (action : A)
    (preEq : ∀ p, net.pre p action = count pre p.val) :
    firing.enabled marking pre = ok true ↔ Enabled net (fun p => count marking p.val) action := by
  obtain ⟨result, hr, hs⟩ := enabled_spec marking pre width
  rw [hr, ok.injEq, hs]
  constructor
  · intro available p
    rw [preEq]
    exact available p.val p.isLt
  · intro enabled i hi
    simpa only [preEq] using enabled ⟨i, hi⟩

theorem prepare_firing_iff (marking pre post scratch : Slice Std.U64) (remaining : Std.U64)
    (preWidth : pre.val.length = marking.val.length)
    (postWidth : post.val.length = marking.val.length)
    (scratchWidth : scratch.val.length = marking.val.length)
    {A : Type*} (net : Net (Fin marking.val.length) A) (action : A)
    (preEq : ∀ p, net.pre p action = count pre p.val)
    (postEq : ∀ p, net.post p action = count post p.val)
    (target : Fin marking.val.length → ℕ) :
    (∃ next, firing.prepare marking pre post remaining scratch = ok (.Ok (), next) ∧
      ∀ p, count next p.val = target p) ↔
      remaining ≠ 0#u64 ∧ (system net).step (fun p => count marking p.val) action target ∧
      ∀ p, target p ≤ U64.max := by
  constructor
  · rintro ⟨next, returned, targetEq⟩
    obtain ⟨available, budget, written⟩ := prepare_success_spec marking pre post scratch next remaining
      preWidth postWidth scratchWidth returned
    have enabled : Enabled net (fun p => count marking p.val) action := by
      intro p
      rw [preEq]
      exact available p.val p.isLt
    refine ⟨budget, ⟨enabled, funext fun p => ?_⟩, fun p => ?_⟩
    · rw [← targetEq p, written.before p.val p.isLt]
      simp [balance, fire, preEq, postEq]
    · rw [← targetEq p, written.before p.val p.isLt]
      exact written.representable p.val p.isLt
  · rintro ⟨budget, ⟨enabled, targetEq⟩, fits⟩
    have available : Available marking pre := by
      intro i hi
      simpa only [preEq] using enabled ⟨i, hi⟩
    have balanceEq : ∀ p : Fin marking.val.length, balance marking pre post p.val = target p := by
      intro p
      rw [targetEq]
      simp [balance, fire, preEq, postEq]
    have fits' : ∀ i, i < marking.val.length → balance marking pre post i ≤ U64.max := by
      intro i hi
      rw [balanceEq ⟨i, hi⟩]
      exact fits ⟨i, hi⟩
    obtain ⟨next, returned, written⟩ := prepare_success marking pre post scratch remaining
      preWidth postWidth scratchWidth available budget fits'
    exact ⟨next, returned, fun p => (written.before p.val p.isLt).trans (balanceEq p)⟩

theorem prepare_coupled_iff (marking pre post scratch : Slice Std.U64) (remaining : Std.U64)
    (preWidth : pre.val.length = marking.val.length)
    (postWidth : post.val.length = marking.val.length)
    (scratchWidth : scratch.val.length = marking.val.length)
    {A X : Type*} (net : Net (Fin marking.val.length) A) (action : A)
    (preEq : ∀ p, net.pre p action = count pre p.val)
    (postEq : ∀ p, net.post p action = count post p.val)
    (update : (Fin marking.val.length → ℕ) → X → A → X)
    (state nextState : X) (target : Fin marking.val.length → ℕ) :
    ((∃ next, firing.prepare marking pre post remaining scratch = ok (.Ok (), next) ∧
      ∀ p, count next p.val = target p) ∧
      nextState = update (fun p => count marking p.val) state action) ↔
      remaining ≠ 0#u64 ∧ (coupled net update).step
        ((fun p => count marking p.val), state) action (target, nextState) ∧
      ∀ p, target p ≤ U64.max := by
  rw [prepare_firing_iff marking pre post scratch remaining preWidth postWidth scratchWidth
    net action preEq postEq target]
  constructor
  · rintro ⟨⟨budget, ⟨enabled, markingEq⟩, fits⟩, localEq⟩
    exact ⟨budget, ⟨enabled, Prod.ext markingEq localEq⟩, fits⟩
  · rintro ⟨budget, ⟨enabled, nextEq⟩, fits⟩
    exact ⟨⟨budget, ⟨enabled, congrArg Prod.fst nextEq⟩, fits⟩, congrArg Prod.snd nextEq⟩

end Petri

/-- info: 'Petri.enabled_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.enabled_iff

/-- info: 'Petri.prepare_firing_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.prepare_firing_iff

/-- info: 'Petri.prepare_coupled_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.prepare_coupled_iff
