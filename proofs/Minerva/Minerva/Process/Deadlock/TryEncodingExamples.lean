import Minerva.Process.Deadlock.TryEncoding
import Minerva.Process.Deadlock.TryLocksExamples

/-!
# Try encoding exhibits

Pins for `Deadlock.TryEncoding`, on the `TryLocksExamples` programs. Lock `0` is `a`.

* Three tries race for one free token: every first step of the encoding has one
  winner, the winner is the holder in the related source state, and the next step of
  a loser is a failure on both sides.
* A try on a lock that the caller holds fails on both sides; the holder stays.
* The added try that creates a deadlock (`tryLock_creates_deadlock`) does so also in
  the encoding: the encoded root reaches a stuck state that is not `TokensOnly`.
* The parallel macro of the scoped calculus is not bisimilar to the try
  encoding after label erasure: every step of the encoding ends in a terminal state.

These are semantic witnesses, not claims about a Rust source program.
-/

namespace Minerva.Process.Deadlock.TryEncodingExamples

open MinervaOrder.Spine
open Minerva.Process.Scoped.InputChoice
open Minerva.Process.Deadlock.TryEncoding
open Minerva.Process.Deadlock.TryLocksExamples

/-! ## A race of three tries -/

theorem tries_wf : TryLocks.WF tries := (TryLocks.wf_iff tries).mpr (by decide)

/-- One winner on both sides. Each thread can win the first step of the encoding. Every
first step has one winner `i`, which holds `a` in the related source state, and every
next step of another thread `j` is the failure of `j` with the holder kept. -/
theorem encoded_tries_one_winner :
    (∀ i : Fin 3, ∃ a σ', system.step (expose (encode tries) Fin.elim0) a σ' ∧
      mover a = i.val) ∧
    ∀ a σ', system.step (expose (encode tries) Fin.elim0) a σ' →
      ∃ i : Fin 3, mover a = i.val ∧ ∃ s', s'.holder 0 = some i ∧
        Represents Fin.val freeOrigin heldOrigin tries s' σ' ∧
        ∀ j, j ≠ i → ∀ b σ'', system.step σ' b σ'' → mover b = j.val →
          Represents Fin.val freeOrigin heldOrigin tries
            ⟨Function.update s'.program j .done, s'.holder⟩ σ'' := by
  have hr := represents_encode tries
  have hch := channels_origin 1
  have hidx : Function.Injective (Fin.val : Fin 3 → ℕ) := Fin.val_injective
  have hfire : ∀ i : Fin 3, TryLocks.fire (TryLocks.root tries) i =
      some ⟨Function.update tries i (.release 0 .done),
        Function.update (fun _ => none) 0 (some i)⟩ := fun i =>
    TryLocks.fire_eq_some_iff.mpr (Or.inr (Or.inr (Or.inl ⟨0, _, _, rfl, rfl, rfl⟩)))
  refine ⟨fun i => ?_, fun a σ' h => ?_⟩
  · obtain ⟨a, σ', hσ, hmover, -⟩ := hr.forward (hfire i)
    exact ⟨a, σ', hσ, hmover⟩
  · obtain ⟨i, s', hs, hmover, -⟩ := hr.backward hch tries_wf h
    obtain ⟨s', hs, hheld, hr'⟩ :=
      race_free hidx hch tries_wf hr (l := 0) rfl (.inr ⟨_, _, rfl⟩) h hmover
    obtain rfl := Option.some.inj ((show TryLocks.fire _ i = some s' from hs).symm.trans (hfire i))
    refine ⟨i, hmover, _, hheld, hr', fun j hj b σ'' hb hbm => ?_⟩
    exact race_held hidx hch tries_wf hr' (l := 0) (y := .release 0 .done) (no := .done)
      (by simp) (by simp [Function.update_of_ne hj]) hb hbm

/-! ## A self-held try -/

/-- `heldTries` after thread `0` takes `a`: thread `0` is at a try of `a`. -/
abbrev selfHeld : TryLocks.State (Fin 1) (Fin 2) :=
  ⟨Function.update heldTries 0 (.tryLock 0 .done (.release 0 .done)),
    Function.update (fun _ => none) 0 (some 0)⟩

/-- A try on a lock that the caller holds fails on both sides. One step of the encoded
root is related to `selfHeld`. From there thread `0` has a step, and every step of
thread `0` is related to the failure branch with the holder map of `selfHeld`. -/
theorem encoded_selfHeld_fails :
    ∃ a σ, system.step (expose (encode heldTries) Fin.elim0) a σ ∧
      Represents Fin.val freeOrigin heldOrigin heldTries selfHeld σ ∧
      (∃ b σ', system.step σ b σ' ∧ mover b = 0) ∧
      ∀ b σ', system.step σ b σ' → mover b = 0 →
        Represents Fin.val freeOrigin heldOrigin heldTries
          ⟨Function.update selfHeld.program 0 (.release 0 .done), selfHeld.holder⟩ σ' := by
  have wf : TryLocks.WF heldTries := (TryLocks.wf_iff heldTries).mpr (by decide)
  have hch := channels_origin 1
  have hidx : Function.Injective (Fin.val : Fin 2 → ℕ) := Fin.val_injective
  have h0 : TryLocks.fire (TryLocks.root heldTries) 0 = some selfHeld :=
    TryLocks.fire_eq_some_iff.mpr (Or.inl ⟨0, _, rfl, rfl, rfl⟩)
  obtain ⟨a, σ, hσ, -, hr⟩ := (represents_encode heldTries).forward h0
  have h1 : TryLocks.fire selfHeld 0 =
      some ⟨Function.update selfHeld.program 0 (.release 0 .done), selfHeld.holder⟩ :=
    TryLocks.fire_eq_some_iff.mpr
      (Or.inr (Or.inr (Or.inr ⟨0, .done, _, rfl, by simp, rfl⟩)))
  obtain ⟨b, σ', hσ', hb, -⟩ := hr.forward h1
  exact ⟨a, σ, hσ, hr, ⟨b, σ', hσ', hb⟩, fun b σ' h hm =>
    race_held hidx hch wf hr (i := 0) (l := 0) (y := .done) (no := .release 0 .done)
      (by simp) rfl h hm⟩

/-! ## An added try, transported -/

/-- The deadlock of `tryBA` transports: the encoded root is not deadlock free and
reaches a stuck state, a terminal state that is not `TokensOnly`. -/
theorem encoded_tryLock_creates_deadlock :
    ¬DeadlockFree system TokensOnly (expose (encode tryBA) Fin.elim0) ∧
      system.closure (Stuck system TokensOnly) (expose (encode tryBA) Fin.elim0) := by
  obtain ⟨-, wf, -, -, -, -, hnot⟩ := tryLock_creates_deadlock
  have h := (deadlockFree_encode_iff wf).not.mp hnot
  refine ⟨h, ?_⟩
  rwa [deadlockFree_iff_not_closure_stuck, not_not] at h

/-! ## The parallel macro against the sum -/

/-- The contrast with N4. Every step of the try encoding of `oneTry` ends in a
terminal state, as in the source. The parallel macro has a step to a live state. So no
bisimulation relates the macro root and the encoded root after label erasure. -/
theorem parallelTry_not_bisimilar_encode :
    (∀ a σ', system.step (expose (encode oneTry) Fin.elim0) a σ' → system.Terminal σ') ∧
      ¬∃ R, Bisimulation (Scoped.system.relabel fun _ => ()) (system.relabel fun _ => ()) R ∧
        R (Scoped.expose parallelTry Fin.elim0) (expose (encode oneTry) Fin.elim0) := by
  have wf : TryLocks.WF oneTry := (TryLocks.wf_iff oneTry).mpr (by decide)
  have hch := channels_origin 1
  obtain ⟨hsrc, hstep, hlive, -⟩ := parallelTry_two_steps
  have henc : ∀ a σ', system.step (expose (encode oneTry) Fin.elim0) a σ' →
      system.Terminal σ' := by
    intro a σ' h
    obtain ⟨i, s', hs, -, hr'⟩ := (represents_encode oneTry).backward hch wf h
    exact (TryEncoding.terminal_iff hch wf hr').mp (hsrc i s' hs)
  refine ⟨henc, ?_⟩
  rintro ⟨R, hR, h0⟩
  obtain ⟨σ', ⟨a, ha, -⟩, hR'⟩ := hR.1 h0 ⟨_, hstep, rfl⟩
  have hterm := (LTS.relabel_terminal_iff system (fun _ => ()) σ').mpr (henc a σ' ha)
  have hσ := (Bisimulation.terminal_iff hR hR').mpr hterm
  exact hlive ((LTS.relabel_terminal_iff Scoped.system (fun _ => ()) afterSuccess).mp hσ)

end Minerva.Process.Deadlock.TryEncodingExamples

/-- info: 'Minerva.Process.Deadlock.TryEncodingExamples.encoded_tries_one_winner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.TryEncodingExamples.encoded_tries_one_winner

/-- info: 'Minerva.Process.Deadlock.TryEncodingExamples.encoded_selfHeld_fails' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.TryEncodingExamples.encoded_selfHeld_fails

/-- info: 'Minerva.Process.Deadlock.TryEncodingExamples.encoded_tryLock_creates_deadlock' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.TryEncodingExamples.encoded_tryLock_creates_deadlock

/-- info: 'Minerva.Process.Deadlock.TryEncodingExamples.parallelTry_not_bisimilar_encode' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.TryEncodingExamples.parallelTry_not_bisimilar_encode

/-- info: 'Minerva.Process.Deadlock.TryEncodingExamples.tries_wf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.TryEncodingExamples.tries_wf
