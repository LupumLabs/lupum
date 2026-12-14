import Minerva.Process.Deadlock.EntrySelection.SoundDeg
import Minerva.Process.Deadlock.EntrySelection.SoundStart
import Minerva.Process.Deadlock.EntrySelection.SoundLane
import Minerva.Process.Deadlock.EntrySelection.SoundDetour
import Minerva.Process.Deadlock.EntrySelection.SoundPhase1
import Minerva.Process.Deadlock.EntrySelection.SoundPhase2
import Minerva.Process.Deadlock.EntrySelection.SoundTurn

/-!
# Entry selection: soundness

## What the module owns

* `inv_of_reach`: every reachable state satisfies the invariant.
* `dead_imp`: a reachable dead end is the target of the shifted table, and the token has
  arrived; the unshifted table has none.

## Proof

Induction on the run, with the closure lemma of each family; both hold for either value of the
flag `sh`. At a dead end the liveness lemma of each family leaves only the target, and only when
`sh = true`; `tok_of_fam_target` reads the token there.
-/

namespace Minerva.Process.Deadlock.EntrySelection

variable (n : ℕ) (es : List (ℕ × ℕ)) {sh : Bool}

/-- Every reachable state satisfies the invariant. -/
theorem inv_of_reach (hn : 2 ≤ n) (hs : Sorted n es) {s : Cfg} (hr : MReach n es sh s) :
    Inv n es sh s := by
  unfold MReach at hr
  induction hr with
  | refl => exact inv_origin n es
  | tail _ hst ih =>
    obtain ⟨hw, hl, hf⟩ := ih
    refine ⟨wf_step n es hw hst, legal_step n es hl hst, ?_⟩
    rcases hf with h | h | h | h | h | h | h
    · exact closure_deg n es hn hs hw hl h hst
    · exact closure_start n es hn hs hw hl h hst
    · exact closure_lane n es hn hs hw hl h hst
    · exact closure_detour n es hn hs hw hl h hst
    · exact closure_phase1 n es hn hs hw hl h hst
    · exact closure_phase2 n es hs hw hl h hst
    · exact closure_turn n es hn hs hw h hst

/-- A reachable dead end is the target of the shifted table, and the token has arrived. -/
theorem dead_imp (hn : 2 ≤ n) (hs : Sorted n es) {s : Cfg} (hr : MReach n es sh s)
    (hd : MDead n es sh s) : sh = true ∧ s = target n es ∧ Tok es es.length (n - 1) := by
  obtain ⟨hw, hl, hf⟩ := inv_of_reach n es hn hs hr
  have htg : sh = true ∧ s = target n es := by
    by_contra hne
    have hstep : ∃ t, MStep n es sh s t := by
      rcases hf with h | h | h | h | h | h | h
      · exact live_deg n es hn hs hw hl h hd.1
      · exact live_start n es hn hs hw hl h
      · exact live_lane n es hn hs hw hl h fun h1 h2 => hne ⟨h1, h2⟩
      · exact live_detour n es hn hs hw hl h
      · exact live_phase1 n es hn hs hw hl h
      · exact live_phase2 n es hs hw h
      · exact live_turn n es hn hs hw h
    obtain ⟨t, ht⟩ := hstep
    exact hd.2 t ht
  obtain ⟨h1, rfl⟩ := htg
  exact ⟨h1, rfl, tok_of_fam_target n es hn hs hf⟩

end Minerva.Process.Deadlock.EntrySelection

/-- info: 'Minerva.Process.Deadlock.EntrySelection.inv_of_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EntrySelection.inv_of_reach

/-- info: 'Minerva.Process.Deadlock.EntrySelection.dead_imp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EntrySelection.dead_imp
