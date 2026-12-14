import Minerva.Transition.PairedRowSpend

set_option autoImplicit false

/-!
# Spines for priced typed clients

A spine continues under at most one public reply at each command. All other
replies halt after their actual row, and source terminals end immediately.
Pruning around a chosen run keeps that run. A new halt keeps every charge
already paid and yields only the fallback verdict.
-/

namespace Minerva.Transition.PricedSpine

open TypedExitTesting PairedRowSpend

universe i
variable {I : Interface.{i}} {v : I.View} {d : Nat}

inductive Spine (I : Interface.{i}) : Nat → I.View → Type i where
  | halt {d : Nat} {v : I.View} (verdict : Bool) : Spine I d v
  | last {d : Nat} {v : I.View} (a : I.Command v) : Spine I (d + 1) v
  | follow {d : Nat} {v : I.View} (a : I.Command v) (chosen : I.Response a)
      (tail : Spine I d (I.next chosen)) : Spine I (d + 1) v

private def ExtendsRuns (p : Pricing I) (fallback : Bool) (original pruned : Client I d v) : Prop :=
  ∀ s e k, Runs p pruned s e k →
    ∃ e' k', Runs p original s e' k' ∧ k ≤ k' ∧ (e ≠ .verdict fallback → e' = e)

private theorem extendsRuns_halt (p : Pricing I) (fallback : Bool) (original : Client I d v) :
    ExtendsRuns p fallback original (.halt fallback) := by
  rintro s _ _ ⟨rfl, rfl⟩
  obtain ⟨ending, ends⟩ := original.exists_ending s
  obtain ⟨spend, run⟩ := (ends_iff_exists_runs p original s ending).1 ends
  exact ⟨ending, spend, run, Nat.zero_le _, fun different => (different rfl).elim⟩

private theorem extendsRuns_act (p : Pricing I) (fallback : Bool) (a : I.Command v)
    {original pruned : (r : I.Response a) → Client I d (I.next r)}
    (child : ∀ r, ExtendsRuns p fallback (original r) (pruned r)) :
    ExtendsRuns p fallback (.act a original) (.act a pruned) := by
  rintro s e k (⟨reason, row, rfl⟩ | ⟨r, t, inc, rest, row, run, rfl⟩)
  · exact ⟨.source reason, k, Or.inl ⟨reason, row, rfl⟩, Nat.le_refl _, fun _ => rfl⟩
  · obtain ⟨e', rest', originalRun, le, sameEnding⟩ := child r t e rest run
    exact ⟨e', inc + rest', Or.inr ⟨r, t, inc, rest', row, originalRun, rfl⟩,
      Nat.add_le_add_left le inc, sameEnding⟩

variable [responseEq : ∀ {v} (a : I.Command v), DecidableEq (I.Response a)]

/-- Each off-spine reply gets the same immediate verdict, at its own next view. -/
def Spine.toClient (fallback : Bool) : {d : Nat} → {v : I.View} → Spine I d v → Client I d v
  | _, _, .halt verdict => .halt verdict
  | _, _, .last a => .act a fun _ => .halt fallback
  | _, _, .follow a chosen tail => .act a fun reply =>
      if equal : chosen = reply then equal ▸ toClient fallback tail else .halt fallback

/-- Pruning around one actual run keeps its exact ending and spend. From every
same-view start, any pruned run has an original counterpart that spends at least
as much and keeps the ending whenever it is distinct from the fallback verdict. -/
theorem prune_run (p : Pricing I) (fallback : Bool) (c : Client I d v)
    {s : I.State v} {e : Ending I.Terminal} {k : Nat} (run : Runs p c s e k) :
    ∃ spine : Spine I d v, Runs p (spine.toClient fallback) s e k ∧
      ∀ t ending spend, Runs p (spine.toClient fallback) t ending spend →
        ∃ ending' spend', Runs p c t ending' spend' ∧ spend ≤ spend' ∧
          (ending ≠ .verdict fallback → ending' = ending) := by
  induction c generalizing k with
  | halt verdict =>
    exact ⟨.halt verdict, run, fun _ ending spend kept =>
      ⟨ending, spend, kept, Nat.le_refl _, fun _ => rfl⟩⟩
  | act a branch ih =>
    rcases run with ⟨reason, row, rfl⟩ | ⟨r, t, inc, rest, row, tail, rfl⟩
    · exact ⟨.last a, Or.inl ⟨reason, row, rfl⟩,
        extendsRuns_act p fallback a (fun reply => extendsRuns_halt p fallback (branch reply))⟩
    · obtain ⟨spine, kept, covered⟩ := ih r tail
      refine ⟨.follow a r spine, Or.inr ⟨r, t, inc, rest, row, ?_, rfl⟩, ?_⟩
      · change Runs p (if equal : r = r then equal ▸ spine.toClient fallback else .halt fallback) t e rest
        rw [dif_pos rfl]
        exact kept
      · apply extendsRuns_act p fallback a
        intro reply
        change ExtendsRuns p fallback (branch reply)
          (if equal : r = reply then equal ▸ spine.toClient fallback else .halt fallback)
        by_cases same : r = reply
        · subst reply
          rw [dif_pos rfl]
          exact covered
        · rw [dif_neg same]
          exact extendsRuns_halt p fallback (branch reply)

/-- An ending that is possible at one start and absent at another still
separates on a spine. The fallback verdict cannot be the targeted ending. -/
theorem ending_separator (p : Pricing I) (c : Client I d v) (s t : I.State v)
    (e : Ending I.Terminal) (hit : c.Ends s e) (miss : ¬ c.Ends t e) :
    ∃ (fallback : Bool) (spine : Spine I d v),
      (spine.toClient fallback).Ends s e ∧ ¬ (spine.toClient fallback).Ends t e := by
  have avoid : ∃ fallback : Bool, e ≠ .verdict fallback := by
    cases e with
    | verdict verdict =>
      refine ⟨!verdict, ?_⟩
      cases verdict <;> intro same <;> cases same
    | source _ => exact ⟨false, fun same => nomatch same⟩
  obtain ⟨fallback, different⟩ := avoid
  obtain ⟨k, run⟩ := (ends_iff_exists_runs p c s e).1 hit
  obtain ⟨spine, kept, covered⟩ := prune_run p fallback c run
  refine ⟨fallback, spine, (ends_iff_exists_runs ..).2 ⟨k, kept⟩, ?_⟩
  intro ends
  obtain ⟨spend, found⟩ := (ends_iff_exists_runs ..).1 ends
  obtain ⟨ending, spend', original, _, same⟩ := covered t e spend found
  obtain rfl := same different
  exact miss ((ends_iff_exists_runs ..).2 ⟨spend', original⟩)

/-- A concrete over-budget run and an all-run opposing bound survive pruning.
The bound does not require either side to have an attained maximum. -/
theorem budget_separator (p : Pricing I) (fallback : Bool) (c : Client I d v) (s t : I.State v)
    (b : Nat) {e : Ending I.Terminal} {k : Nat}
    (run : Runs p c s e k) (over : b < k) (safe : ∀ ending spend, Runs p c t ending spend → spend ≤ b) :
    ∃ spine : Spine I d v, (Runs p (spine.toClient fallback) s e k ∧ b < k) ∧
      ∀ ending spend, Runs p (spine.toClient fallback) t ending spend → spend ≤ b := by
  obtain ⟨spine, kept, covered⟩ := prune_run p fallback c run
  refine ⟨spine, ⟨kept, over⟩, ?_⟩
  intro ending spend found
  obtain ⟨ending', spend', original, le, _⟩ := covered t ending spend found
  exact Nat.le_trans le (safe ending' spend' original)

end Minerva.Transition.PricedSpine

/-- info: 'Minerva.Transition.PricedSpine.Spine' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.PricedSpine.Spine

/-- info: 'Minerva.Transition.PricedSpine.Spine.toClient' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.PricedSpine.Spine.toClient

/-- info: 'Minerva.Transition.PricedSpine.prune_run' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.PricedSpine.prune_run

/-- info: 'Minerva.Transition.PricedSpine.ending_separator' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.PricedSpine.ending_separator

/-- info: 'Minerva.Transition.PricedSpine.budget_separator' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.PricedSpine.budget_separator
