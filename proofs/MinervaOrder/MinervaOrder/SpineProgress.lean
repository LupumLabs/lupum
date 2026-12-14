import MinervaOrder.SpineRelabel
import Mathlib.Order.WellFounded

/-!
# Completion under the maximal-execution policy

All infinite executions and finite terminal paths are complete. Accessibility
of the reversed move relation rules out infinite executions without adding a
scheduler, fairness assumption, or deadline.
-/

namespace MinervaOrder.Spine

variable {S S' A B : Type*}

namespace LTS

structure InfiniteRun (T : LTS S A) (initial : S) where
  state : ℕ → S
  start : state 0 = initial
  next : ∀ n, T.Move (state n) (state (n + 1))

inductive CompleteRun (T : LTS S A) (initial : S)
  | finite (word : List A) (last : S) (path : T.Path word initial last)
      (terminal : T.Terminal last)
  | infinite (run : T.InfiniteRun initial)

def CompleteRun.Finishes {T : LTS S A} {s : S} : T.CompleteRun s → Prop
  | .finite .. => True
  | .infinite _ => False

def MustComplete (T : LTS S A) (s : S) : Prop := Acc (fun t s => T.Move s t) s

def FutureMay (T : LTS S A) (s : S) : Prop := T.interior T.HasCompletion s

theorem mustComplete_iff_no_infinite (T : LTS S A) (s : S) :
    T.MustComplete s ↔ ¬Nonempty (T.InfiniteRun s) := by
  classical
  rw [MustComplete, ← not_iff_not]
  simp only [not_not, not_acc_iff_exists_descending_chain]
  exact ⟨fun ⟨f, h0, hn⟩ => ⟨⟨f, h0, hn⟩⟩,
    fun ⟨r⟩ => ⟨r.state, r.start, r.next⟩⟩

theorem mustComplete_iff_all_complete (T : LTS S A) (s : S) :
    T.MustComplete s ↔ ∀ r : T.CompleteRun s, r.Finishes := by
  rw [mustComplete_iff_no_infinite]
  constructor
  · intro h r
    cases r with
    | finite => trivial
    | infinite r => exact h ⟨r⟩
  · intro h ⟨r⟩
    exact h (.infinite r)

theorem MustComplete.reach {T : LTS S A} {s t : S}
    (hs : T.MustComplete s) (hst : T.Reach s t) : T.MustComplete t := by
  induction hst with
  | refl => exact hs
  | tail _ hm ih => exact ih.inv hm

theorem MustComplete.hasCompletion {T : LTS S A} {s : S}
    (hs : T.MustComplete s) : T.HasCompletion s := by
  classical
  induction hs with
  | intro s _ ih =>
    by_cases ht : T.Terminal s
    · exact ⟨s, Reach.refl _ _, ht⟩
    · obtain ⟨a, t, hst⟩ : ∃ a t, T.step s a t := by
        simpa only [Terminal, not_forall, not_not] using ht
      obtain ⟨z, htz, hz⟩ := ih t ⟨a, hst⟩
      exact ⟨z, (Reach.single hst).trans htz, hz⟩

theorem MustComplete.futureMay {T : LTS S A} {s : S}
    (hs : T.MustComplete s) : T.FutureMay s :=
  fun _ hst => (hs.reach hst).hasCompletion

theorem mustComplete_of_map {T : LTS S A} {U : LTS S' B} (f : S → S')
    (steps : ∀ s t, T.Move s t → U.Move (f s) (f t)) {s : S}
    (hs : U.MustComplete (f s)) : T.MustComplete s := by
  have lift : ∀ q, U.MustComplete q → ∀ p, f p = q → T.MustComplete p := by
    intro q hq
    induction hq with
    | intro q _ ih =>
      intro p hp
      refine Acc.intro p ?_
      intro t ht
      exact ih (f t) (hp ▸ steps p t ht) t rfl
  exact lift _ hs s rfl

theorem relabel_mustComplete_iff (T : LTS S A) (labels : A → B) (s : S) :
    (T.relabel labels).MustComplete s ↔ T.MustComplete s := by
  have hm : (T.relabel labels).Move = T.Move :=
    funext fun s => funext fun t => propext (relabel_move_iff T labels s t)
  simp only [MustComplete, hm]

end LTS

theorem Simulation.mustComplete {T : LTS S A} {U : LTS S' A} {R : S → S' → Prop}
    (h : Simulation T U R) {p : S} {q : S'} (hpq : R p q)
    (hq : U.MustComplete q) : T.MustComplete p := by
  induction hq generalizing p with
  | intro q _ ih =>
    refine Acc.intro p ?_
    rintro p' ⟨a, ha⟩
    obtain ⟨q', hq', hr⟩ := h hpq ha
    exact ih q' ⟨a, hq'⟩ hr

theorem Bisimulation.mustComplete_iff {T : LTS S A} {U : LTS S' A}
    {R : S → S' → Prop} (h : Bisimulation T U R) {p : S} {q : S'} (hpq : R p q) :
    T.MustComplete p ↔ U.MustComplete q :=
  ⟨h.2.mustComplete hpq, h.1.mustComplete hpq⟩

theorem Bisimulation.hasCompletion_iff {T : LTS S A} {U : LTS S' A}
    {R : S → S' → Prop} (h : Bisimulation T U R) {p : S} {q : S'} (hpq : R p q) :
    T.HasCompletion p ↔ U.HasCompletion q :=
  h.closure_iff (fun _ _ hr => h.terminal_iff hr) hpq

theorem Bisimulation.futureMay_iff {T : LTS S A} {U : LTS S' A}
    {R : S → S' → Prop} (h : Bisimulation T U R) {p : S} {q : S'} (hpq : R p q) :
    T.FutureMay p ↔ U.FutureMay q :=
  h.interior_iff (fun _ _ hr => h.hasCompletion_iff hr) hpq

end MinervaOrder.Spine

/-- info: 'MinervaOrder.Spine.LTS.mustComplete_iff_no_infinite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.LTS.mustComplete_iff_no_infinite

/-- info: 'MinervaOrder.Spine.LTS.mustComplete_iff_all_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.LTS.mustComplete_iff_all_complete

/-- info: 'MinervaOrder.Spine.LTS.MustComplete.reach' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Spine.LTS.MustComplete.reach

/-- info: 'MinervaOrder.Spine.LTS.MustComplete.hasCompletion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.LTS.MustComplete.hasCompletion

/-- info: 'MinervaOrder.Spine.LTS.MustComplete.futureMay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.LTS.MustComplete.futureMay

/-- info: 'MinervaOrder.Spine.LTS.mustComplete_of_map' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Spine.LTS.mustComplete_of_map

/-- info: 'MinervaOrder.Spine.LTS.relabel_mustComplete_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.LTS.relabel_mustComplete_iff

/-- info: 'MinervaOrder.Spine.Simulation.mustComplete' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Spine.Simulation.mustComplete

/-- info: 'MinervaOrder.Spine.Bisimulation.mustComplete_iff' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Spine.Bisimulation.mustComplete_iff

/-- info: 'MinervaOrder.Spine.Bisimulation.hasCompletion_iff' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Spine.Bisimulation.hasCompletion_iff

/-- info: 'MinervaOrder.Spine.Bisimulation.futureMay_iff' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Spine.Bisimulation.futureMay_iff
