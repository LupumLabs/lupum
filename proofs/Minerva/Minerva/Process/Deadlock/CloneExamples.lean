import Minerva.Process.Deadlock.Clone

/-!
# Examples of interval-pair clones

Decided pins for `Minerva.Process.Deadlock.Clone`, over two threads indexed by `Bool`.

* `small_expand`: the expansion of `+A -A` beside `+A`, as explicit words.
* `again_free`: `+A -A +A -A` twice is deadlock free, and so is its expansion (12
  operations in each word, `again_length`), by the clone equivalence.
* `cross_stuck`: `+A +B -A -B` beside `+A +B -A +A -A -B` reaches a stuck state at the
  positions (1, 3), and so does its expansion.
* `leak_stuck`: a pair that is not `Balanced`; the equivalence holds.
* `noReacquire_needed`: the empty word beside `+A +A` blocks at its second acquire, and
  its expansion takes two different clones and ends.
* `unheld_stuck`: `+B -A` beside the empty word is not `WF`; the expansion releases a
  clone of `A` that it never acquired, and both reach a stuck state.

The verdicts on the original programs are decided: `decide +kernel` checks a breadth-first
schedule family (`explore`, the two-thread copy of `ProjectionExamples.explore`) by
`Covers`. The verdicts on the expansions of `again`, `cross`, `leak` and `unheld` are read
from `Clone.stuck_expand_iff`; only the expansion of `twice` is explored. These are
semantic witnesses, not claims about a Rust source program.
-/

namespace Minerva.Process.Deadlock.CloneExamples

open MinervaOrder.Spine
open Minerva.Process.Deadlock.Locks
open Minerva.Process.Deadlock.Grid
open Minerva.Process.Deadlock.Clone

/-! ## Schedules for two threads -/

section Explore

variable {L : Type*} [DecidableEq L]

/-- One breadth-first round: extend each frontier schedule by each thread, and keep a new
end state only if its remaining vector is new. -/
def exploreStep (seen frontier : List (List Bool × State L Bool)) :
    List (List Bool × State L Bool) :=
  frontier.foldl (fun acc ws => [false, true].foldl (fun acc i =>
    match fire ws.2 i with
    | none => acc
    | some t =>
      if (seen ++ acc).any (fun p => decide (remaining p.2 = remaining t)) then acc
      else acc ++ [(ws.1 ++ [i], t)]) acc) []

/-- Breadth-first rounds from a seen list and a frontier. -/
def exploreAux : ℕ → List (List Bool × State L Bool) → List (List Bool × State L Bool) →
    List (List Bool × State L Bool)
  | 0, seen, _ => seen
  | fuel + 1, seen, frontier =>
    let next := exploreStep seen frontier
    exploreAux fuel (seen ++ next) next

/-- One schedule for each reachable remaining vector, after `fuel` rounds. -/
def explore (P : Bool → List (Op L)) (fuel : ℕ) : List (List Bool) :=
  (exploreAux fuel [([], root P)] [([], root P)]).map Prod.fst

end Explore

/-- The position vector with `x` for the first thread and `y` for the second. -/
def at2 (x y : ℕ) : Bool → ℕ
  | false => x
  | true => y

private theorem not_stuck_of_free {L : Type*} [DecidableEq L] {P : Bool → List (Op L)}
    (h : DeadlockFree system Final (root P)) :
    ¬system.closure (Stuck system Final) (root P) :=
  fun ⟨_, hs, hterm, hnf⟩ => hnf (h hs hterm)

/-! ## The shape of an expansion -/

/-- `+A -A` beside `+A`. -/
def small : Bool → List (Op (Fin 1))
  | false => [.acquire 0, .release 0]
  | true => [.acquire 0]

/-- The first word takes its private clone and the clone of the pair of acquires, and
releases both; the second word takes its private clone and the shared clone. -/
theorem small_expand :
    expand small false = [.acquire (0, some 0, none), .acquire (0, some 0, some 0),
      .release (0, some 0, none), .release (0, some 0, some 0)] ∧
    expand small true = [.acquire (0, none, some 0), .acquire (0, some 0, some 0)] := by
  decide

/-! ## Repeated holding intervals -/

/-- `+A -A +A -A` twice. -/
def again : Bool → List (Op (Fin 1)) :=
  fun _ => [.acquire 0, .release 0, .acquire 0, .release 0]

theorem again_noReacquire : Reduction.NoReacquire again :=
  (noReacquire_iff again).mpr (by decide)

/-- Each word of the expansion has 12 operations: two blocks of three acquires and two
blocks of three releases. -/
theorem again_length : (expand again false).length = 12 ∧ (expand again true).length = 12 := by
  decide

/-- `again` is deadlock free, and so is its expansion, by the clone equivalence. -/
theorem again_free :
    ¬system.closure (Stuck system Final) (root again) ∧
      ¬system.closure (Stuck system Final) (root (expand again)) := by
  have h : ¬system.closure (Stuck system Final) (root again) :=
    not_stuck_of_free
      (deadlockFree_of_covers (W := explore again 9) (by decide +kernel) (by decide +kernel))
  exact ⟨h, fun h' => h ((stuck_expand_iff again_noReacquire).mp h')⟩

/-! ## A stuck pair with a repeated interval -/

/-- `+A +B -A -B` beside `+A +B -A +A -A -B`. -/
def cross : Bool → List (Op (Fin 2))
  | false => [.acquire 0, .acquire 1, .release 0, .release 1]
  | true => [.acquire 0, .acquire 1, .release 0, .acquire 0, .release 0, .release 1]

theorem cross_noReacquire : Reduction.NoReacquire cross :=
  (noReacquire_iff cross).mpr (by decide)

/-- `cross` reaches a stuck state at the positions (1, 3), and so does its expansion. -/
theorem cross_stuck :
    GReach cross (at2 1 3) ∧ system.closure (Stuck system Final) (root cross) ∧
      system.closure (Stuck system Final) (root (expand cross)) := by
  have hreach : GReach cross (at2 1 3) :=
    (gReach_iff_of_covers (W := explore cross 11) (by decide +kernel) (by decide)).mpr
      (by decide +kernel)
  have hstuck : system.closure (Stuck system Final) (root cross) :=
    stuck_iff.mpr ⟨_, hreach, ⟨false, by decide⟩, by decide⟩
  exact ⟨hreach, hstuck, (stuck_expand_iff cross_noReacquire).mpr hstuck⟩

/-! ## `Balanced` is not needed -/

/-- `+A` beside `+A -A +A`: both words leak a lock. -/
def leak : Bool → List (Op (Fin 1))
  | false => [.acquire 0]
  | true => [.acquire 0, .release 0, .acquire 0]

/-- The leaky pair is not `Balanced`; it reaches a stuck state, and so does its
expansion. -/
theorem leak_stuck :
    ¬Balanced leak ∧ system.closure (Stuck system Final) (root leak) ∧
      system.closure (Stuck system Final) (root (expand leak)) := by
  have hnr : Reduction.NoReacquire leak := (noReacquire_iff leak).mpr (by decide)
  have hreach : GReach leak (at2 1 0) :=
    (gReach_iff_of_covers (W := explore leak 5) (by decide +kernel) (by decide)).mpr
      (by decide +kernel)
  have hstuck : system.closure (Stuck system Final) (root leak) :=
    stuck_iff.mpr ⟨_, hreach, ⟨true, by decide⟩, by decide⟩
  exact ⟨by unfold Balanced; decide, hstuck, (stuck_expand_iff hnr).mpr hstuck⟩

/-! ## `NoReacquire` is needed -/

/-- The empty word beside `+A +A`. -/
def twice : Bool → List (Op (Fin 1))
  | false => []
  | true => [.acquire 0, .acquire 0]

/-- With a re-acquire the equivalence fails: `twice` blocks at its second acquire, and its
expansion takes two different clones and ends. -/
theorem noReacquire_needed :
    WF twice ∧ ¬Reduction.NoReacquire twice ∧
      system.closure (Stuck system Final) (root twice) ∧
      expand twice true = [.acquire (0, none, some 0), .acquire (0, none, some 1)] ∧
      ¬system.closure (Stuck system Final) (root (expand twice)) := by
  have hreach : GReach twice (at2 0 1) :=
    (gReach_iff_of_covers (W := explore twice 3) (by decide +kernel) (by decide)).mpr
      (by decide +kernel)
  refine ⟨(wf_iff twice).mpr (by decide),
    fun h => absurd ((noReacquire_iff twice).mp h) (by decide),
    stuck_iff.mpr ⟨_, hreach, ⟨true, by decide⟩, by decide⟩, by decide, ?_⟩
  exact not_stuck_of_free
    (deadlockFree_of_covers (W := explore (expand twice) 3) (by decide +kernel)
      (by decide +kernel))

/-! ## `WF` is not needed in the canonical order -/

/-- `+B -A` beside the empty word: the release of a lock that is not held. -/
def unheld : Bool → List (Op (Fin 2))
  | false => [.acquire 1, .release 0]
  | true => []

/-- The pair is not `WF`. Its expansion releases a clone of `A` that it never acquired, so
both reach a stuck state. -/
theorem unheld_stuck :
    ¬WF unheld ∧
      expand unheld false = [.acquire (1, some 0, none), .release (0, some 0, none)] ∧
      system.closure (Stuck system Final) (root unheld) ∧
      system.closure (Stuck system Final) (root (expand unheld)) := by
  have hnr : Reduction.NoReacquire unheld := (noReacquire_iff unheld).mpr (by decide)
  have hwf : ¬WF unheld := fun h => absurd ((wf_iff unheld).mp h) (by decide)
  exact ⟨hwf, by decide, IllFormed.stuck_of_not_wf hwf,
    (stuck_expand_iff hnr).mpr (IllFormed.stuck_of_not_wf hwf)⟩

end Minerva.Process.Deadlock.CloneExamples

/-- info: 'Minerva.Process.Deadlock.CloneExamples.small_expand' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.CloneExamples.small_expand

/-- info: 'Minerva.Process.Deadlock.CloneExamples.again_noReacquire' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.CloneExamples.again_noReacquire

/-- info: 'Minerva.Process.Deadlock.CloneExamples.again_length' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.CloneExamples.again_length

/-- info: 'Minerva.Process.Deadlock.CloneExamples.again_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.CloneExamples.again_free

/-- info: 'Minerva.Process.Deadlock.CloneExamples.cross_noReacquire' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.CloneExamples.cross_noReacquire

/-- info: 'Minerva.Process.Deadlock.CloneExamples.cross_stuck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.CloneExamples.cross_stuck

/-- info: 'Minerva.Process.Deadlock.CloneExamples.leak_stuck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.CloneExamples.leak_stuck

/-- info: 'Minerva.Process.Deadlock.CloneExamples.noReacquire_needed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.CloneExamples.noReacquire_needed

/-- info: 'Minerva.Process.Deadlock.CloneExamples.unheld_stuck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.CloneExamples.unheld_stuck
