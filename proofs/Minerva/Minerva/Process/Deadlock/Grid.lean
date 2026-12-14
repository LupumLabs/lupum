import Minerva.Process.Deadlock.Bound
import Minerva.Process.Deadlock.Reduction
import Minerva.Process.Deadlock.Splice

/-!
# Lock programs on positions: the grid

## The question

A reachable state of `Locks.system` is determined by the positions of its threads
(`Bound.state_determined_by_positions`). Can the whole semantics be read on position
vectors, with held sets computed from prefixes and no holder map? Which position
vectors are states, and when is the local test "the successor is legal" the step
rule?

## What the module owns

* `H P i k`: the held set of thread `i` after `k` operations. `Legal P k`: the
  positions are inside the words and the held sets are pairwise disjoint.
* `Enabled P k i`: the rule of `Locks.fire` read on positions. An acquire of `l` needs
  `l` outside every held set, the own one included; a release needs `l` in the own
  held set. `Step`, `GReach`: grid steps and grid reachability from the origin.
* `Shows P k s`: the state `s` is at the positions `k`. `Shows.of_step`,
  `Shows.step_of_enabled`: steps and enabled positions correspond.
* `gReach_of_reach`, `reach_of_gReach`: executions and grid paths from the origin
  correspond, with no premise on the words. `legal_of_gReach`: a reached vector is
  legal.
* `stuck_iff`: a stuck state is reachable iff the grid reaches a vector with an
  unfinished thread and no enabled thread. No premise.
* `gReach_iff_of_covers`: under a closed schedule family (`Bound.Covers`), a vector
  inside the words is reached iff its remaining lengths are an endpoint of the
  family. `Legal` and `Enabled` are decidable over a finite thread type, so the pins
  decide both sides. `noReacquire_iff` is the check of `NoReacquire` along each word.
* `enabled_iff_legal`, the edge lemma: for `WF` words with no re-acquire, at a legal
  vector an unfinished thread is enabled iff its successor vector is legal.
* `sink_iff_cross`: for two `WF`, `Balanced` threads with no re-acquire, a vector with
  an unfinished thread has no enabled thread iff both threads are at acquires of
  locks that the other holds. The vector need not be legal.

## Non-claims

A legal vector need not be reached (`GridExamples.pin_source`). The report
also gives legal vectors with no enabled thread that are not reached; they need four
locks and are not pinned here, so legality with no enabled thread is not offered as a
test for a stuck state. The edge lemma fails at a re-acquire: the successor of a
blocked second `+a` is legal (`GridExamples.reacquire_edge`). The exact rule `Enabled` has no such
premise, and it is the rule to use on words with a re-acquire or a leak.
`sink_iff_cross` is for two threads. The module states no space or time bound and no
decision procedure. These are model theorems over the script semantics of `Locks`.
They make no claim about a Rust source program or the shipped explorer.

The `Process.lean` root does not import this module. The `Minerva.Process.*` glob
builds it, and `module-guard-counts.tsv` enrols it.

## Citations

The report and intake, 9 November 2026: the grid model, the edge lemma and the
local sink lemma. The exact rule without premises is from the intake, Audit 1. All
are deductions over our semantics, not quotations.
-/

namespace Minerva.Process.Deadlock.Grid

open MinervaOrder.Spine
open Minerva.Process.Deadlock.Locks
open Minerva.Process.Deadlock.Splice

variable {L Θ : Type*}

section Positions

variable [DecidableEq L]

/-- The held set of thread `i` after `k` operations. -/
def H (P : Θ → List (Op L)) (i : Θ) (k : ℕ) : Finset L :=
  held ((P i).take k)

/-- The positions are inside the words and the held sets are pairwise disjoint. -/
def Legal (P : Θ → List (Op L)) (k : Θ → ℕ) : Prop :=
  (∀ i, k i ≤ (P i).length) ∧ ∀ i j, i ≠ j → Disjoint (H P i (k i)) (H P j (k j))

/-- The rule of `Locks.fire` on positions: an acquire needs the lock outside every
held set, a release needs it in the own held set. -/
def Enabled (P : Θ → List (Op L)) (k : Θ → ℕ) (i : Θ) : Prop :=
  match (P i)[k i]? with
  | none => False
  | some (.acquire l) => ∀ j, l ∉ H P j (k j)
  | some (.release l) => l ∈ H P i (k i)

/-- One enabled thread advances by one operation. -/
def Step [DecidableEq Θ] (P : Θ → List (Op L)) (k k' : Θ → ℕ) : Prop :=
  ∃ i, Enabled P k i ∧ k' = Function.update k i (k i + 1)

/-- Grid reachability from the origin. -/
def GReach [DecidableEq Θ] (P : Θ → List (Op L)) (k : Θ → ℕ) : Prop :=
  Relation.ReflTransGen (Step P) (fun _ => 0) k

/-- The state `s` is at the positions `k`. -/
def Shows (P : Θ → List (Op L)) (k : Θ → ℕ) (s : State L Θ) : Prop :=
  Tracks P s ∧ ∀ i, k i ≤ (P i).length ∧ s.program i = (P i).drop (k i)

/-- The position of each thread of a state. -/
def pos (P : Θ → List (Op L)) (s : State L Θ) : Θ → ℕ :=
  fun i => (P i).length - (s.program i).length

instance [Fintype Θ] [DecidableEq Θ] (P : Θ → List (Op L)) (k : Θ → ℕ) :
    Decidable (Legal P k) := by
  unfold Legal
  infer_instance

instance [Fintype Θ] (P : Θ → List (Op L)) (k : Θ → ℕ) (i : Θ) : Decidable (Enabled P k i) := by
  unfold Enabled
  cases (P i)[k i]? with
  | none => exact isFalse id
  | some op =>
    cases op with
    | acquire l => exact inferInstanceAs (Decidable (∀ j, l ∉ H P j (k j)))
    | release l => exact inferInstanceAs (Decidable (l ∈ H P i (k i)))

/-- The `NoReacquire` condition on one operation. -/
def freshOk (H : Finset L) : Op L → Prop
  | .acquire l => l ∉ H
  | .release _ => True

instance (H : Finset L) (op : Op L) : Decidable (freshOk H op) := by
  cases op <;> unfold freshOk <;> infer_instance

/-- `NoReacquire` as a check along each program. -/
theorem noReacquire_iff (P : Θ → List (Op L)) :
    Reduction.NoReacquire P ↔ ∀ i, Along freshOk ∅ (P i) := by
  simp only [along_iff]
  constructor
  · intro h i u op v hP
    cases op with
    | acquire l => exact h i u l v hP
    | release l => trivial
  · intro h i u l v hP
    exact h i u (.acquire l) v hP

variable {P : Θ → List (Op L)} {k : Θ → ℕ} {s t : State L Θ} {i : Θ}

theorem shows_root (P : Θ → List (Op L)) : Shows P (fun _ => 0) (root P) :=
  ⟨tracks_root P, fun _ => ⟨Nat.zero_le _, rfl⟩⟩

/-- A state at the positions `k` holds the prefix held sets. -/
theorem Shows.holder_iff (h : Shows P k s) (l : L) (i : Θ) :
    s.holder l = some i ↔ l ∈ H P i (k i) := by
  refine holder_iff_of_prefix h.1 ?_ l
  rw [(h.2 i).2, List.take_append_drop]

/-- The positions of a state are determined by its remaining words. -/
theorem Shows.eq_pos (h : Shows P k s) : k = pos P s := by
  funext i
  have h1 := (h.2 i).1
  have h2 := congrArg List.length (h.2 i).2
  rw [List.length_drop] at h2
  unfold pos
  omega

/-- The held sets of a state are pairwise disjoint. -/
theorem Shows.legal (h : Shows P k s) : Legal P k :=
  ⟨fun i => (h.2 i).1, fun i j hij => Finset.disjoint_left.mpr fun l hi hj =>
    hij (Option.some.inj (((h.holder_iff l i).mpr hi).symm.trans ((h.holder_iff l j).mpr hj)))⟩

/-- One more operation updates the held set by `record`. -/
theorem H_succ {n : ℕ} {op : Op L} (h : (P i)[n]? = some op) :
    H P i (n + 1) = record (H P i n) op := by
  unfold H
  rw [List.take_add_one, h]
  exact held_append _ _

omit [DecidableEq L] in
/-- The remaining word at an operation. -/
theorem drop_of_getElem? {n : ℕ} {op : Op L} (h : (P i)[n]? = some op) :
    (P i).drop n = op :: (P i).drop (n + 1) := by
  obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp h
  exact List.drop_eq_getElem_cons hlt

variable [DecidableEq Θ]

/-- A step of the system is an enabled grid step. -/
theorem Shows.of_step (h : Shows P k s) (hstep : system.step s i t) :
    Enabled P k i ∧ Shows P (Function.update k i (k i + 1)) t := by
  obtain ⟨op, hop⟩ := step_program_eq hstep
  have hdrop : (P i).drop (k i) = op :: t.program i := by rw [← (h.2 i).2, hop]
  have hget : (P i)[k i]? = some op := by
    have := congrArg List.head? hdrop
    simpa using this
  have htail : t.program i = (P i).drop (k i + 1) := by
    have := drop_of_getElem? hget
    rw [hdrop, List.cons.injEq] at this
    exact this.2
  have hlt : k i < (P i).length := (List.getElem?_eq_some_iff.mp hget).1
  refine ⟨?_, h.1.step hstep, fun j => ?_⟩
  · rcases fire_eq_some_iff.mp hstep with ⟨l, rest, hk, hfree, -⟩ | ⟨l, rest, hk, hheld, -⟩
    · obtain ⟨rfl, -⟩ := List.cons.inj (hop.symm.trans hk)
      simp only [Enabled, hget]
      intro j hj
      have := (h.holder_iff l j).mpr hj
      rw [hfree] at this
      cases this
    · obtain ⟨rfl, -⟩ := List.cons.inj (hop.symm.trans hk)
      simp only [Enabled, hget]
      exact (h.holder_iff l i).mp hheld
  · by_cases hj : j = i
    · subst hj
      simp only [Function.update_self]
      exact ⟨hlt, htail⟩
    · rw [Function.update_of_ne hj, step_program_ne hstep hj]
      exact h.2 j

/-- An enabled grid step is a step of the system. -/
theorem Shows.step_of_enabled (h : Shows P k s) (he : Enabled P k i) :
    ∃ t, system.step s i t ∧ Shows P (Function.update k i (k i + 1)) t := by
  unfold Enabled at he
  cases hget : (P i)[k i]? with
  | none =>
    rw [hget] at he
    exact he.elim
  | some op =>
    rw [hget] at he
    have hprog : s.program i = op :: (P i).drop (k i + 1) := by
      rw [(h.2 i).2]
      exact drop_of_getElem? hget
    have hstep : ∃ t, system.step s i t := by
      cases op with
      | acquire l =>
        have he' : ∀ j, l ∉ H P j (k j) := he
        have hfree : s.holder l = none := by
          cases hh : s.holder l with
          | none => rfl
          | some j => exact absurd ((h.holder_iff l j).mp hh) (he' j)
        exact ⟨_, fire_eq_some_iff.mpr (Or.inl ⟨l, _, hprog, hfree, rfl⟩)⟩
      | release l =>
        have he' : l ∈ H P i (k i) := he
        exact ⟨_, fire_eq_some_iff.mpr (Or.inr ⟨l, _, hprog, (h.holder_iff l i).mpr he', rfl⟩)⟩
    obtain ⟨t, ht⟩ := hstep
    exact ⟨t, ht, (h.of_step ht).2⟩

/-! ## Executions and grid paths -/

/-- An execution is a grid path. -/
theorem gReach_of_reach (h : system.Reach (root P) s) : ∃ k, GReach P k ∧ Shows P k s := by
  induction h with
  | refl => exact ⟨_, .refl, shows_root P⟩
  | tail _ hm ih =>
    obtain ⟨i, hi⟩ := hm
    obtain ⟨k, hk, hs⟩ := ih
    obtain ⟨he, hs'⟩ := hs.of_step hi
    exact ⟨_, hk.tail ⟨i, he, rfl⟩, hs'⟩

/-- A grid path is an execution. -/
theorem reach_of_gReach (h : GReach P k) : ∃ s, system.Reach (root P) s ∧ Shows P k s := by
  induction h with
  | refl => exact ⟨_, .refl _ _, shows_root P⟩
  | tail _ hstep ih =>
    obtain ⟨i, he, rfl⟩ := hstep
    obtain ⟨s, hs, hshow⟩ := ih
    obtain ⟨t, ht, hshow'⟩ := hshow.step_of_enabled he
    exact ⟨t, hs.tail ht, hshow'⟩

/-- An execution reaches its own position vector. -/
theorem gReach_pos (h : system.Reach (root P) s) : GReach P (pos P s) := by
  obtain ⟨k, hk, hs⟩ := gReach_of_reach h
  rwa [← hs.eq_pos]

/-- A reached vector is legal. -/
theorem legal_of_gReach (h : GReach P k) : Legal P k := by
  obtain ⟨s, -, hs⟩ := reach_of_gReach h
  exact hs.legal

/-- A stuck state is reachable iff the grid reaches a vector with an unfinished thread
and no enabled thread. -/
theorem stuck_iff :
    system.closure (Stuck system Final) (root P) ↔
      ∃ k, GReach P k ∧ (∃ i, k i < (P i).length) ∧ ∀ i, ¬Enabled P k i := by
  constructor
  · rintro ⟨s, hs, hterm, hfin⟩
    obtain ⟨k, hk, hshow⟩ := gReach_of_reach hs
    refine ⟨k, hk, ?_, fun i he => ?_⟩
    · by_contra hall
      refine hfin fun i => ?_
      rw [(hshow.2 i).2, List.drop_eq_nil_iff]
      exact not_lt.mp fun hlt => hall ⟨i, hlt⟩
    · obtain ⟨t, ht, -⟩ := hshow.step_of_enabled he
      exact hterm i t ht
  · rintro ⟨k, hk, ⟨i, hi⟩, hno⟩
    obtain ⟨s, hs, hshow⟩ := reach_of_gReach hk
    refine ⟨s, hs, fun j t ht => hno j (hshow.of_step ht).1, fun hfin => ?_⟩
    have := hfin i
    rw [(hshow.2 i).2, List.drop_eq_nil_iff] at this
    omega

/-- Under a closed schedule family, a vector inside the words is reached iff its
remaining lengths are an endpoint of the family. -/
theorem gReach_iff_of_covers [Fintype Θ] {W : List (List Θ)} (hW : Covers P W)
    (hk : ∀ i, k i ≤ (P i).length) :
    GReach P k ↔ (fun i => (P i).length - k i) ∈ endpoints P W := by
  constructor
  · intro h
    obtain ⟨s, hs, hshow⟩ := reach_of_gReach h
    have hmem : remaining s ∈ remaining '' {s : State L Θ | system.Reach (root P) s} :=
      ⟨s, hs, rfl⟩
    rw [remaining_image_eq hW] at hmem
    have hrem : remaining s = fun i => (P i).length - k i := by
      funext i
      simp [remaining, (hshow.2 i).2]
    rwa [hrem] at hmem
  · intro h
    obtain ⟨w, -, r, hr, hrem⟩ := mem_endpoints.mp h
    have hreach := gReach_pos (run_path hr).reach
    have hpos : pos P r = k := by
      funext i
      have h1 := congrFun hrem i
      have h2 := hk i
      simp only [remaining] at h1
      unfold pos
      omega
    rwa [hpos] at hreach

/-! ## The edge lemma -/

/-- For `WF` words with no re-acquire, at a legal vector an unfinished thread is enabled
iff its successor vector is legal. -/
theorem enabled_iff_legal (wf : WF P) (nr : Reduction.NoReacquire P) (hk : Legal P k)
    (hi : k i < (P i).length) :
    Enabled P k i ↔ Legal P (Function.update k i (k i + 1)) := by
  obtain ⟨op, hget⟩ : ∃ op, (P i)[k i]? = some op := ⟨_, List.getElem?_eq_getElem hi⟩
  have hP : P i = (P i).take (k i) ++ op :: (P i).drop (k i + 1) := by
    rw [← drop_of_getElem? hget, List.take_append_drop]
  have hself : H P i (Function.update k i (k i + 1) i) = record (H P i (k i)) op := by
    rw [Function.update_self, H_succ hget]
  have hother : ∀ j, j ≠ i → H P j (Function.update k i (k i + 1) j) = H P j (k j) :=
    fun j hj => by rw [Function.update_of_ne hj]
  have hpos : ∀ j, Function.update k i (k i + 1) j ≤ (P j).length := fun j => by
    by_cases hj : j = i
    · subst hj
      rw [Function.update_self]
      exact hi
    · rw [Function.update_of_ne hj]
      exact hk.1 j
  simp only [Enabled, hget]
  cases op with
  | acquire l =>
    have hnr : l ∉ H P i (k i) := nr i _ l _ hP
    constructor
    · intro he
      refine ⟨hpos, fun a b hab => ?_⟩
      by_cases ha : a = i
      · subst ha
        rw [hself, hother b (Ne.symm hab)]
        exact Finset.disjoint_insert_left.mpr ⟨he b, hk.2 a b hab⟩
      · by_cases hb : b = i
        · subst hb
          rw [hself, hother a ha]
          exact Finset.disjoint_insert_right.mpr ⟨he a, hk.2 a b hab⟩
        · rw [hother a ha, hother b hb]
          exact hk.2 a b hab
    · intro hL j
      by_cases hj : j = i
      · subst hj
        exact hnr
      · have := hL.2 i j (Ne.symm hj)
        rw [hself, hother j hj] at this
        exact (Finset.disjoint_insert_left.mp this).1
  | release l =>
    have hwf : l ∈ H P i (k i) := wf i _ l _ hP
    refine ⟨fun _ => ⟨hpos, fun a b hab => ?_⟩, fun _ => hwf⟩
    by_cases ha : a = i
    · subst ha
      rw [hself, hother b (Ne.symm hab)]
      exact (hk.2 a b hab).mono_left (Finset.erase_subset _ _)
    · by_cases hb : b = i
      · subst hb
        rw [hself, hother a ha]
        exact (hk.2 a b hab).mono_right (Finset.erase_subset _ _)
      · rw [hother a ha, hother b hb]
        exact hk.2 a b hab

end Positions

/-! ## Two threads -/

/-- For two `WF`, `Balanced` threads with no re-acquire, a vector with an unfinished
thread has no enabled thread iff both threads are at acquires of locks that the other
holds. Legality of the vector is not needed. -/
theorem sink_iff_cross [DecidableEq L] {P : Fin 2 → List (Op L)} {k : Fin 2 → ℕ} (wf : WF P)
    (nr : Reduction.NoReacquire P) (bal : Balanced P) (hnf : ∃ i, k i < (P i).length) :
    (∀ i, ¬Enabled P k i) ↔ ∃ a b, (P 0)[k 0]? = some (.acquire a) ∧
      (P 1)[k 1]? = some (.acquire b) ∧ a ∈ H P 1 (k 1) ∧ b ∈ H P 0 (k 0) := by
  -- An unfinished thread that is not enabled waits at an acquire of a lock of the other.
  have hwait : ∀ i : Fin 2, k i < (P i).length → ¬Enabled P k i →
      ∃ l, (P i)[k i]? = some (.acquire l) ∧ ∃ j, j ≠ i ∧ l ∈ H P j (k j) := by
    intro i hi hne
    obtain ⟨op, hget⟩ : ∃ op, (P i)[k i]? = some op := ⟨_, List.getElem?_eq_getElem hi⟩
    have hP : P i = (P i).take (k i) ++ op :: (P i).drop (k i + 1) := by
      rw [← drop_of_getElem? hget, List.take_append_drop]
    simp only [Enabled, hget] at hne
    cases op with
    | acquire l =>
      have hne' : ¬∀ j, l ∉ H P j (k j) := hne
      obtain ⟨j, hj⟩ := not_forall.mp hne'
      have hj := not_not.mp hj
      exact ⟨l, hget, j, fun hji => nr i _ l _ hP (hji ▸ hj), hj⟩
    | release l => exact absurd (wf i _ l _ hP) hne
  -- A thread that holds a lock is unfinished.
  have hunf : ∀ (i : Fin 2) (l : L), l ∈ H P i (k i) → k i < (P i).length := by
    intro i l hl
    by_contra hge
    have hfull : (P i).take (k i) = P i := List.take_of_length_le (not_lt.mp hge)
    rw [H, hfull, bal i] at hl
    simp at hl
  have hback : ∀ i j j' : Fin 2, j ≠ i → j' ≠ j → j' = i := by decide
  have hone : ∀ j : Fin 2, j ≠ 0 → j = 1 := by decide
  have hzero : ∀ j : Fin 2, j ≠ 1 → j = 0 := by decide
  constructor
  · intro hno
    obtain ⟨i, hi⟩ := hnf
    obtain ⟨l, hl, j, hji, hlj⟩ := hwait i hi (hno i)
    obtain ⟨l', hl', j', hj'j, hl'j'⟩ := hwait j (hunf j l hlj) (hno j)
    obtain rfl : j' = i := hback i j j' hji hj'j
    by_cases hi0 : j' = 0
    · subst hi0
      obtain rfl : j = 1 := hone j hji
      exact ⟨l, l', hl, hl', hlj, hl'j'⟩
    · obtain rfl : j' = 1 := hone j' hi0
      obtain rfl : j = 0 := hzero j hji
      exact ⟨l', l, hl', hl, hl'j', hlj⟩
  · rintro ⟨a, b, h0, h1, ha, hb⟩ i
    by_cases hi0 : i = 0
    · subst hi0
      simp only [Enabled, h0]
      exact fun h => h 1 ha
    · obtain rfl : i = 1 := hone i hi0
      simp only [Enabled, h1]
      exact fun h => h 0 hb

end Minerva.Process.Deadlock.Grid

/-- info: 'Minerva.Process.Deadlock.Grid.noReacquire_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Grid.noReacquire_iff

/-- info: 'Minerva.Process.Deadlock.Grid.shows_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Grid.shows_root

/-- info: 'Minerva.Process.Deadlock.Grid.Shows.holder_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Grid.Shows.holder_iff

/-- info: 'Minerva.Process.Deadlock.Grid.Shows.eq_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Grid.Shows.eq_pos

/-- info: 'Minerva.Process.Deadlock.Grid.Shows.legal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Grid.Shows.legal

/-- info: 'Minerva.Process.Deadlock.Grid.H_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Grid.H_succ

/-- info: 'Minerva.Process.Deadlock.Grid.drop_of_getElem?' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Grid.drop_of_getElem?

/-- info: 'Minerva.Process.Deadlock.Grid.Shows.of_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Grid.Shows.of_step

/-- info: 'Minerva.Process.Deadlock.Grid.Shows.step_of_enabled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Grid.Shows.step_of_enabled

/-- info: 'Minerva.Process.Deadlock.Grid.gReach_of_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Grid.gReach_of_reach

/-- info: 'Minerva.Process.Deadlock.Grid.reach_of_gReach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Grid.reach_of_gReach

/-- info: 'Minerva.Process.Deadlock.Grid.gReach_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Grid.gReach_pos

/-- info: 'Minerva.Process.Deadlock.Grid.legal_of_gReach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Grid.legal_of_gReach

/-- info: 'Minerva.Process.Deadlock.Grid.stuck_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Grid.stuck_iff

/-- info: 'Minerva.Process.Deadlock.Grid.gReach_iff_of_covers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Grid.gReach_iff_of_covers

/-- info: 'Minerva.Process.Deadlock.Grid.enabled_iff_legal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Grid.enabled_iff_legal

/-- info: 'Minerva.Process.Deadlock.Grid.sink_iff_cross' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Grid.sink_iff_cross
