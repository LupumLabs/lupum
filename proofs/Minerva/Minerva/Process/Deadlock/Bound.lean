import Minerva.Process.Deadlock.Locks
import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Fin

/-!
# Schedule length and reachable states of lock programs

## The question

Each step of a lock system consumes one operation (`Locks.rank_lt`). How long is an
execution, and how many states can a straight-line lock program reach?

## What the module owns

* `Locks.rank_step`: a step decreases `rank` by exactly one.
  `Locks.length_add_rank`: along a path, the length plus the final rank is the start
  rank. `Locks.scheduleLength_le`: every path from any state has length at most its
  `rank`. `Locks.scheduleLength_le_root`: from the root, at most N, the total script
  length. This is T1 audit.
* `Locks.state_determined_by_positions`: two states reachable from the same root
  with the same remaining lengths are equal. The premise is reachability alone, with
  no `WF`: the holder map is the held sets of the executed prefixes
  (`tracks_of_reach`), and each executed prefix is the prefix of its script of the
  given length.
* `Locks.reachable_finite` and `Locks.reachable_card_le`: the reachable states are
  finite and number at most ∏ᵢ (Lᵢ + 1), with Lᵢ the length of script `i` (T2).
  No `WF` or `Balanced` premise.
* Fixed threads: `Locks.reachable_card_le_pow` gives (K + 1) ^ n when every script
  has length at most K and n is the thread count; `Locks.reachable_card_le_longest`
  takes K as the longest script. For fixed n this is polynomial in K. It is a
  counting statement, not an algorithm, and it gives no constant for the work of a
  search (P58). `Locks.reachable_card_le_grid` is the two-thread grid
  (L₀ + 1)(L₁ + 1).
* `Locks.Covers` and `Locks.reachable_ncard_eq`: a schedule family that contains the
  empty schedule and is closed under steps, up to the remaining vector, gives the
  exact reachable count. `Covers` is decidable, so the pins in `BoundExamples`
  decide it. `Locks.deadlockFree_of_covers`: under `Covers`, deadlock freedom holds
  when every terminal end state of the family is final.

## Non-claims

These are model theorems over the script semantics of `Locks`. They make no claim
about a Rust source program, the shipped explorer, or its `Limits`. The bound
∏ᵢ (Lᵢ + 1) counts position vectors; it is not tight in general, and many
contending programs reach far fewer states. The module does not treat one-use
joins (`Join`), where the consumed completions are also determined by the
prefixes. It does not refine the bound by pairwise disjoint held sets, and it does
not give the reduction (slice N3).

The `Process.lean` root does not import this module. The `Minerva.Process.*` glob
builds it, and `module-guard-counts.tsv` enrols it.

## Citations

The audit, 7 November 2026: T1 (the potential Φ = Σᵢ (Lᵢ − pᵢ) and schedules
of length at most N) and T2 (the position grid ∏ᵢ (Lᵢ + 1) and its fixed-thread
form (L + 1) ^ n). Both are deductions over our semantics, not quotations.
-/

namespace Minerva.Process.Deadlock.Locks

open MinervaOrder.Spine

variable {L Θ : Type*}

/-- The remaining length of each script. With the script lengths it is the position
vector. -/
def remaining (s : State L Θ) : Θ → ℕ :=
  fun i => (s.program i).length

section Rule

variable [DecidableEq L] [DecidableEq Θ]

/-! ## Schedule length -/

/-- A step decreases `rank` by exactly one. -/
theorem rank_step [Fintype Θ] {s t : State L Θ} {k : Θ} (h : system.step s k t) :
    rank t + 1 = rank s := by
  obtain ⟨op, rest, hk, ht⟩ : ∃ op rest, s.program k = op :: rest ∧
      t.program = Function.update s.program k rest := by
    rcases fire_eq_some_iff.mp h with ⟨l, rest, hk, -, rfl⟩ | ⟨l, rest, hk, -, rfl⟩
    · exact ⟨_, rest, hk, rfl⟩
    · exact ⟨_, rest, hk, rfl⟩
  unfold rank
  rw [← Finset.add_sum_erase Finset.univ (fun i => (t.program i).length) (Finset.mem_univ k),
    ← Finset.add_sum_erase Finset.univ (fun i => (s.program i).length) (Finset.mem_univ k)]
  have hrest : ∑ i ∈ Finset.univ.erase k, (t.program i).length =
      ∑ i ∈ Finset.univ.erase k, (s.program i).length :=
    Finset.sum_congr rfl fun i hi => by
      rw [ht, Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [hrest, ht, hk]
  simp only [Function.update_self, List.length_cons]
  omega

/-- Along a path, the length plus the final rank is the start rank. -/
theorem length_add_rank [Fintype Θ] {w : List Θ} {s t : State L Θ} (h : system.Path w s t) :
    w.length + rank t = rank s := by
  induction h with
  | nil => simp
  | cons hstep _ ih =>
    have := rank_step hstep
    simp only [List.length_cons]
    omega

/-- Every path has length at most the start rank. -/
theorem scheduleLength_le [Fintype Θ] {w : List Θ} {s t : State L Θ}
    (h : system.Path w s t) : w.length ≤ rank s := by
  have := length_add_rank h
  omega

/-- From the root, every path has length at most the total script length. -/
theorem scheduleLength_le_root [Fintype Θ] {P : Θ → List (Op L)} {w : List Θ}
    {s : State L Θ} (h : system.Path w (root P) s) : w.length ≤ ∑ i, (P i).length :=
  scheduleLength_le h

/-! ## Positions determine reachable states -/

omit [DecidableEq Θ] in
/-- Two tracked states with the same remaining lengths are equal. -/
theorem Tracks.eq_of_remaining_eq {P : Θ → List (Op L)} {s t : State L Θ} (hs : Tracks P s)
    (ht : Tracks P t) (h : remaining s = remaining t) : s = t := by
  have key : ∀ i, ∃ u, s.program i = t.program i ∧
      ∀ l, (s.holder l = some i ↔ l ∈ held u) ∧ (t.holder l = some i ↔ l ∈ held u) := by
    intro i
    obtain ⟨u, hu, hH⟩ := hs i
    obtain ⟨u', hu', hH'⟩ := ht i
    obtain ⟨rfl, hp⟩ := List.append_inj' (hu.symm.trans hu') (congrFun h i)
    exact ⟨u, hp, fun l => ⟨hH l, hH' l⟩⟩
  have hprog : s.program = t.program := funext fun i => (key i).choose_spec.1
  have hhold : s.holder = t.holder := funext fun l => by
    cases hsl : s.holder l with
    | some j =>
      obtain ⟨u, -, hH⟩ := key j
      exact ((hH l).2.mpr ((hH l).1.mp hsl)).symm
    | none =>
      cases htl : t.holder l with
      | none => rfl
      | some j =>
        obtain ⟨u, -, hH⟩ := key j
        have := (hH l).1.mpr ((hH l).2.mp htl)
        rw [hsl] at this
        cases this
  cases s
  cases t
  simp only [State.mk.injEq]
  exact ⟨hprog, hhold⟩

/-- Two states reachable from the same root with the same remaining lengths are equal.
No `WF` premise is needed. -/
theorem state_determined_by_positions {P : Θ → List (Op L)} {s t : State L Θ}
    (hs : system.Reach (root P) s) (ht : system.Reach (root P) t)
    (h : remaining s = remaining t) : s = t :=
  (tracks_of_reach hs).eq_of_remaining_eq (tracks_of_reach ht) h

omit [DecidableEq Θ] in
/-- A tracked state has at most the operations of its script left. -/
theorem Tracks.remaining_le {P : Θ → List (Op L)} {s : State L Θ} (hs : Tracks P s) (i : Θ) :
    remaining s i ≤ (P i).length := by
  obtain ⟨u, hu, -⟩ := hs i
  rw [remaining, hu, List.length_append]
  omega

/-- The remaining length of each script, capped at the script length. -/
def positionIn (P : Θ → List (Op L)) (s : State L Θ) : (i : Θ) → Fin ((P i).length + 1) :=
  fun i => ⟨min (remaining s i) (P i).length, Nat.lt_succ_of_le (min_le_right _ _)⟩

/-- On reachable states, `positionIn` is injective. -/
theorem positionIn_injOn (P : Θ → List (Op L)) :
    Set.InjOn (positionIn P) {s : State L Θ | system.Reach (root P) s} := by
  intro s hs t ht h
  refine state_determined_by_positions hs ht (funext fun i => ?_)
  have hi := congrArg Fin.val (congrFun h i)
  simp only [positionIn] at hi
  rwa [min_eq_left ((tracks_of_reach hs).remaining_le i),
    min_eq_left ((tracks_of_reach ht).remaining_le i)] at hi

/-! ## Counting reachable states -/

/-- The reachable states are finite. -/
theorem reachable_finite [Fintype Θ] (P : Θ → List (Op L)) :
    {s : State L Θ | system.Reach (root P) s}.Finite :=
  Set.Finite.of_finite_image (Set.toFinite _) (positionIn_injOn P)

/-- The reachable states number at most ∏ᵢ (Lᵢ + 1). No `WF` or `Balanced` premise. -/
theorem reachable_card_le [Fintype Θ] (P : Θ → List (Op L)) :
    {s : State L Θ | system.Reach (root P) s}.ncard ≤ ∏ i, ((P i).length + 1) := by
  have := Set.ncard_le_ncard_of_injOn (positionIn P) (fun _ _ => Set.mem_univ _)
    (positionIn_injOn P)
  simpa [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_pi] using this

/-- With every script of length at most `K`, the reachable states number at most
(K + 1) ^ n, for n threads. -/
theorem reachable_card_le_pow [Fintype Θ] {P : Θ → List (Op L)} {K : ℕ}
    (hK : ∀ i, (P i).length ≤ K) :
    {s : State L Θ | system.Reach (root P) s}.ncard ≤ (K + 1) ^ Fintype.card Θ :=
  (reachable_card_le P).trans (Finset.prod_le_pow_card _ _ _ fun i _ => Nat.succ_le_succ (hK i))

/-- The length of the longest script. -/
def longest [Fintype Θ] (P : Θ → List (Op L)) : ℕ :=
  Finset.univ.sup fun i => (P i).length

/-- The reachable states number at most (L + 1) ^ n, with L the longest script and n
the thread count. -/
theorem reachable_card_le_longest [Fintype Θ] (P : Θ → List (Op L)) :
    {s : State L Θ | system.Reach (root P) s}.ncard ≤ (longest P + 1) ^ Fintype.card Θ :=
  reachable_card_le_pow fun i => Finset.le_sup (f := fun i => (P i).length) (Finset.mem_univ i)

/-- Two threads: the reachable states number at most (L₀ + 1)(L₁ + 1). -/
theorem reachable_card_le_grid (P : Fin 2 → List (Op L)) :
    {s : State L (Fin 2) | system.Reach (root P) s}.ncard ≤
      ((P 0).length + 1) * ((P 1).length + 1) := by
  simpa [Fin.prod_univ_two] using reachable_card_le P

/-! ## Exact counts from a closed schedule family -/

/-- The remaining vectors of the end states of the enabled schedules in `W`. -/
def endpoints (P : Θ → List (Op L)) (W : List (List Θ)) : List (Θ → ℕ) :=
  W.filterMap fun w => (run (root P) w).map remaining

/-- `W` holds the empty schedule, and every step from the end state of a schedule in
`W` ends at the remaining vector of a schedule in `W`. -/
def Covers [Fintype Θ] (P : Θ → List (Op L)) (W : List (List Θ)) : Prop :=
  [] ∈ W ∧ ∀ w ∈ W, ∀ i,
    ((run (root P) w).bind fun r => fire r i).all (fun t => decide (remaining t ∈ endpoints P W))

instance [Fintype Θ] (P : Θ → List (Op L)) (W : List (List Θ)) : Decidable (Covers P W) := by
  unfold Covers
  infer_instance

/-- A vector is an endpoint exactly when an enabled schedule of `W` ends there. -/
theorem mem_endpoints {P : Θ → List (Op L)} {W : List (List Θ)} {v : Θ → ℕ} :
    v ∈ endpoints P W ↔ ∃ w ∈ W, ∃ r, run (root P) w = some r ∧ remaining r = v := by
  simp [endpoints, Option.map_eq_some_iff]

/-- Under `Covers`, the remaining vectors of the reachable states are the endpoints. -/
theorem remaining_image_eq [Fintype Θ] {P : Θ → List (Op L)} {W : List (List Θ)}
    (hW : Covers P W) :
    remaining '' {s : State L Θ | system.Reach (root P) s} = {v | v ∈ endpoints P W} := by
  ext v
  constructor
  · rintro ⟨s, hs, rfl⟩
    induction hs with
    | refl => exact mem_endpoints.mpr ⟨[], hW.1, _, rfl, rfl⟩
    | @tail s t hs hm ih =>
      obtain ⟨i, hi⟩ := hm
      obtain ⟨w, hw, r, hr, hrem⟩ := mem_endpoints.mp ih
      have hrs : r = s := state_determined_by_positions (run_path hr).reach hs hrem
      subst hrs
      have hall := hW.2 w hw i
      have hfire : fire r i = some t := hi
      rw [hr, Option.bind_some, hfire] at hall
      simpa using hall
  · intro hv
    obtain ⟨w, -, r, hr, rfl⟩ := mem_endpoints.mp hv
    exact ⟨r, (run_path hr).reach, rfl⟩

/-- Under `Covers`, the reachable count is the number of distinct endpoints. -/
theorem reachable_ncard_eq [Fintype Θ] {P : Θ → List (Op L)} {W : List (List Θ)}
    (hW : Covers P W) :
    {s : State L Θ | system.Reach (root P) s}.ncard = (endpoints P W).toFinset.card := by
  have hinj : Set.InjOn remaining {s : State L Θ | system.Reach (root P) s} :=
    fun s hs t ht h => state_determined_by_positions hs ht h
  rw [← hinj.ncard_image, remaining_image_eq hW, ← Set.ncard_coe_finset]
  congr 1
  ext v
  simp

/-- A closed schedule family whose terminal end states are final gives deadlock
freedom. -/
theorem deadlockFree_of_covers [Fintype Θ]
    {P : Θ → List (Op L)} {W : List (List Θ)} (hW : Covers P W)
    (h : ∀ w ∈ W, (run (root P) w).all fun r =>
      decide ((∀ i, (fire r i).isNone = true) → ∀ i, r.program i = [])) :
    DeadlockFree system Final (root P) := by
  intro t ht hterm
  have hv : remaining t ∈ remaining '' {s : State L Θ | system.Reach (root P) s} := ⟨t, ht, rfl⟩
  rw [remaining_image_eq hW] at hv
  obtain ⟨w, hw, r, hr, hrem⟩ := mem_endpoints.mp hv
  obtain rfl := state_determined_by_positions (run_path hr).reach ht hrem
  have hc := h w hw
  rw [hr] at hc
  simp only [Option.all_some, decide_eq_true_eq] at hc
  exact hc fun i => by rw [(terminal_iff r).mp hterm i]; rfl

end Rule

end Minerva.Process.Deadlock.Locks

/-- info: 'Minerva.Process.Deadlock.Locks.rank_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Locks.rank_step

/-- info: 'Minerva.Process.Deadlock.Locks.length_add_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Locks.length_add_rank

/-- info: 'Minerva.Process.Deadlock.Locks.scheduleLength_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Locks.scheduleLength_le

/-- info: 'Minerva.Process.Deadlock.Locks.scheduleLength_le_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Locks.scheduleLength_le_root

/-- info: 'Minerva.Process.Deadlock.Locks.Tracks.eq_of_remaining_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Locks.Tracks.eq_of_remaining_eq

/-- info: 'Minerva.Process.Deadlock.Locks.state_determined_by_positions' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Locks.state_determined_by_positions

/-- info: 'Minerva.Process.Deadlock.Locks.Tracks.remaining_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Locks.Tracks.remaining_le

/-- info: 'Minerva.Process.Deadlock.Locks.positionIn_injOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Locks.positionIn_injOn

/-- info: 'Minerva.Process.Deadlock.Locks.reachable_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Locks.reachable_finite

/-- info: 'Minerva.Process.Deadlock.Locks.reachable_card_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Locks.reachable_card_le

/-- info: 'Minerva.Process.Deadlock.Locks.reachable_card_le_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Locks.reachable_card_le_pow

/-- info: 'Minerva.Process.Deadlock.Locks.reachable_card_le_longest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Locks.reachable_card_le_longest

/-- info: 'Minerva.Process.Deadlock.Locks.reachable_card_le_grid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Locks.reachable_card_le_grid

/-- info: 'Minerva.Process.Deadlock.Locks.mem_endpoints' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Locks.mem_endpoints

/-- info: 'Minerva.Process.Deadlock.Locks.remaining_image_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Locks.remaining_image_eq

/-- info: 'Minerva.Process.Deadlock.Locks.reachable_ncard_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Locks.reachable_ncard_eq

/-- info: 'Minerva.Process.Deadlock.Locks.deadlockFree_of_covers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Locks.deadlockFree_of_covers
