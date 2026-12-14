import Minerva.Transition.AdapterPeriodic
import Minerva.Transition.AdapterHardExamples

set_option autoImplicit false

/-!
# Examples of finite exactness without a halt

Examples for `Minerva.Transition.AdapterPeriodic`.

`bounce` of `Minerva.Transition.AdapterHardExamples` moves right and left for ever on the
blank tape. It never halts (`bounce_no_halt`), its run first returns at time 2 to time 0
(`bounce_firstReturn`), and no tape has a mark (`bounce_tapeBound`). So its hard instance
has a finite good adapter, and the least memory is 2 (`bounce_leastMemory`). `parity_good`
proves that the two-memory adapter `parity` is good; before, this was evaluation evidence
on a bounded run.

On the input `[true]`, `bounce` carries a mark across its cycle of two configurations
(`bounceMark_firstReturn`). The tape extent is 1 and the suffix set has two elements, so
the least memory is `2 + 2 - min 1 2 = 3` (`bounceMark_leastMemory`): one more than the
number of configurations. The value of the halting law at the same `t`, `|D|` and `K*`
would be 2; the cycle starts at time 0, so only one waiting memory can carry a suffix.

`grow` writes a mark and moves right for ever. Its configurations are pairwise distinct
(`grow_injective`), so its hard instance has no finite good adapter
(`grow_not_finiteExact`), and it never halts (`grow_no_halt`).

Evaluations. The module carries none.
-/

namespace Minerva.Transition.Adapter.Hard.Periodic.Examples

open Turing Least Hard.Examples

/-! ## A run that returns without a halt -/

/-- The first three configurations of `bounce`, as tapes. -/
theorem bounce_run : run bounce [] 0 = ⟨.p0, ⟨false, ListBlank.mk [], ListBlank.mk []⟩⟩ ∧
    run bounce [] 1 = ⟨.p1, ⟨false, ListBlank.mk [false], ListBlank.mk []⟩⟩ ∧
    run bounce [] 2 = ⟨.p0, ⟨false, ListBlank.mk [], ListBlank.mk [false]⟩⟩ :=
  ⟨rfl, rfl, rfl⟩

/-- A blank cell is no cell. -/
private theorem mk_false : (ListBlank.mk [false] : ListBlank Bool) = ListBlank.mk [] := by
  refine ListBlank.ext fun i => ?_
  rw [ListBlank.nth_mk, ListBlank.nth_mk]
  cases i <;> rfl

/-- `bounce` is back at its initial configuration at time 2. -/
theorem bounce_return : run bounce [] 2 = run bounce [] 0 := by
  rw [bounce_run.2.2, bounce_run.1, mk_false]

/-- The run of `bounce` first returns at time 2, to time 0. -/
theorem bounce_firstReturn : FirstReturn bounce [] 0 1 := by
  refine ⟨by omega, bounce_return, ?_⟩
  intro i hi j hj h
  have h01 : run bounce [] 0 ≠ run bounce [] 1 := by
    rw [bounce_run.1, bounce_run.2.1]
    intro h
    exact absurd (congrArg TM0.Cfg.q h) (by decide)
  rcases i with _ | _ | i <;> rcases j with _ | _ | j <;>
    first | rfl | omega | exact absurd h h01 | exact absurd h.symm h01

/-- No tape of `bounce` up to time 1 has a mark. -/
theorem bounce_tapeBound : TapeBound bounce [] 1 0 := by
  intro n hn k _
  rcases n with _ | _ | n
  · rw [bounce_run.1]; rfl
  · rw [bounce_run.2.1, mk_false]; rfl
  · omega

/-- `bounce` never halts. -/
theorem bounce_no_halt (t : ℕ) : ¬ FirstHalt bounce [] t := by
  intro h
  have hs : ∀ c : TM0.Cfg Bool Ctl2, (TM0.step bounce c).isSome = true := by
    rintro ⟨q, T⟩
    cases q <;> rfl
  have := hs (run bounce [] t)
  rw [Option.isSome_iff_ne_none] at this
  exact this (Option.isNone_iff_eq_none.mp h.1)

/-- The least memory of `bounce` is 2: the number of its configurations. -/
theorem bounce_least : least bounce [] 0 1 = 2 :=
  least_of_blank bounce_tapeBound

/-- A good adapter of the hard instance of `bounce` with at most `m` memories exists
exactly when `2 ≤ m`, although `bounce` never halts. -/
theorem bounce_leastMemory (m : ℕ) : (hardOf bounce []).ExactWithin m ↔ 2 ≤ m := by
  rw [leastMemory bounce_firstReturn, bounce_least]

/-- The hard instance of `bounce` has a finite good adapter. -/
theorem bounce_finiteExact : (hardOf bounce []).FiniteExact :=
  finiteExact_iff_returns.mpr bounce_firstReturn.returns

/-- `parity` is good for `bounce`: it has the genuine responses at every time. -/
theorem parity_good : (hardOf bounce []).Good parity := by
  refine good_iff_response.mpr ?_
  have hrun : ∀ n, run bounce [] (n + 2) = run bounce [] n := by
    intro n
    rw [show n + 2 = 2 + n by omega, run_add, bounce_return, ← run_add, Nat.zero_add]
  have hmem : ∀ n, memAt parity (n + 2) = memAt parity n := by
    intro n
    have hw : ∀ m : Fin 2, waitStep parity (waitStep parity m) = m := by decide
    rw [memAt, Function.iterate_succ_apply', Function.iterate_succ_apply', ← memAt, hw]
  have hquiet : ∀ m : Fin 2, (parity.choose m () false).1 = .pair false false := by decide
  have hbase : ∀ n ≤ 1, response parity n = enc (run bounce [] n) := by
    intro n hn
    funext k
    cases k with
    | zero => rcases n with _ | _ | n <;> first | rfl | omega
    | succ k =>
      rw [bounce_tapeBound n hn k (Nat.zero_le _)]
      exact hquiet _
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n 2 with h | h
    · exact hbase n (by omega)
    · obtain ⟨n', rfl⟩ : ∃ n', n = n' + 2 := ⟨n - 2, by omega⟩
      rw [hrun, ← ih n' (by omega), response, response, hmem]

/-! ## A cycle with a mark -/

/-- The first three configurations of `bounce` on the input `[true]`, as tapes. -/
theorem bounceMark_run :
    run bounce [true] 0 = ⟨.p0, ⟨true, ListBlank.mk [], ListBlank.mk []⟩⟩ ∧
    run bounce [true] 1 = ⟨.p1, ⟨false, ListBlank.mk [true], ListBlank.mk []⟩⟩ ∧
    run bounce [true] 2 = ⟨.p0, ⟨true, ListBlank.mk [], ListBlank.mk [false]⟩⟩ :=
  ⟨rfl, rfl, rfl⟩

/-- On the input `[true]` the run of `bounce` first returns at time 2, to time 0. -/
theorem bounceMark_firstReturn : FirstReturn bounce [true] 0 1 := by
  refine ⟨by omega, by rw [bounceMark_run.2.2, bounceMark_run.1, mk_false], ?_⟩
  intro i hi j hj h
  have h01 : run bounce [true] 0 ≠ run bounce [true] 1 := by
    rw [bounceMark_run.1, bounceMark_run.2.1]
    intro h
    exact absurd (congrArg TM0.Cfg.q h) (by decide)
  rcases i with _ | _ | i <;> rcases j with _ | _ | j <;>
    first | rfl | omega | exact absurd h h01 | exact absurd h.symm h01

/-- The tapes of `bounce` on `[true]` up to time 1 are blank beyond distance 1. -/
theorem bounceMark_tapeBound : TapeBound bounce [true] 1 1 := by
  intro n hn k hk
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rcases n with _ | _ | n
  · rw [bounceMark_run.1]; rfl
  · rw [bounceMark_run.2.1]; rfl
  · omega

/-- The tape extent is 1: at time 1 the mark is next to the head. -/
theorem bounceMark_tapeExtent : tapeExtent bounce [true] 1 = 1 := by
  refine le_antisymm (tapeExtent_le bounceMark_tapeBound) ?_
  by_contra hlt
  have h0 : tapeExtent bounce [true] 1 = 0 := by omega
  have hb := tapeBound_tapeExtent bounce [true] 1
  rw [h0] at hb
  have := hb 1 le_rfl 0 le_rfl
  rw [bounceMark_run.2.1] at this
  exact absurd this (by decide)

/-- The suffix set has two elements: the blank stream, and the stream that starts with the
mark. -/
theorem bounceMark_suffixCount : suffixCount bounce [true] 1 = 2 := by
  classical
  have hblank0 : ∀ i, stream bounce [true] 0 (i + 1) = .pair false false := by
    intro i
    unfold stream
    rw [bounceMark_run.1]
    rfl
  have hblank1 : ∀ i, stream bounce [true] 1 (i + 2) = .pair false false := by
    intro i
    unfold stream
    rw [bounceMark_run.2.1]
    rfl
  have hset : suffixSet bounce [true] 1 =
      {fun _ => .pair false false, sfx 1 (stream bounce [true] 1)} := by
    ext s
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨n, hn, j, hj, rfl⟩
      rcases n with _ | _ | n
      · left
        funext i
        obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
        exact hblank0 (i + j')
      · rcases j with _ | _ | j
        · omega
        · right
          rfl
        · left
          funext i
          exact hblank1 (i + j)
      · omega
    · rintro (rfl | rfl)
      · exact ⟨0, by omega, 1, le_rfl, by funext i; exact (hblank0 i).symm⟩
      · exact ⟨1, le_rfl, 1, le_rfl, rfl⟩
  have hne : (fun _ => .pair false false : ℕ → Out Ctl2) ≠ sfx 1 (stream bounce [true] 1) := by
    intro h
    have h0 := congrFun h 0
    simp only [sfx, stream] at h0
    rw [bounceMark_run.2.1] at h0
    exact absurd h0 (by decide)
  have hfin : (suffixSet_finite bounce [true] 1).toFinset =
      {fun _ => .pair false false, sfx 1 (stream bounce [true] 1)} := by
    ext s
    rw [Set.Finite.mem_toFinset, hset]
    simp
  unfold suffixCount
  rw [hfin, Finset.card_pair hne]

/-- The least memory of `bounce` on `[true]` is 3: one more than the number of its
configurations. -/
theorem bounceMark_least : least bounce [true] 0 1 = 3 := by
  unfold least
  rw [bounceMark_suffixCount, bounceMark_tapeExtent]
  decide

/-- A good adapter of the hard instance of `bounce` on `[true]` with at most `m` memories
exists exactly when `3 ≤ m`. -/
theorem bounceMark_leastMemory (m : ℕ) : (hardOf bounce [true]).ExactWithin m ↔ 3 ≤ m := by
  rw [leastMemory bounceMark_firstReturn, bounceMark_least]

/-! ## A run that never returns -/

/-- A machine that marks the scanned cell and moves right, for ever. -/
def grow : TM0.Machine Bool Unit := fun _ s =>
  if s then some ((), .move .right) else some ((), .write true)

/-- A half tape with marks at the first `k` cells. -/
private def ones (k : ℕ) : ListBlank Bool := (ListBlank.cons true)^[k] (ListBlank.mk [])

private theorem ones_nth (k i : ℕ) : (ones k).nth i = decide (i < k) := by
  induction k generalizing i with
  | zero => simp [ones, ListBlank.nth_mk]
  | succ k ih =>
    simp only [ones, Function.iterate_succ_apply']
    cases i with
    | zero => simp
    | succ i =>
      rw [ListBlank.nth_succ, ListBlank.tail_cons]
      have := ih i
      simp only [ones] at this
      rw [this]
      simp

private theorem ones_injective : Function.Injective ones := by
  intro k k' h
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h1 | h1
  · have := ones_nth k k
    rw [h, ones_nth] at this
    simp [h1] at this
  · have := ones_nth k k'
    rw [h, ones_nth] at this
    simp [h1] at this

private theorem grow_run (k : ℕ) :
    run grow [] (2 * k) = ⟨(), ⟨false, ones k, ListBlank.mk []⟩⟩ ∧
      run grow [] (2 * k + 1) = ⟨(), ⟨true, ones k, ListBlank.mk []⟩⟩ := by
  induction k with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    have h1 : run grow [] (2 * k + 1) = ⟨(), ⟨true, ones k, ListBlank.mk []⟩⟩ := ih.2
    have h2 : run grow [] (2 * (k + 1)) = ⟨(), ⟨false, ones (k + 1), ListBlank.mk []⟩⟩ := by
      rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, run_succ, h1]
      simp only [ones, Function.iterate_succ_apply']
      rfl
    refine ⟨h2, ?_⟩
    rw [run_succ, h2]
    rfl

/-- The configuration of `grow` at time `n`: the scanned symbol is the parity of `n`, and
`n / 2` marks lie to the left. -/
theorem grow_run_eq (n : ℕ) :
    run grow [] n = ⟨(), ⟨n % 2 == 1, ones (n / 2), ListBlank.mk []⟩⟩ := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [(grow_run k).1, show 2 * k % 2 = 0 by omega, show 2 * k / 2 = k by omega]
    rfl
  · rw [(grow_run k).2, show (2 * k + 1) % 2 = 1 by omega, show (2 * k + 1) / 2 = k by omega]
    rfl

/-- The configurations of `grow` are pairwise distinct. -/
theorem grow_injective : Function.Injective (run grow []) := by
  intro n n' h
  rw [grow_run_eq, grow_run_eq] at h
  have hh : (n % 2 == 1) = (n' % 2 == 1) := congrArg (fun c => c.Tape.head) h
  have hl : n / 2 = n' / 2 := ones_injective (congrArg (fun c => c.Tape.left) h)
  have hp : n % 2 = n' % 2 := by
    rcases Nat.mod_two_eq_zero_or_one n with h1 | h1 <;>
      rcases Nat.mod_two_eq_zero_or_one n' with h2 | h2 <;> rw [h1, h2] at hh ⊢ <;>
      first | rfl | exact absurd hh (by decide)
  omega

/-- The hard instance of `grow` has no finite good adapter. -/
theorem grow_not_finiteExact : ¬ (hardOf grow []).FiniteExact :=
  not_finiteExact_of_injective grow_injective

/-- `grow` never halts. -/
theorem grow_no_halt (t : ℕ) : ¬ FirstHalt grow [] t :=
  fun h => grow_not_finiteExact (finiteExact_iff_returns.mpr (returns_of_firstHalt h))

end Minerva.Transition.Adapter.Hard.Periodic.Examples

/-- info: 'Minerva.Transition.Adapter.Hard.Periodic.Examples.bounce_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Periodic.Examples.bounce_run

/-- info: 'Minerva.Transition.Adapter.Hard.Periodic.Examples.bounce_return' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Periodic.Examples.bounce_return

/-- info: 'Minerva.Transition.Adapter.Hard.Periodic.Examples.bounce_firstReturn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Periodic.Examples.bounce_firstReturn

/-- info: 'Minerva.Transition.Adapter.Hard.Periodic.Examples.bounce_tapeBound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Periodic.Examples.bounce_tapeBound

/-- info: 'Minerva.Transition.Adapter.Hard.Periodic.Examples.bounce_no_halt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Periodic.Examples.bounce_no_halt

/-- info: 'Minerva.Transition.Adapter.Hard.Periodic.Examples.bounce_least' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Periodic.Examples.bounce_least

/-- info: 'Minerva.Transition.Adapter.Hard.Periodic.Examples.bounce_leastMemory' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Periodic.Examples.bounce_leastMemory

/-- info: 'Minerva.Transition.Adapter.Hard.Periodic.Examples.bounce_finiteExact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Periodic.Examples.bounce_finiteExact

/-- info: 'Minerva.Transition.Adapter.Hard.Periodic.Examples.parity_good' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Periodic.Examples.parity_good

/-- info: 'Minerva.Transition.Adapter.Hard.Periodic.Examples.bounceMark_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Periodic.Examples.bounceMark_run

/-- info: 'Minerva.Transition.Adapter.Hard.Periodic.Examples.bounceMark_firstReturn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Periodic.Examples.bounceMark_firstReturn

/-- info: 'Minerva.Transition.Adapter.Hard.Periodic.Examples.bounceMark_tapeBound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Periodic.Examples.bounceMark_tapeBound

/-- info: 'Minerva.Transition.Adapter.Hard.Periodic.Examples.bounceMark_tapeExtent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Periodic.Examples.bounceMark_tapeExtent

/-- info: 'Minerva.Transition.Adapter.Hard.Periodic.Examples.bounceMark_suffixCount' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Periodic.Examples.bounceMark_suffixCount

/-- info: 'Minerva.Transition.Adapter.Hard.Periodic.Examples.bounceMark_least' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Periodic.Examples.bounceMark_least

/-- info: 'Minerva.Transition.Adapter.Hard.Periodic.Examples.bounceMark_leastMemory' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Periodic.Examples.bounceMark_leastMemory

/-- info: 'Minerva.Transition.Adapter.Hard.Periodic.Examples.grow_run_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Periodic.Examples.grow_run_eq

/-- info: 'Minerva.Transition.Adapter.Hard.Periodic.Examples.grow_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Periodic.Examples.grow_injective

/-- info: 'Minerva.Transition.Adapter.Hard.Periodic.Examples.grow_not_finiteExact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Periodic.Examples.grow_not_finiteExact

/-- info: 'Minerva.Transition.Adapter.Hard.Periodic.Examples.grow_no_halt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Periodic.Examples.grow_no_halt

/-- info: 'Minerva.Transition.Adapter.Hard.Periodic.Examples.grow' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Periodic.Examples.grow
