/- The generated consistency loop is the kernel walk over generated digests.

   `tree.verify_consistency_loop` (Rust `merci/titania/src/tree/mod.rs`, the `while` loop
   of `verify_consistency`) keeps a cursor into the node slice, two accumulators,
   and the two `u64` index registers. `runWalk` is tail recursive, so the walk that
   remains from the current state is a loop invariant: the ghost `target` is the
   walk from the start state. The measure is the slice length minus the cursor.

   The generated body tests the cursor first, then the total register; both exits
   return the cursor, the accumulators, and the total register. The Rust `||` of
   the hashing condition compiles to two copies of the hashing arm. The register
   operations meet `runWalk` on `.val`: `&&& 1` is `% 2`, and a shift by `k` is a
   division by `2 ^ k`. Each register is below `2 ^ 64`, so each shift amount is
   below the width and no shift fails. The node hash is a premise. -/
import Titania.Proofs

open Aeneas Aeneas.Std Result ControlFlow Error WP
open MinervaOrder.HistoryTree
open titania
open TitaniaExtract (Digest)

namespace Minerva.Verification.Titania

/-- The loop invariant against a ghost walk result `target`: the cursor is in
range, and the walk that remains from the current state is `target`. -/
def LoopInv (node : Digest → Digest → Digest) (nodes : Slice Digest)
    (target : Option (Digest × Digest × ℕ × ℕ))
    (state : Std.Usize × Digest × Digest × Std.U64 × Std.U64) : Prop :=
  state.1.val ≤ nodes.length ∧
    runWalk node (state.2.1, state.2.2.1) state.2.2.2.1.val state.2.2.2.2.val
      (nodes.val.drop state.1.val) = target

/-- The exit contract. An accepted walk reads every node and returns its
accumulators and its total counter; a refused walk stops before the last node. -/
def LoopExit (nodes : Slice Digest) (target : Option (Digest × Digest × ℕ × ℕ))
    (result : Std.Usize × Digest × Digest × Std.U64) : Prop :=
  match target with
  | some (fe, fl, _, s) =>
      result.1.val = nodes.length ∧ result.2.1 = fe ∧ result.2.2.1 = fl ∧
        result.2.2.2.val = s
  | none => result.1.val < nodes.length

private theorem and_one_val (f : Std.U64) : (f &&& 1#u64).val = f.val % 2 := by
  rw [UScalar.val_and]
  exact Nat.and_one_is_mod f.val

private theorem and_one_eq_one_iff (f : Std.U64) : f &&& 1#u64 = 1#u64 ↔ f.val % 2 = 1 := by
  rw [UScalar.eq_equiv, and_one_val]
  rfl

private theorem and_one_eq_zero_iff (f : Std.U64) : f &&& 1#u64 = 0#u64 ↔ f.val % 2 = 0 := by
  rw [UScalar.eq_equiv, and_one_val]
  rfl

/-- One unit shift of a register. -/
private theorem shiftOne_spec (x : Std.U64) :
    (x >>> (1#i32 : Std.I32)) ⦃ z => z.val = x.val / 2 ⦄ := by
  apply WP.spec_mono (U64.ShiftRight_IScalar_spec x (1#i32 : Std.I32) (by decide) (by decide))
  intro z hz
  rw [hz.1, Nat.shiftRight_eq_div_pow]
  rfl

/-- The realignment amount of the equal arm is below the register width. -/
private theorem align_bound (f : Std.U64) (nonzero : f.val ≠ 0) {align : Std.U32}
    (align_val : align.val = trailingZeros f.val) : align.val < 64 := by
  have width := trailingZeros_lt_width nonzero f.hBounds
  rw [align_val]
  norm_num at width ⊢
  omega

/-- The body keeps the invariant and decreases the slice length minus the
cursor, or exits under the exit contract. -/
private theorem body_spec (node : Digest → Digest → Digest)
    (node_eq : ∀ left right, tree.node_hash left right = ok (node left right))
    (nodes : Slice Digest) (target : Option (Digest × Digest × ℕ × ℕ))
    (state : Std.Usize × Digest × Digest × Std.U64 × Std.U64)
    (inv : LoopInv node nodes target state) :
    tree.verify_consistency_loop.body nodes state.1 state.2.1 state.2.2.1
        state.2.2.2.1 state.2.2.2.2 ⦃ r =>
      match r with
      | .done y => LoopExit nodes target y
      | .cont x' => LoopInv node nodes target x' ∧
          nodes.length - x'.1.val < nodes.length - state.1.val ⦄ := by
  obtain ⟨cursor, fe, fl, f, s⟩ := state
  obtain ⟨inRange, walk⟩ := inv
  simp only at inRange walk ⊢
  unfold tree.verify_consistency_loop.body
  by_cases more : cursor.val < nodes.length
  · have lt : cursor < Slice.len nodes := by scalar_tac
    rw [if_pos lt]
    have drop_eq : nodes.val.drop cursor.val =
        nodes.val[cursor.val] :: nodes.val.drop (cursor.val + 1) :=
      List.drop_eq_getElem_cons more
    rw [drop_eq, runWalk_cons] at walk
    by_cases zero : s.val = 0
    · have s_zero : s = 0#u64 := UScalar.eq_of_val_eq zero
      simp only [s_zero, bne_self_eq_false, Bool.false_eq_true, if_false, WP.spec_ok]
      rw [if_pos zero] at walk
      subst walk
      exact more
    · have s_ne : (s != 0#u64) = true := by
        simp only [bne_iff_ne, ne_eq]
        intro h
        exact zero (by rw [h]; rfl)
      rw [if_pos s_ne]
      rw [if_neg zero] at walk
      have within := nodes.length_ineq
      step with (Slice.index_usize_spec nodes cursor more) as ⟨sibling, sibling_eq⟩
      simp only [lift, bind_tc_ok]
      by_cases odd : f.val % 2 = 1
      · rw [if_pos ((and_one_eq_one_iff f).mpr odd)]
        rw [node_eq, node_eq]
        simp only [bind_tc_ok]
        rw [if_neg (fun h => by have := (and_one_eq_zero_iff f).mp h; omega)]
        simp only [bind_tc_ok]
        step with (shiftOne_spec f) as ⟨f2, f2_val⟩
        step with (shiftOne_spec s) as ⟨s2, s2_val⟩
        step as ⟨next, next_val⟩
        rw [if_pos (Or.inl odd), if_neg (by omega)] at walk
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · show next.val ≤ nodes.length
          omega
        · show runWalk node (node sibling fe, node sibling fl) f2.val s2.val
            (nodes.val.drop next.val) = target
          rw [next_val, f2_val, s2_val, sibling_eq]
          exact walk
        · show nodes.length - next.val < nodes.length - cursor.val
          omega
      · have even : f.val % 2 = 0 := by omega
        rw [if_neg (fun h => odd ((and_one_eq_one_iff f).mp h))]
        by_cases equal : f = s
        · have equal_val : f.val = s.val := by rw [equal]
          rw [if_pos equal]
          rw [node_eq, node_eq]
          simp only [bind_tc_ok]
          rw [if_pos ((and_one_eq_zero_iff f).mpr even)]
          obtain ⟨align, align_eq, align_val⟩ :=
            TitaniaExtract.trailingZeros_model f (by omega)
          have bound := align_bound f (by omega) align_val
          rw [align_eq, bind_tc_ok]
          step with (U64.ShiftRight_spec f align bound) as ⟨f1, f1_val, _⟩
          step with (U64.ShiftRight_spec s align bound) as ⟨s1, s1_val, _⟩
          step with (shiftOne_spec f1) as ⟨f2, f2_val⟩
          step with (shiftOne_spec s1) as ⟨s2, s2_val⟩
          step as ⟨next, next_val⟩
          rw [if_pos (Or.inr equal_val), if_pos even] at walk
          refine ⟨⟨?_, ?_⟩, ?_⟩
          · show next.val ≤ nodes.length
            omega
          · show runWalk node (node sibling fe, node sibling fl) f2.val s2.val
              (nodes.val.drop next.val) = target
            rw [next_val, f2_val, s2_val, f1_val, s1_val, Nat.shiftRight_eq_div_pow,
              Nat.shiftRight_eq_div_pow, align_val, sibling_eq]
            exact walk
          · show nodes.length - next.val < nodes.length - cursor.val
            omega
        · have unequal_val : f.val ≠ s.val := fun h => equal (UScalar.eq_of_val_eq h)
          rw [if_neg equal]
          rw [node_eq]
          simp only [bind_tc_ok]
          step with (shiftOne_spec f) as ⟨f2, f2_val⟩
          step with (shiftOne_spec s) as ⟨s2, s2_val⟩
          step as ⟨next, next_val⟩
          rw [if_neg (by omega)] at walk
          refine ⟨⟨?_, ?_⟩, ?_⟩
          · show next.val ≤ nodes.length
            omega
          · show runWalk node (fe, node fl sibling) f2.val s2.val
              (nodes.val.drop next.val) = target
            rw [next_val, f2_val, s2_val, sibling_eq]
            exact walk
          · show nodes.length - next.val < nodes.length - cursor.val
            omega
  · have not_lt : ¬cursor < Slice.len nodes := by scalar_tac
    rw [if_neg not_lt]
    simp only [WP.spec_ok]
    have at_end : cursor.val = nodes.length := by omega
    have drop_nil : nodes.val.drop cursor.val = [] := by
      apply List.drop_eq_nil_of_le
      simp [Slice.length] at at_end
      omega
    rw [drop_nil, runWalk_nil] at walk
    subst walk
    exact ⟨at_end, rfl, rfl, rfl⟩

/-- The generated loop is `runWalk` over the generated digests, from every start
state with the cursor in range. It never fails and it terminates. A `some` walk
reads every node and returns its accumulators and total counter; a `none` walk
(the total counter reaches zero with nodes left) stops below the slice length. -/
theorem verifyConsistencyLoop_spec (node : Digest → Digest → Digest)
    (node_eq : ∀ left right, tree.node_hash left right = ok (node left right))
    (nodes : Slice Digest)
    (i : Std.Usize) (fe fl : Digest) (f s : Std.U64) (inRange : i.val ≤ nodes.length) :
    tree.verify_consistency_loop nodes i fe fl f s ⦃ r =>
      LoopExit nodes (runWalk node (fe, fl) f.val s.val (nodes.val.drop i.val)) r ⦄ := by
  unfold tree.verify_consistency_loop
  apply loop.spec_decr_nat
    (fun state : Std.Usize × Digest × Digest × Std.U64 × Std.U64 =>
      nodes.length - state.1.val)
    (LoopInv node nodes (runWalk node (fe, fl) f.val s.val (nodes.val.drop i.val)))
  · rintro ⟨cursor, fe', fl', f', s'⟩ inv
    dsimp only
    apply WP.spec_mono (body_spec node node_eq nodes _ (cursor, fe', fl', f', s') inv)
    intro r hr
    cases r <;> exact hr
  · exact ⟨inRange, rfl⟩

end Minerva.Verification.Titania

/-- info: 'Minerva.Verification.Titania.LoopInv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Titania.LoopInv

/-- info: 'Minerva.Verification.Titania.LoopExit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Titania.LoopExit

/-- info: 'Minerva.Verification.Titania.verifyConsistencyLoop_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 tree.node_hash] -/
#guard_msgs in
#print axioms Minerva.Verification.Titania.verifyConsistencyLoop_spec
