import Anna.Deferred

/-! The const record loop traverses static children in declaration order.
    Its cursor decides whether to call a child and how many inputs to give it.
    The final common addition is paid once per output cell. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result
open anna.paths anna.prefix
open Anna.Paths Anna.Routes Anna.Expansion Anna.Budgets Anna.Nodes
open Anna.Construct Anna.Columns Anna.Deferred

namespace Anna.Spread

abbrev Extend (S : Type) := S → Sizes → Std.Usize → Std.Usize → Result Sizes

def Correct {S : Type} (extend : Extend S) (s : S) (l : Layout) (total : Size)
    (count : Std.U32) : Prop :=
  ∀ (buf : Sizes) (start inputs : Std.Usize), start.val + inputs.val * count.val ≤ buf.length →
    Ready buf start.val inputs.val total.max.val →
    ∃ out, extend s buf start inputs = ok out ∧
      Expanded buf out start.val inputs.val count.val (Widths l)

/-- Projections of the reference walk from the current field through
    the final common addition. The transition itself is extracted. -/
structure Row {S : Type} (src : Source S) (extend : Extend S) where
  run : List S → Sizes → Std.Usize → Std.Usize → Product → Result Sizes
  finish : ∀ buf first stop state, run [] buf first stop state =
    add_common buf first stop state.common
  skip : ∀ f fs buf first stop state next,
    state.include (src.count f) (src.size f) = ok (none, next) →
    run (f :: fs) buf first stop state = run fs buf first stop next
  call : ∀ f fs buf first stop state next stride mid,
    state.include (src.count f) (src.size f) = ok (some stride, next) →
    extend f buf first stride = ok mid →
    run (f :: fs) buf first stop state = run fs mid first stop next

variable {S : Type} {src : Source S} {extend : Extend S} {d : Nat}
  {fs : List S} {l : Layout} {total : Size} {n : Nat}

private theorem walk (row : Row src extend) (chain : Products.Chain (Built src d) fs l total n)
    (child : ∀ v a t c, Built src d v a t c → Correct extend v a t c)
    (buf : Sizes) (first stop : Std.Usize) (state : Product)
    (endAt : stop.val = first.val + state.stride.val * n)
    (space : stop.val ≤ buf.length) (bounded : Bounded state.common)
    (room : state.common.max.val + total.max.val ≤ sliceMax.val)
    (safe : Ready buf first.val state.stride.val (state.common.max.val + total.max.val)) :
    ∃ out, row.run fs buf first stop state = ok out ∧
      Expanded buf out first.val state.stride.val n (Shift state.common l) := by
  induction chain generalizing buf state with
  | empty =>
    rw [row.finish, Deferred.empty]
    exact safe.shift bounded (by omega) (by simpa using endAt) space
  | @cons v vs a b head tail total count rest entry later lo hi ih =>
    have valid := certify entry
    obtain ⟨size, paths⟩ := stored entry
    by_cases one : count.val = 1
    · obtain ⟨sum, step, good, high, plus⟩ := shared state count head one bounded valid.bounded
        (by omega)
      rw [← size, ← paths] at step
      rw [row.skip _ _ _ _ _ _ _ step, ← delay valid one b plus, one, Nat.one_mul]
      have next : sum.max.val + tail.max.val = state.common.max.val + total.max.val := by omega
      exact ih buf ⟨state.stride, sum⟩ (by simpa [one] using endAt) space good
        (by simpa only [next] using room) (by simpa only [next] using safe)
    obtain ⟨pos, _, complete⟩ := Products.properties
      (fields (src := src) (fun _ _ _ _ => certify) later)
    have fit : first.val + state.stride.val * count.val ≤ buf.length := by
      have le := Nat.le_mul_of_pos_right (state.stride.val * count.val) pos
      rw [Nat.mul_assoc] at le
      omega
    have width : state.stride.val * count.val ≤ UScalar.max .Usize := by
      have len : buf.length ≤ UScalar.max .Usize := by scalar_tac
      omega
    obtain ⟨stride, step, strideEq⟩ := branch state count head one width
    rw [← size, ← paths] at step
    obtain ⟨mid, run, filled⟩ := child _ _ _ _ entry buf first state.stride fit (safe.less (by omega))
    rw [row.call _ _ _ _ _ _ _ _ _ step run]
    have margin : Ready buf first.val state.stride.val
        (head.max.val + (state.common.max.val + tail.max.val)) := safe.less (by omega)
    have ready := margin.next filled (capped valid)
    have nextEnd : stop.val = first.val + stride.val * rest := by
      rw [strideEq, Nat.mul_assoc, endAt]
    obtain ⟨out, done, next⟩ := ih mid ⟨stride, state.common⟩ nextEnd
      (by rw [filled.1]; exact space) bounded (by change state.common.max.val + tail.max.val ≤ _; omega)
      (by rw [← strideEq] at ready; exact ready)
    refine ⟨_, done, ?_⟩
    change Expanded mid out first.val stride.val rest (Shift state.common b) at next
    rw [strideEq] at next
    rw [← Deferred.expand valid state.common complete]
    exact product pos filled next

theorem record (row : Row src extend) (chain : Products.Chain (Built src d) fs l total n)
    (child : ∀ v a t c, Built src d v a t c → Correct extend v a t c)
    (buf : Sizes) (first stop inputs : Std.Usize) (endAt : stop.val = first.val + inputs.val * n)
    (space : stop.val ≤ buf.length) (bounded : total.max.val ≤ sliceMax.val)
    (safe : Ready buf first.val inputs.val total.max.val) :
    ∃ state out, Product.new inputs = ok state ∧ row.run fs buf first stop state = ok out ∧
      Expanded buf out first.val inputs.val n (Widths l) := by
  obtain ⟨out, run, filled⟩ := walk row chain child buf first stop ⟨inputs, fixed 0#usize⟩ endAt
    space (by simp [Bounded, fixed]) (by simpa [fixed]) (by simpa [fixed])
  simp only [zero] at filled
  exact ⟨_, out, initial inputs, run, filled⟩

/-- info: 'Anna.Spread.record' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms record

end Anna.Spread
