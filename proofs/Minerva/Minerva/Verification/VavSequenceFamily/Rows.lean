import Minerva.Verification.VavSequenceFamily.Model

/-! Complete ordered rows and the actual generated equality-cache computation. -/

open Aeneas Aeneas.Std Result ControlFlow WP vav_core

namespace Minerva.Verification.VavSequenceFamily

set_option backward.isDefEq.respectTransparency false in
private theorem tail_at (source : owned.sequence.Captured) (index : Usize)
    (bound : index.val < source.program.source.tails.val.length) :
    owned.sequence.Captured.tail source index =
      ok (some (tailView source source.program.source.tails.val[index.val])) := by
  have test : index < alloc.vec.Vec.len source.program.source.tails := bound
  obtain ⟨tail, fetched, same⟩ := spec_imp_exists
    (alloc.vec.Vec.index_usize_spec source.program.source.tails index bound)
  have fetched' :
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice owned.sequence.Tail)
        source.program.source.tails index = ok source.program.source.tails.val[index.val] := by
    rw [alloc.vec.Vec.index_slice_index]
    simpa only [same] using fetched
  simp only [owned.sequence.Captured.tail, test, if_true, fetched', bind_tc_ok,
    owned.continuation.TailView.new, tailView]

private structure Prefix (source : owned.sequence.Captured) (readout : Bool)
    (bits : alloc.vec.Vec Bool) (index : Usize) : Prop where
  position : index.val ≤ source.program.source.tails.val.length
  length : bits.val.length = index.val
  selected : ∀ (i : Nat) (bound : i < bits.val.length),
    owned.continuation.TailView.select
      (tailView source (source.program.source.tails.val[i]'(by omega))) () readout = ok bits.val[i]

set_option backward.isDefEq.respectTransparency false in
theorem row_total (source : owned.sequence.Captured) (total : SelectorsTotal source)
    (readout : Bool) :
    ∃ bits, sequence_family.row source readout = ok bits ∧ Row source readout bits.val := by
  let count := alloc.vec.Vec.len source.program.source.tails
  have size : count.val = source.program.source.tails.val.length := rfl
  have run : ∃ bits,
      sequence_family.row_loop source readout count
        (alloc.vec.Vec.with_capacity Bool count) 0#usize = ok bits ∧
      Row source readout bits.val := by
    unfold sequence_family.row_loop
    apply spec_imp_exists
    apply loop.spec_decr_nat
      (inv := fun q => Prefix source readout q.1 q.2)
      (measure := fun q => count.val - q.2.val)
    · rintro ⟨bits, index⟩ invariant
      dsimp only at invariant ⊢
      by_cases within : index.val < count.val
      · have test : index < count := within
        have bound : index.val < source.program.source.tails.val.length := by omega
        obtain ⟨bit, selected⟩ := total source.program.source.tails.val[index.val]
          (List.getElem_mem bound) readout
        have fetched := tail_at source index bound
        obtain ⟨after, pushed, appended⟩ := spec_imp_exists
          (alloc.vec.Vec.push_spec bits bit (by
            have maximum := count.hmax
            have length := invariant.length
            scalar_tac))
        obtain ⟨next, advanced, distance⟩ := spec_imp_exists
          (Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
        have distance : next.val = index.val + 1 := by simpa using distance
        simp only [sequence_family.row_loop.body, test, if_true, fetched,
          core.option.Option.unwrap, ofOption, bind_tc_ok, selected, pushed, advanced, spec_ok]
        refine ⟨⟨by have := invariant.position; omega, ?_, ?_⟩, by omega⟩
        · simp only [appended, List.length_append, List.length_singleton]
          rw [invariant.length, distance]
        · intro i inside
          by_cases old : i < bits.val.length
          · simpa only [appended, List.getElem_append_left old] using invariant.selected i old
          · have same : i = index.val := by
              have length := invariant.length
              simp only [appended, List.length_append, List.length_singleton] at inside
              omega
            subst i
            simpa [appended, ← invariant.length] using selected
      · have test : ¬ index < count := within
        simp only [sequence_family.row_loop.body, test, if_false, spec_ok]
        have last : index.val = source.program.source.tails.val.length := by
          have := invariant.position
          omega
        refine ⟨invariant.length.trans last, ?_⟩
        intro i bound
        exact invariant.selected i (by rw [invariant.length, last]; exact bound)
    · refine ⟨by simp, rfl, ?_⟩
      intro i impossible
      simp [alloc.vec.Vec.with_capacity] at impossible
  obtain ⟨bits, returned, complete⟩ := run
  exact ⟨bits, by simpa only [sequence_family.row, owned.sequence.Captured.impl.program,
    owned.sequence.Program.impl.source, bind_tc_ok] using returned, complete⟩

private theorem slice_at (bits : Slice Bool) (index : Usize) (bound : index.val < bits.val.length) :
    Slice.index_usize bits index = ok bits.val[index.val] := by
  obtain ⟨bit, fetched, same⟩ := spec_imp_exists (Slice.index_usize_spec bits index bound)
  simpa only [same] using fetched

set_option backward.isDefEq.respectTransparency false in
private theorem same_rows_loop (even odd : Slice Bool) (lengths : even.val.length = odd.val.length) :
    sequence_family.same_rows_loop even odd 0#usize = ok (decide (even.val = odd.val)) := by
  unfold sequence_family.same_rows_loop
  obtain ⟨answer, returned, correct⟩ : ∃ answer,
      loop (fun index => sequence_family.same_rows_loop.body even odd index) 0#usize = ok answer ∧
      answer = decide (even.val = odd.val) := by
    apply spec_imp_exists
    apply loop.spec_decr_nat
      (inv := fun index => index.val ≤ even.val.length ∧
        ∀ (i : Nat) (bound : i < even.val.length), i < index.val →
          even.val[i] = odd.val[i]'(by omega))
      (measure := fun index => even.val.length - index.val)
    · intro index ⟨position, previous⟩
      by_cases within : index.val < even.val.length
      · have test : index < Slice.len even := within
        have e := slice_at even index within
        have o := slice_at odd index (by omega)
        simp only [sequence_family.same_rows_loop.body, test, if_true, e, o, bind_tc_ok]
        by_cases different : even.val[index.val] ≠ odd.val[index.val]'(by omega)
        · have unequal : even.val ≠ odd.val := by
            intro same
            exact different (by simp [same])
          simp only [bne_iff_ne]
          rw [if_pos different]
          simp only [spec_ok, decide_eq_false unequal]
        · have equal : even.val[index.val] = odd.val[index.val]'(by omega) := by simpa using different
          obtain ⟨next, advanced, distance⟩ := spec_imp_exists
            (Usize.add_spec (x := index) (y := 1#usize) (by have := even.property; scalar_tac))
          have distance : next.val = index.val + 1 := by simpa using distance
          simp only [bne_iff_ne]
          rw [if_neg (not_not_intro equal)]
          simp only [advanced, bind_tc_ok, spec_ok]
          refine ⟨⟨by omega, ?_⟩, by omega⟩
          intro i bound before
          by_cases old : i < index.val
          · exact previous i bound old
          · have same : i = index.val := by omega
            subst i
            exact equal
      · have test : ¬ index < Slice.len even := within
        have equal : even.val = odd.val := by
          apply List.ext_getElem lengths
          intro i ei oi
          exact previous i ei (by omega)
        simp only [sequence_family.same_rows_loop.body, test, if_false, spec_ok,
          equal, decide_true]
    · exact ⟨by simp, by simp⟩
  exact correct ▸ returned

theorem same_rows_eq (even odd : Slice Bool) :
    sequence_family.same_rows even odd = ok (decide (even.val = odd.val)) := by
  by_cases lengths : even.val.length = odd.val.length
  · have same : Slice.len even = Slice.len odd := UScalar.eq_of_val_eq lengths
    simp only [sequence_family.same_rows, same, bne_self_eq_false, Bool.false_eq_true, if_false]
    exact same_rows_loop even odd lengths
  · have different : Slice.len even ≠ Slice.len odd := by
      intro same
      exact lengths (congrArg UScalar.val same)
    have unequal : even.val ≠ odd.val := by intro same; exact lengths (congrArg List.length same)
    simp only [sequence_family.same_rows, bne_iff_ne]
    rw [if_pos different]
    simp only [decide_eq_false unequal]

end Minerva.Verification.VavSequenceFamily

/-- info: 'Minerva.Verification.VavSequenceFamily.row_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavSequenceFamily.row_total

/-- info: 'Minerva.Verification.VavSequenceFamily.same_rows_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavSequenceFamily.same_rows_eq
