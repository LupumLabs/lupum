import Minerva.Verification.VavSequenceFamily.Rows

/-! Actual constructor outcomes, with ordered resource checks and exact operand recovery. -/

open Aeneas Aeneas.Std Result vav_core
open Minerva.Affect.DependentCode

namespace Minerva.Verification.VavSequenceFamily

theorem entry_count_total (tails limit : Usize) :
    ∃ result, sequence_family.entry_count tails limit = ok result := by
  cases computed : Usize.checked_mul tails 2#usize with
  | none => exact ⟨.Err .ProfileOverflow, by simp [sequence_family.entry_count, computed, lift]⟩
  | some required =>
    by_cases denied : required > limit
    · exact ⟨.Err (.ProfileEntries required limit), by
        simp only [sequence_family.entry_count, computed, lift, bind_tc_ok]
        rw [if_pos denied]⟩
    · exact ⟨.Ok required, by
        simp only [sequence_family.entry_count, computed, lift, bind_tc_ok]
        rw [if_neg denied]⟩

theorem entry_count_overflow (tails limit : Usize) (overflow : Usize.max < tails.val * 2) :
    sequence_family.entry_count tails limit = ok (.Err .ProfileOverflow) := by
  have spec := Usize.checked_mul_bv_spec tails 2#usize
  cases computed : Usize.checked_mul tails 2#usize with
  | none => simp [sequence_family.entry_count, computed, lift]
  | some required => simp only [computed] at spec; norm_num at spec; omega

theorem entry_count_fits (tails limit : Usize) (fits : tails.val * 2 ≤ Usize.max) :
    ∃ required, required.val = tails.val * 2 ∧
      sequence_family.entry_count tails limit =
        ok (if required > limit then .Err (.ProfileEntries required limit) else .Ok required) := by
  have spec := Usize.checked_mul_bv_spec tails 2#usize
  cases computed : Usize.checked_mul tails 2#usize with
  | none => simp only [computed] at spec; norm_num at spec; omega
  | some required =>
    simp only [computed] at spec
    refine ⟨required, by simpa using spec.2.1, ?_⟩
    simp only [sequence_family.entry_count, computed, lift, bind_tc_ok]
    split <;> rfl

theorem entry_count_success_iff (tails limit required : Usize) :
    sequence_family.entry_count tails limit = ok (.Ok required) ↔
      required.val = tails.val * 2 ∧ required.val ≤ limit.val := by
  by_cases fits : tails.val * 2 ≤ Usize.max
  · obtain ⟨actual, size, returned⟩ := entry_count_fits tails limit fits
    rw [returned]
    by_cases denied : actual > limit
    · rw [if_pos denied]
      simp only [Result.ok.injEq, reduceCtorEq, false_iff, not_and]
      intro same
      have : required.val > limit.val := by rw [same, ← size]; exact denied
      omega
    · rw [if_neg denied]
      simp only [Result.ok.injEq, core.result.Result.Ok.injEq]
      constructor
      · rintro rfl; exact ⟨size, by exact Nat.le_of_not_gt denied⟩
      · rintro ⟨same, _⟩
        exact UScalar.eq_of_val_eq (size.trans same.symm)
  · rw [entry_count_overflow tails limit (by omega)]
    simp only [Result.ok.injEq, reduceCtorEq, false_iff, not_and]
    intro same
    have maximum := required.hmax
    scalar_tac

theorem entry_count_success (tails limit : Usize) (funded : tails.val * 2 ≤ limit.val) :
    ∃ required, sequence_family.entry_count tails limit = ok (.Ok required) ∧
      required.val = tails.val * 2 := by
  have fits : tails.val * 2 ≤ Usize.max := by have := limit.hmax; scalar_tac
  obtain ⟨required, size, _⟩ := entry_count_fits tails limit fits
  exact ⟨required, (entry_count_success_iff tails limit required).mpr ⟨size, by omega⟩, size⟩

theorem entry_count_exhausted (tails limit : Usize) (fits : tails.val * 2 ≤ Usize.max)
    (exhausted : limit.val < tails.val * 2) :
    ∃ required, required.val = tails.val * 2 ∧
      sequence_family.entry_count tails limit = ok (.Err (.ProfileEntries required limit)) := by
  obtain ⟨required, size, returned⟩ := entry_count_fits tails limit fits
  have denied : required > limit := by change limit.val < required.val; omega
  exact ⟨required, size, by simpa only [if_pos denied] using returned⟩

theorem refusal_accessors (refusal : sequence_family.Refusal) :
    sequence_family.Refusal.impl.error refusal = ok refusal.error ∧
    sequence_family.Refusal.into_parts refusal = ok (refusal.error, refusal.even, refusal.odd) := ⟨rfl, rfl⟩

/-- Entry refusal precedes every selector and width computation, regardless of source validity. -/
theorem new_entry_refusal (source : owned.sequence.Captured) (even odd : finite.Code)
    (limit : Usize) (error : sequence_family.Error)
    (refused : sequence_family.entry_count (alloc.vec.Vec.len source.program.source.tails) limit =
      ok (.Err error)) :
    sequence_family.Family.new source even odd limit = ok (.Err ⟨error, even, odd⟩) := by
  simp only [sequence_family.Family.new, owned.sequence.Captured.impl.program,
    owned.sequence.Program.impl.source, bind_tc_ok, refused]

private theorem width_total (code : finite.Code) (wf : VavFinite.Code.Wf code) :
    ∃ width, finite.Code.width code = ok width ∧
      width.val = FiniteNormalizers.card (VavFinite.Code.code code) := by
  obtain ⟨metrics, returned, exact_metrics, _, _⟩ := VavFinite.Node.Wf.metrics wf
  exact ⟨metrics.width, by simp only [finite.Code.width, returned, bind_tc_ok], exact_metrics.width⟩

/-- A complete classification includes both original Codes on every ordinary refusal. -/
def NewContract (source : owned.sequence.Captured) (even odd : finite.Code) (limit : Usize) :
    core.result.Result sequence_family.Family sequence_family.Refusal → Prop
  | .Ok family => family.source = source ∧ family.even = even ∧ family.odd = odd ∧
      Family.Wf family ∧ source.program.source.tails.val.length * 2 ≤ limit.val
  | .Err refusal => refusal.even = even ∧ refusal.odd = odd ∧
      ((refusal.error = .ProfileOverflow ∧ Usize.max < source.program.source.tails.val.length * 2) ∨
        (∃ required, refusal.error = .ProfileEntries required limit ∧
          required.val = source.program.source.tails.val.length * 2 ∧
          limit.val < required.val) ∨
        (∃ even_row odd_row even_width odd_width,
          sequence_family.row source false = ok even_row ∧
          sequence_family.row source true = ok odd_row ∧
          Row source false even_row.val ∧ Row source true odd_row.val ∧
          even_row.val = odd_row.val ∧
          refusal.error = .IncompatibleWidths even_width odd_width ∧
          even_width.val = FiniteNormalizers.card (VavFinite.Code.code even) ∧
          odd_width.val = FiniteNormalizers.card (VavFinite.Code.code odd) ∧
          even_width ≠ odd_width ∧ source.program.source.tails.val.length * 2 ≤ limit.val))

set_option backward.isDefEq.respectTransparency false in
theorem new_total (source : owned.sequence.Captured) (total : SelectorsTotal source)
    (even odd : finite.Code) (even_wf : VavFinite.Code.Wf even) (odd_wf : VavFinite.Code.Wf odd)
    (limit : Usize) :
    ∃ result, sequence_family.Family.new source even odd limit = ok result ∧
      NewContract source even odd limit result := by
  let tails := alloc.vec.Vec.len source.program.source.tails
  have count : tails.val = source.program.source.tails.val.length := rfl
  by_cases fits : tails.val * 2 ≤ Usize.max
  · by_cases funded : tails.val * 2 ≤ limit.val
    · obtain ⟨required, admitted, _⟩ := entry_count_success tails limit funded
      have admitted' : sequence_family.entry_count (alloc.vec.Vec.len source.program.source.tails) limit =
          ok (.Ok required) := admitted
      obtain ⟨even_row, he, even_complete⟩ := row_total source total false
      obtain ⟨odd_row, ho, odd_complete⟩ := row_total source total true
      have cached : sequence_family.same_rows (alloc.vec.Vec.deref even_row)
          (alloc.vec.Vec.deref odd_row) = ok (decide (even_row.val = odd_row.val)) := by
        simpa only [alloc.vec.Vec.deref] using
          same_rows_eq (alloc.vec.Vec.deref even_row) (alloc.vec.Vec.deref odd_row)
      obtain ⟨even_width, ew, even_size⟩ := width_total even even_wf
      obtain ⟨odd_width, ow, odd_size⟩ := width_total odd odd_wf
      have base : sequence_family.Family.new source even odd limit =
          (do
            let collapsed ← sequence_family.same_rows (alloc.vec.Vec.deref even_row) (alloc.vec.Vec.deref odd_row)
            if collapsed then do
              let e ← finite.Code.width even
              let o ← finite.Code.width odd
              if e != o then ok (.Err ⟨.IncompatibleWidths e o, even, odd⟩)
              else ok (.Ok ⟨source, even, odd, even_row, odd_row, true⟩)
            else ok (.Ok ⟨source, even, odd, even_row, odd_row, false⟩)) := by
        simp only [sequence_family.Family.new, owned.sequence.Captured.impl.program,
          owned.sequence.Program.impl.source, bind_tc_ok, admitted', he, ho]
      by_cases rows_equal : even_row.val = odd_row.val
      · have collapse : sequence_family.same_rows (alloc.vec.Vec.deref even_row)
            (alloc.vec.Vec.deref odd_row) = ok true := by simpa [rows_equal] using cached
        by_cases widths_equal : even_width = odd_width
        · refine ⟨.Ok ⟨source, even, odd, even_row, odd_row, true⟩, ?_, ?_⟩
          · simp only [base, collapse, ew, ow, bind_tc_ok, if_true, widths_equal,
              bne_self_eq_false, Bool.false_eq_true, if_false]
          · refine ⟨rfl, rfl, rfl, ⟨even_wf, odd_wf, even_complete, odd_complete, ?_, ?_⟩, funded⟩
            · simp [rows_equal]
            · intro _; exact even_size.symm.trans ((congrArg UScalar.val widths_equal).trans odd_size)
        · refine ⟨.Err ⟨.IncompatibleWidths even_width odd_width, even, odd⟩, ?_, ?_⟩
          · simp only [base, collapse, ew, ow, bind_tc_ok, if_true, bne_iff_ne]
            rw [if_pos widths_equal]
          · exact ⟨rfl, rfl, Or.inr (Or.inr ⟨even_row, odd_row, even_width, odd_width,
              he, ho, even_complete, odd_complete, rows_equal, rfl, even_size, odd_size,
              widths_equal, funded⟩)⟩
      · have collapse : sequence_family.same_rows (alloc.vec.Vec.deref even_row)
            (alloc.vec.Vec.deref odd_row) = ok false := by simpa [rows_equal] using cached
        refine ⟨.Ok ⟨source, even, odd, even_row, odd_row, false⟩, ?_, ?_⟩
        · simp only [base, collapse, bind_tc_ok, Bool.false_eq_true, if_false]
        · refine ⟨rfl, rfl, rfl, ⟨even_wf, odd_wf, even_complete, odd_complete, ?_, ?_⟩, funded⟩
          · simp [rows_equal]
          · intro impossible; cases impossible
    · obtain ⟨required, size, refused⟩ := entry_count_exhausted tails limit fits (by omega)
      exact ⟨.Err ⟨.ProfileEntries required limit, even, odd⟩,
        new_entry_refusal source even odd limit _ refused,
        rfl, rfl, Or.inr (Or.inl ⟨required, rfl, size, by omega⟩)⟩
  · exact ⟨.Err ⟨.ProfileOverflow, even, odd⟩,
      new_entry_refusal source even odd limit _ (entry_count_overflow tails limit (by omega)),
      rfl, rfl, Or.inl ⟨rfl, by omega⟩⟩

theorem new_success_sound (source : owned.sequence.Captured) (total : SelectorsTotal source)
    (even odd : finite.Code) (even_wf : VavFinite.Code.Wf even) (odd_wf : VavFinite.Code.Wf odd)
    (limit : Usize) (family : sequence_family.Family)
    (returned : sequence_family.Family.new source even odd limit = ok (.Ok family)) :
    family.source = source ∧ family.even = even ∧ family.odd = odd ∧ Family.Wf family ∧
      source.program.source.tails.val.length * 2 ≤ limit.val := by
  obtain ⟨result, actual, contract⟩ := new_total source total even odd even_wf odd_wf limit
  have same : result = .Ok family := Result.ok.inj (actual.symm.trans returned)
  simpa only [same, NewContract] using contract

theorem new_refusal_sound (source : owned.sequence.Captured) (total : SelectorsTotal source)
    (even odd : finite.Code) (even_wf : VavFinite.Code.Wf even) (odd_wf : VavFinite.Code.Wf odd)
    (limit : Usize) (refusal : sequence_family.Refusal)
    (returned : sequence_family.Family.new source even odd limit = ok (.Err refusal)) :
    NewContract source even odd limit (.Err refusal) := by
  obtain ⟨result, actual, contract⟩ := new_total source total even odd even_wf odd_wf limit
  have same : result = .Err refusal := Result.ok.inj (actual.symm.trans returned)
  exact same ▸ contract

/-- Sufficient allowance and compatible actual rows imply public construction succeeds.
This is a theorem about the constructor's decision, not a native input law field. -/
theorem new_complete (source : owned.sequence.Captured) (total : SelectorsTotal source)
    (even odd : finite.Code) (even_wf : VavFinite.Code.Wf even) (odd_wf : VavFinite.Code.Wf odd)
    (limit : Usize) (funded : source.program.source.tails.val.length * 2 ≤ limit.val)
    (compatible : ∀ even_bits odd_bits,
      Row source false even_bits → Row source true odd_bits → even_bits = odd_bits →
        FiniteNormalizers.card (VavFinite.Code.code even) =
          FiniteNormalizers.card (VavFinite.Code.code odd)) :
    ∃ family, sequence_family.Family.new source even odd limit = ok (.Ok family) ∧
      family.source = source ∧ family.even = even ∧ family.odd = odd ∧ Family.Wf family := by
  obtain ⟨result, returned, contract⟩ := new_total source total even odd even_wf odd_wf limit
  cases result with
  | Ok family =>
    exact ⟨family, returned, contract.1, contract.2.1, contract.2.2.1, contract.2.2.2.1⟩
  | Err refusal =>
    rcases contract.2.2 with overflow | exhausted | incompatible
    · have maximum := limit.hmax
      scalar_tac
    · obtain ⟨required, _, size, denied⟩ := exhausted
      omega
    · obtain ⟨even_row, odd_row, even_width, odd_width, _, _, even_complete, odd_complete,
        rows_equal, _, even_size, odd_size, unequal, _⟩ := incompatible
      have same := compatible even_row.val odd_row.val even_complete odd_complete rows_equal
      exact False.elim (unequal (UScalar.eq_of_val_eq (even_size.trans (same.trans odd_size.symm))))

end Minerva.Verification.VavSequenceFamily

/-- info: 'Minerva.Verification.VavSequenceFamily.entry_count_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavSequenceFamily.entry_count_total

/-- info: 'Minerva.Verification.VavSequenceFamily.entry_count_overflow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavSequenceFamily.entry_count_overflow

/-- info: 'Minerva.Verification.VavSequenceFamily.entry_count_fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavSequenceFamily.entry_count_fits

/-- info: 'Minerva.Verification.VavSequenceFamily.entry_count_success_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavSequenceFamily.entry_count_success_iff

/-- info: 'Minerva.Verification.VavSequenceFamily.entry_count_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavSequenceFamily.entry_count_success

/-- info: 'Minerva.Verification.VavSequenceFamily.entry_count_exhausted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavSequenceFamily.entry_count_exhausted

/-- info: 'Minerva.Verification.VavSequenceFamily.refusal_accessors' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.VavSequenceFamily.refusal_accessors

/-- info: 'Minerva.Verification.VavSequenceFamily.new_entry_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavSequenceFamily.new_entry_refusal

/-- info: 'Minerva.Verification.VavSequenceFamily.NewContract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavSequenceFamily.NewContract

/-- info: 'Minerva.Verification.VavSequenceFamily.new_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavSequenceFamily.new_total

/-- info: 'Minerva.Verification.VavSequenceFamily.new_success_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavSequenceFamily.new_success_sound

/-- info: 'Minerva.Verification.VavSequenceFamily.new_refusal_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavSequenceFamily.new_refusal_sound

/-- info: 'Minerva.Verification.VavSequenceFamily.new_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavSequenceFamily.new_complete
