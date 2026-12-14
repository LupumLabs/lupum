import Desc.Vave.Funs
import Vav.Owned

/-! Scope and source retention for the actual finite admission functions. -/

open Aeneas Aeneas.Std Result ControlFlow WP vav_core

namespace Minerva.Verification.Vave.Sequence

private theorem bind_ok {A B : Type} (x : Result A) (f : A → Result B) (b : B) :
    (x >>= f) = ok b ↔ ∃ a, x = ok a ∧ f a = ok b := by
  cases x <;> simp

def TailScoped (parameters : Nat) (tail : owned.sequence.Tail) : Prop :=
  tail.template.assignment.«parameters».val = parameters

def SourceScoped (source : owned.sequence.Source) : Prop :=
  source.«parameters».val ≤ 8 ∧
    Vav.Owned.PureScoped source.«parameters».val source.first.argument ∧
    ∀ tail ∈ source.tails.val, TailScoped source.«parameters».val tail

def CapturedScoped (source : owned.sequence.Captured) : Prop :=
  SourceScoped source.program.source ∧
    source.captures.val.length = source.program.source.«parameters».val

theorem admission_source (source : owned.sequence.Source) (limit : Usize)
    (program : owned.sequence.Program)
    (call : owned.sequence.Program.admit source limit = ok (.Ok program)) :
    program.source = source := by
  unfold owned.sequence.Program.admit at call
  obtain ⟨checked, _, call⟩ := (bind_ok _ _ _).mp call
  cases checked with
  | Ok _ =>
    have same : program = ⟨source⟩ := by simpa using call.symm
    exact congrArg owned.sequence.Program.source same
  | Err _ => simp at call

theorem admission_error_source (source : owned.sequence.Source) (limit : Usize)
    (error : owned.sequence.AdmissionFailure)
    (call : owned.sequence.Program.admit source limit = ok (.Err error)) :
    error.source = source := by
  unfold owned.sequence.Program.admit at call
  obtain ⟨checked, _, call⟩ := (bind_ok _ _ _).mp call
  cases checked with
  | Ok _ => simp at call
  | Err reason =>
    have same : error = ⟨reason, source⟩ := by simpa using call.symm
    exact congrArg owned.sequence.AdmissionFailure.source same

theorem capture_iff (program : owned.sequence.Program) (values : alloc.vec.Vec Bool)
    (source : owned.sequence.Captured) :
    owned.sequence.Program.capture program values = ok (.Ok source) ↔
      values.val.length = program.source.«parameters».val ∧ source = ⟨program, values⟩ := by
  simp only [owned.sequence.Program.capture, owned.sequence.Program.parameters,
    bind_tc_ok, bne_iff_ne]
  split <;> simp_all [eq_comm]

theorem capture_error_inputs (program : owned.sequence.Program) (values : alloc.vec.Vec Bool)
    (error : owned.sequence.CaptureFailure)
    (call : owned.sequence.Program.capture program values = ok (.Err error)) :
    error.program = program ∧ error.captures = values := by
  simp only [owned.sequence.Program.capture, owned.sequence.Program.parameters,
    bind_tc_ok] at call
  split at call
  · simp only [Result.ok.injEq, core.result.Result.Err.injEq] at call
    subst error
    exact ⟨rfl, rfl⟩
  · simp at call

theorem first_total (source : owned.sequence.Captured) (scope : CapturedScoped source) :
    ∃ bit, owned.sequence.Captured.first source =
      ok (source.program.source.first.operation, bit) := by
  cases argument : source.program.source.first.argument with
  | Constant bit => exact ⟨bit, by simp [owned.sequence.Captured.first, argument]⟩
  | Parameter index =>
    have bound : index.val < source.captures.val.length := by
      simpa [argument, Vav.Owned.PureScoped, scope.2] using scope.1.2.1
    obtain ⟨bit, call, _⟩ := spec_imp_exists
      (alloc.vec.Vec.index_usize_spec source.captures
        (core.convert.num.FromUsizeU8.from index) (by simpa using bound))
    exact ⟨bit, by simp [owned.sequence.Captured.first, argument, lift, call]⟩

private theorem index_value {T : Type} (values : alloc.vec.Vec T) (index : Usize)
    (bound : index.val < values.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) values index =
      ok values.val[index.val] := by
  rw [alloc.vec.Vec.index_slice_index]
  obtain ⟨value, call, same⟩ := spec_imp_exists
    (alloc.vec.Vec.index_usize_spec values index bound)
  simpa only [same] using call

set_option backward.isDefEq.respectTransparency false in
theorem tails_check (parameters : U8) (tails : alloc.vec.Vec owned.sequence.Tail) :
    ∃ checked, owned.sequence.Program.check_loop0 parameters tails 0#usize = ok checked ∧
      (checked = .Ok () ↔ ∀ tail ∈ tails.val, TailScoped parameters.val tail) := by
  unfold owned.sequence.Program.check_loop0
  apply spec_imp_exists
  apply loop.spec_decr_nat
    (inv := fun index => index.val ≤ tails.val.length ∧
      ∀ (j : Nat) (bound : j < tails.val.length), j < index.val →
        TailScoped parameters.val tails.val[j])
    (measure := fun index => tails.val.length - index.val)
  · intro index ⟨position, previous⟩
    by_cases within : index.val < tails.val.length
    · have test : index < alloc.vec.Vec.len tails := by simpa using within
      have fetched := index_value tails index within
      simp only [owned.sequence.Program.check_loop0.body, test, if_true,
        fetched, record.Program.impl.assignment, assignment.Quotation.declaration,
        encoding.Quotation.checked_bytes, assignment.Declaration.impl.parameters,
        bind_tc_ok, lift]
      obtain ⟨next, advanced, nextValue⟩ := spec_imp_exists
        (Usize.add_spec (x := index) (y := 1#usize) (by have := tails.property; scalar_tac))
      have distance : next.val = index.val + 1 := by simpa using nextValue
      by_cases fits : TailScoped parameters.val tails.val[index.val]
      · have equal : tails.val[index.val].template.assignment.«parameters» =
            core.convert.num.FromUsizeU8.from parameters := UScalar.eq_of_val_eq (by simpa [TailScoped] using fits)
        simp only [bne_iff_ne]
        rw [if_neg (not_not_intro equal), advanced]
        simp only [bind_tc_ok, spec_ok]
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        intro j bound before
        by_cases old : j < index.val
        · exact previous j bound old
        · have same : j = index.val := by omega
          subst j
          exact fits
      · have different : tails.val[index.val].template.assignment.«parameters» ≠
            core.convert.num.FromUsizeU8.from parameters := by
          intro equal
          apply fits
          simpa [TailScoped] using congrArg UScalar.val equal
        simp only [bne_iff_ne]
        rw [if_pos different, advanced]
        simp only [bind_tc_ok, spec_ok]
        constructor
        · intro impossible
          cases impossible
        · intro all
          exact False.elim (fits (all _ (List.getElem_mem within)))
    · have test : ¬ index < alloc.vec.Vec.len tails := by simpa using within
      simp only [owned.sequence.Program.check_loop0.body, test, if_false, spec_ok]
      constructor
      · intro _ tail member
        obtain ⟨j, bound, rfl⟩ := List.mem_iff_getElem.mp member
        exact previous j bound (by omega)
      · intro _
        trivial
  · exact ⟨by simp, by simp⟩


theorem count_success (tails limit count : Usize)
    (call : owned.sequence.invocation_count tails limit = ok (.Ok count)) :
    count.val = tails.val + 1 ∧ count.val ≤ limit.val := by
  unfold owned.sequence.invocation_count at call
  cases checked : Usize.checked_add tails 1#usize with
  | none => simp [lift, checked] at call
  | some found =>
    simp only [lift, checked, bind_tc_ok] at call
    split at call
    · simp at call
    · cases call
      have exactCount := Usize.checked_add_bv_spec tails 1#usize
      rw [checked] at exactCount
      exact ⟨by simpa using exactCount.2.1, by scalar_tac⟩

theorem count_total (tails limit : Usize) (bound : tails.val + 1 ≤ limit.val) :
    ∃ count, owned.sequence.invocation_count tails limit = ok (.Ok count) ∧
      count.val = tails.val + 1 := by
  have exactCount := Usize.checked_add_bv_spec tails 1#usize
  cases checked : Usize.checked_add tails 1#usize with
  | none =>
    rw [checked] at exactCount
    have maximum := limit.hmax
    scalar_tac
  | some count =>
    rw [checked] at exactCount
    have value : count.val = tails.val + 1 := by simpa using exactCount.2.1
    have within : count.val ≤ limit.val := by omega
    exact ⟨count, by simp [owned.sequence.invocation_count, lift, checked, within], value⟩

theorem tails_check_iff (parameters : U8) (tails : alloc.vec.Vec owned.sequence.Tail) :
    owned.sequence.Program.check_loop0 parameters tails 0#usize = ok (.Ok ()) ↔
      ∀ tail ∈ tails.val, TailScoped parameters.val tail := by
  obtain ⟨checked, call, good⟩ := tails_check parameters tails
  rw [call]
  simpa only [Result.ok.injEq] using good

private theorem check_loops_eq (parameters : U8) (tails : alloc.vec.Vec owned.sequence.Tail)
    (index : Usize) :
    owned.sequence.Program.check_loop1 parameters tails index =
      owned.sequence.Program.check_loop0 parameters tails index := rfl

set_option backward.isDefEq.respectTransparency false in
theorem check_success (source : owned.sequence.Source) (limit : Usize)
    (call : owned.sequence.Program.check source limit = ok (.Ok ())) :
    source.tails.val.length + 1 ≤ limit.val ∧ SourceScoped source := by
  unfold owned.sequence.Program.check at call
  obtain ⟨counted, countedCall, call⟩ := (bind_ok _ _ _).mp call
  cases counted with
  | Err reason =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at call
  | Ok count =>
    have size := count_success (alloc.vec.Vec.len source.tails) limit count countedCall
    have value : count.val = source.tails.val.length + 1 := by simpa using size.1
    have budget : source.tails.val.length + 1 ≤ limit.val := by omega
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at call
    split at call
    · simp at call
    · rename_i parameters
      have parameterBound : source.«parameters».val ≤ 8 := by scalar_tac
      cases argument : source.first.argument with
      | Constant bit =>
        simp only [argument] at call
        exact ⟨budget, parameterBound, by simp [Vav.Owned.PureScoped, argument],
          (tails_check_iff _ _).mp call⟩
      | Parameter index =>
        simp only [argument] at call
        split at call
        · simp at call
        · rename_i coordinate
          rw [check_loops_eq] at call
          exact ⟨budget, parameterBound, by simpa [Vav.Owned.PureScoped, argument] using coordinate,
            (tails_check_iff _ _).mp call⟩

set_option backward.isDefEq.respectTransparency false in
theorem check_of_scoped (source : owned.sequence.Source) (limit : Usize)
    (budget : source.tails.val.length + 1 ≤ limit.val) (scope : SourceScoped source) :
    owned.sequence.Program.check source limit = ok (.Ok ()) := by
  obtain ⟨count, counted, _⟩ := count_total (alloc.vec.Vec.len source.tails) limit (by simpa using budget)
  have parameters : ¬ source.«parameters» > 8#u8 := by have := scope.1; scalar_tac
  simp only [owned.sequence.Program.check, counted, core.result.Result.Insts.CoreOpsTry.branch,
    bind_tc_ok, parameters, if_false]
  have tails := (tails_check_iff source.«parameters» source.tails).mpr scope.2.2
  cases argument : source.first.argument with
  | Constant bit => exact tails
  | Parameter index =>
    have coordinate : ¬ index ≥ source.«parameters» := by
      have := scope.2.1
      simp only [Vav.Owned.PureScoped, argument] at this
      scalar_tac
    simpa only [coordinate, if_false, check_loops_eq] using tails

theorem admission_iff (source : owned.sequence.Source) (limit : Usize)
    (program : owned.sequence.Program) :
    owned.sequence.Program.admit source limit = ok (.Ok program) ↔
      source.tails.val.length + 1 ≤ limit.val ∧ SourceScoped source ∧ program = ⟨source⟩ := by
  constructor
  · intro call
    have same : program = ⟨source⟩ := by
      have retained := admission_source source limit program call
      cases program
      cases retained
      rfl
    unfold owned.sequence.Program.admit at call
    obtain ⟨checked, checkCall, call⟩ := (bind_ok _ _ _).mp call
    cases checked with
    | Err reason => simp at call
    | Ok value =>
      cases value
      exact ⟨(check_success source limit checkCall).1,
        (check_success source limit checkCall).2, same⟩
  · rintro ⟨budget, scope, rfl⟩
    simp [owned.sequence.Program.admit, check_of_scoped source limit budget scope]

end Minerva.Verification.Vave.Sequence

/-- info: 'Minerva.Verification.Vave.Sequence.TailScoped' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.TailScoped

/-- info: 'Minerva.Verification.Vave.Sequence.SourceScoped' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.SourceScoped

/-- info: 'Minerva.Verification.Vave.Sequence.CapturedScoped' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.CapturedScoped

/-- info: 'Minerva.Verification.Vave.Sequence.admission_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.admission_source

/-- info: 'Minerva.Verification.Vave.Sequence.admission_error_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.admission_error_source

/-- info: 'Minerva.Verification.Vave.Sequence.capture_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.capture_iff

/-- info: 'Minerva.Verification.Vave.Sequence.capture_error_inputs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.capture_error_inputs

/-- info: 'Minerva.Verification.Vave.Sequence.first_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.first_total

/-- info: 'Minerva.Verification.Vave.Sequence.tails_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.tails_check

/-- info: 'Minerva.Verification.Vave.Sequence.count_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.count_success

/-- info: 'Minerva.Verification.Vave.Sequence.count_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.count_total

/-- info: 'Minerva.Verification.Vave.Sequence.tails_check_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.tails_check_iff

/-- info: 'Minerva.Verification.Vave.Sequence.check_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.check_success

/-- info: 'Minerva.Verification.Vave.Sequence.check_of_scoped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.check_of_scoped

/-- info: 'Minerva.Verification.Vave.Sequence.admission_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.admission_iff

/-- info: 'vav_core.owned.continuation.TailView' depends on axioms: [propext] -/
#guard_msgs in
#print axioms vav_core.owned.continuation.TailView

/-- info: 'vav_core.owned.sequence.First' does not depend on any axioms -/
#guard_msgs in
#print axioms vav_core.owned.sequence.First

/-- info: 'vav_core.owned.sequence.Tail' depends on axioms: [propext] -/
#guard_msgs in
#print axioms vav_core.owned.sequence.Tail

/-- info: 'vav_core.owned.sequence.Source' depends on axioms: [propext] -/
#guard_msgs in
#print axioms vav_core.owned.sequence.Source

/-- info: 'vav_core.owned.sequence.AdmissionError' does not depend on any axioms -/
#guard_msgs in
#print axioms vav_core.owned.sequence.AdmissionError

/-- info: 'vav_core.owned.sequence.AdmissionFailure' does not depend on any axioms -/
#guard_msgs in
#print axioms vav_core.owned.sequence.AdmissionFailure

/-- info: 'vav_core.owned.sequence.Program' depends on axioms: [propext] -/
#guard_msgs in
#print axioms vav_core.owned.sequence.Program

/-- info: 'vav_core.owned.sequence.Captured' depends on axioms: [propext] -/
#guard_msgs in
#print axioms vav_core.owned.sequence.Captured

/-- info: 'vav_core.owned.sequence.CaptureError' does not depend on any axioms -/
#guard_msgs in
#print axioms vav_core.owned.sequence.CaptureError

/-- info: 'vav_core.owned.sequence.CaptureFailure' depends on axioms: [propext] -/
#guard_msgs in
#print axioms vav_core.owned.sequence.CaptureFailure

/-- info: 'vav_core.owned.continuation.TailView.new' depends on axioms: [propext] -/
#guard_msgs in
#print axioms vav_core.owned.continuation.TailView.new

/-- info: 'vav_core.owned.continuation.TailView.bind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vav_core.owned.continuation.TailView.bind

/-- info: 'vav_core.owned.continuation.TailView.select' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vav_core.owned.continuation.TailView.select

/-- info: 'vav_core.owned.continuation.Captured.tail_view' depends on axioms: [propext] -/
#guard_msgs in
#print axioms vav_core.owned.continuation.Captured.tail_view

/-- info: 'vav_core.owned.sequence.Tail.impl.operation' depends on axioms: [propext] -/
#guard_msgs in
#print axioms vav_core.owned.sequence.Tail.impl.operation

/-- info: 'vav_core.owned.sequence.invocation_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vav_core.owned.sequence.invocation_count

/-- info: 'vav_core.owned.sequence.AdmissionFailure.into_parts' depends on axioms: [propext] -/
#guard_msgs in
#print axioms vav_core.owned.sequence.AdmissionFailure.into_parts

/-- info: 'vav_core.owned.sequence.Program.check_loop0.body' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vav_core.owned.sequence.Program.check_loop0.body

/-- info: 'vav_core.owned.sequence.Program.check_loop0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vav_core.owned.sequence.Program.check_loop0

/-- info: 'vav_core.owned.sequence.Program.check_loop1.body' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vav_core.owned.sequence.Program.check_loop1.body

/-- info: 'vav_core.owned.sequence.Program.check_loop1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vav_core.owned.sequence.Program.check_loop1

/-- info: 'vav_core.owned.sequence.Program.check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vav_core.owned.sequence.Program.check

/-- info: 'vav_core.owned.sequence.Program.admit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vav_core.owned.sequence.Program.admit

/-- info: 'vav_core.owned.sequence.Program.impl.source' depends on axioms: [propext] -/
#guard_msgs in
#print axioms vav_core.owned.sequence.Program.impl.source

/-- info: 'vav_core.owned.sequence.Program.parameters' depends on axioms: [propext] -/
#guard_msgs in
#print axioms vav_core.owned.sequence.Program.parameters

/-- info: 'vav_core.owned.sequence.Program.invocations' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vav_core.owned.sequence.Program.invocations

/-- info: 'vav_core.owned.sequence.Program.capture' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms vav_core.owned.sequence.Program.capture

/-- info: 'vav_core.owned.sequence.CaptureFailure.into_parts' depends on axioms: [propext] -/
#guard_msgs in
#print axioms vav_core.owned.sequence.CaptureFailure.into_parts

/-- info: 'vav_core.owned.sequence.Captured.impl.program' depends on axioms: [propext] -/
#guard_msgs in
#print axioms vav_core.owned.sequence.Captured.impl.program

/-- info: 'vav_core.owned.sequence.Captured.impl.captures' depends on axioms: [propext] -/
#guard_msgs in
#print axioms vav_core.owned.sequence.Captured.impl.captures

/-- info: 'vav_core.owned.sequence.Captured.first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vav_core.owned.sequence.Captured.first

/-- info: 'vav_core.owned.sequence.Captured.tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vav_core.owned.sequence.Captured.tail
