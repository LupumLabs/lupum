import Vav.Evaluation
import Vav.Quotation

/-! The captured vector determines the dependent argument and retained application. -/

namespace Vav.Vector

open Aeneas Aeneas.Std Result vav_core Indexed

def decode (environment : vector.Environment) : Σ length : Nat, Fin length → Bool :=
  ⟨environment.values.val.length, fun index => environment.values.val[index.val]⟩

structure Realizes (program : vector.Program) (code : Indexed.Term 1) : Prop where
  arity : program.body.term.arity = 1#usize
  encoding : Encodes program.body.term.body code
  quotation : quote_encoding program.body.term program.body.bytes = ok (.Ok program.body)

theorem admit_iff (length : Usize) (values : alloc.vec.Vec Bool)
    (environment : vector.Environment) :
    admit_vector length values = ok (.Ok environment) ↔
      alloc.vec.Vec.len values = length ∧ environment = ⟨values⟩ := by
  simp only [admit_vector, vector.Environment.new, bne_iff_ne]
  by_cases same : alloc.vec.Vec.len values = length
  · simp only [if_neg (not_not.mpr same), Result.ok.injEq, core.result.Result.Ok.injEq]
    exact ⟨fun equal => ⟨same, equal.symm⟩, fun equal => equal.2.symm⟩
  · simp [same]

theorem admit_refusal (length : Usize) (values : alloc.vec.Vec Bool)
    (mismatch : alloc.vec.Vec.len values ≠ length) :
    admit_vector length values = ok (.Err ⟨length, alloc.vec.Vec.len values⟩) := by
  simp [admit_vector, vector.Environment.new, mismatch]

theorem admitted_prefix (length : Usize) (values : alloc.vec.Vec Bool)
    (environment : vector.Environment)
    (admitted : admit_vector length values = ok (.Ok environment)) :
    (decode environment).1 = length.val ∧ environment.values = values := by
  obtain ⟨same, rfl⟩ := (admit_iff length values environment).mp admitted
  exact ⟨congrArg UScalar.val same, rfl⟩

theorem inspect (environment : vector.Environment) :
    inspect_vector environment = ok (alloc.vec.Vec.len environment.values,
      decide (alloc.vec.Vec.len environment.values = 0#usize),
      alloc.vec.Vec.deref environment.values) := rfl

theorem admit_site_iff (body : encoding.Quotation) (program : vector.Program) :
    admit_vector_site body = ok (.Ok program) ↔
      body.term.arity = 1#usize ∧ program = ⟨body⟩ := by
  simp only [admit_vector_site, vector.Program.new, encoding.Quotation.checked_bytes,
    encoding.CheckedBytes.impl.term, term.Term.impl.arity, bind_tc_ok, bne_iff_ne]
  by_cases arity : body.term.arity = 1#usize
  · simp only [if_neg (not_not.mpr arity), Result.ok.injEq, core.result.Result.Ok.injEq]
    exact ⟨fun equal => ⟨arity, equal.symm⟩, fun equal => equal.2.symm⟩
  · simp [arity]

theorem construct (body : encoding.Quotation) (code : Indexed.Term 1)
    (arity : body.term.arity = 1#usize) (encoding : Encodes body.term.body code)
    (quoted : quote_encoding body.term body.bytes = ok (.Ok body)) :
    ∃ program, admit_vector_site body = ok (.Ok program) ∧ Realizes program code :=
  ⟨⟨body⟩, (admit_site_iff _ _).mpr ⟨arity, rfl⟩, ⟨arity, encoding, quoted⟩⟩

/-- Scope comes from term admission; the actual calls determine all other realization data. -/
theorem admitted_realizes (lowered : term.Term) (bytes : alloc.vec.Vec U8)
    (body : encoding.Quotation) (program : vector.Program)
    (termScope : targetScoped lowered.arity.val lowered.body)
    (quoted : quote_encoding lowered bytes = ok (.Ok body))
    (admitted : admit_vector_site body = ok (.Ok program)) :
    ∃ code, Realizes program code := by
  obtain ⟨arity, rfl⟩ := (admit_site_iff body program).mp admitted
  have retained := (Quotation.construct_iff lowered bytes body).mp quoted
  have sameTerm : body.term = lowered :=
    congrArg (fun packet : encoding.Quotation => packet.term) retained.2
  have sameBytes : body.bytes = bytes :=
    congrArg (fun packet : encoding.Quotation => packet.bytes) retained.2
  have inScope : targetScoped 1 body.term.body := by
    have sameArity := congrArg UScalar.val arity
    simpa only [← sameTerm, sameArity, UScalar.ofNatCore_val_eq] using termScope
  exact ⟨ofScoped body.term.body inScope, arity,
    ofScoped_encodes body.term.body inScope, by simpa only [sameTerm, sameBytes] using quoted⟩

theorem capture (program : vector.Program) (environment : vector.Environment) :
    capture_vector_site program environment = ok ⟨program, environment⟩ := rfl

theorem inspect_site (captured : vector.Captured) :
    inspect_vector_site captured = ok (captured.program.body, captured.environment) := rfl

theorem inspect_application (application : vector.Application) :
    inspect_vector_application application =
      ok (application.captured, application.index, application.value) := rfl

theorem apply_outside (captured : vector.Captured) (index : Usize)
    (outside : captured.environment.values.val.length ≤ index.val) :
    apply_vector_site captured index = ok none := by
  simp only [apply_vector_site, vector.Captured.apply]
  rw [if_pos (by simpa using outside)]

theorem apply_inside (captured : vector.Captured) (code : Indexed.Term 1)
    (realized : Realizes captured.program code) (index : Usize)
    (inside : index.val < (decode captured.environment).1) :
    apply_vector_site captured index = ok (some ⟨captured, index,
      Indexed.eval code ((decode captured.environment).2 ⟨index.val, inside⟩, ())⟩) := by
  obtain ⟨bit, fetched, same⟩ := WP.spec_imp_exists
    (alloc.vec.Vec.index_usize_spec captured.environment.values index inside)
  have captures : Evaluation.Captures (arity := 0) ()
      (Array.to_slice (Std.Array.empty Bool)) := by
    refine ⟨rfl, ?_⟩
    intro slot
    exact Fin.elim0 slot
  have evaluated := Evaluation.evaluate realized.encoding () _ captures bit
  have bound : ¬ index ≥ alloc.vec.Vec.len captured.environment.values := by
    change ¬ index.val ≥ captured.environment.values.val.length
    exact Nat.not_le.mpr inside
  simp only [apply_vector_site, vector.Captured.apply, if_neg bound,
    alloc.vec.Vec.index_slice_index, fetched,
    encoding.Quotation.checked_bytes, encoding.CheckedBytes.impl.term,
    term.Term.evaluate, lift, bind_tc_ok, evaluated]
  simp only [same, decode]

theorem apply_eq (captured : vector.Captured) (code : Indexed.Term 1)
    (realized : Realizes captured.program code) (index : Usize) :
    apply_vector_site captured index =
      if inside : index.val < (decode captured.environment).1 then
        ok (some ⟨captured, index,
          Indexed.eval code ((decode captured.environment).2 ⟨index.val, inside⟩, ())⟩)
      else ok none := by
  split
  · exact apply_inside captured code realized index _
  · exact apply_outside captured index (Nat.le_of_not_lt ‹_›)

theorem source_meaning (program : vector.Program) (code : Indexed.Term 1)
    (realized : Realizes program code) (input : Bool) :
    Indexed.eval code (input, ()) = sourceMeaning program.body.source.body (fun _ => input) := by
  have retained := (Quotation.construct_iff _ _ _).mp realized.quotation
  have source : program.body.source.body = quoteTarget program.body.term.body := by
    have := congrArg (fun packet : encoding.Quotation => packet.source.body) retained.2
    exact this
  rw [source, quoteTarget_meaning]
  apply (Indexed.meaning_corresponds realized.encoding ?_).symm
  intro slot
  fin_cases slot
  rfl

theorem apply_source (captured : vector.Captured) (code : Indexed.Term 1)
    (realized : Realizes captured.program code) (index : Usize) :
    apply_vector_site captured index =
      if inside : index.val < (decode captured.environment).1 then
        ok (some ⟨captured, index, sourceMeaning captured.program.body.source.body
          (fun _ => (decode captured.environment).2 ⟨index.val, inside⟩)⟩)
      else ok none := by
  rw [apply_eq captured code realized index]
  split
  · rw [source_meaning captured.program code realized]
  · rfl

theorem returned (captured : vector.Captured) (code : Indexed.Term 1)
    (realized : Realizes captured.program code) (index : Usize)
    (result : vector.Application) (run : apply_vector_site captured index = ok (some result)) :
    result.captured = captured ∧ result.index = index ∧
      ∃ inside : index.val < (decode captured.environment).1,
        result.value = sourceMeaning captured.program.body.source.body
          (fun _ => (decode captured.environment).2 ⟨index.val, inside⟩) := by
  rw [apply_source captured code realized index] at run
  split at run
  · have same := Option.some.inj (Result.ok.inj run)
    subst result
    exact ⟨rfl, rfl, ‹_›, rfl⟩
  · cases run

/-- Coverage in the generated vector model does not assert native allocation success. -/
theorem coverage (length : Usize) (entries : Fin length.val → Bool) :
    ∃ (values : alloc.vec.Vec Bool) (environment : vector.Environment),
      admit_vector length values = ok (.Ok environment) ∧
        decode environment = ⟨length.val, entries⟩ := by
  let values : alloc.vec.Vec Bool := ⟨List.ofFn entries, by simp; scalar_tac⟩
  refine ⟨values, ⟨values⟩, (admit_iff _ _ _).mpr ⟨?_, rfl⟩, ?_⟩
  · apply UScalar.eq_of_val_eq
    simp [values]
  · exact List.equivSigmaTuple.right_inv ⟨length.val, entries⟩

end Vav.Vector

/-- info: 'Vav.Vector.decode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Vector.decode

/-- info: 'Vav.Vector.Realizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Vector.Realizes

/-- info: 'Vav.Vector.admit_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Vector.admit_iff

/-- info: 'Vav.Vector.admit_refusal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Vector.admit_refusal

/-- info: 'Vav.Vector.admitted_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Vector.admitted_prefix

/-- info: 'Vav.Vector.inspect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Vector.inspect

/-- info: 'Vav.Vector.admit_site_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Vector.admit_site_iff

/-- info: 'Vav.Vector.construct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Vector.construct

/-- info: 'Vav.Vector.admitted_realizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Vector.admitted_realizes

/-- info: 'Vav.Vector.capture' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Vav.Vector.capture

/-- info: 'Vav.Vector.inspect_site' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Vav.Vector.inspect_site

/-- info: 'Vav.Vector.inspect_application' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Vav.Vector.inspect_application

/-- info: 'Vav.Vector.apply_outside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Vector.apply_outside

/-- info: 'Vav.Vector.apply_inside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Vector.apply_inside

/-- info: 'Vav.Vector.apply_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Vector.apply_eq

/-- info: 'Vav.Vector.source_meaning' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Vector.source_meaning

/-- info: 'Vav.Vector.apply_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Vector.apply_source

/-- info: 'Vav.Vector.returned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Vector.returned

/-- info: 'Vav.Vector.coverage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Vector.coverage
