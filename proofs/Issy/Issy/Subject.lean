import Vav.Quotation
import Vav.Evaluation
import Vav.Checker.Canonical

/-! Exact arity-two quotation and generated execution; native adequacy is separate. -/

namespace Issy.Subject

open Aeneas Aeneas.Std Result vav_core Vav
open MinervaExtract.ResultModel

def lowered : term.Term := ⟨2#usize, .Parameter 1#usize⟩

def bytes : alloc.vec.Vec U8 :=
  ⟨targetCanonicalBytes lowered.body, by change 20 ≤ Usize.max; scalar_tac⟩

def quotation : encoding.Quotation :=
  ⟨⟨2#usize, .Parameter 1#usize⟩, lowered, bytes⟩

def indexed : Indexed.Term 2 := .param 1

def captures (second : Bool) : Slice Bool := ⟨[second], by scalar_tac⟩

theorem encoding_accepted :
    check.validate lowered.body 2#usize 2#usize (alloc.vec.Vec.deref bytes) = ok (.Ok ()) :=
  Checker.validate_canonical _ _ _ rfl (by decide)

theorem quotation_constructed : quote_encoding lowered bytes = ok (.Ok quotation) :=
  (Quotation.construct_iff _ _ _).mpr ⟨encoding_accepted, rfl⟩

theorem source_lowered : lower_source quotation.source = ok lowered :=
  Quotation.source_lower _ _ _ quotation_constructed

def checked : CheckedLowering quotation.source.body ⟨2, by decide⟩
    quotation.term.body quotation.term.arity (alloc.vec.Vec.deref quotation.bytes) :=
  Quotation.checked lowered bytes quotation ⟨2, by decide⟩ rfl (by change 1 < 2; decide)
    quotation_constructed

theorem indexed_exact : checked.indexed = indexed :=
  checked.encodes.unique (.parameter 1#usize (by decide))

theorem captures_agree (second : Bool) :
    Evaluation.Captures (arity := 1) (second, ()) (captures second) := by
  refine ⟨rfl, ?_⟩
  intro slot
  have same : slot = 0 := Fin.ext (by omega)
  subst slot
  rfl

theorem evaluate_return (first second : Bool) :
    core.evaluate quotation.term.body first (captures second) = ok second := by
  have evaluated := Evaluation.evaluate
    (Indexed.Encodes.parameter 1#usize (by decide : (1#usize).val < 2))
    (second, ()) (captures second) (captures_agree second) first
  exact evaluated

theorem checked_meaning (first second : Bool) :
    Indexed.eval checked.indexed (first, second, ()) = second := by
  rw [indexed_exact]
  rfl

/-- Preparation and execution are the actual generated calls, in that order. -/
def run (first second : Bool) : Dependent.Computation Bool check.EncodingError :=
  Dependent.chain (quote_encoding lowered bytes) (fun packet => do
    let value ← core.evaluate packet.term.body first (captures second)
    ok (.Ok value))

theorem run_return (first second : Bool) : run first second = ok (.Ok second) := by
  simp only [run, quotation_constructed, Dependent.chain, evaluate_return, bind_tc_ok]

/-- The refinement retains the value returned by this particular modeled call. -/
def certified (first second : Bool) :
    Dependent.Computation {value : Bool // value = second} check.EncodingError :=
  Dependent.certify (fun value => value = second) (run first second) (fun value returned => by
    rw [run_return] at returned
    cases returned
    rfl)

theorem certified_erases (first second : Bool) :
    Dependent.chain (certified first second) (fun value => ok (.Ok value.val)) =
      run first second :=
  Dependent.certify_erases _ _ _

theorem wrong_slot_changes_result :
    core.evaluate (.Parameter 0#usize) false (captures true) ≠
      core.evaluate quotation.term.body false (captures true) := by
  rw [evaluate_return]
  simp [core.evaluate]

theorem reordered_inputs_change_result : run false true ≠ run true false := by
  simp [run_return]

end Issy.Subject

/-- info: 'Issy.Subject.lowered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Subject.lowered

/-- info: 'Issy.Subject.bytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Subject.bytes

/-- info: 'Issy.Subject.quotation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Subject.quotation

/-- info: 'Issy.Subject.indexed' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Issy.Subject.indexed

/-- info: 'Issy.Subject.captures' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Subject.captures

/-- info: 'Issy.Subject.encoding_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Subject.encoding_accepted

/-- info: 'Issy.Subject.quotation_constructed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Subject.quotation_constructed

/-- info: 'Issy.Subject.source_lowered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Subject.source_lowered

/-- info: 'Issy.Subject.checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Subject.checked

/-- info: 'Issy.Subject.indexed_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Subject.indexed_exact

/-- info: 'Issy.Subject.captures_agree' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Subject.captures_agree

/-- info: 'Issy.Subject.evaluate_return' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Subject.evaluate_return

/-- info: 'Issy.Subject.checked_meaning' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Subject.checked_meaning

/-- info: 'Issy.Subject.run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Subject.run

/-- info: 'Issy.Subject.run_return' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Subject.run_return

/-- info: 'Issy.Subject.certified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Subject.certified

/-- info: 'Issy.Subject.certified_erases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Subject.certified_erases

/-- info: 'Issy.Subject.wrong_slot_changes_result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Subject.wrong_slot_changes_result

/-- info: 'Issy.Subject.reordered_inputs_change_result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Subject.reordered_inputs_change_result
