import Minerva.Verification.PetriCallFrameReturn

namespace Minerva.Verification.PetriCallFrame.ReturnExamples

open _root_.Petri.CallFrame Aeneas Aeneas.Std
open minerva.metis.petri

def swap : ResultSubstitution 2 2 where
  entry index := resultValue ⟨1 - index.val, by omega⟩

theorem swap_corresponds (inputs : Inputs) (left right : Datum) :
    swap.Corresponds inputs [left, right] [right, left] := by
  refine ⟨rfl, rfl, ?_⟩
  intro index
  fin_cases index <;> simp [swap, resultValue, decode]

theorem swap_preserves_new_return (inputs : Inputs) (left right returned : Datum) :
    decode inputs [right, left, returned]
      (substituteValue swap.lift (.tuple [.result 0, .result 2])) =
      some (.pair left returned) := by
  have correspondence := (swap_corresponds inputs left right).lift returned
  have preserved := decode_substitute swap.lift correspondence (.tuple [.result 0, .result 2])
  simpa [decode, decodeValues] using preserved

theorem dangling_result_stays_unavailable (inputs : Inputs) (left right : Datum) :
    inScope 2 (substituteValue swap (.result 2)) = false ∧
      decode inputs [right, left] (substituteValue swap (.result 2)) = none := by
  constructor
  · rw [inScope_substitute]
    simp [inScope]
  · rw [decode_substitute swap (swap_corresponds inputs left right)]
    simp [decode]

theorem retired_content_stays_exact (inputs : Inputs) (earlier : List Datum)
    (content : affine.AffineContent) :
    decode inputs (earlier ++ [.content content]) (returnedValue earlier.length).val =
      some (.content content) := decode_returned inputs earlier (.content content)

theorem cancellation_returns_packet {inputs : Inputs} {earlier : List Datum} {call : Call}
    (owner : fusion.Execution) (request : fusion.Request) (commit : Bool)
    (actual : callMeaning inputs earlier call =
      some (.ok (.pair (.owner owner) (.record ⟨request, commit, .Cancelled⟩)))) :
    Calls inputs earlier [call] [.pair (.owner owner) (.record ⟨request, commit, .Cancelled⟩)] := by
  exact ⟨actual, trivial⟩

theorem refusal_returns_packet {inputs : Inputs} {earlier : List Datum} {call : Call}
    (owner : fusion.Execution) (request : fusion.Request) (commit : Bool)
    (error : hybrid.AffinePreparationError)
    (actual : callMeaning inputs earlier call =
      some (.ok (.pair (.owner owner) (.record ⟨request, commit, .Refused error⟩)))) :
    Calls inputs earlier [call] [.pair (.owner owner) (.record ⟨request, commit, .Refused error⟩)] := by
  exact ⟨actual, trivial⟩

theorem generated_failure_is_preserved {source target : Nat}
    (σ : ResultSubstitution source target) {inputs : Inputs} {before after : List Datum}
    (agree : σ.Corresponds inputs before after) (call : Call) (error : Error)
    (failed : callMeaning inputs before call = some (.fail error)) :
    callMeaning inputs after (σ.call call) = some (.fail error) := by
  rw [callMeaning_substitute σ agree, failed]

theorem generated_divergence_is_preserved {source target : Nat}
    (σ : ResultSubstitution source target) {inputs : Inputs} {before after : List Datum}
    (agree : σ.Corresponds inputs before after) (call : Call)
    (diverged : callMeaning inputs before call = some .div) :
    callMeaning inputs after (σ.call call) = some .div := by
  rw [callMeaning_substitute σ agree, diverged]

end Minerva.Verification.PetriCallFrame.ReturnExamples

/-- info: 'Minerva.Verification.PetriCallFrame.ReturnExamples.swap_corresponds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCallFrame.ReturnExamples.swap_corresponds

/-- info: 'Minerva.Verification.PetriCallFrame.ReturnExamples.swap_preserves_new_return' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCallFrame.ReturnExamples.swap_preserves_new_return

/-- info: 'Minerva.Verification.PetriCallFrame.ReturnExamples.dangling_result_stays_unavailable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCallFrame.ReturnExamples.dangling_result_stays_unavailable

/-- info: 'Minerva.Verification.PetriCallFrame.ReturnExamples.retired_content_stays_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCallFrame.ReturnExamples.retired_content_stays_exact

/-- info: 'Minerva.Verification.PetriCallFrame.ReturnExamples.cancellation_returns_packet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCallFrame.ReturnExamples.cancellation_returns_packet

/-- info: 'Minerva.Verification.PetriCallFrame.ReturnExamples.refusal_returns_packet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCallFrame.ReturnExamples.refusal_returns_packet

/-- info: 'Minerva.Verification.PetriCallFrame.ReturnExamples.generated_failure_is_preserved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCallFrame.ReturnExamples.generated_failure_is_preserved

/-- info: 'Minerva.Verification.PetriCallFrame.ReturnExamples.generated_divergence_is_preserved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCallFrame.ReturnExamples.generated_divergence_is_preserved
