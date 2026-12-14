import Vav.ObservationAssignment
import MinervaOrder.FutureEvidenceCurrentWitness

/-! Nested labels remain distinct from immutable captures under diagonal substitution. -/

namespace Vav.Observation.Examples

open Indexed CategoryTheory MinervaOrder.FutureEvidence

private def nested : Descriptor 2 :=
  .observe (.branch (.param 0) (.branch (.param 1) (.lit false) (.lit true)) (.param 1))
    (.observe (.branch (.param 1) (.param 2) (.param 3))
      (.pure (.branch (.param 0)
        (.branch (.param 1) (.literal 7) (.literal 3))
        (.branch (.param 1) (.literal 2) (.literal 0)))))

private def diagonal : Substitution 2 1 := fun _ => .param 0

theorem nested_diagonal :
    nested.reindex diagonal =
      .observe (.branch (.param 0) (.branch (.param 1) (.lit false) (.lit true)) (.param 1))
        (.observe (.branch (.param 1) (.param 2) (.param 2))
          (.pure (.branch (.param 0)
            (.branch (.param 1) (.literal 7) (.literal 3))
            (.branch (.param 1) (.literal 2) (.literal 0))))) := rfl

theorem nested_diagonal_eval (capture witness : Bool) :
    (nested.reindex diagonal).eval (capture, ()) witness =
      if capture then (if witness then 3 else 7) else (if witness then 2 else 0) := by
  cases capture <;> cases witness <;> rfl

private def constants : Substitution 2 0 := Fin.cases (.lit true) (fun _ => .lit false)

theorem nested_constants_eval (witness : Bool) :
    (nested.reindex constants).eval () witness = if witness then 0 else 7 := by
  cases witness <;> rfl

private def readout : FreeTransport.chainValues ⟶ (Functor.const (Fin 2)).obj (ULift Bool) where
  app _ := ↾ULift.up
  naturality _ _ _ := rfl

private theorem late_member : true ∈ FreeTransport.late.app (FreeTransport.toLast 0) := by
  change true ∈ ({true} : Finset Bool)
  exact Finset.mem_singleton_self true

theorem late_lookup :
    ((nested.uniform readout).app FreeTransport.late ⟨(true, (true, ()))⟩).app
      (FreeTransport.toLast 0) true late_member = 3 := rfl

private def zero : Descriptor 0 := .pure (.literal 0)

private def population : Behavior FreeTransport.chainValues 0 := FreeTransport.constant {false, true}

private def supported (value : Bool) : (Assignment.support FreeTransport.chainValues).obj ⟨0, population⟩ :=
  ⟨value, by change value ∈ ({false, true} : Finset Bool); cases value <;> decide⟩

private def zeroRecord (value : Bool) :
    (Assignment.record FreeTransport.chainValues).obj
      ⟨0, ⟨population, (zero.uniform readout).app population ⟨()⟩⟩⟩ :=
  (Assignment.fill FreeTransport.chainValues Assignment.TwoWorlds.entry).app _ (supported value)

theorem zero_length (value : Bool) :
    Assignment.lookup ((zero.uniform readout).app population ⟨()⟩) (supported value) = 0 := rfl

theorem zero_records_distinct : zeroRecord false ≠ zeroRecord true := by
  intro same
  have witnesses := congrArg (fun record => record.1.val) same
  cases witnesses

end Vav.Observation.Examples

/-- info: 'Vav.Observation.Examples.nested_diagonal' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Vav.Observation.Examples.nested_diagonal

/-- info: 'Vav.Observation.Examples.nested_diagonal_eval' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Vav.Observation.Examples.nested_diagonal_eval

/-- info: 'Vav.Observation.Examples.nested_constants_eval' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Vav.Observation.Examples.nested_constants_eval

/-- info: 'Vav.Observation.Examples.late_lookup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Observation.Examples.late_lookup

/-- info: 'Vav.Observation.Examples.zero_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Observation.Examples.zero_length

/-- info: 'Vav.Observation.Examples.zero_records_distinct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Observation.Examples.zero_records_distinct
