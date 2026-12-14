import Minerva.Experiments.FutureEvidence.FutureEvidenceGateSourceDemand

/-! Contexts that distinguish two proposed induction hypotheses for receipt lets. -/

namespace Minerva.Experiments.FutureEvidence.GateSource.Origin.ContextExamples

private def valueTrace (e : Execution .display) :=
  (e.result.value, e.finish, e.events)

private def forget (m : Code [] .display) : Code [] .display :=
  .bind m (.pure (.var .here))

private def projectLast (m : Code [] .display) : Code [] .bit :=
  .letOrigin m (.project .last .here)

/-- Even identical returned displays, journals and full event histories do
not justify substitution into a receipt-sensitive continuation. -/
theorem pure_right_unit_separates (selection : Selection) (b : Bool) (start : Journal) :
    let m := Code.append selection (.bit b)
    let entry := selection.entry b
    let commit := start.issued entry
    (m.run .empty start).map valueTrace = ((forget m).run .empty start).map valueTrace ∧
    (projectLast m).run .empty start =
      .ok ⟨⟨Endpoint.last.select (borrowed commit), none⟩, start.append entry, [commit]⟩ ∧
    (projectLast (forget m)).run .empty start =
      .error ⟨.missingCommit, start.append entry, [commit]⟩ := by
  refine ⟨rfl, ?_, rfl⟩
  exact (Eval.letOrigin (Eval.append selection (.bit b) .empty start)
    (Eval.project (endpoint := .last) rfl rfl (Journal.contains_issued _ _))).run_ok

private def nested (selection : Selection) (b : Bool) (ref : Ref [.binding, .bit, .binding] .binding) :
    Code [] .bit :=
  .letOrigin (.append selection (.bit b))
    (.bind (.project .last .here)
      (.letOrigin (.append selection (.var .here)) (.project .first ref)))

/-- Both terms write the same two events. Replacing the weakened outer
variable by the latest binding also changes the returned Boolean. -/
theorem latest_changes_value (selection : Selection) (short : selection.display = .short)
    (b : Bool) (start : Journal) :
    let first := selection.entry b
    let middle := start.append first
    let second := selection.entry (!b)
    let finish := middle.append second
    let events := [start.issued first, middle.issued second]
    (nested selection b (.there (.there .here))).run .empty start =
        .ok ⟨⟨b, none⟩, finish, events⟩ ∧
      (nested selection b .here).run .empty start =
        .ok ⟨⟨!b, none⟩, finish, events⟩ := by
  let first := start.issued (selection.entry b)
  let middle := start.append (selection.entry b)
  let lastBit := Endpoint.last.select (borrowed first)
  let second := middle.issued (selection.entry lastBit)
  have last_eq : lastBit = !b := Endpoint.select_short .last _ short
  have outer_eq : Endpoint.first.select (borrowed first) = b := Endpoint.select_short .first _ short
  have inner_eq : Endpoint.first.select (borrowed second) = lastBit := Endpoint.select_short .first _ short
  have outerValid := Journal.contains_issued start (selection.entry b)
  have innerValid := Journal.contains_issued middle (selection.entry lastBit)
  have kept := Journal.contains_extend outerValid (Journal.extends_append middle (selection.entry lastBit))
  have prefixProof (ref : Ref [.binding, .bit, .binding] .binding) (v : Bool)
      (body : Eval (.project .first ref)
        (.cons ⟨selection.display, some second⟩ (.cons lastBit (.cons ⟨selection.display, some first⟩ .empty)))
        (middle.append (selection.entry lastBit)) ⟨v, none⟩ (middle.append (selection.entry lastBit)) []) :
      (nested selection b ref).run .empty start =
        .ok ⟨⟨v, none⟩, middle.append (selection.entry lastBit), [first, second]⟩ := by
    exact (Eval.letOrigin (Eval.append selection (.bit b) .empty start)
      (Eval.bind (Eval.project (endpoint := .last) rfl rfl outerValid)
        (Eval.letOrigin (Eval.append selection (.var .here) _ _) body))).run_ok
  have outer := prefixProof (.there (.there .here)) _ (.project rfl rfl kept)
  have inner := prefixProof .here (Endpoint.first.select (borrowed second)) (.project rfl rfl innerValid)
  rw [inner_eq] at inner
  constructor
  · simpa only [outer_eq, second, last_eq, middle, first] using outer
  · simpa only [second, last_eq, middle, first] using inner

private def recomputeLast (selection : Selection) (b : Bool) : Code [] .record :=
  .letOrigin (.append selection (.bit b))
    (.bind (.pure (.bit (!b)))
      (.bind (.append selection (.var .here)) (.read (.there (.there .here)))))

/-- The signed Short family cannot reveal whether the source projected a field
or recomputed its complement, even when every pending request is observable. -/
theorem recomputation_same_demand (selection : Selection) (short : selection.display = .short)
    (b : Bool) (start : Journal) :
    (endpointProgram .last b selection).demand .empty start =
      (recomputeLast selection b).demand .empty start := by
  let first := start.issued (selection.entry b)
  let middle := start.append (selection.entry b)
  have selected : Endpoint.last.select (borrowed first) = !b := Endpoint.select_short .last _ short
  have valid := Journal.contains_issued start (selection.entry b)
  have opened : (⟨selection.display, some first⟩ : Binding).resolve middle = .ok first :=
    Binding.resolve_ok_iff.mpr ⟨rfl, rfl, valid⟩
  have projection : (Code.project .last (.here : Ref [.binding] .binding)).demand
        (.cons ⟨selection.display, some first⟩ .empty) middle = .done ⟨!b, none⟩ middle := by
    change (match (⟨selection.display, some first⟩ : Binding).resolve middle with
      | .ok c => Demand.done (sort := .bit) ⟨Endpoint.last.select (borrowed c), none⟩ middle
      | .error e => .refused e middle) = _
    simp only [opened, selected]
  simp only [endpointProgram, recomputeLast, Code.demand, Demand.thenDo, Expr.eval,
    Returned.binding, Ref.lookup]
  congr 1
  funext u
  cases u
  change ((Code.project .last (.here : Ref [.binding] .binding)).demand
    (.cons ⟨selection.display, some first⟩ .empty) middle).thenDo _ = _
  rw [projection]
  rfl

end Minerva.Experiments.FutureEvidence.GateSource.Origin.ContextExamples

/-- info: 'Minerva.Experiments.FutureEvidence.GateSource.Origin.ContextExamples.pure_right_unit_separates' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateSource.Origin.ContextExamples.pure_right_unit_separates

/-- info: 'Minerva.Experiments.FutureEvidence.GateSource.Origin.ContextExamples.latest_changes_value' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateSource.Origin.ContextExamples.latest_changes_value

/-- info: 'Minerva.Experiments.FutureEvidence.GateSource.Origin.ContextExamples.recomputation_same_demand' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateSource.Origin.ContextExamples.recomputation_same_demand
