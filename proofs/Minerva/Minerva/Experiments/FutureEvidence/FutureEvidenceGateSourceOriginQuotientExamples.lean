import Minerva.Experiments.FutureEvidence.FutureEvidenceGateSourceOriginQuotient

/-! Two typed source continuations can expose the same paused request and
anchored prefix while differing after the exact same resumption. -/

namespace Minerva.Experiments.FutureEvidence.GateSource.Origin.QuotientExamples

def requestFront {sort : Ty} : Demand sort → Option Request
  | .request pending _ => some pending
  | .done .. | .refused .. => none

private def pendingProjection (selection : Selection)
    (ref : Ref [.binding, .bit, .binding] .binding) : Code [.bit, .binding] .bit :=
  .letOrigin (.append selection (.var .here)) (.project .first ref)

private def projectionProgram (selection : Selection) (capture : Bool)
    (ref : Ref [.binding, .bit, .binding] .binding) : Code [] .bit :=
  .letOrigin (.append selection (.bit capture))
    (.bind (.project .last .here) (pendingProjection selection ref))

private theorem projection_demand {context : List Ty} {ref : Ref context .binding}
    {env : Env context} {journal : Journal} {commit : Commit} (endpoint : Endpoint)
    (selected : (ref.lookup env).origin = some commit)
    (display : (ref.lookup env).value = commit.entry.display)
    (valid : journal.Contains commit) :
    (Code.project endpoint ref).demand env journal =
      .done ⟨endpoint.select (borrowed commit), none⟩ journal := by
  have opened := Binding.resolve_ok_iff.mpr ⟨selected, display, valid⟩
  change (match (ref.lookup env).resolve journal with
    | .ok receipt => Demand.done (sort := .bit) ⟨endpoint.select (borrowed receipt), none⟩ journal
    | .error reason => .refused reason journal) = _
  rw [opened]

private theorem projectionProgram_first (selection : Selection) (short : selection.display = .short)
    (capture : Bool) (start : Journal) (ref : Ref [.binding, .bit, .binding] .binding) :
    let entry := selection.entry capture
    let first := start.issued entry
    let before := start.append entry
    let old : Env [.binding] := .cons ⟨selection.display, some first⟩ .empty
    ((projectionProgram selection capture ref).demand .empty start).attempt true =
      ((pendingProjection selection ref).demand (.cons (!capture) old) before, [first]) := by
  let entry := selection.entry capture
  let first := start.issued entry
  let before := start.append entry
  let old : Env [.binding] := .cons ⟨selection.display, some first⟩ .empty
  have firstValid : before.Contains first := Journal.contains_issued _ _
  have projected := projection_demand (ref := .here) (env := old) .last rfl rfl firstValid
  rw [Endpoint.select_short .last first short] at projected
  change (((Code.project .last .here).demand old before).thenDo
    (fun result journal => (pendingProjection selection ref).demand
      (.cons result.value old) journal), [first]) = _
  rw [projected]
  rfl

/-- The second request is literally the same `Request`, including its typed
environment and original receipt. Denial followed by acceptance publishes the
same second commit, but the historical and latest reads return opposite bits. -/
theorem same_front_different_resume (selection : Selection) (short : selection.display = .short)
    (capture : Bool) (start : Journal) :
    let entry := selection.entry capture
    let first := start.issued entry
    let before := start.append entry
    let env : Env [.bit, .binding] := .cons (!capture) (.cons ⟨selection.display, some first⟩ .empty)
    let nextEntry := selection.entry (!capture)
    let pending : Request := ⟨[.bit, .binding], env, before, nextEntry⟩
    let historical := (pendingProjection selection (.there (.there .here))).demand env before
    let latest := (pendingProjection selection .here).demand env before
    requestFront historical = some pending ∧ requestFront latest = some pending ∧
      Compatible first.anchor pending.before first ∧
      historical.replay [false, true] =
        (.done ⟨capture, none⟩ (before.append nextEntry), [before.issued nextEntry]) ∧
      latest.replay [false, true] =
        (.done ⟨!capture, none⟩ (before.append nextEntry), [before.issued nextEntry]) ∧
      ((projectionProgram selection capture (.there (.there .here))).demand .empty start).attempt
        true = (historical, [first]) ∧
      ((projectionProgram selection capture .here).demand .empty start).attempt
        true = (latest, [first]) := by
  let entry := selection.entry capture
  let first := start.issued entry
  let before := start.append entry
  let env : Env [.bit, .binding] := .cons (!capture) (.cons ⟨selection.display, some first⟩ .empty)
  let nextEntry := selection.entry (!capture)
  let second := before.issued nextEntry
  let after := before.append nextEntry
  let extended : Env [.binding, .bit, .binding] := .cons ⟨selection.display, some second⟩ env
  have firstValid : before.Contains first := Journal.contains_issued _ _
  have firstRetained : after.Contains first :=
    Journal.contains_extend firstValid (Journal.extends_append _ _)
  have secondValid : after.Contains second := Journal.contains_issued _ _
  have historical := projection_demand (ref := .there (.there .here)) (env := extended)
    .first rfl rfl firstRetained
  have latest := projection_demand (ref := .here) (env := extended) .first rfl rfl secondValid
  rw [Endpoint.select_short .first first short] at historical
  rw [Endpoint.select_short .first second short] at latest
  refine ⟨rfl, rfl, ⟨rfl, firstValid⟩, ?_, ?_,
    projectionProgram_first selection short capture start _,
    projectionProgram_first selection short capture start _⟩
  · change ((Code.project .first (.there (.there .here))).demand extended after, [second]) = _
    rw [historical]
    rfl
  · change ((Code.project .first .here).demand extended after, [second]) = _
    rw [latest]
    rfl

/-- A predictor cannot recover the later typed Boolean from the current
request alone, even for source terms with a common typed incoming environment. -/
theorem request_front_no_factorization (selection : Selection) (short : selection.display = .short)
    (capture : Bool) (start : Journal) :
    let entry := selection.entry capture
    let before := start.append entry
    let env : Env [.bit, .binding] :=
      .cons (!capture) (.cons ⟨selection.display, some (start.issued entry)⟩ .empty)
    ¬ ∃ predict : Option Request → Option Bool, ∀ code : Code [.bit, .binding] .bit,
      predict (requestFront (code.demand env before)) =
        ((code.demand env before).replay [false, true]).1.bitResult := by
  dsimp only
  rintro ⟨predict, predicts⟩
  obtain ⟨sameHistorical, sameLatest, _, oldRead, newRead, _, _⟩ :=
    same_front_different_resume selection short capture start
  have left := predicts (pendingProjection selection (.there (.there .here)))
  have right := predicts (pendingProjection selection .here)
  rw [sameHistorical, oldRead] at left
  rw [sameLatest, newRead] at right
  have equal : capture = !capture := Option.some.inj (left.symm.trans right)
  cases capture <;> contradiction

/-- Relabeling through a success, an exact retry, and a later success leaves
the historical selection at the original snapshot and preserves its payload. -/
theorem endpoint_retry_relabel (rename : Nat ≃ Nat) (selection : Selection)
    (capture : Bool) (start : Journal) :
    let entry := selection.entry capture
    let first := start.issued entry
    let before := start.append entry
    let nextEntry := selection.entry (Endpoint.last.select (borrowed first))
    let second := before.issued nextEntry
    ((endpointProgram .last capture selection).demand .empty (start.relabel rename)).replay
      [true, false, true] =
      (.done ⟨(borrowed first).relabel rename, none⟩ ((before.append nextEntry).relabel rename),
        [first.relabel rename, second.relabel rename]) := by
  change ((endpointProgram .last capture selection).demand
    ((Env.empty).relabel rename) (start.relabel rename)).replay [true, false, true] = _
  rw [← Code.demand_relabel rename, Demand.replay_relabel, endpointProgram_demand]
  rfl

private def appendDemand (selection : Selection) (invocation : Nat) : Demand .display :=
  (Code.append selection (.bit false)).demand .empty ⟨invocation, []⟩

private theorem appendDemand_relabel (rename : Nat ≃ Nat) (selection : Selection)
    (invocation : Nat) :
    (appendDemand selection invocation).relabel rename = appendDemand selection (rename invocation) :=
  Code.demand_relabel rename (Code.append selection (.bit false)) .empty ⟨invocation, []⟩

/-- The observer designates slot zero of invocation 17 independently. The
private swap moves an active publishing demand and leaves that designation
fixed. Moving the expected anchor instead changes the public publication,
which also rules out every alternative anchored relabeling of those demands. -/
theorem independent_public_anchor_relabel (selection : Selection) :
    let expected : Anchor := ⟨17, 0⟩
    let privateSwap : Nat ≃ Nat := Equiv.swap 42 73
    let publicSwap : Nat ≃ Nat := Equiv.swap 17 42
    let initial : Journal := ⟨17, []⟩
    let entry := selection.entry false
    let journal := initial.append entry
    let candidate := initial.issued entry
    let original := Demand.Orbit.of [expected] (appendDemand selection 17)
    let foreign := Demand.Orbit.of [expected] (appendDemand selection 42)
    let renamedPrivate := Demand.Orbit.of [expected] (appendDemand selection 73)
    FixesPublic privateSwap [expected] ∧ ¬ FixesPublic publicSwap [expected] ∧
      Compatible expected journal candidate ∧
      Compatible expected (journal.relabel privateSwap) (candidate.relabel privateSwap) ∧
      (journal.relabel publicSwap).Contains (candidate.relabel publicSwap) ∧
      ¬ Compatible expected (journal.relabel publicSwap) (candidate.relabel publicSwap) ∧
      (appendDemand selection 42).relabel privateSwap = appendDemand selection 73 ∧
      appendDemand selection 42 ≠ appendDemand selection 73 ∧
      renamedPrivate = foreign ∧
      (appendDemand selection 17).relabel publicSwap = appendDemand selection 42 ∧
      (original.attempt true).2.map Prod.fst = [some expected] ∧
      (foreign.attempt true).2.map Prod.fst = [none] ∧ original ≠ foreign := by
  let expected : Anchor := ⟨17, 0⟩
  let privateSwap : Nat ≃ Nat := Equiv.swap 42 73
  let publicSwap : Nat ≃ Nat := Equiv.swap 17 42
  let initial : Journal := ⟨17, []⟩
  let entry := selection.entry false
  let journal := initial.append entry
  let candidate := initial.issued entry
  let original := Demand.Orbit.of [expected] (appendDemand selection 17)
  let foreign := Demand.Orbit.of [expected] (appendDemand selection 42)
  have fixed : FixesPublic privateSwap [expected] := by
    intro anchor retained
    rw [List.mem_singleton.mp retained]
    decide
  have moved : expected.relabel publicSwap ≠ expected := by decide
  have rejectedSwap : ¬ FixesPublic publicSwap [expected] :=
    fun fixed => moved (fixed expected (by simp))
  have accepted : Compatible expected journal candidate :=
    ⟨rfl, Journal.contains_issued _ _⟩
  have privateAccepted :=
    (Compatible.relabel_fixed privateSwap fixed (by simp) journal candidate).mpr accepted
  have foreignValid : (journal.relabel publicSwap).Contains (candidate.relabel publicSwap) :=
    (Journal.contains_relabel publicSwap journal candidate).mpr accepted.2
  have rejected : ¬ Compatible expected (journal.relabel publicSwap) (candidate.relabel publicSwap) :=
    fun compatible => moved compatible.1
  have privateRelabel : (appendDemand selection 42).relabel privateSwap = appendDemand selection 73 := by
    simpa [privateSwap] using appendDemand_relabel privateSwap selection 42
  have privateChanged : appendDemand selection 42 ≠ appendDemand selection 73 := by
    intro same
    have invocations := congrArg (fun demand : Demand .display => demand.journal.invocation) same
    change 42 = 73 at invocations
    exact (by decide : 42 ≠ 73) invocations
  have privateOrbit := Demand.Orbit.of_relabel privateSwap fixed (appendDemand selection 42)
  rw [privateRelabel] at privateOrbit
  have publicRelabel : (appendDemand selection 17).relabel publicSwap = appendDemand selection 42 := by
    simpa [publicSwap] using appendDemand_relabel publicSwap selection 17
  have originalPublication : (original.attempt true).2.map Prod.fst = [some expected] := rfl
  have foreignPublication : (foreign.attempt true).2.map Prod.fst = [none] := rfl
  refine ⟨fixed, rejectedSwap, accepted, privateAccepted, foreignValid, rejected, privateRelabel,
    privateChanged, privateOrbit, publicRelabel, originalPublication, foreignPublication, ?_⟩
  intro same
  have observes := congrArg
    (fun orbit : Demand.Orbit [expected] .display => (orbit.attempt true).2.map Prod.fst) same
  rw [originalPublication, foreignPublication] at observes
  have different : (some expected : Option Anchor) = none := (List.cons.inj observes).1
  cases different

private def aliasEntry : Entry := ⟨.left, .short, false⟩

private def aliasReceipts (invocation : Nat) : Commit × Commit :=
  let start : Journal := ⟨invocation, []⟩
  (start.issued aliasEntry, (start.append aliasEntry).issued aliasEntry)

/-- Even a partial function on receipt occurrences cannot match one aliased
pair with two distinct targets. The two successes have equal ordered fields.
This is a representation obstruction, independent of a source equality test. -/
theorem equal_fields_no_alias_match :
    let left := aliasReceipts 17
    let right := aliasReceipts 42
    (borrowed left.1).2.entries.ordered = (borrowed left.2).2.entries.ordered ∧
      (borrowed left.1).2.entries.ordered = (borrowed right.2).2.entries.ordered ∧
      ¬ ∃ matchOrigin : Anchor → Option Anchor,
        matchOrigin left.1.anchor = some right.1.anchor ∧
        matchOrigin left.1.anchor = some right.2.anchor := by
  refine ⟨rfl, rfl, ?_⟩
  rintro ⟨matchOrigin, first, second⟩
  have equal := Option.some.inj (first.symm.trans second)
  have distinct : (aliasReceipts 42).1.anchor ≠ (aliasReceipts 42).2.anchor := by decide
  exact distinct equal

#guard (borrowed (aliasReceipts 42).1).2.entries.ordered ==
  (borrowed (aliasReceipts 42).2).2.entries.ordered
#guard (aliasReceipts 42).1.anchor != (aliasReceipts 42).2.anchor

end Minerva.Experiments.FutureEvidence.GateSource.Origin.QuotientExamples

/-- info: 'Minerva.Experiments.FutureEvidence.GateSource.Origin.QuotientExamples.same_front_different_resume' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateSource.Origin.QuotientExamples.same_front_different_resume

/-- info: 'Minerva.Experiments.FutureEvidence.GateSource.Origin.QuotientExamples.request_front_no_factorization' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateSource.Origin.QuotientExamples.request_front_no_factorization

/-- info: 'Minerva.Experiments.FutureEvidence.GateSource.Origin.QuotientExamples.endpoint_retry_relabel' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateSource.Origin.QuotientExamples.endpoint_retry_relabel

/-- info: 'Minerva.Experiments.FutureEvidence.GateSource.Origin.QuotientExamples.independent_public_anchor_relabel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateSource.Origin.QuotientExamples.independent_public_anchor_relabel

/-- info: 'Minerva.Experiments.FutureEvidence.GateSource.Origin.QuotientExamples.equal_fields_no_alias_match' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateSource.Origin.QuotientExamples.equal_fields_no_alias_match
