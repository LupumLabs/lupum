import DependentPayload.OccurrenceShared.Funs
import Minerva.Verification.DependentPayload.OccurrenceSharedMaps
import Minerva.Affect.DependentCode.SharedSourceMultiplicity
import Minerva.Affect.DependentCode.SharedSourceNavigation

/-! Exact local DAG counts from the generated kernel. Source validity is an
explicit semantic admission boundary. Construction charges are independent of
the existing selected-run meter and do not measure native time or allocation. -/

namespace Minerva.Verification.DependentPayload.OccurrenceShared.Weights

open Aeneas Aeneas.Std Result WP dependent_occurrence_shared
open Minerva.Affect.DependentCode
open Minerva.Affect.ScheduleBank

private def workTotal (work : weights.WeightWork) : Nat :=
  work.nodes.val + work.captures.val + work.reads.val + work.additions.val + work.writes.val

/-- The separate count-construction account, with representable total allowance. -/
def MeterValid (meter : weights.WeightMeter) : Prop :=
  meter.work.spent.val = workTotal meter.work ∧
    meter.work.spent.val + meter.remaining.val ≤ Usize.max

private def counter (work : weights.WeightWork) : weights.WeightCharge → Usize
  | .Node => work.nodes
  | .Capture => work.captures
  | .Read => work.reads
  | .Add => work.additions
  | .Write => work.writes

private def chargedWork (work : weights.WeightWork) (charge : weights.WeightCharge)
    (spent count : Usize) : weights.WeightWork :=
  match charge with
  | .Node => { work with spent, nodes := count }
  | .Capture => { work with spent, captures := count }
  | .Read => { work with spent, reads := count }
  | .Add => { work with spent, additions := count }
  | .Write => { work with spent, writes := count }

private theorem counter_le_total (work : weights.WeightWork) (charge : weights.WeightCharge) :
    (counter work charge).val ≤ workTotal work := by
  cases charge <;> simp only [counter, workTotal] <;> omega

private theorem chargedWork_total (work : weights.WeightWork) (charge : weights.WeightCharge)
    (spent count : Usize) (increment : count.val = (counter work charge).val + 1) :
    workTotal (chargedWork work charge spent count) = workTotal work + 1 := by
  cases charge <;> simp only [counter] at increment <;>
    simp only [chargedWork, workTotal] <;> omega

private theorem tick_resource (meter : weights.WeightMeter) (charge : weights.WeightCharge)
    (empty : meter.remaining = 0#usize) :
    weights.weight_tick meter charge = ok (.Err .Resource, meter) := by
  simp [weights.weight_tick, empty]

private theorem tick_success (meter : weights.WeightMeter) (charge : weights.WeightCharge)
    (valid : MeterValid meter) (funded : 0 < meter.remaining.val) :
    ∃ next, weights.weight_tick meter charge = ok (.Ok (), next) ∧
      MeterValid next ∧ next.work.spent.val = meter.work.spent.val + 1 ∧
      next.remaining.val + 1 = meter.remaining.val := by
  have bound := counter_le_total meter.work charge
  have spentBound : meter.work.spent.val + 1 ≤ Usize.max := by have := valid.2; omega
  have counterBound : (counter meter.work charge).val + 1 ≤ Usize.max := by
    have := valid.1; omega
  obtain ⟨remaining, sub, remainingVal⟩ := spec_imp_exists
    (Usize.sub_spec (x := meter.remaining) (y := 1#usize) (by scalar_tac))
  obtain ⟨spent, addSpent, spentVal⟩ := spec_imp_exists
    (Usize.add_spec (x := meter.work.spent) (y := 1#usize) (by simpa using spentBound))
  obtain ⟨count, addCount, countVal⟩ := spec_imp_exists
    (Usize.add_spec (x := counter meter.work charge) (y := 1#usize) (by simpa using counterBound))
  have notEmpty : meter.remaining ≠ 0#usize := by scalar_tac
  have rest : remaining.val + 1 = meter.remaining.val := by
    have : remaining.val = meter.remaining.val - 1 := by simpa using remainingVal.1
    omega
  have spentEq : spent.val = meter.work.spent.val + 1 := by simpa using spentVal
  have countEq : count.val = (counter meter.work charge).val + 1 := by simpa using countVal
  have spentField : (chargedWork meter.work charge spent count).spent = spent := by cases charge <;> rfl
  refine ⟨⟨chargedWork meter.work charge spent count, remaining⟩, ?_, ?_, ?_, rest⟩
  · cases charge <;> simp_all [weights.weight_tick, chargedWork, counter]
  · constructor
    · change (chargedWork meter.work charge spent count).spent.val =
        workTotal (chargedWork meter.work charge spent count)
      rw [spentField, chargedWork_total meter.work charge spent count countEq]
      exact spentEq.trans (congrArg (· + 1) valid.1)
    · have := valid.2
      change (chargedWork meter.work charge spent count).spent.val + remaining.val ≤ Usize.max
      rw [spentField]
      omega
  · change (chargedWork meter.work charge spent count).spent.val = meter.work.spent.val + 1
    cases charge <;> exact spentEq

private def Account (before after : weights.WeightMeter) : Prop :=
  MeterValid after ∧ after.remaining.val ≤ before.remaining.val ∧
    after.work.spent.val + after.remaining.val = before.work.spent.val + before.remaining.val

private theorem account_refl (before : weights.WeightMeter) (valid : MeterValid before) :
    Account before before := ⟨valid, Nat.le_refl _, rfl⟩

private theorem account_trans {first middle last : weights.WeightMeter}
    (left : Account first middle) (right : Account middle last) : Account first last :=
  ⟨right.1, Nat.le_trans right.2.1 left.2.1, right.2.2.trans left.2.2⟩

private theorem tick_accounted (before : weights.WeightMeter) (charge : weights.WeightCharge)
    (valid : MeterValid before) :
    ∃ result after, weights.weight_tick before charge = ok (result, after) ∧
      Account before after ∧ (∀ error, result = .Err error → error = .Resource) := by
  by_cases empty : before.remaining = 0#usize
  · exact ⟨.Err .Resource, before, tick_resource before charge empty, account_refl before valid,
      by intro error same; cases same; rfl⟩
  · obtain ⟨after, actual, finalValid, spent, remaining⟩ :=
      tick_success before charge valid (by scalar_tac)
    exact ⟨.Ok (), after, actual, ⟨finalValid, by omega, by omega⟩,
      by intro error impossible; cases impossible⟩

private def admitted (mode : weights.CountMode) (release : Nat) : Bool :=
  match mode with
  | .Full => true
  | .At endpoint => decide (release ≤ endpoint.val)

private theorem admits_exact (mode : weights.CountMode) (release : Usize) :
    weights.admits mode release = ok (admitted mode release.val) := by
  cases mode <;> simp [weights.admits, admitted]

/-- The specification counts structural sites, retaining their multiplicity. -/
def shapeCount {terms : List SharedSource.Term} (mode : weights.CountMode)
    (shape : SharedSource.Shape terms.length) : Nat :=
  match mode with
  | .Full => shape.multiplicity (terms := terms)
  | .At endpoint => shape.activeMultiplicity (terms := terms) endpoint.val

private def nodeCount (level : SharedSource.Level) (mode : weights.CountMode) (node : Nat) : Nat :=
  shapeCount mode (level.unfold level.nodes.length node)

/-- Every committed cell describes the original stored node at fixed valid fuel. -/
def Prefix (level : Level) (mode : weights.CountMode) (cells : alloc.vec.Vec Usize)
    (committed : Usize) : Prop :=
  committed.val ≤ level.nodes.val.length ∧ committed.val ≤ cells.val.length ∧
    ∀ node : Nat, node < committed.val → ∃ value,
      cells.val[node]? = some value ∧ value.val = nodeCount (Maps.level level) mode node

private theorem read_weight_accounted (cells : alloc.vec.Vec Usize) (committed child : Usize)
    (before : weights.WeightMeter) (valid : MeterValid before) :
    ∃ result after, weights.read_weight cells committed child before = ok (result, after) ∧
      Account before after ∧
      (∀ value, result = .Ok value → child.val < committed.val ∧ cells.val[child.val]? = some value) := by
  obtain ⟨chargedResult, after, charged, account, errors⟩ := tick_accounted before .Read valid
  cases chargedResult with
  | Err error =>
      have same := errors error rfl
      subst error
      refine ⟨.Err .Resource, after, ?_, account, by intro _ impossible; cases impossible⟩
      simp [weights.read_weight, charged, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  | Ok returnedUnit =>
      cases returnedUnit
      by_cases outside : child >= committed
      · refine ⟨.Err .Invariant, after, ?_, account, by intro _ impossible; cases impossible⟩
        simp [weights.read_weight, charged, outside, core.result.Result.Insts.CoreOpsTry.branch]
      · cases located : cells.val[child.val]? with
        | none =>
            refine ⟨.Err .Invariant, after, ?_, account, by intro _ impossible; cases impossible⟩
            simp [weights.read_weight, charged, outside, alloc.vec.Vec.deref,
              core.slice.Slice.get, core.slice.index.Usize.get, Slice.getElem?_Usize_eq, located,
              core.result.Result.Insts.CoreOpsTry.branch]
        | some value =>
            refine ⟨.Ok value, after, ?_, account, ?_⟩
            · simp [weights.read_weight, charged, outside, alloc.vec.Vec.deref,
                core.slice.Slice.get, core.slice.index.Usize.get, Slice.getElem?_Usize_eq, located,
                core.result.Result.Insts.CoreOpsTry.branch]
            · intro returned same
              cases same
              exact ⟨by scalar_tac, rfl⟩

private theorem add_weights_accounted (left right : Usize) (before : weights.WeightMeter)
    (valid : MeterValid before) :
    ∃ result after, weights.add_weights left right before = ok (result, after) ∧
      Account before after ∧ (∀ value, result = .Ok value → value.val = left.val + right.val) := by
  obtain ⟨chargedResult, after, charged, account, errors⟩ := tick_accounted before .Add valid
  cases chargedResult with
  | Err error =>
      have same := errors error rfl
      subst error
      refine ⟨.Err .Resource, after, ?_, account, by intro _ impossible; cases impossible⟩
      simp [weights.add_weights, charged, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  | Ok returnedUnit =>
      cases returnedUnit
      have specification := Usize.checked_add_bv_spec left right
      cases checked : Usize.checked_add left right with
      | none =>
          refine ⟨.Err .Overflow, after, ?_, account, by intro _ impossible; cases impossible⟩
          simp [weights.add_weights, charged, lift, checked, core.result.Result.Insts.CoreOpsTry.branch]
      | some value =>
          rw [checked] at specification
          refine ⟨.Ok value, after, ?_, account, ?_⟩
          · simp [weights.add_weights, charged, lift, checked, core.result.Result.Insts.CoreOpsTry.branch]
          · intro returned same
            cases same
            simpa using specification.2.1

private def captureValue (level : Level) (mode : weights.CountMode) (entry : Usize) : Nat :=
  match level.captures.val[entry.val]? with
  | none => 0
  | some capture => if admitted mode capture.release.val then
      nodeCount (Maps.level level) mode capture.child.val else 0

private def captureSum (level : Level) (mode : weights.CountMode)
    (entries : alloc.vec.Vec Usize) (count : Nat) : Nat :=
  ((entries.val.take count).map (captureValue level mode)).sum

private abbrev CaptureInv (level : Level) (mode : weights.CountMode) (entries : alloc.vec.Vec Usize)
    (before : weights.WeightMeter) (state : weights.WeightMeter × Usize × Usize) : Prop :=
  Account before state.1 ∧ state.2.2.val ≤ entries.val.length ∧
    state.2.1.val = captureSum level mode entries state.2.2.val

private theorem captured_finish (level : Level) (mode : weights.CountMode)
    (entries : alloc.vec.Vec Usize) (before current : weights.WeightMeter) (total position value : Usize)
    (inside : position.val < entries.val.length)
    (prior : CaptureInv level mode entries before (current, total, position))
    (meaning : value.val = captureValue level mode entries.val[position.val]) :
    ((do
      let (answer, after) ← weights.add_weights total value current
      let flow ← core.result.Result.Insts.CoreOpsTry.branch answer
      match flow with
      | core.ops.control_flow.ControlFlow.Continue nextTotal =>
          let next ← position + 1#usize
          ok (ControlFlow.cont (after, nextTotal, next))
      | core.ops.control_flow.ControlFlow.Break residual =>
          let returned ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              Usize (core.convert.FromSame weights.WeightError) residual
          ok (ControlFlow.done (returned, after))) :
      Result (ControlFlow (weights.WeightMeter × Usize × Usize)
        (core.result.Result Usize weights.WeightError × weights.WeightMeter)))
      ⦃ fun result => match result with
        | .done answer => Account before answer.2 ∧
            ∀ selected, answer.1 = .Ok selected →
              selected.val = (entries.val.map (captureValue level mode)).sum
        | .cont next => CaptureInv level mode entries before next ∧
            entries.val.length - next.2.2.val < entries.val.length - position.val ⦄ := by
  obtain ⟨answer, after, actual, account, count⟩ := add_weights_accounted total value current prior.1.1
  dsimp only [CaptureInv] at prior
  cases answer with
  | Err error =>
      apply exists_imp_spec
      refine ⟨ControlFlow.done (.Err error, after), ?_,
        account_trans prior.1 account, by intro _ impossible; cases impossible⟩
      simp [actual, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  | Ok nextTotal =>
      obtain ⟨next, advanced, nextValue⟩ := spec_imp_exists
        (Usize.add_spec (x := position) (y := 1#usize)
          (by have := entries.property; scalar_tac))
      have nextVal : next.val = position.val + 1 := by simpa using nextValue
      apply exists_imp_spec
      refine ⟨ControlFlow.cont (after, nextTotal, next), ?_, ?_⟩
      · simp [actual, core.result.Result.Insts.CoreOpsTry.branch, advanced]
      change (Account before after ∧ next.val ≤ entries.val.length ∧
        nextTotal.val = captureSum level mode entries next.val) ∧
        entries.val.length - next.val < entries.val.length - position.val
      refine ⟨⟨account_trans prior.1 account, by omega, ?_⟩, by omega⟩
      rw [nextVal, captureSum, List.take_succ_eq_append_getElem inside]
      simp only [List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
      have increment := count nextTotal rfl
      exact increment.trans (congrArg₂ (· + ·) prior.2.2 meaning)

private theorem captured_weight_accounted (level : Level) (entries : alloc.vec.Vec Usize)
    (mode : weights.CountMode) (cells : alloc.vec.Vec Usize) (committed : Usize)
    (represented : Prefix level mode cells committed) (before : weights.WeightMeter)
    (valid : MeterValid before) :
    ∃ result after, weights.captured_weight level entries mode cells committed before = ok (result, after) ∧
      Account before after ∧
      (∀ value, result = .Ok value → value.val = (entries.val.map (captureValue level mode)).sum) := by
  have specification : weights.captured_weight level entries mode cells committed before
      ⦃ fun answer => Account before answer.2 ∧
          ∀ selected, answer.1 = .Ok selected →
            selected.val = (entries.val.map (captureValue level mode)).sum ⦄ := by
    unfold weights.captured_weight weights.captured_weight_loop
    apply loop.spec_decr_nat
      (inv := CaptureInv level mode entries before)
      (measure := fun (_, _, position) => entries.val.length - position.val)
    · rintro ⟨current, total, position⟩ prior
      dsimp only
      dsimp only [CaptureInv] at prior
      by_cases inside : position.val < entries.val.length
      · have notEnded : ¬ position >= alloc.vec.Vec.len entries := by simpa using inside
        obtain ⟨chargeResult, chargedMeter, charged, account, _⟩ := tick_accounted current .Capture prior.1.1
        cases chargeResult with
        | Err error =>
            apply exists_imp_spec
            refine ⟨ControlFlow.done (.Err error, chargedMeter), ?_,
              account_trans prior.1 account, by intro _ impossible; cases impossible⟩
            simp [weights.captured_weight_loop.body, notEnded, charged,
              core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
        | Ok returnedUnit =>
            cases returnedUnit
            obtain ⟨entry, fetched, entryEq⟩ := spec_imp_exists
              (alloc.vec.Vec.index_usize_spec entries position inside)
            subst entry
            cases located : level.captures.val[entries.val[position.val].val]? with
            | none =>
                apply exists_imp_spec
                refine ⟨ControlFlow.done (.Err .Invariant, chargedMeter), ?_,
                  account_trans prior.1 account, by intro _ impossible; cases impossible⟩
                simp [weights.captured_weight_loop.body, notEnded, charged,
                  core.result.Result.Insts.CoreOpsTry.branch, alloc.vec.Vec.index_slice_index,
                  fetched, alloc.vec.Vec.deref, core.slice.Slice.get, core.slice.index.Usize.get,
                  Slice.getElem?_Usize_eq, located]
            | some capture =>
                by_cases active : admitted mode capture.release.val = true
                · obtain ⟨readResult, readMeter, read, readAccount, observed⟩ :=
                    read_weight_accounted cells committed capture.child chargedMeter account.1
                  cases readResult with
                  | Err error =>
                      apply exists_imp_spec
                      refine ⟨ControlFlow.done (.Err error, readMeter), ?_,
                        account_trans prior.1 (account_trans account readAccount),
                        by intro _ impossible; cases impossible⟩
                      simp [weights.captured_weight_loop.body, notEnded, charged,
                        core.result.Result.Insts.CoreOpsTry.branch,
                        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
                        alloc.vec.Vec.index_slice_index, fetched, alloc.vec.Vec.deref,
                        core.slice.Slice.get, core.slice.index.Usize.get, Slice.getElem?_Usize_eq,
                        located, admits_exact, active, read]
                  | Ok value =>
                      have observedValue := observed value rfl
                      obtain ⟨stored, lookup, meaning⟩ := represented.2.2 capture.child.val observedValue.1
                      have same : stored = value := Option.some.inj (lookup.symm.trans observedValue.2)
                      subst stored
                      have selected : value.val = captureValue level mode entries.val[position.val] := by
                        simp [captureValue, located, active, meaning]
                      have accumulated : CaptureInv level mode entries before (readMeter, total, position) :=
                        ⟨account_trans prior.1 (account_trans account readAccount), prior.2⟩
                      obtain ⟨outcome, finished, post⟩ := spec_imp_exists
                        (captured_finish level mode entries before readMeter total position value inside accumulated selected)
                      apply exists_imp_spec
                      refine ⟨outcome, ?_, ?_⟩
                      · obtain ⟨added, finalMeter, addActual, _, _⟩ :=
                          add_weights_accounted total value readMeter accumulated.1.1
                        cases added <;> simpa [weights.captured_weight_loop.body, notEnded, charged,
                        core.result.Result.Insts.CoreOpsTry.branch,
                        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
                        alloc.vec.Vec.index_slice_index, fetched, alloc.vec.Vec.deref,
                        core.slice.Slice.get, core.slice.index.Usize.get, Slice.getElem?_Usize_eq,
                        located, admits_exact, active, read, addActual] using finished
                      · cases outcome <;> exact post
                · have selected : (0#usize).val = captureValue level mode entries.val[position.val] := by
                    simp [captureValue, located, active]
                  have accumulated : CaptureInv level mode entries before (chargedMeter, total, position) :=
                    ⟨account_trans prior.1 account, prior.2⟩
                  obtain ⟨outcome, finished, post⟩ := spec_imp_exists
                    (captured_finish level mode entries before chargedMeter total position 0#usize inside accumulated selected)
                  apply exists_imp_spec
                  refine ⟨outcome, ?_, ?_⟩
                  · obtain ⟨added, finalMeter, addActual, _, _⟩ :=
                      add_weights_accounted total 0#usize chargedMeter accumulated.1.1
                    cases added <;> simpa [weights.captured_weight_loop.body, notEnded, charged,
                    core.result.Result.Insts.CoreOpsTry.branch,
                    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
                    alloc.vec.Vec.index_slice_index, fetched, alloc.vec.Vec.deref,
                    core.slice.Slice.get, core.slice.index.Usize.get, Slice.getElem?_Usize_eq,
                    located, admits_exact, active, addActual] using finished
                  · cases outcome <;> exact post
      · have ended : position >= alloc.vec.Vec.len entries := by simpa using Nat.le_of_not_gt inside
        apply exists_imp_spec
        refine ⟨ControlFlow.done (.Ok total, current), ?_, prior.1, ?_⟩
        · simp [weights.captured_weight_loop.body, ended]
        · intro value same
          cases same
          have positionEq : position.val = entries.val.length := by have := prior.2.1; omega
          simpa [captureSum, positionEq] using prior.2.2
    · exact ⟨account_refl before valid, by simp, by simp [captureSum]⟩
  obtain ⟨⟨result, after⟩, returned, checked⟩ := spec_imp_exists specification
  exact ⟨result, after, returned, checked⟩

private def nodeValue (level : Level) (mode : weights.CountMode) : dependent_occurrence_shared.Node → Nat
  | .Empty => 0
  | .Emit release _ => if admitted mode release.val then 1 else 0
  | .Choice left right => nodeCount (Maps.level level) mode left.val +
      nodeCount (Maps.level level) mode right.val
  | .Gate release child => if admitted mode release.val then
      nodeCount (Maps.level level) mode child.val else 0
  | .Captured entries => (entries.val.map (captureValue level mode)).sum

private theorem read_weight_meaning (level : Level) (mode : weights.CountMode)
    (cells : alloc.vec.Vec Usize) (committed child : Usize)
    (represented : Prefix level mode cells committed) (value : Usize)
    (observed : child.val < committed.val ∧ cells.val[child.val]? = some value) :
    value.val = nodeCount (Maps.level level) mode child.val := by
  obtain ⟨stored, lookup, meaning⟩ := represented.2.2 child.val observed.1
  have same : stored = value := Option.some.inj (lookup.symm.trans observed.2)
  subst stored
  exact meaning

private theorem node_weight_accounted (level : Level) (node : dependent_occurrence_shared.Node)
    (mode : weights.CountMode) (cells : alloc.vec.Vec Usize) (committed : Usize)
    (represented : Prefix level mode cells committed) (before : weights.WeightMeter)
    (valid : MeterValid before) :
    ∃ result after, weights.node_weight level node mode cells committed before = ok (result, after) ∧
      Account before after ∧
      (∀ value, result = .Ok value → value.val = nodeValue level mode node) := by
  obtain ⟨chargeResult, chargedMeter, charged, account, _⟩ := tick_accounted before .Node valid
  cases chargeResult with
  | Err error =>
      refine ⟨.Err error, chargedMeter, ?_, account, by intro _ impossible; cases impossible⟩
      simp [weights.node_weight, charged, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  | Ok returnedUnit =>
      cases returnedUnit
      cases node with
      | Empty =>
          refine ⟨.Ok 0#usize, chargedMeter, ?_, account, ?_⟩
          · simp [weights.node_weight, charged, core.result.Result.Insts.CoreOpsTry.branch]
          · intro value same
            cases same
            rfl
      | Emit release slot =>
          by_cases active : admitted mode release.val = true
          · refine ⟨.Ok 1#usize, chargedMeter, ?_, account, ?_⟩
            · simp [weights.node_weight, charged, core.result.Result.Insts.CoreOpsTry.branch,
                admits_exact, active]
            · intro value same
              cases same
              simp [nodeValue, active]
          · refine ⟨.Ok 0#usize, chargedMeter, ?_, account, ?_⟩
            · simp [weights.node_weight, charged, core.result.Result.Insts.CoreOpsTry.branch,
                admits_exact, active]
            · intro value same
              cases same
              simp [nodeValue, active]
      | Choice left right =>
          obtain ⟨firstResult, firstMeter, firstRead, firstAccount, firstObserved⟩ :=
            read_weight_accounted cells committed left chargedMeter account.1
          cases firstResult with
          | Err error =>
              refine ⟨.Err error, firstMeter, ?_, account_trans account firstAccount,
                by intro _ impossible; cases impossible⟩
              simp [weights.node_weight, charged, core.result.Result.Insts.CoreOpsTry.branch,
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, firstRead]
          | Ok first =>
              obtain ⟨secondResult, secondMeter, secondRead, secondAccount, secondObserved⟩ :=
                read_weight_accounted cells committed right firstMeter firstAccount.1
              cases secondResult with
              | Err error =>
                  refine ⟨.Err error, secondMeter, ?_,
                    account_trans account (account_trans firstAccount secondAccount),
                    by intro _ impossible; cases impossible⟩
                  simp [weights.node_weight, charged, core.result.Result.Insts.CoreOpsTry.branch,
                    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
                    firstRead, secondRead]
              | Ok second =>
                  obtain ⟨sumResult, finalMeter, added, sumAccount, counted⟩ :=
                    add_weights_accounted first second secondMeter secondAccount.1
                  refine ⟨sumResult, finalMeter, ?_,
                    account_trans account (account_trans firstAccount (account_trans secondAccount sumAccount)), ?_⟩
                  · simpa [weights.node_weight, charged, core.result.Result.Insts.CoreOpsTry.branch,
                      firstRead, secondRead] using added
                  · intro value same
                    have count := counted value same
                    have firstMeaning := read_weight_meaning level mode cells committed left represented first
                      (firstObserved first rfl)
                    have secondMeaning := read_weight_meaning level mode cells committed right represented second
                      (secondObserved second rfl)
                    simp only [nodeValue]
                    omega
      | Gate release child =>
          by_cases active : admitted mode release.val = true
          · obtain ⟨result, after, returned, lastAccount, observed⟩ :=
              read_weight_accounted cells committed child chargedMeter account.1
            refine ⟨result, after, ?_, account_trans account lastAccount, ?_⟩
            · simpa [weights.node_weight, charged, core.result.Result.Insts.CoreOpsTry.branch,
                admits_exact, active] using returned
            · intro value same
              simp only [nodeValue, active, ↓reduceIte]
              exact read_weight_meaning level mode cells committed child represented value (observed value same)
          · refine ⟨.Ok 0#usize, chargedMeter, ?_, account, ?_⟩
            · simp [weights.node_weight, charged, core.result.Result.Insts.CoreOpsTry.branch,
                admits_exact, active]
            · intro value same
              cases same
              simp [nodeValue, active]
      | Captured entries =>
          obtain ⟨result, after, returned, lastAccount, counted⟩ :=
            captured_weight_accounted level entries mode cells committed represented chargedMeter account.1
          refine ⟨result, after, ?_, account_trans account lastAccount, counted⟩
          simpa [weights.node_weight, charged, core.result.Result.Insts.CoreOpsTry.branch] using returned

-- The fixed-fuel step uses the existing admitted backward-edge stability theorem.
-- It does not unfold the represented DAG into an input tree.
private theorem unfold_fixed_step {ctx : Context} (level : SharedSource.Level) (valid : level.Valid ctx)
    (index : Nat) (bound : index < level.nodes.length) (node : SharedSource.Node)
    (lookup : level.nodes[index]? = some node) :
    level.unfold level.nodes.length index =
      match node, valid.nodes index node lookup with
      | .empty, _ => .empty
      | .emit release slot, formed => .emit release ⟨slot, by simpa only [SharedSource.Node.Valid] using formed⟩
      | .choice first second, _ =>
          .choice (level.unfold level.nodes.length first) (level.unfold level.nodes.length second)
      | .gate release child, _ => .gate release (level.unfold level.nodes.length child)
      | .captured entries, _ =>
          .captured (entries.map fun entry =>
            match level.captures[entry]? with
            | none => (0, .empty)
            | some capture => (capture.release, level.unfold level.nodes.length capture.child)) := by
  have formed := valid.nodes index node lookup
  cases size : level.nodes.length with
  | zero => omega
  | succ fuel =>
      cases node with
      | empty => simp only [SharedSource.Level.unfold, lookup]
      | emit release slot =>
          change slot < level.emissions.length at formed
          conv_lhs => simp only [SharedSource.Level.unfold, lookup, dif_pos formed]
      | choice first second =>
          rcases formed with ⟨left, right⟩
          conv_lhs => simp only [SharedSource.Level.unfold, lookup]
          dsimp only
          rw [level.unfold_stable valid fuel 1 first (by omega),
            level.unfold_stable valid fuel 1 second (by omega)]
      | gate release child =>
          change child < index at formed
          conv_lhs => simp only [SharedSource.Level.unfold, lookup]
          dsimp only
          rw [level.unfold_stable valid fuel 1 child (by omega)]
      | captured entries =>
          conv_lhs => simp only [SharedSource.Level.unfold, lookup]
          dsimp only
          congr 1
          apply List.map_congr_left
          intro entry member
          obtain ⟨capture, retained, child⟩ := formed entry member
          simp only [retained]
          rw [level.unfold_stable valid fuel 1 capture.child (by omega)]

private theorem nodeValue_eq_count {ctx : Context} (level : Level)
    (valid : (Maps.level level).Valid ctx) (mode : weights.CountMode)
    (index : Nat) (node : dependent_occurrence_shared.Node) (lookup : level.nodes.val[index]? = some node)
    (bound : index < level.nodes.val.length) :
    nodeValue level mode node = nodeCount (Maps.level level) mode index := by
  have mapped : (Maps.level level).nodes[index]? = some (Maps.node node) := by
    simp [Maps.level, List.getElem?_map, lookup]
  have bounded : index < (Maps.level level).nodes.length := by simpa [Maps.level] using bound
  unfold nodeCount
  rw [unfold_fixed_step (Maps.level level) valid index bounded (Maps.node node) mapped]
  cases node with
  | Empty => cases mode <;> simp [nodeValue, shapeCount, Maps.node,
      SharedSource.Shape.multiplicity_empty, SharedSource.Shape.activeMultiplicity_empty]
  | Emit release slot => cases mode <;> simp [nodeValue, shapeCount, Maps.node, admitted,
      SharedSource.Shape.multiplicity_emit, SharedSource.Shape.activeMultiplicity_emit]
  | Choice left right => cases mode <;> simp [nodeValue, shapeCount, Maps.node, nodeCount,
      SharedSource.Shape.multiplicity_choice, SharedSource.Shape.activeMultiplicity_choice]
  | Gate release child => cases mode <;> simp [nodeValue, shapeCount, Maps.node, admitted, nodeCount,
      SharedSource.Shape.multiplicity_gate, SharedSource.Shape.activeMultiplicity_gate]
  | Captured entries =>
      cases mode with
      | Full =>
          simp only [Maps.node, shapeCount, SharedSource.Shape.multiplicity_captured,
            List.map_map, Function.comp_def, nodeValue]
          congr 1
          apply List.map_congr_left
          intro entry _
          cases located : level.captures.val[entry.val]? with
          | none => simp [captureValue, Maps.level, List.getElem?_map, located,
              SharedSource.Shape.multiplicity_empty]
          | some capture => simp [captureValue, Maps.level, List.getElem?_map, located,
              Maps.capture, admitted, nodeCount, shapeCount]
      | At endpoint =>
          simp only [Maps.node, shapeCount, SharedSource.Shape.activeMultiplicity_captured,
            List.map_map, Function.comp_def, nodeValue]
          congr 1
          apply List.map_congr_left
          intro entry _
          cases located : level.captures.val[entry.val]? with
          | none => simp [captureValue, Maps.level, List.getElem?_map, located,
              SharedSource.Shape.activeMultiplicity_empty]
          | some capture => simp [captureValue, Maps.level, List.getElem?_map, located,
              Maps.capture, admitted, nodeCount, shapeCount]

/-- Cells beyond the construction frontier keep their supplied contents. -/
def Untouched (initial current : alloc.vec.Vec Usize) (committed : Usize) : Prop :=
  current.val.length = initial.val.length ∧
    ∀ node : Nat, committed.val ≤ node → current.val[node]? = initial.val[node]?

private theorem untouched_refl (cells : alloc.vec.Vec Usize) (committed : Usize) :
    Untouched cells cells committed := ⟨rfl, by intro _ _; rfl⟩

private theorem prefix_store (level : Level) (mode : weights.CountMode)
    (cells : alloc.vec.Vec Usize) (committed next value : Usize)
    (represented : Prefix level mode cells committed)
    (inside : committed.val < level.nodes.val.length)
    (capacity : level.nodes.val.length ≤ cells.val.length)
    (advanced : next.val = committed.val + 1)
    (meaning : value.val = nodeCount (Maps.level level) mode committed.val) :
    Prefix level mode (cells.set committed value) next := by
  refine ⟨by omega, ?_, ?_⟩
  · simpa using (show next.val ≤ cells.val.length by omega)
  · intro node bound
    by_cases same : committed.val = node
    · subst node
      exact ⟨value, by simp [show committed.val < cells.val.length by omega], meaning⟩
    · have previous : node < committed.val := by omega
      obtain ⟨stored, lookup, counted⟩ := represented.2.2 node previous
      exact ⟨stored, by simpa [same] using lookup, counted⟩

private theorem untouched_store (initial cells : alloc.vec.Vec Usize)
    (committed next value : Usize) (prior : Untouched initial cells committed)
    (advanced : next.val = committed.val + 1) :
    Untouched initial (cells.set committed value) next := by
  refine ⟨by simpa using prior.1, ?_⟩
  intro node beyond
  have different : committed.val ≠ node := by omega
  simpa [different] using prior.2 node (by omega)

private abbrev BuildInv (level : Level) (mode : weights.CountMode)
    (initial : alloc.vec.Vec Usize) (before : weights.WeightMeter)
    (state : alloc.vec.Vec Usize × Usize × weights.WeightMeter) : Prop :=
  Account before state.2.2 ∧ Prefix level mode state.1 state.2.1 ∧
    Untouched initial state.1 state.2.1

private abbrev BuildPost (level : Level) (mode : weights.CountMode)
    (initial : alloc.vec.Vec Usize) (before : weights.WeightMeter)
    (result : core.result.Result Usize weights.WeightError × alloc.vec.Vec Usize × Usize × weights.WeightMeter) : Prop :=
  Account before result.2.2.2 ∧ Prefix level mode result.2.1 result.2.2.1 ∧
    Untouched initial result.2.1 result.2.2.1 ∧
    ∀ value, result.1 = .Ok value → result.2.2.1.val = level.nodes.val.length ∧
      value.val = nodeCount (Maps.level level) mode level.base.val

private theorem build_loop_accounted (level : Level) (mode : weights.CountMode)
    (initial cells : alloc.vec.Vec Usize) (committed : Usize)
    (before current : weights.WeightMeter)
    (prior : BuildInv level mode initial before (cells, committed, current))
    (capacity : level.nodes.val.length ≤ cells.val.length)
    (recurrence : ∀ (index : Nat) (node : dependent_occurrence_shared.Node), level.nodes.val[index]? = some node →
      index < level.nodes.val.length → nodeValue level mode node = nodeCount (Maps.level level) mode index) :
    weights.build_weights_loop mode cells committed current level.declaration level.emissions
      level.nodes level.captures level.base ⦃ BuildPost level mode initial before ⦄ := by
  unfold weights.build_weights_loop
  apply loop.spec_decr_nat (inv := BuildInv level mode initial before)
    (measure := fun (_, committed, _) => level.nodes.val.length - committed.val)
  · rintro ⟨nowCells, nowCommitted, nowMeter⟩ invariant
    have capacityNow : level.nodes.val.length ≤ nowCells.val.length := by
      have first : cells.val.length = initial.val.length := prior.2.2.1
      have second : nowCells.val.length = initial.val.length := invariant.2.2.1
      omega
    by_cases inside : nowCommitted.val < level.nodes.val.length
    · have notEnded : ¬ nowCommitted >= alloc.vec.Vec.len level.nodes := by simpa using inside
      obtain ⟨chargeResult, readMeter, charged, chargedAccount, _⟩ :=
        tick_accounted nowMeter .Read invariant.1.1
      cases chargeResult with
      | Err error =>
          apply exists_imp_spec
          refine ⟨ControlFlow.done (.Err error, nowCells, nowCommitted, readMeter), ?_,
            account_trans invariant.1 chargedAccount, invariant.2.1, invariant.2.2,
            by intro _ impossible; cases impossible⟩
          simp [weights.build_weights_loop.body, notEnded, charged,
            core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
      | Ok returnedUnit =>
          cases returnedUnit
          obtain ⟨node, fetched, nodeEq⟩ := spec_imp_exists
            (alloc.vec.Vec.index_usize_spec level.nodes nowCommitted inside)
          have nodeLookup : level.nodes.val[nowCommitted.val]? = some node := by
            rw [nodeEq]
            exact List.getElem?_eq_getElem inside
          obtain ⟨nodeResult, nodeMeter, counted, nodeAccount, nodeMeaning⟩ :=
            node_weight_accounted level node mode nowCells nowCommitted invariant.2.1 readMeter chargedAccount.1
          cases nodeResult with
          | Err error =>
              apply exists_imp_spec
              refine ⟨ControlFlow.done (.Err error, nowCells, nowCommitted, nodeMeter), ?_,
                account_trans invariant.1 (account_trans chargedAccount nodeAccount),
                invariant.2.1, invariant.2.2, by intro _ impossible; cases impossible⟩
              simp [weights.build_weights_loop.body, notEnded, charged,
                core.result.Result.Insts.CoreOpsTry.branch,
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
                alloc.vec.Vec.index_slice_index, fetched, counted]
          | Ok value =>
              obtain ⟨writeResult, writeMeter, written, writeAccount, _⟩ :=
                tick_accounted nodeMeter .Write nodeAccount.1
              cases writeResult with
              | Err error =>
                  apply exists_imp_spec
                  refine ⟨ControlFlow.done (.Err error, nowCells, nowCommitted, writeMeter), ?_,
                    account_trans invariant.1 (account_trans chargedAccount (account_trans nodeAccount writeAccount)),
                    invariant.2.1, invariant.2.2, by intro _ impossible; cases impossible⟩
                  simp [weights.build_weights_loop.body, notEnded, charged,
                    core.result.Result.Insts.CoreOpsTry.branch,
                    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
                    alloc.vec.Vec.index_slice_index, fetched, counted, written]
              | Ok returnedUnit =>
                  cases returnedUnit
                  obtain ⟨⟨oldValue, back⟩, addressed, _, backEq⟩ := spec_imp_exists
                    (alloc.vec.Vec.index_mut_usize_spec nowCells nowCommitted (by scalar_tac))
                  subst back
                  obtain ⟨next, advanced, nextValue⟩ := spec_imp_exists
                    (Usize.add_spec (x := nowCommitted) (y := 1#usize)
                      (by have := level.nodes.property; scalar_tac))
                  have nextVal : next.val = nowCommitted.val + 1 := by simpa using nextValue
                  apply exists_imp_spec
                  refine ⟨ControlFlow.cont (nowCells.set nowCommitted value, next, writeMeter), ?_, ?_⟩
                  · simp [weights.build_weights_loop.body, notEnded, charged,
                      core.result.Result.Insts.CoreOpsTry.branch,
                      alloc.vec.Vec.index_slice_index, fetched, counted, written,
                      alloc.vec.Vec.index_mut_slice_index, addressed, advanced]
                  · change (Account before writeMeter ∧
                      Prefix level mode (nowCells.set nowCommitted value) next ∧
                      Untouched initial (nowCells.set nowCommitted value) next) ∧
                      level.nodes.val.length - next.val < level.nodes.val.length - nowCommitted.val
                    refine ⟨⟨account_trans invariant.1
                      (account_trans chargedAccount (account_trans nodeAccount writeAccount)), ?_, ?_⟩, by omega⟩
                    · exact prefix_store level mode nowCells nowCommitted next value invariant.2.1 inside capacityNow nextVal
                        ((nodeMeaning value rfl).trans (recurrence nowCommitted.val node nodeLookup inside))
                    · exact untouched_store initial nowCells nowCommitted next value invariant.2.2 nextVal
    · have ended : nowCommitted >= alloc.vec.Vec.len level.nodes := by simpa using Nat.le_of_not_gt inside
      obtain ⟨result, after, returned, account, observed⟩ :=
        read_weight_accounted nowCells nowCommitted level.base nowMeter invariant.1.1
      apply exists_imp_spec
      refine ⟨ControlFlow.done (result, nowCells, nowCommitted, after), ?_,
        account_trans invariant.1 account, invariant.2.1, invariant.2.2, ?_⟩
      · simp [weights.build_weights_loop.body, ended, returned]
      · intro value same
        refine ⟨by have := invariant.2.1.1; simpa using Nat.le_antisymm this (Nat.le_of_not_gt inside), ?_⟩
        exact read_weight_meaning level mode nowCells nowCommitted level.base invariant.2.1 value
          (observed value same)
  · exact prior

/-- Count of the original ordered semantic row, with endpoint filtering explicit. -/
def rowCount (level : SharedSource.Level) (mode : weights.CountMode) : Nat :=
  match mode with
  | .Full => level.multiplicity
  | .At endpoint => level.activeMultiplicity endpoint.val

private theorem root_count (level : SharedSource.Level) (mode : weights.CountMode) :
    nodeCount level mode level.base = rowCount level mode := by
  cases mode <;> rfl

/-- Construction can return an invalid-level refusal before any node is committed. -/
def SourcePrefix (source : CheckedSource) (level : Usize) (mode : weights.CountMode)
    (cells : alloc.vec.Vec Usize) (committed : Usize) : Prop :=
  match source.source.levels.val[level.val]? with
  | none => committed = 0#usize
  | some row => Prefix row mode cells committed

private theorem prefix_zero (level : Level) (mode : weights.CountMode) (cells : alloc.vec.Vec Usize) :
    Prefix level mode cells 0#usize := by
  refine ⟨by simp, by simp, ?_⟩
  intro node impossible
  simp at impossible

private theorem build_weights_accounted (source : CheckedSource)
    (formed : (Maps.source source.source).Valid) (level : Usize) (mode : weights.CountMode)
    (cells : alloc.vec.Vec Usize) (before : weights.WeightMeter) (valid : MeterValid before) :
    ∃ result finalCells committed after,
      weights.build_weights source level mode cells 0#usize before = ok (result, finalCells, committed, after) ∧
      Account before after ∧ Untouched cells finalCells committed ∧
      SourcePrefix source level mode finalCells committed ∧
      (∀ value, result = .Ok value → ∃ row,
        source.source.levels.val[level.val]? = some row ∧ committed.val = row.nodes.val.length ∧
        value.val = rowCount (Maps.level row) mode) := by
  obtain ⟨chargeResult, chargedMeter, charged, account, _⟩ := tick_accounted before .Read valid
  cases chargeResult with
  | Err error =>
      refine ⟨.Err error, cells, 0#usize, chargedMeter, ?_, account,
        untouched_refl cells 0#usize, ?_, by intro _ impossible; cases impossible⟩
      · simp [weights.build_weights, charged, core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
      · unfold SourcePrefix
        split <;> simp_all [prefix_zero]
  | Ok returnedUnit =>
      cases returnedUnit
      cases located : source.source.levels.val[level.val]? with
      | none =>
          refine ⟨.Err .Level, cells, 0#usize, chargedMeter, ?_, account,
            untouched_refl cells 0#usize, ?_, by intro _ impossible; cases impossible⟩
          · simp [weights.build_weights, charged, core.result.Result.Insts.CoreOpsTry.branch,
              alloc.vec.Vec.deref, core.slice.Slice.get, core.slice.index.Usize.get,
              Slice.getElem?_Usize_eq, located]
          · simp [SourcePrefix, located]
      | some row =>
          have mapped : (Maps.source source.source).levels[level.val]? = some (Maps.level row) := by
            simp [Maps.source, List.getElem?_map, located]
          have rowValid := formed.levels level.val (Maps.level row) mapped
          by_cases small : cells.val.length < row.nodes.val.length
          · refine ⟨.Err .Capacity, cells, 0#usize, chargedMeter, ?_, account,
              untouched_refl cells 0#usize, ?_, by intro _ impossible; cases impossible⟩
            · simp [weights.build_weights, charged, core.result.Result.Insts.CoreOpsTry.branch,
                alloc.vec.Vec.deref, core.slice.Slice.get, core.slice.index.Usize.get,
                Slice.getElem?_Usize_eq, located, small]
            · simpa [SourcePrefix, located] using prefix_zero row mode cells
          · have baseInside : ¬ row.nodes.val.length ≤ row.base.val := by
              have := rowValid.base
              simpa [Maps.level] using this
            have capacity : row.nodes.val.length ≤ cells.val.length := Nat.le_of_not_gt small
            obtain ⟨⟨result, finalCells, committed, after⟩, loopActual, loopPost⟩ := spec_imp_exists
              (build_loop_accounted row mode cells cells 0#usize chargedMeter chargedMeter
                ⟨account_refl chargedMeter account.1, prefix_zero row mode cells, untouched_refl cells 0#usize⟩
                capacity (nodeValue_eq_count row rowValid mode))
            refine ⟨result, finalCells, committed, after, ?_,
              account_trans account loopPost.1, loopPost.2.2.1, ?_, ?_⟩
            · simpa [weights.build_weights, charged, core.result.Result.Insts.CoreOpsTry.branch,
                alloc.vec.Vec.deref, core.slice.Slice.get, core.slice.index.Usize.get,
                Slice.getElem?_Usize_eq, located, small, baseInside] using loopActual
            · simpa [SourcePrefix, located] using loopPost.2.1
            · intro value same
              obtain ⟨complete, counted⟩ := loopPost.2.2.2 value same
              exact ⟨row, rfl, complete, counted.trans (root_count (Maps.level row) mode)⟩

/-- A complete published table, tied to the same checked source value and original row. -/
def IndexCorrect (source : CheckedSource) (level : Usize) (mode : weights.CountMode)
    (initial : alloc.vec.Vec Usize) (budget : Usize) (index : weights.LocalWeights) : Prop :=
  index.source = source ∧ index.level = level ∧ index.mode = mode ∧
  MeterValid ⟨index.work, index.remaining⟩ ∧ index.remaining.val ≤ budget.val ∧
  index.work.spent.val + index.remaining.val = budget.val ∧
  Untouched initial index.cells index.committed ∧
  ∃ row, source.source.levels.val[level.val]? = some row ∧
    index.committed.val = row.nodes.val.length ∧ Prefix row mode index.cells index.committed ∧
    index.total.val = rowCount (Maps.level row) mode

/-- A refused construction exposes only a correct committed prefix and unchanged suffix. -/
def RefusalCorrect (source : CheckedSource) (level : Usize) (mode : weights.CountMode)
    (initial : alloc.vec.Vec Usize) (budget : Usize) (refusal : weights.WeightRefusal) : Prop :=
  MeterValid ⟨refusal.work, refusal.remaining⟩ ∧ refusal.remaining.val ≤ budget.val ∧
  refusal.work.spent.val + refusal.remaining.val = budget.val ∧
  Untouched initial refusal.cells refusal.committed ∧
  SourcePrefix source level mode refusal.cells refusal.committed

/-- Actual generated construction returns normally; successful and refused prefixes refine the original source. -/
theorem build_local_refines (source : CheckedSource) (formed : (Maps.source source.source).Valid)
    (level : Usize) (mode : weights.CountMode) (cells : alloc.vec.Vec Usize) (budget : Usize) :
    ∃ result, weights.build_local source level mode cells budget = ok result ∧
      match result with
      | .Ok index => IndexCorrect source level mode cells budget index
      | .Err refusal => RefusalCorrect source level mode cells budget refusal := by
  let initialMeter : weights.WeightMeter := ⟨⟨0#usize, 0#usize, 0#usize, 0#usize, 0#usize, 0#usize⟩, budget⟩
  have valid : MeterValid initialMeter := by
    constructor
    · rfl
    · have := budget.hmax
      dsimp only [initialMeter]
      scalar_tac
  obtain ⟨result, finalCells, committed, after, actual, account, untouched, represented, success⟩ :=
    build_weights_accounted source formed level mode cells initialMeter valid
  cases result with
  | Err error =>
      refine ⟨.Err ⟨error, finalCells, committed, after.work, after.remaining⟩, ?_, ?_⟩
      · unfold weights.build_local
        change (weights.build_weights source level mode cells 0#usize initialMeter >>= _) = _
        rw [actual]
        rfl
      · exact ⟨account.1, account.2.1, by simpa [initialMeter] using account.2.2, untouched, represented⟩
  | Ok total =>
      obtain ⟨row, located, complete, count⟩ := success total rfl
      refine ⟨.Ok ⟨source, level, mode, finalCells, committed, total, after.work, after.remaining⟩, ?_, ?_⟩
      · unfold weights.build_local
        change (weights.build_weights source level mode cells 0#usize initialMeter >>= _) = _
        rw [actual]
        rfl
      · refine ⟨rfl, rfl, rfl, account.1, account.2.1,
          by simpa [initialMeter] using account.2.2, untouched, row, located, complete, ?_, count⟩
        simpa [SourcePrefix, located] using represented

/-- A successful actual call publishes exact source-bound full/endpoint counts. -/
theorem build_local_sound (source : CheckedSource) (formed : (Maps.source source.source).Valid)
    (level : Usize) (mode : weights.CountMode) (cells : alloc.vec.Vec Usize) (budget : Usize)
    (index : weights.LocalWeights)
    (returned : weights.build_local source level mode cells budget = ok (.Ok index)) :
    IndexCorrect source level mode cells budget index := by
  obtain ⟨result, actual, post⟩ := build_local_refines source formed level mode cells budget
  rw [returned] at actual
  have same : result = .Ok index := Result.ok.inj actual.symm
  subst result
  exact post

/-- Refusal preserves the same source-indexed committed frontier for arbitrary supplied cells. -/
theorem build_local_refusal (source : CheckedSource) (formed : (Maps.source source.source).Valid)
    (level : Usize) (mode : weights.CountMode) (cells : alloc.vec.Vec Usize) (budget : Usize)
    (refusal : weights.WeightRefusal)
    (returned : weights.build_local source level mode cells budget = ok (.Err refusal)) :
    RefusalCorrect source level mode cells budget refusal := by
  obtain ⟨result, actual, post⟩ := build_local_refines source formed level mode cells budget
  rw [returned] at actual
  have same : result = .Err refusal := Result.ok.inj actual.symm
  subst result
  exact post

/-- The actual getter returns the same source supplied to the actual successful construction. -/
theorem retained_source_sound (source : CheckedSource) (formed : (Maps.source source.source).Valid)
    (level : Usize) (mode : weights.CountMode) (cells : alloc.vec.Vec Usize) (budget : Usize)
    (index : weights.LocalWeights)
    (returned : weights.build_local source level mode cells budget = ok (.Ok index)) :
    weights.retained_source index = ok source := by
  have same := (build_local_sound source formed level mode cells budget index returned).1
  simp [weights.retained_source, same]

/-- Full counts agree with every current menu's original ordered semantic row, with multiplicity. -/
theorem full_bank_count (source : CheckedSource) (formed : (Maps.source source.source).Valid)
    (level : Usize) (cells : alloc.vec.Vec Usize) (budget : Usize) (index : weights.LocalWeights)
    (returned : weights.build_local source level .Full cells budget = ok (.Ok index))
    (menu : SharedSource.Menu) :
    ∃ row, source.source.levels.val[level.val]? = some row ∧
      weights.total index = ok index.total ∧
      index.total.val = (Scheduled.sites ((Maps.level row).actualCode menu)).length := by
  obtain ⟨_, _, _, _, _, _, _, row, located, _, _, count⟩ :=
    build_local_sound source formed level .Full cells budget index returned
  refine ⟨row, located, rfl, ?_⟩
  exact count.trans ((Maps.level row).actual_multiplicity menu).symm

/-- Endpoint counts use the exact release-filtered bank; ancestor-release masks belong outside this local row. -/
theorem endpoint_bank_count (source : CheckedSource) (formed : (Maps.source source.source).Valid)
    (level endpoint : Usize) (cells : alloc.vec.Vec Usize) (budget : Usize) (index : weights.LocalWeights)
    (returned : weights.build_local source level (.At endpoint) cells budget = ok (.Ok index))
    (menu : SharedSource.Menu) :
    ∃ row, source.source.levels.val[level.val]? = some row ∧
      weights.total index = ok index.total ∧
      index.total.val = ((Nested.siteBank ((Maps.level row).actualCode menu)).query endpoint.val).length := by
  obtain ⟨_, _, _, _, _, _, _, row, located, _, _, count⟩ :=
    build_local_sound source formed level (.At endpoint) cells budget index returned
  refine ⟨row, located, rfl, ?_⟩
  exact count.trans ((Maps.level row).actual_activeMultiplicity menu endpoint.val).symm

/-- Every stored node has a published semantic count, including nodes after the designated base. -/
theorem weight_at_sound (source : CheckedSource) (formed : (Maps.source source.source).Valid)
    (level : Usize) (mode : weights.CountMode) (cells : alloc.vec.Vec Usize) (budget : Usize)
    (index : weights.LocalWeights)
    (returned : weights.build_local source level mode cells budget = ok (.Ok index))
    (node : Usize) (inside : node.val < index.committed.val) :
    ∃ row value, source.source.levels.val[level.val]? = some row ∧
      weights.weight_at index node = ok (some value) ∧
      value.val = shapeCount mode ((Maps.level row).unfold (Maps.level row).nodes.length node.val) := by
  obtain ⟨_, _, _, _, _, _, _, row, located, _, represented, _⟩ :=
    build_local_sound source formed level mode cells budget index returned
  obtain ⟨value, found, meaning⟩ := represented.2.2 node.val inside
  refine ⟨row, value, located, ?_, meaning⟩
  have outside : ¬ node >= index.committed := by simpa using inside
  simp [weights.weight_at, outside, alloc.vec.Vec.deref, core.slice.Slice.get,
    core.slice.index.Usize.get, Slice.getElem?_Usize_eq, found]

/-- Oversized exact semantic counts cannot be silently published as bounded integers. -/
theorem oversized_count_no_success (source : CheckedSource) (formed : (Maps.source source.source).Valid)
    (level : Usize) (mode : weights.CountMode) (cells : alloc.vec.Vec Usize) (budget : Usize)
    (row : Level) (located : source.source.levels.val[level.val]? = some row)
    (oversized : Usize.max < rowCount (Maps.level row) mode) :
    ∀ index, weights.build_local source level mode cells budget ≠ ok (.Ok index) := by
  intro index returned
  obtain ⟨_, _, _, _, _, _, _, actualRow, actualLocated, _, _, count⟩ :=
    build_local_sound source formed level mode cells budget index returned
  have same : actualRow = row := Option.some.inj (actualLocated.symm.trans located)
  subst actualRow
  have bounded := index.total.hmax
  scalar_tac

private theorem admitted_source (raw : Source) (budget : Usize) (admission : Admission)
    (returned : admit raw budget = ok (.Ok admission)) : admission.checked.source = raw := by
  obtain ⟨initial, initialized⟩ : ∃ work, empty_work = ok work := ⟨_, rfl⟩
  rw [admit, initialized, bind_tc_ok] at returned
  cases validated : validate raw ⟨initial, budget⟩ <;> simp [validated] at returned
  case ok result =>
    rcases result with ⟨validation, meter⟩
    cases validation <;> simp_all
    cases returned
    rfl

/-- Actual admission and actual count construction retain the supplied raw source.
This theorem keeps its semantic validity premise explicit; it does not prove admission soundness. -/
theorem admitted_build_sound (raw : Source) (formed : (Maps.source raw).Valid)
    (admitBudget : Usize) (admission : Admission) (admitted : admit raw admitBudget = ok (.Ok admission))
    (level : Usize) (mode : weights.CountMode) (cells : alloc.vec.Vec Usize) (budget : Usize)
    (index : weights.LocalWeights)
    (returned : weights.build_local admission.checked level mode cells budget = ok (.Ok index)) :
    IndexCorrect admission.checked level mode cells budget index ∧ index.source.source = raw := by
  have original := admitted_source raw admitBudget admission admitted
  have checked : (Maps.source admission.checked.source).Valid := by simpa [original] using formed
  have correct := build_local_sound admission.checked checked level mode cells budget index returned
  exact ⟨correct, by rw [correct.1, original]⟩

end Minerva.Verification.DependentPayload.OccurrenceShared.Weights

/--
info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Weights.MeterValid' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Weights.MeterValid

/--
info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Weights.shapeCount' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Weights.shapeCount

/--
info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Weights.Prefix' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Weights.Prefix

/--
info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Weights.Untouched' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Weights.Untouched

/--
info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Weights.rowCount' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Weights.rowCount

/--
info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Weights.SourcePrefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Weights.SourcePrefix

/--
info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Weights.IndexCorrect' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Weights.IndexCorrect

/--
info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Weights.RefusalCorrect' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Weights.RefusalCorrect

/--
info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Weights.build_local_refines' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Weights.build_local_refines

/--
info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Weights.build_local_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Weights.build_local_sound

/--
info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Weights.build_local_refusal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Weights.build_local_refusal

/--
info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Weights.retained_source_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Weights.retained_source_sound

/--
info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Weights.full_bank_count' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Weights.full_bank_count

/--
info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Weights.endpoint_bank_count' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Weights.endpoint_bank_count

/--
info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Weights.weight_at_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Weights.weight_at_sound

/--
info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Weights.oversized_count_no_success' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Weights.oversized_count_no_success

/--
info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Weights.admitted_build_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Weights.admitted_build_sound
