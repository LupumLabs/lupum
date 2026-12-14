import Minerva.Verification.Intuit.SymbolicForcing.Phase
import Minerva.Verification.Intuit.SymbolicForcing.Representation

/-! Ordered finite neutral checks establish the decoded minimum certificate. -/

namespace Minerva.Verification.Intuit.SymbolicForcing.Neutral

open Aeneas Aeneas.Std Result ControlFlow WP intuit

def value (values : Slice Std.Usize) (residue : Nat) : Std.Usize :=
  values.val.getD residue (0#usize)

def normalized (layout : symbolic.check.Layout) (demand : Nat) : Nat :=
  (layout.demands.val.getD demand (0#usize)).val / layout.modulus.val

def MinimaPrefix (delta : Std.Usize) (values : Slice Std.Usize) (stop : Nat) : Prop :=
  ∀ residue : Nat, residue < stop → (value values residue).val % delta.val = residue

def MinimaOutcome (delta : Std.Usize) (values : Slice Std.Usize) (budget : error.Budget)
    (result : core.result.Result error.Budget symbolic.error.SymbolicError) : Prop :=
  match result with
  | .Ok remaining => MinimaPrefix delta values delta.val ∧
      remaining.remaining.val + delta.val = budget.remaining.val
  | .Err failure => ∃ residue : Std.Usize, residue.val < delta.val ∧
      MinimaPrefix delta values residue.val ∧
      ((failure = .Refused Intuit.workRefusal ∧ budget.remaining.val = residue.val) ∨
        (failure = .Rejected (.MinimumResidue residue (value values residue.val)) ∧
          (value values residue.val).val % delta.val ≠ residue.val ∧
          residue.val + 1 ≤ budget.remaining.val))

theorem minima (layout : symbolic.check.Layout) (values : Slice Std.Usize)
    (budget : error.Budget) (positive : 0 < layout.delta.val)
    (length : values.val.length = layout.delta.val) :
    ∃ result, symbolic.neutral.minima layout values budget = ok result ∧
      MinimaOutcome layout.delta values budget result := by
  let inv := fun state : error.Budget × Std.Usize =>
    state.2.val ≤ layout.delta.val ∧ MinimaPrefix layout.delta values state.2.val ∧
      state.1.remaining.val + state.2.val = budget.remaining.val
  unfold symbolic.neutral.minima symbolic.neutral.minima_loop
  apply spec_imp_exists
  apply loop.spec_decr_nat (inv := inv) (measure := fun state => layout.delta.val - state.2.val)
  · rintro ⟨current, residue⟩ ⟨bound, checked, account⟩
    dsimp at bound account ⊢
    rw [symbolic.neutral.minima_loop.body]
    by_cases active : residue < layout.delta
    · have inside : residue.val < layout.delta.val := by scalar_tac
      simp only [if_pos active]
      obtain ⟨spent, spendRun, spendOutcome⟩ := Intuit.spend current
      rw [spendRun]
      simp only [bind_tc_ok]
      cases spent with
      | Err refusal =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          symbolic.error.SymbolicError.Insts.CoreConvertFromRefusal.from, bind_tc_ok,
          spendOutcome.1, spec_ok, MinimaOutcome]
        exact ⟨residue, inside, checked, Or.inl ⟨trivial, by omega⟩⟩
      | Ok remaining =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
        rw [Intuit.slice_index values residue (0#usize) (by omega)]
        simp only [bind_tc_ok]
        obtain ⟨remainder, remainderRun, remainderValue⟩ := spec_imp_exists
          (Std.Usize.rem_spec (values.val.getD residue.val (0#usize)) (by omega : layout.delta.val ≠ 0))
        rw [remainderRun]
        simp only [bind_tc_ok, bne_iff_ne]
        by_cases different : remainder ≠ residue
        · simp only [if_pos different, spec_ok, MinimaOutcome]
          refine ⟨residue, inside, checked, Or.inr ⟨rfl, ?_, by omega⟩⟩
          change (values.val.getD residue.val (0#usize)).val % layout.delta.val ≠ residue.val
          scalar_tac
        · simp only [if_neg different]
          obtain ⟨next, nextRun, nextValue⟩ := spec_imp_exists
            (Std.Usize.add_spec (x := residue) (y := 1#usize) (by scalar_tac))
          have nextExact : next.val = residue.val + 1 := by simpa using nextValue
          rw [nextRun]
          simp only [bind_tc_ok, spec_ok]
          dsimp [inv]
          refine ⟨⟨by omega, ?_, by omega⟩, by omega⟩
          intro prior before
          by_cases old : prior < residue.val
          · exact checked prior old
          · have same : prior = residue.val := by omega
            rw [same]
            change (values.val.getD residue.val (0#usize)).val % layout.delta.val = residue.val
            scalar_tac
    · have ended : residue.val = layout.delta.val := by scalar_tac
      simp only [if_neg active, spec_ok, MinimaOutcome]
      exact ⟨by simpa only [← ended] using checked, by omega⟩
  · simp [inv, MinimaPrefix]

def parentTarget (layout : symbolic.check.Layout) (selected : symbolic.SymbolicParent) : Nat :=
  (selected.previous.val + normalized layout selected.demand.val) % layout.delta.val

def parentDistance (layout : symbolic.check.Layout) (values : Slice Std.Usize)
    (selected : symbolic.SymbolicParent) : Nat :=
  (value values selected.previous.val).val + normalized layout selected.demand.val

def ParentGood (layout : symbolic.check.Layout) (candidate : symbolic.SymbolicCandidate)
    (residue : Nat) : Prop :=
  ∃ selected : symbolic.SymbolicParent,
    candidate.parents.val.getD residue none = some selected ∧
    selected.previous.val < layout.delta.val ∧
    selected.demand.val < layout.demands.val.length ∧
    parentTarget layout selected = residue ∧
    (value candidate.minima residue).val = parentDistance layout candidate.minima selected

def ParentFailure (layout : symbolic.check.Layout) (candidate : symbolic.SymbolicCandidate)
    (residue : Std.Usize) (failure : symbolic.error.SymbolicError) : Prop :=
  (candidate.parents.val.getD residue.val none = none ∧
      failure = .Rejected (.MissingParent residue)) ∨
    ∃ selected : symbolic.SymbolicParent,
      candidate.parents.val.getD residue.val none = some selected ∧
      (((layout.delta.val ≤ selected.previous.val ∨
          layout.demands.val.length ≤ selected.demand.val) ∧
          failure = .Rejected (.ParentCoordinate residue selected.previous selected.demand)) ∨
        (selected.previous.val < layout.delta.val ∧
          selected.demand.val < layout.demands.val.length ∧
          ((∃ actual : Std.Usize, actual.val = parentTarget layout selected ∧
              actual.val ≠ residue.val ∧ failure = .Rejected (.ParentResidue residue actual)) ∨
            (parentTarget layout selected = residue.val ∧
              ((Usize.max < parentDistance layout candidate.minima selected ∧
                  failure = .Refused .Overflow) ∨
                ∃ expected : Std.Usize,
                  expected.val = parentDistance layout candidate.minima selected ∧
                  (value candidate.minima residue.val).val ≠ expected.val ∧
                  failure = .Rejected (.ParentDistance residue expected
                    (value candidate.minima residue.val)))))))

def ParentOutcome (layout : symbolic.check.Layout) (candidate : symbolic.SymbolicCandidate)
    (residue : Std.Usize) (result : core.result.Result Unit symbolic.error.SymbolicError) : Prop :=
  match result with
  | .Ok _ => ParentGood layout candidate residue.val
  | .Err failure => ParentFailure layout candidate residue failure

theorem parent {layout : symbolic.check.Layout} {candidate : symbolic.SymbolicCandidate}
    (prepared : Representation.Prepared layout) (tables : Representation.Tables layout candidate)
    (residue : Std.Usize) (inside : residue.val < layout.delta.val) :
    ∃ result, symbolic.neutral.parent layout candidate residue = ok result ∧
      ParentOutcome layout candidate residue result := by
  rw [symbolic.neutral.parent,
    Intuit.slice_index candidate.parents residue none (by rw [tables.parentsLength]; exact inside)]
  simp only [bind_tc_ok]
  cases selected : candidate.parents.val.getD residue.val none with
  | none =>
    exact ⟨_, rfl, Or.inl ⟨selected, rfl⟩⟩
  | some chosen =>
    by_cases badPrevious : chosen.previous >= layout.delta
    · simp only [if_pos badPrevious]
      refine ⟨_, rfl, Or.inr ⟨chosen, selected, Or.inl ⟨Or.inl ?_, rfl⟩⟩⟩
      scalar_tac
    · simp only [if_neg badPrevious]
      have previousBound : chosen.previous.val < layout.delta.val := by scalar_tac
      by_cases badDemand : chosen.demand >= Slice.len layout.demands
      · simp only [if_pos badDemand]
        refine ⟨_, rfl, Or.inr ⟨chosen, selected, Or.inl ⟨Or.inr ?_, rfl⟩⟩⟩
        scalar_tac
      · simp only [if_neg badDemand]
        have demandBound : chosen.demand.val < layout.demands.val.length := by scalar_tac
        rw [Intuit.slice_index layout.demands chosen.demand (0#usize) demandBound]
        simp only [bind_tc_ok]
        obtain ⟨cost, costRun, costValue⟩ := spec_imp_exists
          (Std.Usize.div_spec (layout.demands.val.getD chosen.demand.val (0#usize))
            (by have := prepared.modulusPositive; omega : layout.modulus.val ≠ 0))
        have costExact : cost.val = normalized layout chosen.demand.val := costValue
        rw [costRun]
        simp only [bind_tc_ok]
        obtain ⟨remainder, remainderRun, remainderValue⟩ := spec_imp_exists
          (Std.Usize.rem_spec cost (by have := prepared.deltaPositive; omega : layout.delta.val ≠ 0))
        rw [remainderRun]
        simp only [bind_tc_ok]
        obtain ⟨actual, actualRun, actualValue⟩ := Arithmetic.residue_add chosen.previous remainder
          layout.delta prepared.deltaPositive previousBound
          (by rw [remainderValue]; exact Nat.mod_lt cost.val prepared.deltaPositive)
        have actualExact : actual.val = parentTarget layout chosen := by
          rw [actualValue, remainderValue, costExact]
          exact Nat.add_mod_mod _ _ _
        rw [actualRun]
        simp only [bind_tc_ok, bne_iff_ne]
        by_cases wrongResidue : actual ≠ residue
        · simp only [if_pos wrongResidue]
          refine ⟨_, rfl, Or.inr ⟨chosen, selected, Or.inr
            ⟨previousBound, demandBound, Or.inl ⟨actual, actualExact, ?_, rfl⟩⟩⟩⟩
          scalar_tac
        · simp only [if_neg wrongResidue]
          have targetExact : parentTarget layout chosen = residue.val := by scalar_tac
          rw [Intuit.slice_index candidate.minima chosen.previous (0#usize)
            (by rw [tables.minimaLength]; exact previousBound)]
          simp only [bind_tc_ok]
          obtain ⟨addition, additionRun, additionOutcome⟩ :=
            Arithmetic.add (candidate.minima.val.getD chosen.previous.val (0#usize)) cost
          rw [additionRun]
          simp only [bind_tc_ok]
          cases addition with
          | Err refusal =>
            simp only [Arithmetic.AddOutcome] at additionOutcome
            simp only [core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
              symbolic.error.SymbolicError.Insts.CoreConvertFromRefusal.from,
              additionOutcome.1]
            refine ⟨_, rfl, Or.inr ⟨chosen, selected, Or.inr
              ⟨previousBound, demandBound, Or.inr ⟨targetExact, Or.inl ⟨?_, rfl⟩⟩⟩⟩⟩
            simpa only [parentDistance, value, ← costExact] using additionOutcome.2
          | Ok expected =>
            simp only [Arithmetic.AddOutcome] at additionOutcome
            have distanceExact : expected.val = parentDistance layout candidate.minima chosen := by
              simpa only [parentDistance, value, ← costExact] using additionOutcome
            simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
            rw [Intuit.slice_index candidate.minima residue (0#usize)
              (by rw [tables.minimaLength]; exact inside)]
            simp only [bind_tc_ok]
            by_cases wrongDistance : candidate.minima.val.getD residue.val (0#usize) ≠ expected
            · simp only [if_pos wrongDistance]
              refine ⟨_, rfl, Or.inr ⟨chosen, selected, Or.inr
                ⟨previousBound, demandBound, Or.inr
                  ⟨targetExact, Or.inr ⟨expected, distanceExact, ?_, rfl⟩⟩⟩⟩⟩
              change (candidate.minima.val.getD residue.val (0#usize)).val ≠ expected.val
              scalar_tac
            · simp only [if_neg wrongDistance]
              refine ⟨_, rfl, chosen, selected, previousBound, demandBound, targetExact, ?_⟩
              change (candidate.minima.val.getD residue.val (0#usize)).val = _
              scalar_tac

def ParentsPrefix (layout : symbolic.check.Layout) (candidate : symbolic.SymbolicCandidate)
    (stop : Nat) : Prop :=
  ∀ residue : Nat, residue < stop → residue ≠ 0 → ParentGood layout candidate residue

def ParentsOutcome (layout : symbolic.check.Layout) (candidate : symbolic.SymbolicCandidate)
    (budget : error.Budget)
    (result : core.result.Result error.Budget symbolic.error.SymbolicError) : Prop :=
  match result with
  | .Ok remaining => ParentsPrefix layout candidate layout.delta.val ∧
      remaining.remaining.val + layout.delta.val = budget.remaining.val
  | .Err failure => ∃ residue : Std.Usize, residue.val < layout.delta.val ∧
      ParentsPrefix layout candidate residue.val ∧
      ((failure = .Refused Intuit.workRefusal ∧ budget.remaining.val = residue.val) ∨
        (residue.val ≠ 0 ∧ ParentFailure layout candidate residue failure ∧
          residue.val + 1 ≤ budget.remaining.val))

theorem parents {layout : symbolic.check.Layout} {candidate : symbolic.SymbolicCandidate}
    (prepared : Representation.Prepared layout) (tables : Representation.Tables layout candidate)
    (budget : error.Budget) :
    ∃ result, symbolic.neutral.parents layout candidate budget = ok result ∧
      ParentsOutcome layout candidate budget result := by
  let inv := fun state : error.Budget × Std.Usize =>
    state.2.val ≤ layout.delta.val ∧ ParentsPrefix layout candidate state.2.val ∧
      state.1.remaining.val + state.2.val = budget.remaining.val
  unfold symbolic.neutral.parents symbolic.neutral.parents_loop
  apply spec_imp_exists
  apply loop.spec_decr_nat (inv := inv) (measure := fun state => layout.delta.val - state.2.val)
  · rintro ⟨current, residue⟩ ⟨bound, checked, account⟩
    dsimp at bound account ⊢
    rw [symbolic.neutral.parents_loop.body]
    by_cases active : residue < layout.delta
    · have inside : residue.val < layout.delta.val := by scalar_tac
      simp only [if_pos active]
      obtain ⟨spent, spendRun, spendOutcome⟩ := Intuit.spend current
      rw [spendRun]
      simp only [bind_tc_ok]
      cases spent with
      | Err refusal =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          symbolic.error.SymbolicError.Insts.CoreConvertFromRefusal.from, bind_tc_ok,
          spendOutcome.1, spec_ok, ParentsOutcome]
        exact ⟨residue, inside, checked, Or.inl ⟨trivial, by omega⟩⟩
      | Ok remaining =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, bne_iff_ne]
        obtain ⟨next, nextRun, nextValue⟩ := spec_imp_exists
          (Std.Usize.add_spec (x := residue) (y := 1#usize) (by scalar_tac))
        have nextExact : next.val = residue.val + 1 := by simpa using nextValue
        have advance (valid : residue.val ≠ 0 → ParentGood layout candidate residue.val) :
            inv (remaining, next) ∧
              layout.delta.val - next.val < layout.delta.val - residue.val := by
          dsimp [inv]
          refine ⟨⟨by omega, ?_, by omega⟩, by omega⟩
          intro prior before nonzero
          by_cases old : prior < residue.val
          · exact checked prior old nonzero
          · have same : prior = residue.val := by omega
            subst prior
            exact valid nonzero
        by_cases nonzero : residue ≠ 0#usize
        · simp only [if_pos nonzero]
          obtain ⟨selected, parentRun, parentOutcome⟩ := parent prepared tables residue inside
          rw [parentRun]
          simp only [bind_tc_ok]
          cases selected with
          | Err failure =>
            simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
              core.convert.FromSame.from, bind_tc_ok, spec_ok, ParentsOutcome]
            exact ⟨residue, inside, checked, Or.inr ⟨by scalar_tac, parentOutcome, by omega⟩⟩
          | Ok selectedUnit =>
            cases selectedUnit
            simp only [bind_tc_ok]
            rw [nextRun]
            simp only [bind_tc_ok, spec_ok]
            exact advance (fun _ => parentOutcome)
        · simp only [if_neg nonzero]
          rw [nextRun]
          simp only [bind_tc_ok, spec_ok]
          apply advance
          intro impossible
          exact False.elim (by scalar_tac)
    · have ended : residue.val = layout.delta.val := by scalar_tac
      simp only [if_neg active, spec_ok, ParentsOutcome]
      exact ⟨by simpa only [← ended] using checked, by omega⟩
  · simp [inv, ParentsPrefix]

def edgeTarget (layout : symbolic.check.Layout) (residue demand : Nat) : Nat :=
  (residue + normalized layout demand) % layout.delta.val

def available (layout : symbolic.check.Layout) (values : Slice Std.Usize)
    (residue demand : Nat) : Nat :=
  (value values residue).val + normalized layout demand

def EdgeGood (layout : symbolic.check.Layout) (values : Slice Std.Usize)
    (residue demand : Nat) : Prop :=
  available layout values residue demand ≤ Usize.max ∧
    (value values (edgeTarget layout residue demand)).val ≤ available layout values residue demand

def EdgeFailure (layout : symbolic.check.Layout) (values : Slice Std.Usize)
    (residue demand : Std.Usize) (failure : symbolic.error.SymbolicError) : Prop :=
  (Usize.max < available layout values residue.val demand.val ∧ failure = .Refused .Overflow) ∨
    (available layout values residue.val demand.val ≤ Usize.max ∧
      ∃ target : Std.Usize, target.val = edgeTarget layout residue.val demand.val ∧
        available layout values residue.val demand.val < (value values target.val).val ∧
        failure = .Rejected (.NeutralEdge residue demand target))

def EdgeRowPrefix (layout : symbolic.check.Layout) (values : Slice Std.Usize)
    (residue stop : Nat) : Prop :=
  ∀ demand : Nat, demand < stop → EdgeGood layout values residue demand

def EdgeRowOutcome (layout : symbolic.check.Layout) (values : Slice Std.Usize)
    (residue : Std.Usize) (budget : error.Budget)
    (result : core.result.Result error.Budget symbolic.error.SymbolicError) : Prop :=
  match result with
  | .Ok remaining => EdgeRowPrefix layout values residue.val layout.demands.val.length ∧
      remaining.remaining.val + layout.demands.val.length = budget.remaining.val
  | .Err failure => ∃ demand : Std.Usize, demand.val < layout.demands.val.length ∧
      EdgeRowPrefix layout values residue.val demand.val ∧
      ((failure = .Refused Intuit.workRefusal ∧ budget.remaining.val = demand.val) ∨
        (EdgeFailure layout values residue demand failure ∧ demand.val + 1 ≤ budget.remaining.val))

theorem edge_row {layout : symbolic.check.Layout} (prepared : Representation.Prepared layout)
    (values : Slice Std.Usize) (length : values.val.length = layout.delta.val)
    (residue : Std.Usize) (inside : residue.val < layout.delta.val) (budget : error.Budget) :
    ∃ result, symbolic.neutral.edge_row layout values residue budget = ok result ∧
      EdgeRowOutcome layout values residue budget result := by
  let inv := fun state : error.Budget × Std.Usize =>
    state.2.val ≤ layout.demands.val.length ∧ EdgeRowPrefix layout values residue.val state.2.val ∧
      state.1.remaining.val + state.2.val = budget.remaining.val
  unfold symbolic.neutral.edge_row symbolic.neutral.edge_row_loop
  apply spec_imp_exists
  apply loop.spec_decr_nat (inv := inv)
    (measure := fun state => layout.demands.val.length - state.2.val)
  · rintro ⟨current, demand⟩ ⟨bound, checked, account⟩
    dsimp at bound account ⊢
    rw [symbolic.neutral.edge_row_loop.body]
    by_cases active : demand < Slice.len layout.demands
    · have demandBound : demand.val < layout.demands.val.length := by scalar_tac
      simp only [if_pos active]
      obtain ⟨spent, spendRun, spendOutcome⟩ := Intuit.spend current
      rw [spendRun]
      simp only [bind_tc_ok]
      cases spent with
      | Err refusal =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          symbolic.error.SymbolicError.Insts.CoreConvertFromRefusal.from, bind_tc_ok,
          spendOutcome.1, spec_ok, EdgeRowOutcome]
        exact ⟨demand, demandBound, checked, Or.inl ⟨trivial, by omega⟩⟩
      | Ok remaining =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
        rw [Intuit.slice_index layout.demands demand (0#usize) demandBound]
        simp only [bind_tc_ok]
        obtain ⟨cost, costRun, costValue⟩ := spec_imp_exists
          (Std.Usize.div_spec (layout.demands.val.getD demand.val (0#usize))
            (by have := prepared.modulusPositive; omega : layout.modulus.val ≠ 0))
        have costExact : cost.val = normalized layout demand.val := costValue
        rw [costRun]
        simp only [bind_tc_ok]
        obtain ⟨remainder, remainderRun, remainderValue⟩ := spec_imp_exists
          (Std.Usize.rem_spec cost (by have := prepared.deltaPositive; omega : layout.delta.val ≠ 0))
        rw [remainderRun]
        simp only [bind_tc_ok]
        obtain ⟨target, targetRun, targetValue⟩ := Arithmetic.residue_add residue remainder layout.delta
          prepared.deltaPositive inside
          (by rw [remainderValue]; exact Nat.mod_lt cost.val prepared.deltaPositive)
        have targetExact : target.val = edgeTarget layout residue.val demand.val := by
          rw [targetValue, remainderValue, costExact]
          exact Nat.add_mod_mod _ _ _
        have targetBound : target.val < values.val.length := by
          rw [length, targetExact]
          exact Nat.mod_lt _ prepared.deltaPositive
        rw [targetRun]
        simp only [bind_tc_ok]
        rw [Intuit.slice_index values residue (0#usize) (by omega)]
        simp only [bind_tc_ok]
        obtain ⟨addition, additionRun, additionOutcome⟩ :=
          Arithmetic.add (values.val.getD residue.val (0#usize)) cost
        rw [additionRun]
        simp only [bind_tc_ok]
        cases addition with
        | Err refusal =>
          simp only [Arithmetic.AddOutcome] at additionOutcome
          simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
            symbolic.error.SymbolicError.Insts.CoreConvertFromRefusal.from,
            additionOutcome.1, bind_tc_ok, spec_ok, EdgeRowOutcome]
          refine ⟨demand, demandBound, checked, Or.inr ⟨Or.inl ⟨?_, rfl⟩, by omega⟩⟩
          simpa only [available, value, ← costExact] using additionOutcome.2
        | Ok sum =>
          simp only [Arithmetic.AddOutcome] at additionOutcome
          have sumExact : sum.val = available layout values residue.val demand.val := by
            simpa only [available, value, ← costExact] using additionOutcome
          have sumFits : available layout values residue.val demand.val ≤ Usize.max := by scalar_tac
          simp only [bind_tc_ok]
          rw [Intuit.slice_index values target (0#usize) targetBound]
          simp only [bind_tc_ok]
          by_cases violation : values.val.getD target.val (0#usize) > sum
          · simp only [if_pos violation, spec_ok, EdgeRowOutcome]
            refine ⟨demand, demandBound, checked, Or.inr
              ⟨Or.inr ⟨sumFits, target, targetExact, ?_, rfl⟩, by omega⟩⟩
            change available layout values residue.val demand.val <
              (values.val.getD target.val (0#usize)).val
            scalar_tac
          · simp only [if_neg violation]
            have edgeGood : EdgeGood layout values residue.val demand.val := by
              refine ⟨sumFits, ?_⟩
              change (values.val.getD (edgeTarget layout residue.val demand.val) (0#usize)).val ≤ _
              rw [← targetExact]
              scalar_tac
            obtain ⟨next, nextRun, nextValue⟩ := spec_imp_exists
              (Std.Usize.add_spec (x := demand) (y := 1#usize) (by
                have := Slice.length_ineq layout.demands
                scalar_tac))
            have nextExact : next.val = demand.val + 1 := by simpa using nextValue
            rw [nextRun]
            simp only [bind_tc_ok, spec_ok]
            dsimp [inv]
            refine ⟨⟨by omega, ?_, by omega⟩, by omega⟩
            intro prior before
            by_cases old : prior < demand.val
            · exact checked prior old
            · have same : prior = demand.val := by omega
              simpa only [same] using edgeGood
    · have ended : demand.val = layout.demands.val.length := by scalar_tac
      simp only [if_neg active, spec_ok, EdgeRowOutcome]
      exact ⟨by simpa only [← ended] using checked, by omega⟩
  · simp [inv, EdgeRowPrefix]

def EdgesPrefix (layout : symbolic.check.Layout) (values : Slice Std.Usize) (stop : Nat) : Prop :=
  ∀ residue : Nat, residue < stop →
    EdgeRowPrefix layout values residue layout.demands.val.length

def EdgesOutcome (layout : symbolic.check.Layout) (values : Slice Std.Usize)
    (budget : error.Budget)
    (result : core.result.Result error.Budget symbolic.error.SymbolicError) : Prop :=
  match result with
  | .Ok remaining => EdgesPrefix layout values layout.delta.val ∧
      remaining.remaining.val + layout.delta.val * (1 + layout.demands.val.length) = budget.remaining.val
  | .Err failure => ∃ residue : Std.Usize, residue.val < layout.delta.val ∧
      EdgesPrefix layout values residue.val ∧
      ((failure = .Refused Intuit.workRefusal ∧
          budget.remaining.val = residue.val * (1 + layout.demands.val.length)) ∨
        ∃ inner : error.Budget,
          inner.remaining.val + 1 + residue.val * (1 + layout.demands.val.length) = budget.remaining.val ∧
          EdgeRowOutcome layout values residue inner (.Err failure))

theorem edges {layout : symbolic.check.Layout} (prepared : Representation.Prepared layout)
    (values : Slice Std.Usize) (length : values.val.length = layout.delta.val)
    (budget : error.Budget) :
    ∃ result, symbolic.neutral.edges layout values budget = ok result ∧
      EdgesOutcome layout values budget result := by
  let inv := fun state : error.Budget × Std.Usize =>
    state.2.val ≤ layout.delta.val ∧ EdgesPrefix layout values state.2.val ∧
      state.1.remaining.val + state.2.val * (1 + layout.demands.val.length) = budget.remaining.val
  unfold symbolic.neutral.edges symbolic.neutral.edges_loop
  apply spec_imp_exists
  apply loop.spec_decr_nat (inv := inv) (measure := fun state => layout.delta.val - state.2.val)
  · rintro ⟨current, residue⟩ ⟨bound, checked, account⟩
    dsimp at bound account ⊢
    rw [symbolic.neutral.edges_loop.body]
    by_cases active : residue < layout.delta
    · have inside : residue.val < layout.delta.val := by scalar_tac
      simp only [if_pos active]
      obtain ⟨spent, spendRun, spendOutcome⟩ := Intuit.spend current
      rw [spendRun]
      simp only [bind_tc_ok]
      cases spent with
      | Err refusal =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          symbolic.error.SymbolicError.Insts.CoreConvertFromRefusal.from, bind_tc_ok,
          spendOutcome.1, spec_ok, EdgesOutcome]
        exact ⟨residue, inside, checked, Or.inl ⟨trivial, by omega⟩⟩
      | Ok remaining =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
        obtain ⟨row, rowRun, rowOutcome⟩ := edge_row prepared values length residue inside remaining
        rw [rowRun]
        simp only [bind_tc_ok]
        cases row with
        | Err failure =>
          simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
            core.convert.FromSame.from, bind_tc_ok, spec_ok, EdgesOutcome]
          exact ⟨residue, inside, checked, Or.inr ⟨remaining, by omega, rowOutcome⟩⟩
        | Ok rest =>
          simp only [EdgeRowOutcome] at rowOutcome
          simp only [bind_tc_ok]
          obtain ⟨next, nextRun, nextValue⟩ := spec_imp_exists
            (Std.Usize.add_spec (x := residue) (y := 1#usize) (by scalar_tac))
          have nextExact : next.val = residue.val + 1 := by simpa using nextValue
          have nextCharge : next.val * (1 + layout.demands.val.length) =
              residue.val * (1 + layout.demands.val.length) + (1 + layout.demands.val.length) := by
            rw [nextExact, Nat.add_mul, Nat.one_mul]
          rw [nextRun]
          simp only [bind_tc_ok, spec_ok]
          dsimp [inv]
          refine ⟨⟨by omega, ?_, ?_⟩, by omega⟩
          · intro prior before
            by_cases old : prior < residue.val
            · exact checked prior old
            · have same : prior = residue.val := by omega
              simpa only [same] using rowOutcome.1
          · omega
    · have ended : residue.val = layout.delta.val := by scalar_tac
      simp only [if_neg active, spec_ok, EdgesOutcome]
      exact ⟨by simpa only [← ended] using checked, by simpa only [ended] using account⟩
  · simp [inv, EdgesPrefix]

def work (layout : symbolic.check.Layout) : Nat :=
  layout.delta.val * (3 + layout.demands.val.length)

def Outcome {layout : symbolic.check.Layout} {candidate : symbolic.SymbolicCandidate}
    (prepared : Representation.Prepared layout) (tables : Representation.Tables layout candidate)
    (budget : error.Budget)
    (result : core.result.Result error.Budget symbolic.error.SymbolicError) : Prop :=
  match result with
  | .Ok remaining =>
      (Representation.neutral prepared tables).Valid (Representation.menu prepared)
        (Representation.menu_nonempty prepared) ∧
      remaining.remaining.val + work layout = budget.remaining.val
  | .Err failure =>
      ((value candidate.minima 0).val ≠ 0 ∧
        failure = .Rejected (.ZeroMinimum (value candidate.minima 0))) ∨
      ((value candidate.minima 0).val = 0 ∧ candidate.parents.val.getD 0 none ≠ none ∧
        failure = .Rejected .RootParent) ∨
      ((value candidate.minima 0).val = 0 ∧ candidate.parents.val.getD 0 none = none ∧
        (MinimaOutcome layout.delta candidate.minima budget (.Err failure) ∨
          (MinimaPrefix layout.delta candidate.minima layout.delta.val ∧
            ∃ afterMinima : error.Budget,
              afterMinima.remaining.val + layout.delta.val = budget.remaining.val ∧
              (ParentsOutcome layout candidate afterMinima (.Err failure) ∨
                (ParentsPrefix layout candidate layout.delta.val ∧
                  ∃ afterParents : error.Budget,
                    afterParents.remaining.val + layout.delta.val = afterMinima.remaining.val ∧
                    EdgesOutcome layout candidate.minima afterParents (.Err failure))))))

theorem check {layout : symbolic.check.Layout} {candidate : symbolic.SymbolicCandidate}
    (prepared : Representation.Prepared layout) (tables : Representation.Tables layout candidate)
    (budget : error.Budget) :
    ∃ result, symbolic.neutral.check layout candidate budget = ok result ∧
      Outcome prepared tables budget result := by
  have zeroIndex : (0#usize).val = 0 := by scalar_tac
  rw [symbolic.neutral.check,
    Intuit.slice_index candidate.minima (0#usize) (0#usize)
      (by rw [tables.minimaLength]; exact prepared.deltaPositive)]
  simp only [bind_tc_ok, bne_iff_ne, zeroIndex]
  by_cases badZero : candidate.minima.val.getD 0 (0#usize) ≠ 0#usize
  · simp only [if_pos badZero]
    refine ⟨_, rfl, Or.inl ⟨?_, rfl⟩⟩
    change (candidate.minima.val.getD 0 (0#usize)).val ≠ 0
    scalar_tac
  · simp only [if_neg badZero]
    have zero : (candidate.minima.val.getD 0 (0#usize)).val = 0 := by scalar_tac
    rw [Intuit.slice_index candidate.parents (0#usize) none
      (by rw [tables.parentsLength]; exact prepared.deltaPositive)]
    simp only [bind_tc_ok, zeroIndex]
    cases root : candidate.parents.val.getD 0 none with
    | some selected =>
      simp only [core.option.Option.is_some]
      refine ⟨_, rfl, Or.inr (Or.inl ⟨zero, ?_, rfl⟩)⟩
      rw [root]
      intro impossible
      cases impossible
    | none =>
      simp only [core.option.Option.is_some]
      obtain ⟨minimaResult, minimaRun, minimaOutcome⟩ :=
        minima layout candidate.minima budget prepared.deltaPositive tables.minimaLength
      rw [minimaRun]
      simp only [bind_tc_ok]
      cases minimaResult with
      | Err failure =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          core.convert.FromSame.from, bind_tc_ok]
        exact ⟨_, rfl, Or.inr (Or.inr ⟨zero, root, Or.inl minimaOutcome⟩)⟩
      | Ok afterMinima =>
        simp only [MinimaOutcome] at minimaOutcome
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
        obtain ⟨parentsResult, parentsRun, parentsOutcome⟩ := parents prepared tables afterMinima
        rw [parentsRun]
        simp only [bind_tc_ok]
        cases parentsResult with
        | Err failure =>
          simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
            core.convert.FromSame.from, bind_tc_ok]
          exact ⟨_, rfl, Or.inr (Or.inr ⟨zero, root, Or.inr
            ⟨minimaOutcome.1, afterMinima, minimaOutcome.2, Or.inl parentsOutcome⟩⟩)⟩
        | Ok afterParents =>
          simp only [ParentsOutcome] at parentsOutcome
          simp only [bind_tc_ok]
          obtain ⟨edgesResult, edgesRun, edgesOutcome⟩ :=
            edges prepared candidate.minima tables.minimaLength afterParents
          refine ⟨edgesResult, edgesRun, ?_⟩
          cases edgesResult with
          | Err failure =>
            exact Or.inr (Or.inr ⟨zero, root, Or.inr
              ⟨minimaOutcome.1, afterMinima, minimaOutcome.2, Or.inr
                ⟨parentsOutcome.1, afterParents, parentsOutcome.2, edgesOutcome⟩⟩⟩)
          | Ok remaining =>
            simp only [EdgesOutcome] at edgesOutcome
            refine ⟨Representation.neutral_valid prepared tables zero root minimaOutcome.1 ?_ ?_, ?_⟩
            · intro residue bound nonzero
              simpa only [ParentGood, parentTarget, parentDistance, value, normalized] using
                parentsOutcome.1 residue bound nonzero
            · intro residue demand residueBound demandBound
              exact (edgesOutcome.1 residue residueBound demand demandBound).2
            · have workEq : work layout = layout.delta.val * (1 + layout.demands.val.length) +
                  layout.delta.val + layout.delta.val := by
                unfold work
                simp only [Nat.mul_add, Nat.mul_one]
                omega
              rw [workEq]
              omega

theorem check_success {layout : symbolic.check.Layout} {candidate : symbolic.SymbolicCandidate}
    (prepared : Representation.Prepared layout) (tables : Representation.Tables layout candidate)
    (budget remaining : error.Budget)
    (accepted : symbolic.neutral.check layout candidate budget = ok (.Ok remaining)) :
    (Representation.neutral prepared tables).Valid (Representation.menu prepared)
      (Representation.menu_nonempty prepared) ∧
      remaining.remaining.val + work layout = budget.remaining.val := by
  obtain ⟨result, run, outcome⟩ := check prepared tables budget
  rw [run] at accepted
  cases accepted
  exact outcome

theorem minima_exact {layout : symbolic.check.Layout} {candidate : symbolic.SymbolicCandidate}
    (prepared : Representation.Prepared layout) (tables : Representation.Tables layout candidate)
    (budget remaining : error.Budget)
    (accepted : symbolic.neutral.check layout candidate budget = ok (.Ok remaining)) (h : Nat) :
    (∃ counts : (Representation.menu prepared).Counts,
      Minerva.Intuit.SymbolicForcing.Menu.normSpend (Representation.menu prepared) counts = h) ↔
      (Representation.neutral prepared tables).value
        (Minerva.Intuit.SymbolicForcing.residue (Representation.menu prepared)
          (Representation.menu_nonempty prepared) h) ≤ h :=
  Minerva.Intuit.SymbolicForcing.neutral_minima_exact _ _ _
    (check_success prepared tables budget remaining accepted).1 h

end Minerva.Verification.Intuit.SymbolicForcing.Neutral

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Neutral.minima' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Neutral.minima

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Neutral.parent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Neutral.parent

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Neutral.parents' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Neutral.parents

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Neutral.edge_row' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Neutral.edge_row

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Neutral.edges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Neutral.edges

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Neutral.check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Neutral.check

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Neutral.check_success' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Neutral.check_success

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Neutral.minima_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Neutral.minima_exact

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Neutral.value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Neutral.value

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Neutral.normalized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Neutral.normalized

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Neutral.MinimaPrefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Neutral.MinimaPrefix

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Neutral.MinimaOutcome' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Neutral.MinimaOutcome

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Neutral.parentTarget' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Neutral.parentTarget

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Neutral.parentDistance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Neutral.parentDistance

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Neutral.ParentGood' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Neutral.ParentGood

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Neutral.ParentFailure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Neutral.ParentFailure

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Neutral.ParentOutcome' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Neutral.ParentOutcome

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Neutral.ParentsPrefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Neutral.ParentsPrefix

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Neutral.ParentsOutcome' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Neutral.ParentsOutcome

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Neutral.edgeTarget' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Neutral.edgeTarget

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Neutral.available' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Neutral.available

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Neutral.EdgeGood' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Neutral.EdgeGood

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Neutral.EdgeFailure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Neutral.EdgeFailure

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Neutral.EdgeRowPrefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Neutral.EdgeRowPrefix

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Neutral.EdgeRowOutcome' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Neutral.EdgeRowOutcome

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Neutral.EdgesPrefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Neutral.EdgesPrefix

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Neutral.EdgesOutcome' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Neutral.EdgesOutcome

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Neutral.work' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Neutral.work

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Neutral.Outcome' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Neutral.Outcome
