import Intuit.Reachability.Initialization
import Intuit.Reachability

/-! Construction binds the returned frame to its rows and exact recorded paths. -/

namespace Intuit.Reachability.Construction

open Aeneas Aeneas.Std Result WP
open intuit
open MinervaOrder.Intuitionistic.Finite.Reachability

structure Capacity (R : rows.Rows) (storage : Slice Bool) (limits : error.Limits) : Prop where
  worlds : R.prefixes.val.length ≤ limits.worlds.val
  slots : R.entries.val.length ≤ limits.cells.val
  matrix : R.prefixes.val.length * R.prefixes.val.length ≤ limits.cells.val
  storage : R.prefixes.val.length * R.prefixes.val.length ≤ storage.val.length

def work (R : rows.Rows) : ℕ := Initialization.work R + Closure.work R.prefixes.val.length

theorem work_eq (R : rows.Rows) :
    work R = R.prefixes.val.length ^ 3 + 2 * R.prefixes.val.length ^ 2 +
      2 * R.prefixes.val.length + R.entries.val.length := by
  simp only [work, Initialization.work, Closure.work]
  ring

def Ready (R : rows.Rows) (storage : Slice Bool) (limits : error.Limits) : Prop :=
  Capacity R storage limits ∧ work R ≤ limits.work.val

structure Built (R : rows.Rows) (valid : Intuit.Rows.Valid R) (storage : Slice Bool)
    (result : reachability.Reachability) : Prop where
  rows : result.rows = R
  worlds : result.frame.worlds = Slice.len R.prefixes
  shape : result.frame.access.val.length = R.prefixes.val.length * R.prefixes.val.length
  storage : result.frame.access.val = storage.val.take (R.prefixes.val.length * R.prefixes.val.length)
  content : Closure.Content result.frame.access R.prefixes.val.length
    (stage (edges (Intuit.Rows.semantic R valid)) R.prefixes.val.length)

def Outcome (R : rows.Rows) (valid : Intuit.Rows.Valid R) (before : Slice Bool)
    (limits : error.Limits)
    (pair : core.result.Result reachability.Reachability error.Refusal × Slice Bool) : Prop :=
  Preserves before pair.2 0 (R.prefixes.val.length * R.prefixes.val.length) ∧
    (¬Capacity R before limits → pair.2 = before) ∧
    match pair.1 with
    | .Err e => ¬Ready R before limits ∧ (Capacity R before limits → e = workRefusal)
    | .Ok result => Ready R before limits ∧ Built R valid pair.2 result

private theorem final_prefix (storage : Slice Bool) (cells : Std.Usize)
    (capacity : cells.val ≤ storage.val.length) :
    ∃ access, core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Bool) storage { «end» := cells } = ok access ∧
      access.val = storage.val.take cells.val ∧ access.val.length = cells.val := by
  rw [Slice.index_SliceIndexRangeToUsizeSliceInst]
  obtain ⟨access, run, contents, size⟩ := spec_imp_exists
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := cells } storage capacity)
  exact ⟨access, run, by simpa only [List.slice_zero_j] using contents, size⟩

theorem construct (R : rows.Rows) (valid : Intuit.Rows.Valid R) (storage : Slice Bool)
    (limits : error.Limits) :
    ∃ pair, reachability.Rows.reachability R storage limits = ok pair ∧ Outcome R valid storage limits pair := by
  rw [reachability.Rows.reachability]
  simp only [rows.Rows.worlds, bind_tc_ok, error.bound]
  by_cases hw : Slice.len R.prefixes > limits.worlds
  · simp only [hw, ite_true, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from]
    have refused : ¬Capacity R storage limits := fun h => (by have := h.worlds; scalar_tac)
    exact ⟨_, rfl, preserves_refl _ _ _, fun _ => rfl, fun h => refused h.1,
      fun h => False.elim (refused h)⟩
  · simp only [hw, ite_false, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch,
      rows.Rows.impl.entries]
    by_cases hs : Slice.len R.entries > limits.cells
    · simp only [hs, ite_true, bind_tc_ok,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        core.convert.FromSame.from]
      have refused : ¬Capacity R storage limits := fun h => (by have := h.slots; scalar_tac)
      exact ⟨_, rfl, preserves_refl _ _ _, fun _ => rfl, fun h => refused h.1,
        fun h => False.elim (refused h)⟩
    · simp only [hs, ite_false, bind_tc_ok]
      obtain ⟨result, runProduct, productValue⟩ := product (Slice.len R.prefixes) (Slice.len R.prefixes) limits.cells
      rw [runProduct]
      simp only [bind_tc_ok]
      cases result with
      | Err e =>
        simp only [bind_tc_ok,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          core.convert.FromSame.from]
        have refused : ¬Capacity R storage limits := fun h => (by have := h.matrix; scalar_tac)
        exact ⟨_, rfl, preserves_refl _ _ _, fun _ => rfl, fun h => refused h.1,
          fun h => False.elim (refused h)⟩
      | Ok cells =>
        simp only [bind_tc_ok]
        have square : cells.val = R.prefixes.val.length * R.prefixes.val.length := productValue.1
        by_cases short : Slice.len storage < cells
        · simp only [short, ite_true]
          have refused : ¬Capacity R storage limits := fun h => (by have := h.storage; scalar_tac)
          exact ⟨_, rfl, preserves_refl _ _ _, fun _ => rfl, fun h => refused h.1,
            fun h => False.elim (refused h)⟩
        · simp only [short, ite_false]
          have capacity : Capacity R storage limits :=
            ⟨by scalar_tac, by scalar_tac, by have := productValue.2; scalar_tac, by scalar_tac⟩
          obtain ⟨⟨result, initialized⟩, runInit, kept, initializedContent⟩ :=
            Initialization.run R valid storage cells ⟨limits.work⟩ square (by scalar_tac)
          rw [runInit]
          simp only [bind_tc_ok]
          cases result with
          | Err e =>
            simp only [bind_tc_ok,
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
              core.convert.FromSame.from]
            refine ⟨_, rfl, kept, fun h => False.elim (h capacity), ?_, fun _ => initializedContent.1⟩
            intro ready
            have enough := ready.2
            have shortWork : limits.work.val < Initialization.work R := initializedContent.2
            dsimp only [work] at enough
            omega
          | Ok rest =>
            change ∃ pair, (do
              let (result, updated) ← reachability.close (Slice.len R.prefixes) initialized rest
              let branch ← core.result.Result.Insts.CoreOpsTry.branch result
              match branch with
              | core.ops.control_flow.ControlFlow.Continue _ => do
                let access ← core.slice.index.Slice.index
                  (core.slice.index.SliceIndexRangeToUsizeSlice Bool) updated { «end» := cells }
                ok (core.result.Result.Ok
                  ({ rows := R, frame := { worlds := Slice.len R.prefixes, access } } : reachability.Reachability), updated)
              | core.ops.control_flow.ControlFlow.Break residual => do
                let refused ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  reachability.Reachability (core.convert.FromSame error.Refusal) residual
                ok (refused, updated)) =
                  ok pair ∧ Outcome R valid storage limits pair
            have space : R.prefixes.val.length * R.prefixes.val.length ≤ initialized.val.length := by
              rw [kept.1]; exact capacity.storage
            obtain ⟨⟨result, updated⟩, runClose, keptClose, closedContent⟩ :=
              Closure.close (Slice.len R.prefixes) initialized rest (edges (Intuit.Rows.semantic R valid))
                space initializedContent.2
            erw [runClose]
            simp only [bind_tc_ok]
            have preserves := preserves_trans kept keptClose
            cases result with
            | Err e =>
              simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
                core.convert.FromSame.from]
              refine ⟨_, rfl, preserves, fun h => False.elim (h capacity), ?_, fun _ => closedContent.1⟩
              intro ready
              have enough := ready.2
              have initialCost : rest.remaining.val + Initialization.work R = limits.work.val := initializedContent.1
              have shortWork : rest.remaining.val < Closure.work R.prefixes.val.length := closedContent.2
              dsimp only [work] at enough
              omega
            | Ok after =>
              simp only [core.result.Result.Insts.CoreOpsTry.branch]
              change ∃ pair, (do
                let access ← core.slice.index.Slice.index
                  (core.slice.index.SliceIndexRangeToUsizeSlice Bool) updated { «end» := cells }
                ok (core.result.Result.Ok
                  ({ rows := R, frame := { worlds := Slice.len R.prefixes, access } } : reachability.Reachability), updated)) =
                  ok pair ∧ Outcome R valid storage limits pair
              obtain ⟨access, runSlice, contents, size⟩ := final_prefix updated cells
                (by rw [preserves.1, square]; exact capacity.storage)
              rw [runSlice]
              simp only [bind_tc_ok]
              refine ⟨_, rfl, preserves, fun h => False.elim (h capacity), ⟨capacity, ?_⟩,
                rfl, rfl, size.trans square, ?_, ?_⟩
              · have initialCost : rest.remaining.val + Initialization.work R = limits.work.val := initializedContent.1
                have closeCost : after.remaining.val + Closure.work R.prefixes.val.length = rest.remaining.val := closedContent.1
                dsimp only [work]
                omega
              · simpa only [square] using contents
              · intro a b
                have bound : a.val * R.prefixes.val.length + b.val < cells.val := by
                  rw [square]
                  have := a.isLt; have := b.isLt
                  nlinarith
                have inside : a.val * R.prefixes.val.length + b.val < updated.val.length := by
                  rw [preserves.1]
                  have := capacity.storage
                  omega
                rw [contents]
                have same : (updated.val.take cells.val).getD (a.val * R.prefixes.val.length + b.val) false =
                    updated.val.getD (a.val * R.prefixes.val.length + b.val) false := by
                  simp [List.getD, bound, inside]
                rw [same]
                exact closedContent.2 a b

theorem accepts_iff (R : rows.Rows) (valid : Intuit.Rows.Valid R) (storage : Slice Bool)
    (limits : error.Limits) :
    (∃ result updated, reachability.Rows.reachability R storage limits = ok (.Ok result, updated)) ↔
      Ready R storage limits := by
  obtain ⟨⟨result, updated⟩, execution, _, _, checked⟩ := construct R valid storage limits
  rw [execution]
  cases result with
  | Err e =>
    constructor
    · rintro ⟨_, _, h⟩; cases h
    · intro ready; exact False.elim (checked.1 ready)
  | Ok result => exact ⟨fun _ => checked.1, fun _ => ⟨result, updated, rfl⟩⟩

theorem built_of_success (R : rows.Rows) (valid : Intuit.Rows.Valid R) (storage : Slice Bool)
    (limits : error.Limits) (result : reachability.Reachability) (updated : Slice Bool)
    (success : reachability.Rows.reachability R storage limits = ok (.Ok result, updated)) :
    Built R valid updated result := by
  obtain ⟨pair, execution, _, _, checked⟩ := construct R valid storage limits
  have same : pair = (.Ok result, updated) := Result.ok.inj (execution.symm.trans success)
  subst pair
  exact checked.2

theorem Built.frame_valid {R : rows.Rows} {valid : Intuit.Rows.Valid R} {storage : Slice Bool}
    {result : reachability.Reachability} (built : Built R valid storage result) :
    Intuit.Frame.Valid result.frame := by
  rcases result with ⟨recorded, ⟨worlds, access⟩⟩
  have sameWorlds := built.worlds
  change worlds = Slice.len R.prefixes at sameWorlds
  subst worlds
  let finite := frame (Intuit.Rows.semantic R valid)
  have content (a b : Fin R.prefixes.val.length) :
      Intuit.Frame.access ⟨Slice.len R.prefixes, access⟩ a.val b.val = finite.access a b :=
    built.content a b
  refine ⟨built.shape, ?_⟩
  intro source hs
  refine ⟨(content ⟨source, hs⟩ ⟨source, hs⟩).trans (finite.refl _), ?_⟩
  intro via hv target ht first second
  change Intuit.Frame.access ⟨Slice.len R.prefixes, access⟩ source target = true
  rw [content ⟨source, hs⟩ ⟨target, ht⟩]
  exact finite.trans ((content ⟨source, hs⟩ ⟨via, hv⟩).symm.trans first)
    ((content ⟨via, hv⟩ ⟨target, ht⟩).symm.trans second)

def Built.presentation {R : rows.Rows} {valid : Intuit.Rows.Valid R} {storage : Slice Bool}
    {result : reachability.Reachability} (built : Built R valid storage result) :
    MinervaOrder.Intuitionistic.Finite.Presentation (Intuit.Frame.semantic result.frame built.frame_valid) := by
  rcases result with ⟨recorded, ⟨worlds, access⟩⟩
  have sameWorlds := built.worlds
  change worlds = Slice.len R.prefixes at sameWorlds
  subst worlds
  refine ⟨Intuit.Rows.semantic R valid, ?_⟩
  intro a b
  change access.val.getD (a.val * R.prefixes.val.length + b.val) false = true ↔ _
  rw [built.content a b]
  exact access_iff_reach (Intuit.Rows.semantic R valid) a b

theorem Built.cone_iff {R : rows.Rows} {valid : Intuit.Rows.Valid R} {storage : Slice Bool}
    {result : reachability.Reachability} (built : Built R valid storage result)
    (world : Fin result.frame.worlds.val) :
    built.presentation.closedCone world = true ↔ Closed result world.val := by
  rcases result with ⟨recorded, ⟨worlds, access⟩⟩
  have sameRows := built.rows
  change recorded = R at sameRows
  subst recorded
  have sameWorlds := built.worlds
  change worlds = Slice.len R.prefixes at sameWorlds
  subst worlds
  simp only [Built.presentation, MinervaOrder.Intuitionistic.Finite.Presentation.closedCone,
    List.all_eq_true, List.mem_finRange, forall_const]
  constructor
  · intro closed future hf accessible
    have checked := closed ⟨future, hf⟩
    change Intuit.Frame.access ⟨Slice.len R.prefixes, access⟩ world.val future = true at accessible
    change (!Intuit.Frame.access ⟨Slice.len R.prefixes, access⟩ world.val future ||
      (Intuit.Rows.header R future).exhausted) = true at checked
    simpa only [accessible, Bool.not_true, Bool.false_or] using checked
  · intro closed future
    have checked := closed future.val future.isLt
    change (!Intuit.Frame.access ⟨Slice.len R.prefixes, access⟩ world.val future.val ||
      (Intuit.Rows.header R future.val).exhausted) = true
    cases accessible : Intuit.Frame.access ⟨Slice.len R.prefixes, access⟩ world.val future.val
    · simp
    · simpa using checked accessible

theorem Built.closed_cone_some_iff {R : rows.Rows} {valid : Intuit.Rows.Valid R} {storage : Slice Bool}
    {result : reachability.Reachability} (built : Built R valid storage result)
    (world : Std.Usize) (limits : error.Limits) (cone : reachability.ClosedCone) :
    reachability.Reachability.closed_cone result world limits = ok (.Ok (some cone)) ↔
      Intuit.Reachability.Ready result world limits ∧ cone.reachability = result ∧ cone.world = world ∧
        ∃ hw : world.val < result.frame.worlds.val, built.presentation.closedCone ⟨world.val, hw⟩ = true := by
  have shape : Shape result := by
    rw [Shape, built.rows, built.worlds]
    exact ⟨rfl, built.shape⟩
  rw [Intuit.Reachability.closed_cone_some_iff result shape world limits cone]
  constructor
  · rintro ⟨ready, same, selected, closed⟩
    exact ⟨ready, same, selected, ready.1, (built.cone_iff ⟨world.val, ready.1⟩).mpr closed⟩
  · rintro ⟨ready, same, selected, hw, closed⟩
    exact ⟨ready, same, selected, (built.cone_iff ⟨world.val, hw⟩).mp closed⟩

end Intuit.Reachability.Construction

/-- info: 'Intuit.Reachability.Construction.work_eq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Intuit.Reachability.Construction.work_eq

/-- info: 'Intuit.Reachability.Construction.construct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Reachability.Construction.construct

/-- info: 'Intuit.Reachability.Construction.accepts_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Reachability.Construction.accepts_iff

/-- info: 'Intuit.Reachability.Construction.built_of_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Reachability.Construction.built_of_success

/-- info: 'Intuit.Reachability.Construction.Built.frame_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Reachability.Construction.Built.frame_valid

/-- info: 'Intuit.Reachability.Construction.Built.cone_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Reachability.Construction.Built.cone_iff

/-- info: 'Intuit.Reachability.Construction.Built.closed_cone_some_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Reachability.Construction.Built.closed_cone_some_iff
