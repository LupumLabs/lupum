import Minerva.Verification.Intuit.ClassificationTransport.Model
import Minerva.Verification.Intuit.ClassificationTransport.Scans

/-! Actual charged range, atom and order scans over admitted immutable models. -/

namespace Minerva.Verification.Intuit.ClassificationTransport

open Aeneas Aeneas.Std Result ControlFlow WP intuit

structure MapValid (map : transport.ModelMap) : Prop where
  source : Intuit.Model.Valid map.source
  target : Intuit.Model.Valid map.target
  vocabulary : map.source.atoms = map.target.atoms
  length : map.mapping.val.length = map.source.frame.worlds.val
  ranges : Ranges map.source map.target map.mapping

private def rangeTest (map : transport.ModelMap) (world : Std.Usize)
    (budget : error.Budget) : Result (core.result.Result error.Budget transport.TransportError) := do
  let target ← Slice.index_usize map.mapping world
  if target ≥ map.target.frame.worlds then
    ok (.Err (.Rejected (.Target world target)))
  else ok (.Ok budget)

private theorem rangeTest_checked (map : transport.ModelMap) (world : Std.Usize)
    (inside : world.val < map.mapping.val.length) (budget : error.Budget) :
    ∃ result, rangeTest map world budget = ok result ∧
      Outcome ((image map.mapping world.val).val < map.target.frame.worlds.val)
        budget.remaining.val 0 id result := by
  rw [rangeTest, Intuit.slice_index map.mapping world 0#usize inside]
  simp only [bind_tc_ok]
  by_cases bad : image map.mapping world.val ≥ map.target.frame.worlds
  · simp only [bad, ite_true]
    exact ⟨_, rfl, Or.inr ⟨⟨_, rfl⟩, by scalar_tac⟩⟩
  · simp only [bad, ite_false]
    exact ⟨_, rfl, budget, rfl, by simp, by scalar_tac⟩

theorem ranges_checked (map : transport.ModelMap)
    (length : map.mapping.val.length = map.source.frame.worlds.val) (budget : error.Budget) :
    ∃ result, transport.ModelMap.check_ranges map budget = ok result ∧
      Outcome (Ranges map.source map.target map.mapping) budget.remaining.val
        map.source.frame.worlds.val id result := by
  unfold transport.ModelMap.check_ranges transport.ModelMap.check_ranges_loop
  have checked := scan (Slice.len map.mapping) 1
    (fun world => (image map.mapping world).val < map.target.frame.worlds.val)
    (fun world => charge (rangeTest map world)) id
    (fun (remaining, world) => transport.ModelMap.check_ranges_loop.body
      map.target.frame.worlds map.mapping remaining world)
    (by
      intro remaining world
      simp only [transport.ModelMap.check_ranges_loop.body, charge, rangeTest]
      split
      · cases spent : error.Budget.spend remaining with
        | fail failure => simp
        | div => simp
        | ok result =>
          cases result with
          | Err failure => simp [core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
              transport.TransportError.Insts.CoreConvertFromRefusal.from]
          | Ok rest =>
            simp [core.result.Result.Insts.CoreOpsTry.branch, bind_assoc]
            intro target _
            split <;> simp [bind_tc_ok]
      · rfl)
    (fun world inside remaining => charged _ _ _ (rangeTest_checked map world inside) remaining)
    budget
  simpa only [Ranges, Slice.len_val, length, Nat.mul_one] using checked

private def atomTest (map : transport.ModelMap) (world atom : Std.Usize)
    (budget : error.Budget) : Result (core.result.Result error.Budget transport.TransportError) := do
  let before ← model.Model.value map.source world atom
  let target ← Slice.index_usize map.mapping world
  let after ← model.Model.value map.target target atom
  if before != after then ok (.Err (.Rejected (.AtomAgreement world atom)))
  else ok (.Ok budget)

private theorem atomTest_checked (map : transport.ModelMap) (valid : MapValid map)
    (world atom : Std.Usize) (worldInside : world.val < map.source.frame.worlds.val)
    (atomInside : atom.val < map.source.atoms.val) (budget : error.Budget) :
    ∃ result, atomTest map world atom budget = ok result ∧
      Outcome (Atoms map.source map.target map.mapping world.val atom.val)
        budget.remaining.val 0 id result := by
  have inMapping : world.val < map.mapping.val.length := by rw [valid.length]; exact worldInside
  have targetAtom : atom.val < map.target.atoms.val := by rw [← valid.vocabulary]; exact atomInside
  rw [atomTest, Intuit.atom_value map.source world atom valid.source.2.1 worldInside atomInside]
  simp only [bind_tc_ok]
  rw [Intuit.slice_index map.mapping world 0#usize inMapping]
  simp only [bind_tc_ok]
  rw [Intuit.atom_value map.target (image map.mapping world.val) atom valid.target.2.1
    (valid.ranges world.val worldInside) targetAtom]
  simp only [bind_tc_ok]
  by_cases agree : Atoms map.source map.target map.mapping world.val atom.val
  · have same : Intuit.Model.value map.source world.val atom.val =
        Intuit.Model.value map.target (image map.mapping world.val).val atom.val := agree
    simp only [same, bne_self_eq_false, Bool.false_eq_true, ite_false]
    exact ⟨_, rfl, budget, rfl, by simp, agree⟩
  · have different : (Intuit.Model.value map.source world.val atom.val !=
        Intuit.Model.value map.target (image map.mapping world.val).val atom.val) = true := by
      rw [bne_iff_ne]
      exact agree
    simp only [different, ite_true]
    exact ⟨_, rfl, Or.inr ⟨⟨_, rfl⟩, agree⟩⟩

theorem atoms_checked (map : transport.ModelMap) (valid : MapValid map) (world : Std.Usize)
    (worldInside : world.val < map.source.frame.worlds.val) (budget : error.Budget) :
    ∃ result, transport.ModelMap.check_atoms map world budget = ok result ∧
      Outcome (∀ atom, atom < map.source.atoms.val →
        Atoms map.source map.target map.mapping world.val atom)
        budget.remaining.val map.source.atoms.val id result := by
  unfold transport.ModelMap.check_atoms transport.ModelMap.check_atoms_loop
  simpa only [Nat.mul_one] using scan map.source.atoms 1
    (Atoms map.source map.target map.mapping world.val)
    (fun atom => charge (atomTest map world atom)) id
    (fun (remaining, atom) => transport.ModelMap.check_atoms_loop.body
      map.source.frame.worlds map.source.frame.access map.source.atoms map.source.values
      map.target.frame.worlds map.target.frame.access map.target.atoms map.target.values
      map.mapping world remaining atom)
    (by
      intro remaining atom
      simp only [transport.ModelMap.check_atoms_loop.body, charge, atomTest]
      split
      · cases spent : error.Budget.spend remaining with
        | fail failure => simp
        | div => simp
        | ok result =>
          cases result <;> simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
            transport.TransportError.Insts.CoreConvertFromRefusal.from, bind_assoc]
      · rfl)
    (fun atom inside remaining => charged _ _ _
      (atomTest_checked map valid world atom worldInside inside) remaining) budget

private def orderTest (map : transport.ModelMap) (world future : Std.Usize)
    (budget : error.Budget) : Result (core.result.Result error.Budget transport.TransportError) := do
  let edge ← frame.Frame.relates map.source.frame world future
  if edge then
    let sourceImage ← Slice.index_usize map.mapping world
    let futureImage ← Slice.index_usize map.mapping future
    let targetEdge ← frame.Frame.relates map.target.frame sourceImage futureImage
    if targetEdge then ok (.Ok budget)
    else ok (.Err (.Rejected (.Monotonicity world future)))
  else ok (.Ok budget)

private theorem orderTest_checked (map : transport.ModelMap) (valid : MapValid map)
    (world future : Std.Usize) (worldInside : world.val < map.source.frame.worlds.val)
    (futureInside : future.val < map.source.frame.worlds.val) (budget : error.Budget) :
    ∃ result, orderTest map world future budget = ok result ∧
      Outcome (Order map.source map.target map.mapping world.val future.val)
        budget.remaining.val 0 id result := by
  have inMapping : world.val < map.mapping.val.length := by rw [valid.length]; exact worldInside
  have futureMapping : future.val < map.mapping.val.length := by rw [valid.length]; exact futureInside
  rw [orderTest, Intuit.relates map.source.frame world future valid.source.1.1 worldInside futureInside]
  simp only [bind_tc_ok]
  cases sourceEdge : Intuit.Frame.access map.source.frame world.val future.val
  · simp only [Intuit.Frame.access] at sourceEdge
    simp only [sourceEdge, Bool.false_eq_true, ite_false]
    refine ⟨_, rfl, budget, rfl, by simp, ?_⟩
    intro edge
    change Intuit.Frame.access map.source.frame world.val future.val = true at edge
    rw [show Intuit.Frame.access map.source.frame world.val future.val = false from sourceEdge] at edge
    cases edge
  · simp only [Intuit.Frame.access] at sourceEdge
    simp only [sourceEdge, ite_true]
    rw [Intuit.slice_index map.mapping world 0#usize inMapping]
    simp only [bind_tc_ok]
    rw [Intuit.slice_index map.mapping future 0#usize futureMapping]
    simp only [bind_tc_ok]
    rw [Intuit.relates map.target.frame (image map.mapping world.val) (image map.mapping future.val)
      valid.target.1.1 (valid.ranges world.val worldInside) (valid.ranges future.val futureInside)]
    simp only [bind_tc_ok]
    cases targetEdge : Intuit.Frame.access map.target.frame
        (image map.mapping world.val).val (image map.mapping future.val).val
    · simp only [Intuit.Frame.access] at targetEdge
      simp only [targetEdge, Bool.false_eq_true, ite_false]
      refine ⟨_, rfl, Or.inr ⟨⟨_, rfl⟩, ?_⟩⟩
      intro preserves
      have impossible := preserves sourceEdge
      rw [show Intuit.Frame.access map.target.frame (image map.mapping world.val).val
        (image map.mapping future.val).val = false from targetEdge] at impossible
      cases impossible
    · simp only [Intuit.Frame.access] at targetEdge
      simp only [targetEdge, ite_true]
      exact ⟨_, rfl, budget, rfl, by simp, fun _ => targetEdge⟩

theorem order_checked (map : transport.ModelMap) (valid : MapValid map) (world : Std.Usize)
    (worldInside : world.val < map.source.frame.worlds.val) (budget : error.Budget) :
    ∃ result, transport.ModelMap.check_order map world budget = ok result ∧
      Outcome (∀ future, future < map.source.frame.worlds.val →
        Order map.source map.target map.mapping world.val future)
        budget.remaining.val map.source.frame.worlds.val id result := by
  unfold transport.ModelMap.check_order transport.ModelMap.check_order_loop
  simpa only [Nat.mul_one] using scan map.source.frame.worlds 1
    (Order map.source map.target map.mapping world.val)
    (fun future => charge (orderTest map world future)) id
    (fun (remaining, future) => transport.ModelMap.check_order_loop.body
      map.source.frame.worlds map.source.frame.access map.target.frame.worlds map.target.frame.access
      map.mapping world remaining future)
    (by
      intro remaining future
      simp only [transport.ModelMap.check_order_loop.body, charge, orderTest]
      split
      · cases spent : error.Budget.spend remaining with
        | fail failure => simp
        | div => simp
        | ok result =>
          cases result <;> simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
            transport.TransportError.Insts.CoreConvertFromRefusal.from, bind_assoc]
      · rfl)
    (fun future inside remaining => charged _ _ _
      (orderTest_checked map valid world future worldInside inside) remaining) budget

end Minerva.Verification.Intuit.ClassificationTransport

/-- info: 'Minerva.Verification.Intuit.ClassificationTransport.MapValid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.ClassificationTransport.MapValid
/-- info: 'Minerva.Verification.Intuit.ClassificationTransport.ranges_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.ClassificationTransport.ranges_checked
/-- info: 'Minerva.Verification.Intuit.ClassificationTransport.atoms_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.ClassificationTransport.atoms_checked
/-- info: 'Minerva.Verification.Intuit.ClassificationTransport.order_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.ClassificationTransport.order_checked
