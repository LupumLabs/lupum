import Minerva.Verification.Intuit.ClassificationTransport.Checks

/-! Full candidate searches charge failed searches and prove exact future lifts. -/

namespace Minerva.Verification.Intuit.ClassificationTransport

open Aeneas Aeneas.Std Result ControlFlow WP intuit

private def candidate (map : transport.ModelMap) (world target : Std.Usize) (future : ℕ) : Prop :=
  Intuit.Frame.access map.source.frame world.val future = true ∧ image map.mapping future = target

private theorem exists_succ (P : ℕ → Prop) (n : ℕ) :
    (∃ j, j < n + 1 ∧ P j) ↔ (∃ j, j < n ∧ P j) ∨ P n := by
  constructor
  · rintro ⟨j, hj, hp⟩
    by_cases before : j < n
    · exact Or.inl ⟨j, before, hp⟩
    · have same : j = n := by omega
      exact Or.inr (same ▸ hp)
  · rintro (⟨j, hj, hp⟩ | hp)
    · exact ⟨j, by omega, hp⟩
    · exact ⟨n, by omega, hp⟩

theorem find_lift (map : transport.ModelMap) (valid : MapValid map) (world target : Std.Usize)
    (worldInside : world.val < map.source.frame.worlds.val) (budget : error.Budget) :
    ∃ result, transport.ModelMap.find_lift map world target budget = ok result ∧
      match result with
      | .Err failure => failure = workFailure ∧ budget.remaining.val < map.source.frame.worlds.val
      | .Ok (found, remaining) =>
        remaining.remaining.val + map.source.frame.worlds.val = budget.remaining.val ∧
          (found = true ↔ Lift map.source map.mapping world.val target.val) := by
  let inv := fun p : error.Budget × Bool × Std.Usize =>
    p.2.2.val ≤ map.source.frame.worlds.val ∧
      p.1.remaining.val + p.2.2.val = budget.remaining.val ∧
      (p.2.1 = true ↔ ∃ future, future < p.2.2.val ∧ candidate map world target future)
  unfold transport.ModelMap.find_lift transport.ModelMap.find_lift_loop
  apply spec_imp_exists
  apply loop.spec_decr_nat (inv := inv) (measure := fun p => map.source.frame.worlds.val - p.2.2.val)
  · rintro ⟨remaining, found, future⟩ ⟨upper, spent, prior⟩
    dsimp at upper spent prior ⊢
    rw [transport.ModelMap.find_lift_loop.body]
    by_cases inside : future.val < map.source.frame.worlds.val
    · have inside' : future < map.source.frame.worlds := inside
      simp only [inside', ite_true]
      obtain ⟨result, ran, paid⟩ := Intuit.spend remaining
      rw [ran]
      simp only [bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]
      cases result with
      | Err failure =>
        simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          transport.TransportError.Insts.CoreConvertFromRefusal.from, bind_tc_ok, spec_ok]
        exact ⟨by simpa [workFailure] using congrArg transport.TransportError.Refused paid.1, by omega⟩
      | Ok rest =>
        rw [Intuit.relates map.source.frame world future valid.source.1.1 worldInside inside]
        simp only [bind_tc_ok]
        obtain ⟨next, advanced, position⟩ := spec_imp_exists
          (Std.Usize.add_spec (x := future) (y := 1#usize) (by scalar_tac))
        have position' : next.val = future.val + 1 := by simpa using position
        have mappingInside : future.val < map.mapping.val.length := by rw [valid.length]; exact inside
        cases edge : Intuit.Frame.access map.source.frame world.val future.val
        · simp only [Intuit.Frame.access] at edge
          simp only [edge, Bool.false_eq_true, ite_false, advanced, bind_tc_ok, spec_ok]
          dsimp only [inv]
          refine ⟨⟨by omega, by omega, ?_⟩, by omega⟩
          rw [position', exists_succ]
          have absent : ¬candidate map world target future.val := by
            rintro ⟨accessible, _⟩
            rw [show Intuit.Frame.access map.source.frame world.val future.val = false from edge] at accessible
            cases accessible
          simpa only [absent, or_false] using prior
        · simp only [Intuit.Frame.access] at edge
          simp only [edge, ite_true]
          rw [Intuit.slice_index map.mapping future 0#usize mappingInside]
          simp only [bind_tc_ok]
          by_cases same : image map.mapping future.val = target
          · simp only [same, ite_true, advanced, bind_tc_ok, spec_ok]
            dsimp only [inv]
            refine ⟨⟨by omega, by omega, ?_⟩, by omega⟩
            rw [position', exists_succ]
            constructor
            · intro _
              exact Or.inr ⟨edge, same⟩
            · intro _
              rfl
          · simp only [same, ite_false, advanced, bind_tc_ok, spec_ok]
            dsimp only [inv]
            refine ⟨⟨by omega, by omega, ?_⟩, by omega⟩
            rw [position', exists_succ]
            have absent : ¬candidate map world target future.val := fun matched => same matched.2
            simpa only [absent, or_false] using prior
    · have outside : ¬future < map.source.frame.worlds := inside
      have finished : future.val = map.source.frame.worlds.val := by omega
      simp only [outside, ite_false, spec_ok]
      refine ⟨by omega, prior.trans ?_⟩
      rw [finished]
      constructor
      · rintro ⟨v, hv, edge, same⟩
        exact ⟨v, hv, edge, congrArg UScalar.val same⟩
      · rintro ⟨v, hv, edge, same⟩
        exact ⟨v, hv, edge, UScalar.eq_of_val_eq same⟩
  · dsimp only [inv]
    simp

private def futureTest (map : transport.ModelMap) (world target : Std.Usize)
    (budget : error.Budget) : Result (core.result.Result error.Budget transport.TransportError) := do
  let result ← transport.ModelMap.find_lift map world target budget
  match result with
  | .Err failure => ok (.Err failure)
  | .Ok (found, remaining) =>
    let sourceImage ← Slice.index_usize map.mapping world
    let edge ← frame.Frame.relates map.target.frame sourceImage target
    if edge then
      if found then ok (.Ok remaining)
      else ok (.Err (.Rejected (.FutureLift world target)))
    else ok (.Ok remaining)

private theorem futureTest_checked (map : transport.ModelMap) (valid : MapValid map)
    (world target : Std.Usize) (worldInside : world.val < map.source.frame.worlds.val)
    (targetInside : target.val < map.target.frame.worlds.val) (budget : error.Budget) :
    ∃ result, futureTest map world target budget = ok result ∧
      Outcome (Future map.source map.target map.mapping world.val target.val)
        budget.remaining.val map.source.frame.worlds.val id result := by
  obtain ⟨result, ran, found⟩ := find_lift map valid world target worldInside budget
  rw [futureTest, ran]
  simp only [bind_tc_ok]
  cases result with
  | Err failure => exact ⟨_, rfl, Or.inl found⟩
  | Ok pair =>
    rcases pair with ⟨seen, remaining⟩
    have mappingInside : world.val < map.mapping.val.length := by rw [valid.length]; exact worldInside
    rw [Intuit.slice_index map.mapping world 0#usize mappingInside]
    simp only [bind_tc_ok]
    rw [Intuit.relates map.target.frame (image map.mapping world.val) target valid.target.1.1
      (valid.ranges world.val worldInside) targetInside]
    simp only [bind_tc_ok]
    cases edge : Intuit.Frame.access map.target.frame (image map.mapping world.val).val target.val
    · simp only [Intuit.Frame.access] at edge
      simp only [edge, Bool.false_eq_true, ite_false]
      refine ⟨_, rfl, remaining, rfl, found.1, ?_⟩
      intro accessible
      rw [show Intuit.Frame.access map.target.frame (image map.mapping world.val).val target.val = false from edge] at accessible
      cases accessible
    · simp only [Intuit.Frame.access] at edge
      simp only [edge, ite_true]
      cases seen with
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        exact ⟨_, rfl, Or.inr ⟨⟨_, rfl⟩, fun lifted =>
          Bool.false_ne_true (found.2.mpr (lifted edge))⟩⟩
      | true =>
        simp only [ite_true]
        exact ⟨_, rfl, remaining, rfl, found.1, fun _ => found.2.mp rfl⟩

theorem futures_checked (map : transport.ModelMap) (valid : MapValid map) (world : Std.Usize)
    (worldInside : world.val < map.source.frame.worlds.val) (budget : error.Budget) :
    ∃ result, transport.ModelMap.check_futures map world budget = ok result ∧
      Outcome (∀ target, target < map.target.frame.worlds.val →
        Future map.source map.target map.mapping world.val target)
        budget.remaining.val (map.target.frame.worlds.val * (map.source.frame.worlds.val + 1)) id result := by
  unfold transport.ModelMap.check_futures transport.ModelMap.check_futures_loop
  exact scan map.target.frame.worlds (map.source.frame.worlds.val + 1)
    (Future map.source map.target map.mapping world.val)
    (fun target => charge (futureTest map world target)) id
    (fun (remaining, target) => transport.ModelMap.check_futures_loop.body
      map.source.frame.worlds map.source.frame.access map.source.atoms map.source.values
      map.target.frame.worlds map.target.frame.access map.target.atoms map.target.values
      map.mapping world remaining target)
    (by
      intro remaining target
      simp only [transport.ModelMap.check_futures_loop.body, charge, futureTest]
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
            simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, bind_assoc]
            congr 1
            funext result
            cases result with
            | Err failure => simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
                core.convert.FromSame.from]
            | Ok pair =>
              rcases pair with ⟨found, rest⟩
              simp only [bind_tc_ok]
              change (show Result (ControlFlow (error.Budget × Std.Usize)
                  (core.result.Result error.Budget transport.TransportError)) from do
                let sourceImage ← Slice.index_usize map.mapping world
                let edge ← frame.Frame.relates map.target.frame sourceImage target
                if edge then
                  if found then do
                    let next ← target + 1#usize
                    ok (cont (rest, next))
                  else ok (done (.Err (.Rejected (.FutureLift world target))))
                else do
                  let next ← target + 1#usize
                  ok (cont (rest, next))) = _
              dsimp only []
              simp only [bind_assoc]
              congr 1
              funext sourceImage
              congr 1
              funext edge
              cases edge <;> cases found <;> simp [bind_tc_ok]
      · rfl)
    (fun target inside remaining => charged _ _ _
      (futureTest_checked map valid world target worldInside inside) remaining) budget

private def sourceTest (map : transport.ModelMap) (world : Std.Usize) :
    error.Budget → Result (core.result.Result error.Budget transport.TransportError) :=
  andThen (transport.ModelMap.check_atoms map world)
    (andThen (transport.ModelMap.check_order map world) (transport.ModelMap.check_futures map world))

private theorem sourceTest_checked (map : transport.ModelMap) (valid : MapValid map)
    (world : Std.Usize) (inside : world.val < map.source.frame.worlds.val) (budget : error.Budget) :
    ∃ result, sourceTest map world budget = ok result ∧
      Outcome ((∀ atom, atom < map.source.atoms.val → Atoms map.source map.target map.mapping world.val atom) ∧
        (∀ future, future < map.source.frame.worlds.val → Order map.source map.target map.mapping world.val future) ∧
        (∀ target, target < map.target.frame.worlds.val → Future map.source map.target map.mapping world.val target))
        budget.remaining.val (map.source.atoms.val +
          (map.source.frame.worlds.val + map.target.frame.worlds.val * (map.source.frame.worlds.val + 1))) id result := by
  exact and_then _ _ _ _ _ _ (atoms_checked map valid world inside)
    (fun remaining _ => and_then _ _ _ _ _ _ (order_checked map valid world inside)
      (fun rest _ => futures_checked map valid world inside rest) remaining) budget

theorem properties_checked (map : transport.ModelMap) (valid : MapValid map) (budget : error.Budget) :
    ∃ result, transport.ModelMap.check map budget = ok result ∧
      Outcome (Properties map.source map.target map.mapping) budget.remaining.val
        (map.source.frame.worlds.val * (map.source.atoms.val +
          (map.source.frame.worlds.val + map.target.frame.worlds.val * (map.source.frame.worlds.val + 1)) + 1)) id result := by
  unfold transport.ModelMap.check transport.ModelMap.check_loop
  exact scan map.source.frame.worlds _ _ (fun world => charge (sourceTest map world)) id
    (fun (remaining, world) => transport.ModelMap.check_loop.body
      map.source.frame.worlds map.source.frame.access map.source.atoms map.source.values
      map.target.frame.worlds map.target.frame.access map.target.atoms map.target.values
      map.mapping remaining world)
    (by
      intro remaining world
      simp only [transport.ModelMap.check_loop.body, charge, sourceTest, andThen]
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
            simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, bind_assoc]
            congr 1
            funext result
            cases result with
            | Err failure => simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
                core.convert.FromSame.from]
            | Ok rest =>
              simp only [bind_tc_ok, bind_assoc]
              congr 1
              funext result
              cases result with
              | Err failure => simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
                  core.convert.FromSame.from]
              | Ok rest =>
                simp only [bind_tc_ok]
                congr 1
                funext result
                cases result <;> simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
                  core.convert.FromSame.from]
      · rfl)
    (fun world inside remaining => charged _ _ _
      (sourceTest_checked map valid world inside) remaining) budget

end Minerva.Verification.Intuit.ClassificationTransport

/-- info: 'Minerva.Verification.Intuit.ClassificationTransport.find_lift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.ClassificationTransport.find_lift
/-- info: 'Minerva.Verification.Intuit.ClassificationTransport.futures_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.ClassificationTransport.futures_checked
/-- info: 'Minerva.Verification.Intuit.ClassificationTransport.properties_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.ClassificationTransport.properties_checked
