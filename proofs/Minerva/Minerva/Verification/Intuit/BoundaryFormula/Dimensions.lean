import Minerva.Verification.Intuit.BoundaryFormula.Representation

/-! The checked dimension chain retains every intermediate overflow obligation. -/

namespace Minerva.Verification.Intuit.BoundaryFormula.Dimensions

open Aeneas Aeneas.Std Result intuit

theorem add (left right : Std.Usize) :
    ∃ result, dense.boundary.add left right = ok result ∧
      match result with
      | .Err refusal => refusal = .Overflow ∧ Usize.max < left.val + right.val
      | .Ok total => total.val = left.val + right.val := by
  rw [dense.boundary.add]
  have checked := Std.Usize.checked_add_bv_spec left right
  cases run : Usize.checked_add left right with
  | none =>
    simp only [run] at checked
    exact ⟨_, rfl, rfl, by scalar_tac⟩
  | some total =>
    simp only [run] at checked
    exact ⟨_, rfl, checked.2.1⟩

theorem mul (left right : Std.Usize) :
    ∃ result, dense.boundary.mul left right = ok result ∧
      match result with
      | .Err refusal => refusal = .Overflow ∧ Usize.max < left.val * right.val
      | .Ok total => total.val = left.val * right.val := by
  rw [dense.boundary.mul]
  have checked := Std.Usize.checked_mul_bv_spec left right
  cases run : Usize.checked_mul left right with
  | none =>
    simp only [run] at checked
    exact ⟨_, rfl, rfl, by scalar_tac⟩
  | some total =>
    simp only [run] at checked
    exact ⟨_, rfl, checked.2.1⟩

def plan (worlds nodes implications records : Nat) : List Nat :=
  let chain := worlds * 4 + 1
  let recon := nodes * worlds * chain
  let nonlocal := implications * worlds * 4
  let edge := worlds * worlds * implications * 3
  let memberSlot := implications * 2 + 2
  let member := worlds * records * memberSlot
  [worlds * 4, chain, nodes * worlds, recon, implications * worlds, nonlocal,
    worlds * worlds, worlds * worlds * implications, edge, implications * 2,
    memberSlot, worlds * records, member, 2 + recon, 2 + recon + nonlocal,
    2 + recon + nonlocal + edge, 2 + recon + nonlocal + edge + member]

def Fits (worlds nodes implications records : Nat) : Prop :=
  ∀ value ∈ plan worlds nodes implications records, value ≤ Usize.max

structure Meaning (worlds atoms nodes implications slots records : Std.Usize)
    (dims : dense.boundary.Dims) : Prop where
  worldsEq : dims.worlds = worlds
  atomsEq : dims.atoms = atoms
  nodesEq : dims.nodes = nodes
  implicationsEq : dims.implications = implications
  slotsEq : dims.slots = slots
  recordsEq : dims.records = records
  chainEq : dims.chain.val = worlds.val * 4 + 1
  nonlocalEq : dims.nonlocal_base.val = 2 + nodes.val * worlds.val * (worlds.val * 4 + 1)
  edgeEq : dims.edge_base.val = 2 + nodes.val * worlds.val * (worlds.val * 4 + 1) +
    implications.val * worlds.val * 4
  memberEq : dims.member_base.val = 2 + nodes.val * worlds.val * (worlds.val * 4 + 1) +
    implications.val * worlds.val * 4 + worlds.val * worlds.val * implications.val * 3
  memberSlotEq : dims.member_slot.val = implications.val * 2 + 2
  finalEq : dims.final_base.val = 2 + nodes.val * worlds.val * (worlds.val * 4 + 1) +
    implications.val * worlds.val * 4 + worlds.val * worlds.val * implications.val * 3 +
    worlds.val * records.val * (implications.val * 2 + 2)

set_option maxHeartbeats 1200000 in
set_option linter.unusedSimpArgs false in
theorem dimensions (worlds atoms nodes implications slots records : Std.Usize) :
    ∃ result, dense.boundary.dimensions worlds atoms nodes implications slots records = ok result ∧
      match result with
      | .Err refusal => refusal = .Overflow ∧ ¬Fits worlds.val nodes.val implications.val records.val
      | .Ok dims => Meaning worlds atoms nodes implications slots records dims ∧
          Fits worlds.val nodes.val implications.val records.val := by
  rw [dense.boundary.dimensions]
  obtain ⟨r0, run0, outcome0⟩ := mul worlds 4#usize
  rw [run0]
  simp only [bind_tc_ok]
  cases r0 with
  | Err refusal =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from, bind_tc_ok]
    refine ⟨_, rfl, outcome0.1, ?_⟩
    intro fits
    have bound := fits (worlds.val * 4) (by simp [plan])
    have overflow : Usize.max < worlds.val * 4 := by
      simpa [] using outcome0.2
    omega
  | Ok v0 =>
    have value0 : v0.val = worlds.val * 4 := by
      simpa [] using outcome0
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    obtain ⟨r1, run1, outcome1⟩ := add v0 1#usize
    rw [run1]
    simp only [bind_tc_ok]
    cases r1 with
    | Err refusal =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        core.convert.FromSame.from, bind_tc_ok]
      refine ⟨_, rfl, outcome1.1, ?_⟩
      intro fits
      have bound := fits (worlds.val * 4 + 1) (by simp [plan])
      have overflow : Usize.max < worlds.val * 4 + 1 := by
        simpa [value0] using outcome1.2
      omega
    | Ok v1 =>
      have value1 : v1.val = worlds.val * 4 + 1 := by
        simpa [value0] using outcome1
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
      obtain ⟨r2, run2, outcome2⟩ := mul nodes worlds
      rw [run2]
      simp only [bind_tc_ok]
      cases r2 with
      | Err refusal =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          core.convert.FromSame.from, bind_tc_ok]
        refine ⟨_, rfl, outcome2.1, ?_⟩
        intro fits
        have bound := fits (nodes.val * worlds.val) (by simp [plan])
        have overflow : Usize.max < nodes.val * worlds.val := by
          simpa [value0, value1] using outcome2.2
        omega
      | Ok v2 =>
        have value2 : v2.val = nodes.val * worlds.val := by
          simpa [value0, value1] using outcome2
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
        obtain ⟨r3, run3, outcome3⟩ := mul v2 v1
        rw [run3]
        simp only [bind_tc_ok]
        cases r3 with
        | Err refusal =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
            core.convert.FromSame.from, bind_tc_ok]
          refine ⟨_, rfl, outcome3.1, ?_⟩
          intro fits
          have bound := fits (nodes.val * worlds.val * (worlds.val * 4 + 1)) (by simp [plan])
          have overflow : Usize.max < nodes.val * worlds.val * (worlds.val * 4 + 1) := by
            simpa [value0, value1, value2] using outcome3.2
          omega
        | Ok v3 =>
          have value3 : v3.val = nodes.val * worlds.val * (worlds.val * 4 + 1) := by
            simpa [value0, value1, value2] using outcome3
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
          obtain ⟨r4, run4, outcome4⟩ := mul implications worlds
          rw [run4]
          simp only [bind_tc_ok]
          cases r4 with
          | Err refusal =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
              core.convert.FromSame.from, bind_tc_ok]
            refine ⟨_, rfl, outcome4.1, ?_⟩
            intro fits
            have bound := fits (implications.val * worlds.val) (by simp [plan])
            have overflow : Usize.max < implications.val * worlds.val := by
              simpa [value0, value1, value2, value3] using outcome4.2
            omega
          | Ok v4 =>
            have value4 : v4.val = implications.val * worlds.val := by
              simpa [value0, value1, value2, value3] using outcome4
            simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
            obtain ⟨r5, run5, outcome5⟩ := mul v4 4#usize
            rw [run5]
            simp only [bind_tc_ok]
            cases r5 with
            | Err refusal =>
              simp only [core.result.Result.Insts.CoreOpsTry.branch,
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
                core.convert.FromSame.from, bind_tc_ok]
              refine ⟨_, rfl, outcome5.1, ?_⟩
              intro fits
              have bound := fits (implications.val * worlds.val * 4) (by simp [plan])
              have overflow : Usize.max < implications.val * worlds.val * 4 := by
                simpa [value0, value1, value2, value3, value4] using outcome5.2
              omega
            | Ok v5 =>
              have value5 : v5.val = implications.val * worlds.val * 4 := by
                simpa [value0, value1, value2, value3, value4] using outcome5
              simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
              obtain ⟨r6, run6, outcome6⟩ := mul worlds worlds
              rw [run6]
              simp only [bind_tc_ok]
              cases r6 with
              | Err refusal =>
                simp only [core.result.Result.Insts.CoreOpsTry.branch,
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
                  core.convert.FromSame.from, bind_tc_ok]
                refine ⟨_, rfl, outcome6.1, ?_⟩
                intro fits
                have bound := fits (worlds.val * worlds.val) (by simp [plan])
                have overflow : Usize.max < worlds.val * worlds.val := by
                  simpa [value0, value1, value2, value3, value4, value5] using outcome6.2
                omega
              | Ok v6 =>
                have value6 : v6.val = worlds.val * worlds.val := by
                  simpa [value0, value1, value2, value3, value4, value5] using outcome6
                simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
                obtain ⟨r7, run7, outcome7⟩ := mul v6 implications
                rw [run7]
                simp only [bind_tc_ok]
                cases r7 with
                | Err refusal =>
                  simp only [core.result.Result.Insts.CoreOpsTry.branch,
                    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
                    core.convert.FromSame.from, bind_tc_ok]
                  refine ⟨_, rfl, outcome7.1, ?_⟩
                  intro fits
                  have bound := fits (worlds.val * worlds.val * implications.val) (by simp [plan])
                  have overflow : Usize.max < worlds.val * worlds.val * implications.val := by
                    simpa [value0, value1, value2, value3, value4, value5, value6] using outcome7.2
                  omega
                | Ok v7 =>
                  have value7 : v7.val = worlds.val * worlds.val * implications.val := by
                    simpa [value0, value1, value2, value3, value4, value5, value6] using outcome7
                  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
                  obtain ⟨r8, run8, outcome8⟩ := mul v7 3#usize
                  rw [run8]
                  simp only [bind_tc_ok]
                  cases r8 with
                  | Err refusal =>
                    simp only [core.result.Result.Insts.CoreOpsTry.branch,
                      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
                      core.convert.FromSame.from, bind_tc_ok]
                    refine ⟨_, rfl, outcome8.1, ?_⟩
                    intro fits
                    have bound := fits (worlds.val * worlds.val * implications.val * 3) (by simp [plan])
                    have overflow : Usize.max < worlds.val * worlds.val * implications.val * 3 := by
                      simpa [value0, value1, value2, value3, value4, value5, value6, value7] using outcome8.2
                    omega
                  | Ok v8 =>
                    have value8 : v8.val = worlds.val * worlds.val * implications.val * 3 := by
                      simpa [value0, value1, value2, value3, value4, value5, value6, value7] using outcome8
                    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
                    obtain ⟨r9, run9, outcome9⟩ := mul implications 2#usize
                    rw [run9]
                    simp only [bind_tc_ok]
                    cases r9 with
                    | Err refusal =>
                      simp only [core.result.Result.Insts.CoreOpsTry.branch,
                        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
                        core.convert.FromSame.from, bind_tc_ok]
                      refine ⟨_, rfl, outcome9.1, ?_⟩
                      intro fits
                      have bound := fits (implications.val * 2) (by simp [plan])
                      have overflow : Usize.max < implications.val * 2 := by
                        simpa [value0, value1, value2, value3, value4, value5, value6, value7, value8] using outcome9.2
                      omega
                    | Ok v9 =>
                      have value9 : v9.val = implications.val * 2 := by
                        simpa [value0, value1, value2, value3, value4, value5, value6, value7, value8] using outcome9
                      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
                      obtain ⟨r10, run10, outcome10⟩ := add v9 2#usize
                      rw [run10]
                      simp only [bind_tc_ok]
                      cases r10 with
                      | Err refusal =>
                        simp only [core.result.Result.Insts.CoreOpsTry.branch,
                          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
                          core.convert.FromSame.from, bind_tc_ok]
                        refine ⟨_, rfl, outcome10.1, ?_⟩
                        intro fits
                        have bound := fits (implications.val * 2 + 2) (by simp [plan])
                        have overflow : Usize.max < implications.val * 2 + 2 := by
                          simpa [value0, value1, value2, value3, value4, value5, value6, value7, value8, value9] using outcome10.2
                        omega
                      | Ok v10 =>
                        have value10 : v10.val = implications.val * 2 + 2 := by
                          simpa [value0, value1, value2, value3, value4, value5, value6, value7, value8, value9] using outcome10
                        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
                        obtain ⟨r11, run11, outcome11⟩ := mul worlds records
                        rw [run11]
                        simp only [bind_tc_ok]
                        cases r11 with
                        | Err refusal =>
                          simp only [core.result.Result.Insts.CoreOpsTry.branch,
                            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
                            core.convert.FromSame.from, bind_tc_ok]
                          refine ⟨_, rfl, outcome11.1, ?_⟩
                          intro fits
                          have bound := fits (worlds.val * records.val) (by simp [plan])
                          have overflow : Usize.max < worlds.val * records.val := by
                            simpa [value0, value1, value2, value3, value4, value5, value6, value7, value8, value9, value10] using outcome11.2
                          omega
                        | Ok v11 =>
                          have value11 : v11.val = worlds.val * records.val := by
                            simpa [value0, value1, value2, value3, value4, value5, value6, value7, value8, value9, value10] using outcome11
                          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
                          obtain ⟨r12, run12, outcome12⟩ := mul v11 v10
                          rw [run12]
                          simp only [bind_tc_ok]
                          cases r12 with
                          | Err refusal =>
                            simp only [core.result.Result.Insts.CoreOpsTry.branch,
                              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
                              core.convert.FromSame.from, bind_tc_ok]
                            refine ⟨_, rfl, outcome12.1, ?_⟩
                            intro fits
                            have bound := fits (worlds.val * records.val * (implications.val * 2 + 2)) (by simp [plan])
                            have overflow : Usize.max < worlds.val * records.val * (implications.val * 2 + 2) := by
                              simpa [value0, value1, value2, value3, value4, value5, value6, value7, value8, value9, value10, value11] using outcome12.2
                            omega
                          | Ok v12 =>
                            have value12 : v12.val = worlds.val * records.val * (implications.val * 2 + 2) := by
                              simpa [value0, value1, value2, value3, value4, value5, value6, value7, value8, value9, value10, value11] using outcome12
                            simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
                            obtain ⟨r13, run13, outcome13⟩ := add 2#usize v3
                            rw [run13]
                            simp only [bind_tc_ok]
                            cases r13 with
                            | Err refusal =>
                              simp only [core.result.Result.Insts.CoreOpsTry.branch,
                                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
                                core.convert.FromSame.from, bind_tc_ok]
                              refine ⟨_, rfl, outcome13.1, ?_⟩
                              intro fits
                              have bound := fits (2 + nodes.val * worlds.val * (worlds.val * 4 + 1)) (by simp [plan])
                              have overflow : Usize.max < 2 + nodes.val * worlds.val * (worlds.val * 4 + 1) := by
                                simpa [value0, value1, value2, value3, value4, value5, value6, value7, value8, value9, value10, value11, value12] using outcome13.2
                              omega
                            | Ok v13 =>
                              have value13 : v13.val = 2 + nodes.val * worlds.val * (worlds.val * 4 + 1) := by
                                simpa [value0, value1, value2, value3, value4, value5, value6, value7, value8, value9, value10, value11, value12] using outcome13
                              simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
                              obtain ⟨r14, run14, outcome14⟩ := add v13 v5
                              rw [run14]
                              simp only [bind_tc_ok]
                              cases r14 with
                              | Err refusal =>
                                simp only [core.result.Result.Insts.CoreOpsTry.branch,
                                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
                                  core.convert.FromSame.from, bind_tc_ok]
                                refine ⟨_, rfl, outcome14.1, ?_⟩
                                intro fits
                                have bound := fits (2 + nodes.val * worlds.val * (worlds.val * 4 + 1) + implications.val * worlds.val * 4) (by simp [plan])
                                have overflow : Usize.max < 2 + nodes.val * worlds.val * (worlds.val * 4 + 1) + implications.val * worlds.val * 4 := by
                                  simpa [value0, value1, value2, value3, value4, value5, value6, value7, value8, value9, value10, value11, value12, value13] using outcome14.2
                                omega
                              | Ok v14 =>
                                have value14 : v14.val = 2 + nodes.val * worlds.val * (worlds.val * 4 + 1) + implications.val * worlds.val * 4 := by
                                  simpa [value0, value1, value2, value3, value4, value5, value6, value7, value8, value9, value10, value11, value12, value13] using outcome14
                                simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
                                obtain ⟨r15, run15, outcome15⟩ := add v14 v8
                                rw [run15]
                                simp only [bind_tc_ok]
                                cases r15 with
                                | Err refusal =>
                                  simp only [core.result.Result.Insts.CoreOpsTry.branch,
                                    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
                                    core.convert.FromSame.from, bind_tc_ok]
                                  refine ⟨_, rfl, outcome15.1, ?_⟩
                                  intro fits
                                  have bound := fits (2 + nodes.val * worlds.val * (worlds.val * 4 + 1) + implications.val * worlds.val * 4 + worlds.val * worlds.val * implications.val * 3) (by simp [plan])
                                  have overflow : Usize.max < 2 + nodes.val * worlds.val * (worlds.val * 4 + 1) + implications.val * worlds.val * 4 + worlds.val * worlds.val * implications.val * 3 := by
                                    simpa [value0, value1, value2, value3, value4, value5, value6, value7, value8, value9, value10, value11, value12, value13, value14] using outcome15.2
                                  omega
                                | Ok v15 =>
                                  have value15 : v15.val = 2 + nodes.val * worlds.val * (worlds.val * 4 + 1) + implications.val * worlds.val * 4 + worlds.val * worlds.val * implications.val * 3 := by
                                    simpa [value0, value1, value2, value3, value4, value5, value6, value7, value8, value9, value10, value11, value12, value13, value14] using outcome15
                                  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
                                  obtain ⟨r16, run16, outcome16⟩ := add v15 v12
                                  rw [run16]
                                  simp only [bind_tc_ok]
                                  cases r16 with
                                  | Err refusal =>
                                    simp only [core.result.Result.Insts.CoreOpsTry.branch,
                                      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
                                      core.convert.FromSame.from, bind_tc_ok]
                                    refine ⟨_, rfl, outcome16.1, ?_⟩
                                    intro fits
                                    have bound := fits (2 + nodes.val * worlds.val * (worlds.val * 4 + 1) + implications.val * worlds.val * 4 + worlds.val * worlds.val * implications.val * 3 + worlds.val * records.val * (implications.val * 2 + 2)) (by simp [plan])
                                    have overflow : Usize.max < 2 + nodes.val * worlds.val * (worlds.val * 4 + 1) + implications.val * worlds.val * 4 + worlds.val * worlds.val * implications.val * 3 + worlds.val * records.val * (implications.val * 2 + 2) := by
                                      simpa [value0, value1, value2, value3, value4, value5, value6, value7, value8, value9, value10, value11, value12, value13, value14, value15] using outcome16.2
                                    omega
                                  | Ok v16 =>
                                    have value16 : v16.val = 2 + nodes.val * worlds.val * (worlds.val * 4 + 1) + implications.val * worlds.val * 4 + worlds.val * worlds.val * implications.val * 3 + worlds.val * records.val * (implications.val * 2 + 2) := by
                                      simpa [value0, value1, value2, value3, value4, value5, value6, value7, value8, value9, value10, value11, value12, value13, value14, value15] using outcome16
                                    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
                                    refine ⟨_, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, value1, value13, value14, value15, value10, value16⟩, ?_⟩
                                    intro value member
                                    simp only [plan, List.mem_cons, List.not_mem_nil, or_false] at member
                                    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                    · rw [← value0]; have := v0.hBounds; scalar_tac
                                    · rw [← value1]; have := v1.hBounds; scalar_tac
                                    · rw [← value2]; have := v2.hBounds; scalar_tac
                                    · rw [← value3]; have := v3.hBounds; scalar_tac
                                    · rw [← value4]; have := v4.hBounds; scalar_tac
                                    · rw [← value5]; have := v5.hBounds; scalar_tac
                                    · rw [← value6]; have := v6.hBounds; scalar_tac
                                    · rw [← value7]; have := v7.hBounds; scalar_tac
                                    · rw [← value8]; have := v8.hBounds; scalar_tac
                                    · rw [← value9]; have := v9.hBounds; scalar_tac
                                    · rw [← value10]; have := v10.hBounds; scalar_tac
                                    · rw [← value11]; have := v11.hBounds; scalar_tac
                                    · rw [← value12]; have := v12.hBounds; scalar_tac
                                    · rw [← value13]; have := v13.hBounds; scalar_tac
                                    · rw [← value14]; have := v14.hBounds; scalar_tac
                                    · rw [← value15]; have := v15.hBounds; scalar_tac
                                    · rw [← value16]; have := v16.hBounds; scalar_tac

theorem dimensions_accept_iff (worlds atoms nodes implications slots records : Std.Usize) :
    (∃ dims, dense.boundary.dimensions worlds atoms nodes implications slots records = ok (.Ok dims)) ↔
      Fits worlds.val nodes.val implications.val records.val := by
  obtain ⟨result, run, outcome⟩ := dimensions worlds atoms nodes implications slots records
  rw [run]
  cases result with
  | Err refusal =>
    constructor
    · rintro ⟨_, impossible⟩; cases impossible
    · intro fits; exact False.elim (outcome.2 fits)
  | Ok dims => exact ⟨fun _ => outcome.2, fun _ => ⟨dims, rfl⟩⟩

end Minerva.Verification.Intuit.BoundaryFormula.Dimensions

/-- info: 'Minerva.Verification.Intuit.BoundaryFormula.Dimensions.plan' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.Dimensions.plan

/-- info: 'Minerva.Verification.Intuit.BoundaryFormula.Dimensions.Meaning' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.Dimensions.Meaning

/-- info: 'Minerva.Verification.Intuit.BoundaryFormula.Dimensions.Fits' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.Dimensions.Fits

/-- info: 'Minerva.Verification.Intuit.BoundaryFormula.Dimensions.add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.Dimensions.add

/-- info: 'Minerva.Verification.Intuit.BoundaryFormula.Dimensions.mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.Dimensions.mul

/--
info: 'Minerva.Verification.Intuit.BoundaryFormula.Dimensions.dimensions' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.Dimensions.dimensions

/--
info: 'Minerva.Verification.Intuit.BoundaryFormula.Dimensions.dimensions_accept_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.Dimensions.dimensions_accept_iff
