import DependentPayload.Funs
import DependentPayload.Model

namespace DependentPayload

open Aeneas Aeneas.Std Result ControlFlow WP dependent_payload

private theorem slice_index {A : Type} (s : Slice A) (i : Std.Usize)
    (h : i.val < s.val.length) : Slice.index_usize s i = ok s.val[i.val] := by
  obtain ⟨_, hr, rfl⟩ := spec_imp_exists (Slice.index_usize_spec s i h)
  exact hr

private theorem vec_index {A : Type} (v : alloc.vec.Vec A) (i : Std.Usize)
    (h : i.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice A) v i = ok v.val[i.val] := by
  rw [alloc.vec.Vec.index_slice_index]
  obtain ⟨_, hr, rfl⟩ := spec_imp_exists (alloc.vec.Vec.index_usize_spec v i h)
  exact hr

theorem charge (remaining : Std.Usize) :
    ∃ out, dependent_payload.charge remaining = ok out ∧
      observe out = chargeModel remaining.val := by
  rw [dependent_payload.charge]
  by_cases hz : remaining = 0#usize
  · simp only [hz, ite_true]
    exact ⟨_, rfl, by simp [observe, chargeModel]⟩
  · have hn : remaining.val ≠ 0 := by simpa using hz
    obtain ⟨rest, hr, hv⟩ := spec_imp_exists
      (Std.Usize.sub_spec (x := remaining) (y := 1#usize) (by scalar_tac))
    simp only [hz, ite_false, hr, bind_tc_ok]
    exact ⟨_, rfl, by simp [observe, chargeModel, hn, hv.1]⟩

theorem clause (world : Slice Bool) (atoms : Slice Std.Usize) (remaining : Std.Usize) :
    ∃ out, dependent_payload.clause world atoms remaining = ok out ∧
      observe out = clauseModel world.val atoms.val remaining.val true := by
  let target := clauseModel world.val atoms.val remaining.val true
  let inv := fun p : Std.Usize × Bool × Std.Usize => p.2.2.val ≤ atoms.val.length ∧
    clauseModel world.val (atoms.val.drop p.2.2.val) p.1.val p.2.1 = target
  apply spec_imp_exists
  apply loop.spec_decr_nat (inv := inv) (measure := fun p => atoms.val.length - p.2.2.val)
  · rintro ⟨remaining, enabled, i⟩ ⟨hi, hm⟩
    dsimp at hi hm ⊢
    rw [dependent_payload.clause_loop.body]
    by_cases hlt : i.val < atoms.val.length
    · have hi' : i < Slice.len atoms := by simpa using hlt
      simp only [hi', ite_true]
      rw [List.drop_eq_getElem_cons hlt, clauseModel] at hm
      by_cases hz : remaining = 0#usize
      · simp only [hz, dependent_payload.charge, ite_true, bind_tc_ok,
          core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          core.convert.FromSame.from]
        simpa [hz, observe] using hm
      · have hz' : remaining.val ≠ 0 := by simpa using hz
        obtain ⟨rest, hr, hv⟩ := spec_imp_exists
          (Std.Usize.sub_spec (x := remaining) (y := 1#usize) (by scalar_tac))
        have hv' : rest.val = remaining.val - 1 := by simpa using hv.1
        simp only [dependent_payload.charge, hz, ite_false, hr, bind_tc_ok,
          core.result.Result.Insts.CoreOpsTry.branch, slice_index atoms i hlt]
        dsimp! only
        simp only [bind_tc_ok]
        simp only [hz', ite_false] at hm
        by_cases hn : atoms.val[i.val].val < world.val.length
        · have hn' : ¬atoms.val[i.val] ≥ Slice.len world := by simpa using hn
          erw [if_neg hn', slice_index world _ hn]
          simp only [bind_tc_ok]
          erw [dif_pos hn] at hm
          obtain ⟨next, hnext, hnv⟩ := spec_imp_exists
            (Std.Usize.add_spec (x := i) (y := 1#usize)
              (by have := Slice.length_ineq atoms; scalar_tac))
          have hnv' : next.val = i.val + 1 := by simpa using hnv
          rw [hnext]
          simp only [bind_tc_ok, spec_ok]
          dsimp! only [inv]
          refine ⟨⟨by omega, ?_⟩, by omega⟩
          rw [hnv', hv']
          exact hm
        · have hn' : atoms.val[i.val] ≥ Slice.len world := by simpa using hn
          erw [if_pos hn']
          simp only [spec_ok]
          erw [dif_neg hn] at hm
          simpa only [observe, hv'] using hm
    · have hi' : ¬i < Slice.len atoms := by simpa using hlt
      simp only [hi', ite_false, spec_ok]
      have he : i.val = atoms.val.length := by omega
      simpa only [he, List.drop_length, clauseModel, observe] using hm
  · exact ⟨by simp, by simp [target]⟩

theorem evaluate (world : Slice Bool) (region : Region) (remaining : Std.Usize) :
    ∃ out, dependent_payload.evaluate world region remaining = ok out ∧
      observe out = regionModel world.val region.clauses.val remaining.val false := by
  let target := regionModel world.val region.clauses.val remaining.val false
  let inv := fun p : Std.Usize × Bool × Std.Usize => p.2.2.val ≤ region.clauses.val.length ∧
    regionModel world.val (region.clauses.val.drop p.2.2.val) p.1.val p.2.1 = target
  apply spec_imp_exists
  apply loop.spec_decr_nat (inv := inv)
    (measure := fun p => region.clauses.val.length - p.2.2.val)
  · rintro ⟨remaining, enabled, i⟩ ⟨hi, hm⟩
    dsimp at hi hm ⊢
    rw [dependent_payload.evaluate_loop.body]
    by_cases hlt : i.val < region.clauses.val.length
    · have hi' : i < alloc.vec.Vec.len region.clauses := by simpa using hlt
      simp only [hi', ite_true]
      rw [List.drop_eq_getElem_cons hlt, regionModel] at hm
      by_cases hz : remaining = 0#usize
      · simp only [hz, dependent_payload.charge, ite_true, bind_tc_ok,
          core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          core.convert.FromSame.from]
        simpa [hz, observe] using hm
      · have hz' : remaining.val ≠ 0 := by simpa using hz
        obtain ⟨rest, hr, hv⟩ := spec_imp_exists
          (Std.Usize.sub_spec (x := remaining) (y := 1#usize) (by scalar_tac))
        have hv' : rest.val = remaining.val - 1 := by simpa using hv.1
        obtain ⟨⟨r, restWork⟩, hcl, hp⟩ := clause world
          (alloc.vec.Vec.deref region.clauses.val[i.val].atoms) rest
        simp only [dependent_payload.charge, hz, ite_false, hr, bind_tc_ok,
          core.result.Result.Insts.CoreOpsTry.branch, vec_index _ i hlt]
        dsimp! only
        simp only [bind_tc_ok]
        erw [hcl]
        simp only [bind_tc_ok]
        dsimp! only
        have hp' : (r, restWork.val) = clauseModel world.val
            region.clauses.val[i.val].atoms.val (remaining.val - 1) true := by
          simpa only [observe, hv', alloc.vec.Vec.deref] using hp
        simp only [hz', ite_false] at hm
        erw [← hp'] at hm
        cases r with
        | Err e =>
          simpa only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
            core.convert.FromSame, core.convert.FromSame.from, spec_ok, observe, next] using hm
        | Ok forced =>
          simp only [bind_tc_ok]
          obtain ⟨next, hnext, hnv⟩ := spec_imp_exists
            (Std.Usize.add_spec (x := i) (y := 1#usize)
              (by have := Slice.length_ineq (alloc.vec.Vec.deref region.clauses); scalar_tac))
          have hnv' : next.val = i.val + 1 := by simpa using hnv
          rw [hnext]
          simp only [bind_tc_ok, spec_ok]
          dsimp! only [inv]
          exact ⟨⟨by omega, by simpa only [hnv', DependentPayload.next] using hm⟩, by omega⟩
    · have hi' : ¬i < alloc.vec.Vec.len region.clauses := by simpa using hlt
      simp only [hi', ite_false, spec_ok]
      have he : i.val = region.clauses.val.length := by omega
      simpa only [he, List.drop_length, regionModel, observe] using hm
  · exact ⟨by simp, by simp [target]⟩

theorem pack (world : Slice Bool) (index : Index) (payload : Payload) (remaining : Std.Usize) :
    ∃ out, dependent_payload.pack world index payload remaining = ok out ∧
      observe out = packModel world index payload remaining.val := by
  obtain ⟨⟨r₁, n₁⟩, h₁, p₁⟩ := charge remaining
  rw [dependent_payload.pack, h₁, packModel, ← p₁]
  simp only [bind_tc_ok]
  dsimp! only
  cases r₁ with
  | Err e =>
    exact ⟨(.Err e, n₁), rfl, rfl⟩
  | Ok u =>
    cases u
    obtain ⟨⟨r₂, n₂⟩, h₂, p₂⟩ := evaluate world index.lower n₁
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, observe, next]
    rw [h₂, ← p₂]
    simp only [bind_tc_ok]
    dsimp! only
    cases r₂ with
    | Err e =>
      exact ⟨(.Err e, n₂), rfl, rfl⟩
    | Ok lower =>
      obtain ⟨⟨r₃, n₃⟩, h₃, p₃⟩ := evaluate world index.extension n₂
      simp only [bind_tc_ok, observe]
      rw [h₃, ← p₃]
      simp only [bind_tc_ok]
      dsimp! only
      cases r₃ with
      | Err e =>
        exact ⟨(.Err e, n₃), rfl, rfl⟩
      | Ok extension =>
        obtain ⟨⟨r₄, n₄⟩, h₄, p₄⟩ := evaluate world payload.input n₃
        simp only [bind_tc_ok, observe]
        rw [h₄, ← p₄]
        simp only [bind_tc_ok]
        dsimp! only
        cases r₄ with
        | Err e =>
          exact ⟨(.Err e, n₄), rfl, rfl⟩
        | Ok input =>
          obtain ⟨⟨r₅, n₅⟩, h₅, p₅⟩ := charge n₄
          simp only [bind_tc_ok, observe]
          rw [h₅, ← p₅]
          simp only [bind_tc_ok]
          dsimp! only
          cases r₅ with
          | Err e =>
            exact ⟨(.Err e, n₅), rfl, rfl⟩
          | Ok u =>
            cases u
            have empty : alloc.vec.Vec.len payload.bits = 0#usize ↔ payload.bits.val = [] := by
              constructor
              · intro h
                have hv := congrArg UScalar.val h
                simpa using hv
              · intro h
                apply UScalar.eq_of_val_eq
                simpa using congrArg List.length h
            simp only [bind_tc_ok, observe]
            simp only [empty]
            cases lower <;> cases extension <;> cases input <;>
              by_cases h : payload.bits.val = [] <;>
              simp [h, finish, chooseSeal]

theorem pack_outcome_iff (world : Slice Bool) (index : Index) (payload : Payload)
    (remaining : Std.Usize) (out : core.result.Result Record PackError × Std.Usize) :
    dependent_payload.pack world index payload remaining = ok out ↔
      observe out = packModel world index payload remaining.val := by
  obtain ⟨actual, he, hm⟩ := pack world index payload remaining
  constructor
  · intro returned
    rw [returned] at he
    cases Result.ok.inj he
    exact hm
  · intro expected
    have same := expected.trans hm.symm
    have result := congrArg Prod.fst same
    change out.1 = actual.1 at result
    have state : out.2 = actual.2 := UScalar.eq_of_val_eq (congrArg Prod.snd same)
    rw [Prod.ext result state]
    exact he

end DependentPayload

/-- info: 'DependentPayload.charge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.charge

/-- info: 'DependentPayload.clause' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.clause

/-- info: 'DependentPayload.evaluate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.evaluate

/-- info: 'DependentPayload.pack' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.pack

/-- info: 'DependentPayload.pack_outcome_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.pack_outcome_iff
