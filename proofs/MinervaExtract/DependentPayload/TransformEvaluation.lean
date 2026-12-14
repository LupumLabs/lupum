import DependentPayload.Funs
import DependentPayload.TransformModel

namespace DependentPayload.Transform

open Aeneas Aeneas.Std Result ControlFlow WP dependent_payload

private theorem slice_index {A : Type} (s : Slice A) (i : Std.Usize)
    (h : i.val < s.val.length) : Slice.index_usize s i = ok s.val[i.val] := by
  obtain ⟨_, hr, rfl⟩ := spec_imp_exists (Slice.index_usize_spec s i h)
  exact hr

private theorem slice_update {A : Type} (s : Slice A) (i : Std.Usize) (value : A)
    (h : i.val < s.val.length) : Slice.update s i value = ok (s.set i value) := by
  obtain ⟨_, hr, rfl⟩ := spec_imp_exists (Slice.update_spec s i value h)
  exact hr

private theorem vec_index {A : Type} (v : alloc.vec.Vec A) (i : Std.Usize)
    (h : i.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice A) v i = ok v.val[i.val] := by
  rw [alloc.vec.Vec.index_slice_index]
  obtain ⟨_, hr, rfl⟩ := spec_imp_exists (alloc.vec.Vec.index_usize_spec v i h)
  exact hr

theorem charge (base : State) (remaining : Std.Usize) :
    ∃ out, transform.charge remaining = ok out ∧
      (out.1, { base with remaining := out.2.val }) =
        chargeModel { base with remaining := remaining.val } := by
  rw [transform.charge]
  by_cases hz : remaining = 0#usize
  · simp only [hz, ite_true]
    exact ⟨_, rfl, by simp [chargeModel]⟩
  · have hn : remaining.val ≠ 0 := by simpa using hz
    obtain ⟨rest, hr, hv⟩ := spec_imp_exists
      (Std.Usize.sub_spec (x := remaining) (y := 1#usize) (by scalar_tac))
    simp only [hz, ite_false, hr, bind_tc_ok]
    exact ⟨_, rfl, by simp [chargeModel, hn, hv.1]⟩

theorem copy (base : State) (source atoms : Slice Std.Usize) (used remaining : Std.Usize) :
    ∃ out, transform.copy source atoms used remaining = ok out ∧
      observeCopy base out = copyModel source.val (copyState base atoms used remaining) := by
  let target := copyModel source.val (copyState base atoms used remaining)
  let inv := fun p : Slice Std.Usize × Std.Usize × Std.Usize × Std.Usize =>
    p.2.2.2.val ≤ source.val.length ∧
      copyModel (source.val.drop p.2.2.2.val) (copyState base p.1 p.2.1 p.2.2.1) = target
  apply spec_imp_exists
  apply loop.spec_decr_nat (inv := inv) (measure := fun p => source.val.length - p.2.2.2.val)
  · rintro ⟨atoms, used, remaining, i⟩ ⟨hi, hm⟩
    dsimp at hi hm ⊢
    rw [transform.copy_loop.body]
    by_cases hlt : i.val < source.val.length
    · have hi' : i < Slice.len source := by simpa using hlt
      simp only [hi', ite_true]
      rw [List.drop_eq_getElem_cons hlt, copyModel] at hm
      by_cases hz : remaining = 0#usize
      · simp only [hz, transform.charge, ite_true, bind_tc_ok,
          core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          core.convert.FromSame.from]
        simpa [hz, observeCopy, copyState, chargeModel, next, target] using hm
      · have hz' : remaining.val ≠ 0 := by simpa using hz
        obtain ⟨rest, hr, hv⟩ := spec_imp_exists
          (Std.Usize.sub_spec (x := remaining) (y := 1#usize) (by scalar_tac))
        have hv' : rest.val = remaining.val - 1 := by simpa using hv.1
        simp only [transform.charge, hz, ite_false, hr, bind_tc_ok,
          core.result.Result.Insts.CoreOpsTry.branch]
        dsimp! only
        simp only [bind_tc_ok]
        simp only [copyState, chargeModel, hz', ite_false, next] at hm
        by_cases space : used.val < atoms.val.length
        · have space' : ¬used ≥ Slice.len atoms := by simpa using space
          simp only [space', ite_false, slice_index source i hlt, bind_tc_ok,
            slice_update atoms used _ space]
          obtain ⟨usedNext, hu, huv⟩ := spec_imp_exists
            (Std.Usize.add_spec (x := used) (y := 1#usize)
              (by have := Slice.length_ineq atoms; scalar_tac))
          obtain ⟨iNext, hn, hnv⟩ := spec_imp_exists
            (Std.Usize.add_spec (x := i) (y := 1#usize)
              (by have := Slice.length_ineq source; scalar_tac))
          rw [hu, hn]
          simp only [bind_tc_ok, spec_ok]
          dsimp! only [inv]
          have huv' : usedNext.val = used.val + 1 := by simpa using huv
          have hnv' : iNext.val = i.val + 1 := by simpa using hnv
          refine ⟨⟨by omega, ?_⟩, by omega⟩
          simpa only [copyState, Slice.set, Slice.setAtNat, huv', hnv', hv', space, ite_true] using hm
        · have space' : used ≥ Slice.len atoms := by simpa using space
          simp only [space', ite_true, spec_ok]
          simpa only [observeCopy, copyState, hv', space, ite_false, target] using hm
    · have hi' : ¬i < Slice.len source := by simpa using hlt
      simp only [hi', ite_false, spec_ok]
      have he : i.val = source.val.length := by omega
      simpa only [he, List.drop_length, copyModel, observeCopy] using hm
  · exact ⟨by simp, by simp [target]⟩

theorem emit (left right ends atoms : Slice Std.Usize) (bits : Slice Bool)
    (written : transform.Written) (remaining : Std.Usize) :
    ∃ out, transform.emit left right ends atoms written remaining = ok out ∧
      observeEmit bits out = emitModel left.val right.val (state ends atoms bits written remaining) := by
  obtain ⟨⟨r, rest⟩, he, hm⟩ := charge (state ends atoms bits written remaining) remaining
  change (r, state ends atoms bits written rest) = chargeModel (state ends atoms bits written remaining) at hm
  rw [transform.emit, he, emitModel, ← hm]
  simp only [bind_tc_ok]
  dsimp! only
  cases r with
  | Err error =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from, next]
    exact ⟨_, rfl, rfl⟩
  | Ok value =>
    cases value
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, next]
    by_cases space : written.clauses.val < ends.val.length
    · have space' : ¬written.clauses ≥ Slice.len ends := by simpa using space
      simp only [space', ite_false, state, List.length_map, space, ite_true]
      obtain ⟨⟨r₁, atoms₁, used₁, rest₁⟩, h₁, p₁⟩ :=
        copy (state ends atoms bits written rest) left atoms written.atoms rest
      change (r₁, state ends atoms₁ bits { written with atoms := used₁ } rest₁) =
        copyModel left.val (state ends atoms bits written rest) at p₁
      rw [h₁]
      simp only [bind_tc_ok]
      dsimp! only
      erw [← p₁]
      cases r₁ with
      | Err error =>
        simp only [bind_tc_ok,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          core.convert.FromSame.from]
        exact ⟨_, rfl, rfl⟩
      | Ok value =>
        cases value
        simp only [bind_tc_ok]
        obtain ⟨⟨r₂, atoms₂, used₂, rest₂⟩, h₂, p₂⟩ :=
          copy (state ends atoms₁ bits { written with atoms := used₁ } rest₁) right atoms₁ used₁ rest₁
        change (r₂, state ends atoms₂ bits { written with atoms := used₂ } rest₂) =
          copyModel right.val (state ends atoms₁ bits { written with atoms := used₁ } rest₁) at p₂
        rw [h₂]
        simp only [bind_tc_ok]
        dsimp! only
        erw [← p₂]
        cases r₂ with
        | Err error =>
          simp only [bind_tc_ok,
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
            core.convert.FromSame.from]
          exact ⟨_, rfl, rfl⟩
        | Ok value =>
          cases value
          simp only [bind_tc_ok,
            slice_update ends written.clauses used₂ space]
          obtain ⟨count, hc, hcv⟩ := spec_imp_exists
            (Std.Usize.add_spec (x := written.clauses) (y := 1#usize)
              (by have := Slice.length_ineq ends; scalar_tac))
          rw [hc]
          simp only [bind_tc_ok]
          refine ⟨_, rfl, ?_⟩
          simp [observeEmit, state, Slice.set, Slice.setAtNat, List.map_set, hcv]
    · have space' : written.clauses ≥ Slice.len ends := by simpa using space
      simp only [space', ite_true, state, List.length_map, space, ite_false]
      exact ⟨_, rfl, rfl⟩

theorem rowLoop (left : Slice Std.Usize) (right : Region) (ends atoms : Slice Std.Usize)
    (bits : Slice Bool) (written : transform.Written) (remaining : Std.Usize) :
    ∃ out, transform.row_loop left right ends atoms written remaining 0#usize = ok out ∧
      observeEmit bits out = rowLoopModel left.val right.clauses.val (state ends atoms bits written remaining) := by
  let target := rowLoopModel left.val right.clauses.val (state ends atoms bits written remaining)
  let inv := fun p : Slice Std.Usize × Slice Std.Usize × transform.Written × Std.Usize × Std.Usize =>
    p.2.2.2.2.val ≤ right.clauses.val.length ∧
      rowLoopModel left.val (right.clauses.val.drop p.2.2.2.2.val)
        (state p.1 p.2.1 bits p.2.2.1 p.2.2.2.1) = target
  apply spec_imp_exists
  apply loop.spec_decr_nat (inv := inv) (measure := fun p => right.clauses.val.length - p.2.2.2.2.val)
  · rintro ⟨ends, atoms, written, remaining, i⟩ ⟨hi, hm⟩
    dsimp at hi hm ⊢
    rw [transform.row_loop.body]
    by_cases hlt : i.val < right.clauses.val.length
    · have hi' : i < alloc.vec.Vec.len right.clauses := by simpa using hlt
      simp only [hi', ite_true, vec_index _ i hlt, bind_tc_ok]
      obtain ⟨⟨r, ends₁, atoms₁, written₁, rest⟩, he, hp⟩ :=
        emit left (alloc.vec.Vec.deref right.clauses.val[i.val].atoms) ends atoms bits written remaining
      erw [he]
      simp only [bind_tc_ok]
      dsimp! only
      rw [List.drop_eq_getElem_cons hlt, rowLoopModel] at hm
      change (r, state ends₁ atoms₁ bits written₁ rest) =
        emitModel left.val right.clauses.val[i.val].atoms.val (state ends atoms bits written remaining) at hp
      erw [← hp] at hm
      cases r with
      | Err error =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          core.convert.FromSame.from, spec_ok]
        simpa only [observeEmit, next, target] using hm
      | Ok value =>
        cases value
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
        obtain ⟨nextIndex, hn, hnv⟩ := spec_imp_exists
          (Std.Usize.add_spec (x := i) (y := 1#usize)
            (by have := Slice.length_ineq (alloc.vec.Vec.deref right.clauses); scalar_tac))
        have hnv' : nextIndex.val = i.val + 1 := by simpa using hnv
        rw [hn]
        simp only [bind_tc_ok, spec_ok]
        dsimp! only [inv]
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        simpa only [next, hnv'] using hm
    · have hi' : ¬i < alloc.vec.Vec.len right.clauses := by simpa using hlt
      simp only [hi', ite_false, spec_ok]
      have hi : i.val = right.clauses.val.length := by omega
      simpa only [hi, List.drop_length, rowLoopModel, observeEmit, target] using hm
  · exact ⟨by simp, by simp [target]⟩

theorem row (left : Slice Std.Usize) (right : Region) (ends atoms : Slice Std.Usize)
    (bits : Slice Bool) (written : transform.Written) (remaining : Std.Usize) :
    ∃ out, transform.row left right ends atoms written remaining = ok out ∧
      observeEmit bits out = rowModel left.val right.clauses.val (state ends atoms bits written remaining) := by
  obtain ⟨⟨r, rest⟩, he, hm⟩ := charge (state ends atoms bits written remaining) remaining
  change (r, state ends atoms bits written rest) = chargeModel (state ends atoms bits written remaining) at hm
  rw [transform.row, he, rowModel, ← hm]
  simp only [bind_tc_ok]
  dsimp! only
  cases r with
  | Err error =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from, next]
    exact ⟨_, rfl, rfl⟩
  | Ok value =>
    cases value
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, next]
    exact rowLoop left right ends atoms bits written rest

private theorem empty_array_slice :
    lift (Array.to_slice (Std.Array.empty Std.Usize)) =
      (ok (⟨[], by simp⟩ : Slice Std.Usize) : Result (Slice Std.Usize)) := rfl

theorem lower (source : Region) (ends atoms : Slice Std.Usize)
    (bits : Slice Bool) (written : transform.Written) (remaining : Std.Usize) :
    ∃ out, transform.lower source ends atoms written remaining = ok out ∧
      observeEmit bits out = lowerModel source.clauses.val (state ends atoms bits written remaining) := by
  let target := lowerModel source.clauses.val (state ends atoms bits written remaining)
  let inv := fun p : Slice Std.Usize × Slice Std.Usize × transform.Written × Std.Usize × Std.Usize =>
    p.2.2.2.2.val ≤ source.clauses.val.length ∧
      lowerModel (source.clauses.val.drop p.2.2.2.2.val)
        (state p.1 p.2.1 bits p.2.2.1 p.2.2.2.1) = target
  apply spec_imp_exists
  apply loop.spec_decr_nat (inv := inv) (measure := fun p => source.clauses.val.length - p.2.2.2.2.val)
  · rintro ⟨ends, atoms, written, remaining, i⟩ ⟨hi, hm⟩
    dsimp at hi hm ⊢
    rw [transform.lower_loop.body]
    by_cases hlt : i.val < source.clauses.val.length
    · have hi' : i < alloc.vec.Vec.len source.clauses := by simpa using hlt
      simp only [hi', ite_true, vec_index _ i hlt, bind_tc_ok, empty_array_slice]
      obtain ⟨⟨r, ends₁, atoms₁, written₁, rest⟩, he, hp⟩ :=
        emit (alloc.vec.Vec.deref source.clauses.val[i.val].atoms) (⟨[], by simp⟩ : Slice Std.Usize) ends atoms bits written remaining
      erw [he]
      simp only [bind_tc_ok]
      dsimp! only
      rw [List.drop_eq_getElem_cons hlt, lowerModel] at hm
      change (r, state ends₁ atoms₁ bits written₁ rest) =
        emitModel source.clauses.val[i.val].atoms.val [] (state ends atoms bits written remaining) at hp
      erw [← hp] at hm
      cases r with
      | Err error =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          core.convert.FromSame.from, spec_ok]
        simpa only [observeEmit, next, target] using hm
      | Ok value =>
        cases value
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
        obtain ⟨nextIndex, hn, hnv⟩ := spec_imp_exists
          (Std.Usize.add_spec (x := i) (y := 1#usize)
            (by have := Slice.length_ineq (alloc.vec.Vec.deref source.clauses); scalar_tac))
        have hnv' : nextIndex.val = i.val + 1 := by simpa using hnv
        rw [hn]
        simp only [bind_tc_ok, spec_ok]
        dsimp! only [inv]
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        simpa only [next, hnv'] using hm
    · have hi' : ¬i < alloc.vec.Vec.len source.clauses := by simpa using hlt
      simp only [hi', ite_false, spec_ok]
      have hi : i.val = source.clauses.val.length := by omega
      simpa only [hi, List.drop_length, lowerModel, observeEmit, target] using hm
  · exact ⟨by simp, by simp [target]⟩

theorem product (left right : Region) (ends atoms : Slice Std.Usize)
    (bits : Slice Bool) (written : transform.Written) (remaining : Std.Usize) :
    ∃ out, transform.product left right ends atoms written remaining = ok out ∧
      observeEmit bits out = productModel right.clauses.val left.clauses.val (state ends atoms bits written remaining) := by
  let target := productModel right.clauses.val left.clauses.val (state ends atoms bits written remaining)
  let inv := fun p : Slice Std.Usize × Slice Std.Usize × transform.Written × Std.Usize × Std.Usize =>
    p.2.2.2.2.val ≤ left.clauses.val.length ∧
      productModel right.clauses.val (left.clauses.val.drop p.2.2.2.2.val)
        (state p.1 p.2.1 bits p.2.2.1 p.2.2.2.1) = target
  apply spec_imp_exists
  apply loop.spec_decr_nat (inv := inv) (measure := fun p => left.clauses.val.length - p.2.2.2.2.val)
  · rintro ⟨ends, atoms, written, remaining, i⟩ ⟨hi, hm⟩
    dsimp at hi hm ⊢
    rw [transform.product_loop.body]
    by_cases hlt : i.val < left.clauses.val.length
    · have hi' : i < alloc.vec.Vec.len left.clauses := by simpa using hlt
      simp only [hi', ite_true, vec_index _ i hlt, bind_tc_ok]
      obtain ⟨⟨r, ends₁, atoms₁, written₁, rest⟩, he, hp⟩ :=
        row (alloc.vec.Vec.deref left.clauses.val[i.val].atoms) right ends atoms bits written remaining
      erw [he]
      simp only [bind_tc_ok]
      dsimp! only
      rw [List.drop_eq_getElem_cons hlt, productModel] at hm
      change (r, state ends₁ atoms₁ bits written₁ rest) =
        rowModel left.clauses.val[i.val].atoms.val right.clauses.val (state ends atoms bits written remaining) at hp
      erw [← hp] at hm
      cases r with
      | Err error =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          core.convert.FromSame.from, spec_ok]
        simpa only [observeEmit, next, target] using hm
      | Ok value =>
        cases value
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
        obtain ⟨nextIndex, hn, hnv⟩ := spec_imp_exists
          (Std.Usize.add_spec (x := i) (y := 1#usize)
            (by have := Slice.length_ineq (alloc.vec.Vec.deref left.clauses); scalar_tac))
        have hnv' : nextIndex.val = i.val + 1 := by simpa using hnv
        rw [hn]
        simp only [bind_tc_ok, spec_ok]
        dsimp! only [inv]
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        simpa only [next, hnv'] using hm
    · have hi' : ¬i < alloc.vec.Vec.len left.clauses := by simpa using hlt
      simp only [hi', ite_false, spec_ok]
      have hi : i.val = left.clauses.val.length := by omega
      simpa only [hi, List.drop_length, productModel, observeEmit, target] using hm
  · exact ⟨by simp, by simp [target]⟩

theorem flip (ends atoms : Slice Std.Usize) (source bits : Slice Bool)
    (written : transform.Written) (remaining : Std.Usize) :
    ∃ out, transform.flip source bits written remaining = ok out ∧
      observeFlip ends atoms out = flipModel source.val (state ends atoms bits written remaining) := by
  let target := flipModel source.val (state ends atoms bits written remaining)
  let inv := fun p : Slice Bool × transform.Written × Std.Usize × Std.Usize =>
    p.2.2.2.val ≤ source.val.length ∧
      flipModel (source.val.drop p.2.2.2.val) (state ends atoms p.1 p.2.1 p.2.2.1) = target
  apply spec_imp_exists
  apply loop.spec_decr_nat (inv := inv) (measure := fun p => source.val.length - p.2.2.2.val)
  · rintro ⟨bits, written, remaining, i⟩ ⟨hi, hm⟩
    dsimp at hi hm ⊢
    rw [transform.flip_loop.body]
    by_cases hlt : i.val < source.val.length
    · have hi' : i < Slice.len source := by simpa using hlt
      simp only [hi', ite_true]
      rw [List.drop_eq_getElem_cons hlt, flipModel] at hm
      by_cases hz : remaining = 0#usize
      · simp only [hz, transform.charge, ite_true, bind_tc_ok,
          core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          core.convert.FromSame.from]
        simpa [hz, observeFlip, state, chargeModel, next, target] using hm
      · have hz' : remaining.val ≠ 0 := by simpa using hz
        obtain ⟨rest, hr, hv⟩ := spec_imp_exists
          (Std.Usize.sub_spec (x := remaining) (y := 1#usize) (by scalar_tac))
        have hv' : rest.val = remaining.val - 1 := by simpa using hv.1
        simp only [transform.charge, hz, ite_false, hr, bind_tc_ok,
          core.result.Result.Insts.CoreOpsTry.branch]
        dsimp! only
        simp only [bind_tc_ok]
        simp only [state, chargeModel, hz', ite_false, next] at hm
        by_cases space : written.bits.val < bits.val.length
        · have space' : ¬written.bits ≥ Slice.len bits := by simpa using space
          simp only [space', ite_false, slice_index source i hlt, bind_tc_ok,
            slice_update bits written.bits _ space]
          obtain ⟨usedNext, hu, huv⟩ := spec_imp_exists
            (Std.Usize.add_spec (x := written.bits) (y := 1#usize)
              (by have := Slice.length_ineq bits; scalar_tac))
          obtain ⟨iNext, hn, hnv⟩ := spec_imp_exists
            (Std.Usize.add_spec (x := i) (y := 1#usize)
              (by have := Slice.length_ineq source; scalar_tac))
          rw [hu, hn]
          simp only [bind_tc_ok, spec_ok]
          dsimp! only [inv]
          have huv' : usedNext.val = written.bits.val + 1 := by simpa using huv
          have hnv' : iNext.val = i.val + 1 := by simpa using hnv
          refine ⟨⟨by omega, ?_⟩, by omega⟩
          have negate (b : Bool) : decide (¬b = true) = !b := by cases b <;> rfl
          simpa only [state, Slice.set, Slice.setAtNat, huv', hnv', hv', space, ite_true, negate] using hm
        · have space' : written.bits ≥ Slice.len bits := by simpa using space
          simp only [space', ite_true, spec_ok]
          simpa only [observeFlip, state, hv', space, ite_false, target] using hm
    · have hi' : ¬i < Slice.len source := by simpa using hlt
      simp only [hi', ite_false, spec_ok]
      have he : i.val = source.val.length := by omega
      simpa only [he, List.drop_length, flipModel, observeFlip] using hm
  · exact ⟨by simp, by simp [target]⟩

theorem fill (source : Record) (ends atoms : Slice Std.Usize) (bits : Slice Bool)
    (written : transform.Written) (remaining : Std.Usize) :
    ∃ out, transform.fill source ends atoms bits written remaining = ok out ∧
      observeFill out = fillModel source (state ends atoms bits written remaining) := by
  obtain ⟨⟨r, rest⟩, he, hm⟩ := charge (state ends atoms bits written remaining) remaining
  change (r, state ends atoms bits written rest) = chargeModel (state ends atoms bits written remaining) at hm
  rw [transform.fill, he, fillModel, ← hm]
  simp only [bind_tc_ok]
  dsimp! only
  cases r with
  | Err error =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from, next]
    exact ⟨_, rfl, rfl⟩
  | Ok value =>
    cases value
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, next]
    obtain ⟨⟨r₁, ends₁, atoms₁, written₁, rest₁⟩, h₁, p₁⟩ :=
      lower source.index.lower ends atoms bits written rest
    rw [h₁]
    simp only [bind_tc_ok]
    dsimp! only
    change (r₁, state ends₁ atoms₁ bits written₁ rest₁) =
      lowerModel source.index.lower.clauses.val (state ends atoms bits written rest) at p₁
    erw [← p₁]
    cases r₁ with
    | Err error =>
      simp only [bind_tc_ok,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        core.convert.FromSame.from]
      exact ⟨_, rfl, rfl⟩
    | Ok value =>
      cases value
      simp only [bind_tc_ok]
      obtain ⟨⟨r₂, ends₂, atoms₂, written₂, rest₂⟩, h₂, p₂⟩ :=
        product source.index.extension source.payload.input ends₁ atoms₁ bits written₁ rest₁
      rw [h₂]
      simp only [bind_tc_ok]
      dsimp! only
      change (r₂, state ends₂ atoms₂ bits written₂ rest₂) =
        productModel source.payload.input.clauses.val source.index.extension.clauses.val
          (state ends₁ atoms₁ bits written₁ rest₁) at p₂
      erw [← p₂]
      cases r₂ with
      | Err error =>
        simp only [bind_tc_ok,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          core.convert.FromSame.from]
        exact ⟨_, rfl, rfl⟩
      | Ok value =>
        cases value
        simp only [bind_tc_ok]
        obtain ⟨⟨r₃, bits₃, written₃, rest₃⟩, h₃, p₃⟩ :=
          flip ends₂ atoms₂ (alloc.vec.Vec.deref source.payload.bits) bits written₂ rest₂
        erw [h₃]
        simp only [bind_tc_ok]
        dsimp! only
        change (r₃, state ends₂ atoms₂ bits₃ written₃ rest₃) =
          flipModel source.payload.bits.val (state ends₂ atoms₂ bits written₂ rest₂) at p₃
        erw [← p₃]
        cases r₃ with
        | Err error =>
          simp only [bind_tc_ok,
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
            core.convert.FromSame.from]
          exact ⟨_, rfl, rfl⟩
        | Ok value =>
          cases value
          simp only [bind_tc_ok]
          obtain ⟨⟨r₄, rest₄⟩, h₄, p₄⟩ := charge (state ends₂ atoms₂ bits₃ written₃ rest₃) rest₃
          rw [h₄]
          simp only [bind_tc_ok]
          refine ⟨_, rfl, ?_⟩
          simpa only [observeFill, state] using p₄

theorem transform (source : Record) (ends atoms : Slice Std.Usize) (bits : Slice Bool)
    (remaining : Std.Usize) :
    ∃ out, transform.transform source ends atoms bits remaining = ok out ∧
      observe out = fillModel source (state ends atoms bits ⟨0#usize, 0#usize, 0#usize⟩ remaining) ∧
        Bound source out := by
  obtain ⟨⟨r, ends₁, atoms₁, bits₁, written₁, rest⟩, he, hp⟩ :=
    fill source ends atoms bits ⟨0#usize, 0#usize, 0#usize⟩ remaining
  rw [transform.transform, he]
  simp only [bind_tc_ok]
  dsimp! only
  cases r with
  | Err error => exact ⟨_, rfl, hp, trivial⟩
  | Ok value =>
    cases value
    exact ⟨_, rfl, hp, by simp [Bound]⟩

theorem returned_model {source : Record} {ends atoms : Slice Std.Usize} {bits : Slice Bool}
    {remaining : Std.Usize} {out : RawOutput}
    (returned : transform.transform source ends atoms bits remaining = ok out) :
    observe out = fillModel source (state ends atoms bits ⟨0#usize, 0#usize, 0#usize⟩ remaining) ∧
      Bound source out := by
  obtain ⟨actual, he, hm⟩ := transform source ends atoms bits remaining
  rw [returned] at he
  cases Result.ok.inj he
  exact hm

end DependentPayload.Transform

/-- info: 'DependentPayload.Transform.charge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Transform.charge

/-- info: 'DependentPayload.Transform.copy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Transform.copy

/-- info: 'DependentPayload.Transform.emit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Transform.emit

/-- info: 'DependentPayload.Transform.rowLoop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Transform.rowLoop

/-- info: 'DependentPayload.Transform.row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Transform.row

/-- info: 'DependentPayload.Transform.lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Transform.lower

/-- info: 'DependentPayload.Transform.product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Transform.product

/-- info: 'DependentPayload.Transform.flip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Transform.flip

/-- info: 'DependentPayload.Transform.fill' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Transform.fill

/-- info: 'DependentPayload.Transform.transform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Transform.transform

/-- info: 'DependentPayload.Transform.returned_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Transform.returned_model
