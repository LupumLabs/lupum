import Affectus.Model

open Aeneas Aeneas.Std Result ControlFlow WP affectus

set_option backward.isDefEq.respectTransparency false

namespace AffectusProof

def read {α : Type} {size : Usize} (values : Array α size) (axis : Fin size.val) : α :=
  values.val[axis.val]'(by simpa only [Array.length_eq] using axis.isLt)

def tabulate {α : Type} (size : Usize) (f : Fin size.val → α) : Array α size :=
  ⟨List.ofFn f, by simp⟩

theorem prefix_step {α : Type} {size : Usize} (output : Array α size)
    (f : Fin size.val → α) (index : Usize) (within : index.val < size.val)
    (processed : ∀ axis, axis.val < index.val → read output axis = f axis) :
    ∀ axis, axis.val < index.val + 1 →
      read (output.set index (f ⟨index.val, within⟩)) axis = f axis := by
  intro axis earlier
  by_cases same : index.val = axis.val
  · simp [read, same]
  · have before : axis.val < index.val := by omega
    simpa [read, Array.set, List.getElem_set, same] using processed axis before

theorem prefix_done {α : Type} {size : Usize} (output : Array α size)
    (f : Fin size.val → α) (index : Usize) (finished : size.val ≤ index.val)
    (processed : ∀ axis, axis.val < index.val → read output axis = f axis) :
    output = tabulate size f := by
  apply Subtype.ext
  apply List.ext_getElem
  · simp [tabulate]
  · intro i hi hj
    have axis : i < size.val := by simpa using hi
    simpa [read, tabulate] using processed ⟨i, axis⟩ (by omega)

def evalCoordinate {source : Usize} (term : CoordinateShape source.val)
    (values : Array Bool source) : Bool :=
  match term with
  | .inl value => value
  | .inr axis => read values axis

theorem apply_loop_correct {source target : Usize} (shape : CubeShape source.val target.val)
    (values : Array Bool source) (output : Array Bool target) (index : Usize)
    (processed : ∀ axis, axis.val < index.val →
      read output axis = evalCoordinate (shape axis) values) :
    cube.CubeMap.apply_loop (encodeCube shape).val values output index =
      ok (tabulate target (fun axis => evalCoordinate (shape axis) values)) := by
  rw [cube.CubeMap.apply_loop, loop.eq_1]
  by_cases within : index < target
  · have bound : index.val < target.val := within
    obtain ⟨term, indexed, rfl⟩ := spec_imp_exists
      (Array.index_usize_spec (encodeCube shape).val.coordinates index (by simpa using bound))
    have indexedShape : Array.index_usize (encodeCube shape).val.coordinates index =
        ok (encodeCoordinate (shape ⟨index.val, bound⟩)) := by
      simpa only [encodeCube, List.getElem_ofFn] using indexed
    obtain ⟨updated, updatedEq, rfl⟩ := spec_imp_exists
      (Array.update_spec output index (evalCoordinate (shape ⟨index.val, bound⟩) values)
        (by simpa using bound))
    obtain ⟨next, increment, nextValue⟩ :=
      spec_imp_exists (Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
    have nextVal : next.val = index.val + 1 := by simpa using nextValue
    have tail := apply_loop_correct shape values
      (output.set index (evalCoordinate (shape ⟨index.val, bound⟩) values)) next
      (by simpa only [nextVal] using prefix_step output _ index bound processed)
    have stepped : cube.CubeMap.apply_loop.body (encodeCube shape).val values output index =
        ok (.cont (output.set index (evalCoordinate (shape ⟨index.val, bound⟩) values), next)) := by
      cases termEq : shape ⟨index.val, bound⟩ with
      | inl value =>
        simp only [termEq, evalCoordinate] at updatedEq
        simp only [cube.CubeMap.apply_loop.body, if_pos within, indexedShape, bind_tc_ok,
          termEq, encodeCoordinate, evalCoordinate]
        simp only [updatedEq, bind_tc_ok, increment]
      | inr axis =>
        obtain ⟨value, sourceIndexed, rfl⟩ := spec_imp_exists
          (Array.index_usize_spec values
            (Usize.ofNatCore axis.val (Nat.lt_trans axis.isLt source.hmax)) (by simp))
        have sourceRead : Array.index_usize values
            (Usize.ofNatCore axis.val (Nat.lt_trans axis.isLt source.hmax)) = ok (read values axis) := by
          simpa [read, Usize.ofNatCore] using sourceIndexed
        simp only [termEq, evalCoordinate] at updatedEq
        simp only [cube.CubeMap.apply_loop.body, if_pos within, indexedShape, bind_tc_ok,
          termEq, encodeCoordinate, evalCoordinate]
        rw [sourceRead]
        simp only [bind_tc_ok, updatedEq, increment]
    simpa only [stepped, cube.CubeMap.apply_loop] using tail
  · simp [cube.CubeMap.apply_loop.body, within, prefix_done output _ index (by scalar_tac) processed]
termination_by target.val - index.val
decreasing_by scalar_tac

theorem apply_correct {source target : Usize} (shape : CubeShape source.val target.val)
    (values : Array Bool source) :
    cube.CubeMap.apply (encodeCube shape).val values =
      ok (tabulate target (fun axis => evalCoordinate (shape axis) values)) := by
  apply apply_loop_correct
  intro axis earlier
  simp at earlier

def composeCoordinate {source target : Usize} (shape : CubeShape source.val target.val)
    (term : CoordinateShape target.val) : CoordinateShape source.val :=
  match term with
  | .inl value => .inl value
  | .inr axis => shape axis

theorem then_loop_correct {source target finish : Usize}
    (shape : CubeShape source.val target.val) (nextShape : CubeShape target.val finish.val)
    (output : Array cube.Coordinate finish) (index : Usize)
    (processed : ∀ axis, axis.val < index.val →
      read output axis = encodeCoordinate (composeCoordinate shape (nextShape axis))) :
    cube.CubeMap.then_loop (encodeCube shape).val (encodeCube nextShape).val output index =
      ok (tabulate finish (fun axis => encodeCoordinate (composeCoordinate shape (nextShape axis)))) := by
  rw [cube.CubeMap.then_loop, loop.eq_1]
  by_cases within : index < finish
  · have bound : index.val < finish.val := within
    obtain ⟨term, indexed, rfl⟩ := spec_imp_exists
      (Array.index_usize_spec (encodeCube nextShape).val.coordinates index (by simpa using bound))
    have indexedShape : Array.index_usize (encodeCube nextShape).val.coordinates index =
        ok (encodeCoordinate (nextShape ⟨index.val, bound⟩)) := by
      simpa only [encodeCube, List.getElem_ofFn] using indexed
    obtain ⟨updated, updatedEq, rfl⟩ := spec_imp_exists
      (Array.update_spec output index (encodeCoordinate (composeCoordinate shape (nextShape ⟨index.val, bound⟩)))
        (by simpa using bound))
    obtain ⟨next, increment, nextValue⟩ :=
      spec_imp_exists (Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
    have nextVal : next.val = index.val + 1 := by simpa using nextValue
    have tail := then_loop_correct shape nextShape
      (output.set index (encodeCoordinate (composeCoordinate shape (nextShape ⟨index.val, bound⟩)))) next
      (by simpa only [nextVal] using prefix_step output _ index bound processed)
    have stepped : cube.CubeMap.then_loop.body (encodeCube nextShape).val (encodeCube shape).val output index =
        ok (.cont ((encodeCube shape).val,
          output.set index (encodeCoordinate (composeCoordinate shape (nextShape ⟨index.val, bound⟩))), next)) := by
      cases termEq : nextShape ⟨index.val, bound⟩ with
      | inl value =>
        simp [termEq, composeCoordinate, encodeCoordinate] at updatedEq
        simp only [cube.CubeMap.then_loop.body, if_pos within, indexedShape, bind_tc_ok,
          termEq, encodeCoordinate, composeCoordinate]
        change (do
          let a ← output.update index (.Endpoint value)
          let i ← index + 1#usize
          (ok (cont ((encodeCube shape).val, a, i)) : Result (ControlFlow _ (Array cube.Coordinate finish)))) = _
        rw [updatedEq]
        simp [increment]
      | inr axis =>
        obtain ⟨value, sourceIndexed, rfl⟩ := spec_imp_exists
          (Array.index_usize_spec (encodeCube shape).val.coordinates
            (Usize.ofNatCore axis.val (Nat.lt_trans axis.isLt target.hmax)) (by simp))
        have sourceShape : Array.index_usize (encodeCube shape).val.coordinates
            (Usize.ofNatCore axis.val (Nat.lt_trans axis.isLt target.hmax)) =
            ok (encodeCoordinate (shape axis)) := by
          simpa [encodeCube, Usize.ofNatCore] using sourceIndexed
        simp [termEq, composeCoordinate] at updatedEq
        simp only [cube.CubeMap.then_loop.body, if_pos within, indexedShape, bind_tc_ok,
          termEq, encodeCoordinate, composeCoordinate]
        rw [sourceShape]
        simp only [bind_tc_ok]
        change (do
          let a ← output.update index (encodeCoordinate (shape axis))
          let i ← index + 1#usize
          (ok (cont ((encodeCube shape).val, a, i)) : Result (ControlFlow _ (Array cube.Coordinate finish)))) = _
        rw [updatedEq]
        simp [increment, encodeCoordinate]
    simpa only [stepped, cube.CubeMap.then_loop] using tail
  · simp [cube.CubeMap.then_loop.body, within, prefix_done output _ index (by scalar_tac) processed]
termination_by finish.val - index.val
decreasing_by scalar_tac

theorem then_correct {source target finish : Usize}
    (shape : CubeShape source.val target.val) (nextShape : CubeShape target.val finish.val) :
    cube.CubeMap.then (encodeCube shape).val (encodeCube nextShape).val =
      ok (encodeCube (fun axis => composeCoordinate shape (nextShape axis))).val := by
  have result := then_loop_correct shape nextShape (Array.repeat finish (.Endpoint false)) 0#usize
    (by intro axis earlier; simp at earlier)
  simp only [cube.CubeMap.then, result, bind_tc_ok]
  rfl

theorem identity_loop_correct (size : Usize) (output : Array cube.Coordinate size) (index : Usize)
    (processed : ∀ axis, axis.val < index.val →
      read output axis = encodeCoordinate (source := size) (.inr axis)) :
    cube.CubeMap.identity_loop output index =
      ok (tabulate size (fun axis => encodeCoordinate (source := size) (.inr axis))) := by
  rw [cube.CubeMap.identity_loop, loop.eq_1]
  simp only [cube.CubeMap.identity_loop.body]
  by_cases within : index < size
  · have bound : index.val < size.val := within
    have encoded : encodeCoordinate (source := size) (.inr ⟨index.val, bound⟩) =
        cube.Coordinate.Axis index := by simp only [encodeCoordinate]; congr 1
    obtain ⟨updated, updatedEq, rfl⟩ := spec_imp_exists
      (Array.update_spec output index (cube.Coordinate.Axis index) (by simpa using bound))
    obtain ⟨next, increment, nextValue⟩ :=
      spec_imp_exists (Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
    have nextVal : next.val = index.val + 1 := by simpa using nextValue
    have tail := identity_loop_correct size (output.set index (.Axis index)) next
      (by simpa only [nextVal, encoded] using
        prefix_step output (fun axis => encodeCoordinate (source := size) (.inr axis)) index bound processed)
    simp only [if_pos within, updatedEq, bind_tc_ok, increment]
    simpa only [cube.CubeMap.identity_loop, cube.CubeMap.identity_loop.body] using tail
  · simp [within, prefix_done output _ index (by scalar_tac) processed]
termination_by size.val - index.val
decreasing_by scalar_tac

theorem identity_correct (size : Usize) :
    cube.CubeMap.identity size = ok (encodeCube (source := size) (target := size) Sum.inr).val := by
  have result := identity_loop_correct size (Array.repeat size (.Endpoint false)) 0#usize
    (by intro axis earlier; simp at earlier)
  simp only [cube.CubeMap.identity, result, bind_tc_ok]
  rfl

end AffectusProof

/-- info: 'AffectusProof.read' depends on axioms: [propext] -/
#guard_msgs in
#print axioms AffectusProof.read

/-- info: 'AffectusProof.tabulate' depends on axioms: [propext] -/
#guard_msgs in
#print axioms AffectusProof.tabulate

/-- info: 'AffectusProof.prefix_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms AffectusProof.prefix_step

/-- info: 'AffectusProof.prefix_done' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms AffectusProof.prefix_done

/-- info: 'AffectusProof.evalCoordinate' depends on axioms: [propext] -/
#guard_msgs in
#print axioms AffectusProof.evalCoordinate

/-- info: 'AffectusProof.apply_loop_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AffectusProof.apply_loop_correct

/-- info: 'AffectusProof.apply_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AffectusProof.apply_correct

/-- info: 'AffectusProof.composeCoordinate' does not depend on any axioms -/
#guard_msgs in
#print axioms AffectusProof.composeCoordinate

/-- info: 'AffectusProof.then_loop_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AffectusProof.then_loop_correct

/-- info: 'AffectusProof.then_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AffectusProof.then_correct

/-- info: 'AffectusProof.identity_loop_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AffectusProof.identity_loop_correct

/-- info: 'AffectusProof.identity_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AffectusProof.identity_correct
