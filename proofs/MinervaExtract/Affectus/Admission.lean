import Affectus.Funs

open Aeneas Aeneas.Std Result ControlFlow WP affectus

set_option backward.isDefEq.respectTransparency false

namespace AffectusProof

def invalid (source : Usize) : cube.Coordinate → Bool
  | .Endpoint _ => false
  | .Axis axis => decide (axis ≥ source)

theorem scan_exact (source target : Usize) (coordinates : Array cube.Coordinate target)
    (index : Usize) :
    cube.CubeMap.new_loop source coordinates index =
      ok (if (coordinates.val.drop index.val).any (invalid source)
        then .Err () else .Ok ⟨coordinates⟩) := by
  rw [cube.CubeMap.new_loop, loop.eq_1]
  simp only [cube.CubeMap.new_loop.body]
  by_cases within : index < target
  · have bound : index.val < coordinates.val.length := by simpa using within
    obtain ⟨term, indexed, rfl⟩ := spec_imp_exists (Array.index_usize_spec coordinates index bound)
    obtain ⟨next, increment, nextValue⟩ :=
      spec_imp_exists (Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
    have nextVal : next.val = index.val + 1 := by simpa using nextValue
    have tail := scan_exact source target coordinates next
    rw [List.drop_eq_getElem_cons bound]
    simp only [List.any_cons]
    simp only [if_pos within, indexed, bind_tc_ok]
    cases termEq : coordinates.val[index.val] with
    | Endpoint value =>
      simp only [invalid, Bool.false_or, increment, bind_tc_ok, Bool.false_eq_true, if_false]
      simpa only [cube.CubeMap.new_loop, cube.CubeMap.new_loop.body, nextVal] using tail
    | Axis axis =>
      by_cases bad : axis ≥ source
      · simp [invalid, bad]
      · simp only [if_neg bad, invalid, decide_eq_false bad, Bool.false_or,
          increment, bind_tc_ok, Bool.false_eq_true, if_false]
        simpa only [cube.CubeMap.new_loop, cube.CubeMap.new_loop.body, nextVal] using tail
  · simp [within, List.drop_of_length_le (by simpa using within : coordinates.val.length ≤ index.val)]
termination_by target.val - index.val
decreasing_by scalar_tac

theorem new_exact (source target : Usize) (coordinates : Array cube.Coordinate target) :
    cube.CubeMap.new source coordinates =
      ok (if coordinates.val.any (invalid source) then .Err () else .Ok ⟨coordinates⟩) := by
  simpa [cube.CubeMap.new] using scan_exact source target coordinates 0#usize

def CoordinateValid (source : Usize) : cube.Coordinate → Prop
  | .Endpoint _ => True
  | .Axis axis => axis.val < source.val

def WellFormed (source : Usize) {target : Usize}
    (coordinates : Array cube.Coordinate target) : Prop :=
  ∀ coordinate ∈ coordinates.val, CoordinateValid source coordinate

theorem invalid_false_iff (source : Usize) (coordinate : cube.Coordinate) :
    invalid source coordinate = false ↔ CoordinateValid source coordinate := by
  cases coordinate <;> simp [invalid, CoordinateValid]

theorem any_false_iff (source : Usize) {target : Usize}
    (coordinates : Array cube.Coordinate target) :
    coordinates.val.any (invalid source) = false ↔ WellFormed source coordinates := by
  simp [WellFormed, List.any_eq_false, invalid_false_iff]

end AffectusProof

/-- info: 'AffectusProof.invalid' does not depend on any axioms -/
#guard_msgs in
#print axioms AffectusProof.invalid

/-- info: 'AffectusProof.scan_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AffectusProof.scan_exact

/-- info: 'AffectusProof.new_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AffectusProof.new_exact

/-- info: 'AffectusProof.CoordinateValid' does not depend on any axioms -/
#guard_msgs in
#print axioms AffectusProof.CoordinateValid

/-- info: 'AffectusProof.WellFormed' does not depend on any axioms -/
#guard_msgs in
#print axioms AffectusProof.WellFormed

/-- info: 'AffectusProof.invalid_false_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms AffectusProof.invalid_false_iff

/-- info: 'AffectusProof.any_false_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms AffectusProof.any_false_iff

/-- info: 'affectus.cube.CubeMap.new_loop.body' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms affectus.cube.CubeMap.new_loop.body

/-- info: 'affectus.cube.CubeMap.new_loop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms affectus.cube.CubeMap.new_loop

/-- info: 'affectus.cube.CubeMap.new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms affectus.cube.CubeMap.new

/-- info: 'affectus.cube.CubeMap.impl.coordinates' does not depend on any axioms -/
#guard_msgs in
#print axioms affectus.cube.CubeMap.impl.coordinates

/-- info: 'affectus.cube.CubeMap.apply_loop.body' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms affectus.cube.CubeMap.apply_loop.body

/-- info: 'affectus.cube.CubeMap.apply_loop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms affectus.cube.CubeMap.apply_loop

/-- info: 'affectus.cube.CubeMap.apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms affectus.cube.CubeMap.apply

/-- info: 'affectus.cube.CubeMap.then_loop.body' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms affectus.cube.CubeMap.then_loop.body

/-- info: 'affectus.cube.CubeMap.then_loop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms affectus.cube.CubeMap.then_loop

/-- info: 'affectus.cube.CubeMap.then' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms affectus.cube.CubeMap.then

/-- info: 'affectus.cube.CubeMap.identity_loop.body' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms affectus.cube.CubeMap.identity_loop.body

/-- info: 'affectus.cube.CubeMap.identity_loop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms affectus.cube.CubeMap.identity_loop

/-- info: 'affectus.cube.CubeMap.identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms affectus.cube.CubeMap.identity
