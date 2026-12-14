import Affectus.Admission

open Aeneas Aeneas.Std Result affectus

set_option backward.isDefEq.respectTransparency false

namespace AffectusProof

abbrev AdmittedCube (source target : Usize) :=
  { raw : cube.CubeMap source target // WellFormed source raw.coordinates }

theorem new_success_iff (source target : Usize)
    (coordinates : Array cube.Coordinate target) (output : cube.CubeMap source target) :
    cube.CubeMap.new source coordinates = ok (.Ok output) ↔
      output.coordinates = coordinates ∧ WellFormed source coordinates := by
  cases output with
  | mk out =>
    rw [new_exact]
    cases bad : coordinates.val.any (invalid source) <;>
      simp [bad, ← any_false_iff, eq_comm]

abbrev CoordinateShape (source : Nat) := Bool ⊕ Fin source

def decodeCoordinate {source : Usize} (coordinate : cube.Coordinate)
    (valid : CoordinateValid source coordinate) : CoordinateShape source.val :=
  match coordinate with
  | .Endpoint value => .inl value
  | .Axis axis => .inr ⟨axis.val, valid⟩

def encodeCoordinate {source : Usize} : CoordinateShape source.val → cube.Coordinate
  | .inl value => .Endpoint value
  | .inr axis => .Axis (Usize.ofNatCore axis.val (Nat.lt_trans axis.isLt source.hmax))

theorem encode_valid {source : Usize} (coordinate : CoordinateShape source.val) :
    CoordinateValid source (encodeCoordinate coordinate) := by
  cases coordinate <;> simp [encodeCoordinate, CoordinateValid, Usize.ofNatCore]

theorem decode_encode {source : Usize} (coordinate : CoordinateShape source.val) :
    decodeCoordinate (encodeCoordinate coordinate) (encode_valid coordinate) = coordinate := by
  cases coordinate <;> simp [decodeCoordinate, encodeCoordinate, Usize.ofNatCore]

theorem encode_decode {source : Usize} (coordinate : cube.Coordinate)
    (valid : CoordinateValid source coordinate) :
    encodeCoordinate (decodeCoordinate coordinate valid) = coordinate := by
  cases coordinate with
  | Endpoint value => rfl
  | Axis axis =>
    simp only [decodeCoordinate, encodeCoordinate]
    congr 1

abbrev CubeShape (source target : Nat) := Fin target → CoordinateShape source

def decodeCube {source target : Usize} (admitted : AdmittedCube source target) :
    CubeShape source.val target.val := fun axis =>
  let coordinates := admitted.val.coordinates
  have bound : axis.val < coordinates.val.length := by
    simpa only [Array.length_eq] using axis.isLt
  decodeCoordinate coordinates.val[axis.val]
    (admitted.property _ (List.getElem_mem bound))

def encodeCube {source target : Usize} (shape : CubeShape source.val target.val) :
    AdmittedCube source target :=
  ⟨⟨⟨List.ofFn (fun axis => encodeCoordinate (shape axis)), by simp⟩⟩, by
    intro coordinate member
    simp only [List.mem_ofFn] at member
    obtain ⟨axis, rfl⟩ := member
    exact encode_valid (shape axis)⟩

theorem decode_encode_cube {source target : Usize} (shape : CubeShape source.val target.val) :
    decodeCube (encodeCube shape) = shape := by
  funext axis
  simp only [decodeCube, encodeCube, List.getElem_ofFn]
  exact decode_encode (shape axis)

theorem encode_decode_cube {source target : Usize} (admitted : AdmittedCube source target) :
    encodeCube (decodeCube admitted) = admitted := by
  apply Subtype.ext
  apply congrArg cube.CubeMap.mk
  apply Subtype.ext
  apply List.ext_getElem
  · simp
  · intro i left right
    simp only [List.getElem_ofFn, decodeCube]
    exact encode_decode _ _

def cubeEquiv (source target : Usize) :
    AdmittedCube source target ≃ CubeShape source.val target.val where
  toFun := decodeCube
  invFun := encodeCube
  left_inv := encode_decode_cube
  right_inv := decode_encode_cube

def AdmittedCube.ofSuccess {source target : Usize}
    (coordinates : Array cube.Coordinate target) (output : cube.CubeMap source target)
    (success : cube.CubeMap.new source coordinates = ok (.Ok output)) :
    AdmittedCube source target :=
  ⟨output, by
    obtain ⟨same, valid⟩ := (new_success_iff source target coordinates output).mp success
    simpa only [same] using valid⟩

theorem encoded_new_accepts {source target : Usize} (shape : CubeShape source.val target.val) :
    cube.CubeMap.new source (encodeCube shape).val.coordinates = ok (.Ok (encodeCube shape).val) :=
  (new_success_iff _ _ _ _).mpr ⟨rfl, (encodeCube shape).property⟩

theorem success_recovers_input {source target : Usize}
    (coordinates : Array cube.Coordinate target) (output : cube.CubeMap source target)
    (success : cube.CubeMap.new source coordinates = ok (.Ok output)) :
    (encodeCube (decodeCube (AdmittedCube.ofSuccess coordinates output success))).val.coordinates =
      coordinates := by
  rw [encode_decode_cube]
  exact ((new_success_iff _ _ _ _).mp success).left

theorem raw_invalid_exists (source : Usize) :
    ∃ raw : cube.CubeMap source (Usize.ofNat 1), ¬ WellFormed source raw.coordinates := by
  refine ⟨⟨Array.make (Usize.ofNat 1) [.Axis source]⟩, ?_⟩
  simp [WellFormed, CoordinateValid, Array.make]

theorem zero_target_unique (source : Usize)
    (left right : AdmittedCube source (Usize.ofNat 0)) : left = right := by
  apply (cubeEquiv source (Usize.ofNat 0)).injective
  funext axis
  exact Fin.elim0 axis

theorem zero_source_endpoints (target : Usize)
    (admitted : AdmittedCube (Usize.ofNat 0) target) (axis : Fin target.val) :
    ∃ value, decodeCube admitted axis = .inl value := by
  cases term : decodeCube admitted axis with
  | inl value => exact ⟨value, rfl⟩
  | inr impossible => exact Fin.elim0 impossible

end AffectusProof

-- Exact axiom guards.

/-- info: 'AffectusProof.AdmittedCube' does not depend on any axioms -/
#guard_msgs in
#print axioms AffectusProof.AdmittedCube

/-- info: 'AffectusProof.new_success_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AffectusProof.new_success_iff

/-- info: 'AffectusProof.CoordinateShape' does not depend on any axioms -/
#guard_msgs in
#print axioms AffectusProof.CoordinateShape

/-- info: 'AffectusProof.decodeCoordinate' does not depend on any axioms -/
#guard_msgs in
#print axioms AffectusProof.decodeCoordinate

/-- info: 'AffectusProof.encodeCoordinate' depends on axioms: [propext] -/
#guard_msgs in
#print axioms AffectusProof.encodeCoordinate

/-- info: 'AffectusProof.encode_valid' depends on axioms: [propext] -/
#guard_msgs in
#print axioms AffectusProof.encode_valid

/-- info: 'AffectusProof.decode_encode' depends on axioms: [propext] -/
#guard_msgs in
#print axioms AffectusProof.decode_encode

/-- info: 'AffectusProof.encode_decode' depends on axioms: [propext] -/
#guard_msgs in
#print axioms AffectusProof.encode_decode

/-- info: 'AffectusProof.CubeShape' does not depend on any axioms -/
#guard_msgs in
#print axioms AffectusProof.CubeShape

/-- info: 'AffectusProof.decodeCube' depends on axioms: [propext] -/
#guard_msgs in
#print axioms AffectusProof.decodeCube

/-- info: 'AffectusProof.encodeCube' depends on axioms: [propext] -/
#guard_msgs in
#print axioms AffectusProof.encodeCube

/-- info: 'AffectusProof.decode_encode_cube' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms AffectusProof.decode_encode_cube

/-- info: 'AffectusProof.encode_decode_cube' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms AffectusProof.encode_decode_cube

/-- info: 'AffectusProof.cubeEquiv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms AffectusProof.cubeEquiv

/-- info: 'AffectusProof.AdmittedCube.ofSuccess' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AffectusProof.AdmittedCube.ofSuccess

/-- info: 'AffectusProof.encoded_new_accepts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AffectusProof.encoded_new_accepts

/-- info: 'AffectusProof.success_recovers_input' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AffectusProof.success_recovers_input

/-- info: 'AffectusProof.raw_invalid_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AffectusProof.raw_invalid_exists

/-- info: 'AffectusProof.zero_target_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AffectusProof.zero_target_unique

/-- info: 'AffectusProof.zero_source_endpoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AffectusProof.zero_source_endpoints
