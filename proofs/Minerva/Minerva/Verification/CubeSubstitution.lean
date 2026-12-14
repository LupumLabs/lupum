import Minerva.Verification.Cube
import Desc.SubstitutionEvaluation

/-! Exact cube-coordinate tables at the existing generated Desc substitution boundary.
Tables retain target order and repeated axes at every representable Usize dimension.
The agreement concerns separately generated operations, not a new native adapter,
dynamic callback execution, native custody or a whole-program semantic model. -/

namespace Minerva.Verification.CubeSubstitution

open Aeneas Aeneas.Std Result affectus affectio AffectusProof

/-- Every source coordinate is copied into the existing Desc term syntax. -/
def coordinate : cube.Coordinate → desc.Term
  | .Endpoint bit => .Constant bit
  | .Axis axis => .Axis axis

/-- One term per target axis, preserving the actual raw array's order and repetitions. -/
def table {source target : Usize} (map : cube.CubeMap source target) : Slice desc.Term :=
  ⟨map.coordinates.val.map coordinate, by
    simpa only [List.length_map, Array.to_slice] using map.coordinates.to_slice.property⟩

theorem table_length {source target : Usize} (map : cube.CubeMap source target) :
    (table map).val.length = target.val := by simp [table]

theorem table_substitution {source target : Usize} (map : AdmittedCube source target) :
    Desc.Substitution source target (table map.val) := by
  refine ⟨table_length map.val, ?_⟩
  intro term member
  obtain ⟨original, inside, rfl⟩ := List.mem_map.mp member
  have valid := map.property original inside
  cases original with
  | Endpoint bit => rfl
  | Axis axis => exact decide_eq_true valid

/-- Public constructor success supplies the invariant and keeps the entire original array. -/
theorem constructor_table {source target : Usize} (coordinates : Array cube.Coordinate target)
    (output : cube.CubeMap source target)
    (returned : cube.CubeMap.new source coordinates = ok (.Ok output)) :
    (table output).val = coordinates.val.map coordinate ∧
      Desc.Substitution source target (table output) := by
  have fields := (new_success_iff source target coordinates output).mp returned
  exact ⟨by simp only [table, fields.1],
    table_substitution (AdmittedCube.ofSuccess coordinates output returned)⟩

/-- The existing finite-array result, computed from the admitted map's actual coordinates. -/
def applied {source target : Usize} (map : AdmittedCube source target)
    (values : Array Bool source) : Array Bool target :=
  tabulate target (fun axis => evalCoordinate (decodeCube map axis) values)

theorem apply_exact {source target : Usize} (map : AdmittedCube source target)
    (values : Array Bool source) :
    cube.CubeMap.apply map.val values = ok (applied map values) := by
  simpa only [encode_decode_cube, applied] using apply_correct (decodeCube map) values

private theorem coordinate_value {source : Usize} (values : Array Bool source)
    (term : cube.Coordinate) (valid : CoordinateValid source term)
    (fits : Desc.coordinateFits values.to_slice.val.length (coordinate term) = true) :
    Desc.coordinateValue values.to_slice (coordinate term) fits =
      evalCoordinate (decodeCoordinate term valid) values := by
  cases term <;> rfl

/-- Desc evaluation of the ordered table is exactly the actual cube application's environment. -/
theorem environment_applied {source target : Usize} (map : AdmittedCube source target)
    (values : Array Bool source) :
    (table_substitution map).environment values.to_slice (by simp [Array.to_slice]) =
      (applied map values).to_slice := by
  apply Subtype.ext
  apply List.ext_getElem
  · simp [Desc.Substitution.environment, table, applied, tabulate, Array.to_slice]
  · intro index left right
    have bound : index < target.val := by
      simpa [Desc.Substitution.environment, table] using left
    have inside : index < map.val.coordinates.val.length := by
      simpa only [Array.length_eq] using bound
    simp only [Desc.Substitution.environment, table, List.getElem_pmap, List.getElem_map,
      applied, tabulate, Array.to_slice, List.getElem_ofFn]
    exact coordinate_value values map.val.coordinates.val[index]
      (map.property _ (List.getElem_mem inside)) (by
        simpa only [Array.to_slice, Array.length_eq] using
          (table_substitution map).coordinates _
            (List.mem_map.mpr ⟨_, List.getElem_mem inside, rfl⟩))

theorem environment_of_apply {source target : Usize} (map : AdmittedCube source target)
    (values : Array Bool source) (output : Array Bool target)
    (returned : cube.CubeMap.apply map.val values = ok output) :
    (table_substitution map).environment values.to_slice (by simp [Array.to_slice]) =
      output.to_slice := by
  have same := Result.ok.inj (returned.symm.trans (apply_exact map values))
  rw [same]
  exact environment_applied map values

/-- Both actual Desc entry points commute with cube substitution as complete Results.
The constructor premise derives source scope; no readiness or desired execution law is supplied. -/
theorem reindex_execution {source : Usize} {program : desc.Program}
    (map : AdmittedCube source program.arity)
    (admitted : desc.Program.new program.arity program.steps = ok (.Ok program))
    (values : Array Bool source) :
    ∃ mapped,
      desc.Program.reindex program source (table map.val) = ok (.Ok mapped) ∧
      desc.Program.new mapped.arity mapped.steps = ok (.Ok mapped) ∧
      (∀ state, desc.evaluate mapped values.to_slice state = (do
        let target ← cube.CubeMap.apply map.val values
        desc.evaluate program target.to_slice state)) ∧
      (∀ store handle, desc.Store.run store mapped handle values.to_slice = (do
        let target ← cube.CubeMap.apply map.val values
        desc.Store.run store program handle target.to_slice)) := by
  have substitution := table_substitution map
  obtain ⟨mapped, reindexed, represented⟩ := Desc.reindex_ok substitution
  refine ⟨mapped, reindexed, Desc.reindex_admitted admitted substitution represented, ?_, ?_⟩
  · intro state
    rw [apply_exact, bind_tc_ok]
    have equation := Desc.evaluate_reindex substitution (Desc.admitted_scoped admitted) represented
      values.to_slice (by simp [Array.to_slice]) state
    rw [environment_applied] at equation
    exact equation
  · intro store handle
    rw [apply_exact, bind_tc_ok]
    have equation := Desc.store_run_reindex substitution (Desc.admitted_scoped admitted) represented
      values.to_slice (by simp [Array.to_slice]) store handle
    rw [environment_applied] at equation
    exact equation

theorem identity_table (size : Usize) :
    ∃ output, cube.CubeMap.identity size = ok output ∧
      (table output).val = List.ofFn (fun axis : Fin size.val =>
        desc.Term.Axis (Usize.ofNatCore axis.val (Nat.lt_trans axis.isLt size.hmax))) := by
  refine ⟨_, identity_correct size, ?_⟩
  simp only [table, encodeCube, List.map_ofFn]
  congr 1

private theorem coordinate_reindex_encoded {source target : Usize}
    (first : CubeShape source.val target.val) (term : CoordinateShape target.val) :
    Desc.reindexTerm (table (encodeCube first).val) (coordinate (encodeCoordinate term)) =
      coordinate (encodeCoordinate (composeCoordinate first term)) := by
  cases term with
  | inl bit => rfl
  | inr axis =>
    simp [Desc.reindexTerm, encodeCoordinate, coordinate, table, encodeCube,
      List.map_ofFn, composeCoordinate]

private theorem table_comp_encoded {source target finish : Usize}
    (first : CubeShape source.val target.val) (second : CubeShape target.val finish.val) :
    (table (encodeCube (fun axis => composeCoordinate first (second axis))).val).val =
      (table (encodeCube second).val).val.map (Desc.reindexTerm (table (encodeCube first).val)) := by
  have pointwise :
      (fun axis => coordinate (encodeCoordinate (composeCoordinate first (second axis)))) =
        (fun axis => Desc.reindexTerm (table (encodeCube first).val)
          (coordinate (encodeCoordinate (second axis)))) := by
    funext axis
    exact (coordinate_reindex_encoded first (second axis)).symm
  simpa only [table, encodeCube, List.map_ofFn, Function.comp_def] using
    congrArg List.ofFn pointwise

/-- First source→middle, then middle→target. Desc substitutes the first table into the second. -/
theorem then_table {source middle target : Usize}
    (first : AdmittedCube source middle) (second : AdmittedCube middle target) :
    ∃ composed : AdmittedCube source target,
      cube.CubeMap.then first.val second.val = ok composed.val ∧
      (table composed.val).val =
        (table second.val).val.map (Desc.reindexTerm (table first.val)) := by
  refine ⟨encodeCube (fun axis => composeCoordinate (decodeCube first) (decodeCube second axis)),
    ?_, ?_⟩
  · simpa only [encode_decode_cube] using then_correct (decodeCube first) (decodeCube second)
  · simpa only [encode_decode_cube] using table_comp_encoded (decodeCube first) (decodeCube second)

end Minerva.Verification.CubeSubstitution

/-- info: 'Minerva.Verification.CubeSubstitution.coordinate' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.CubeSubstitution.coordinate

/-- info: 'Minerva.Verification.CubeSubstitution.table' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.CubeSubstitution.table

/-- info: 'Minerva.Verification.CubeSubstitution.table_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.CubeSubstitution.table_length

/-- info: 'Minerva.Verification.CubeSubstitution.table_substitution' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.CubeSubstitution.table_substitution

/-- info: 'Minerva.Verification.CubeSubstitution.constructor_table' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.CubeSubstitution.constructor_table

/-- info: 'Minerva.Verification.CubeSubstitution.applied' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.CubeSubstitution.applied

/-- info: 'Minerva.Verification.CubeSubstitution.apply_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.CubeSubstitution.apply_exact

/-- info: 'Minerva.Verification.CubeSubstitution.environment_applied' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.CubeSubstitution.environment_applied

/-- info: 'Minerva.Verification.CubeSubstitution.environment_of_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.CubeSubstitution.environment_of_apply

/-- info: 'Minerva.Verification.CubeSubstitution.reindex_execution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.CubeSubstitution.reindex_execution

/-- info: 'Minerva.Verification.CubeSubstitution.identity_table' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.CubeSubstitution.identity_table

/-- info: 'Minerva.Verification.CubeSubstitution.then_table' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.CubeSubstitution.then_table
