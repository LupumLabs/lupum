import Minerva.Verification.CubeSubstitution
import Desc.SourceSubstitution

/-! Lossless cube specialization at the existing bounded owned-source interface.
U8 representation and the public source-arity bound of eight remain distinct.
Both stages see substituted inputs; the continuation uses the actual returned
cursor. Readiness is supplied independently; no native adapter is introduced. -/

namespace Minerva.Verification.CubeOwnedSubstitution

open Aeneas Aeneas.Std Result affectus affectio vav_core AffectusProof

/-- Widen by the exact natural value, with no modular conversion. -/
def widen (value : U8) : Usize :=
  Usize.ofNatCore value.val (by have := value.hmax; scalar_tac)

theorem widen_val (value : U8) : (widen value).val = value.val := rfl

/-- An admitted source axis is strictly below the U8 dimension, so narrowing is lossless. -/
def coordinate (source : U8) : CoordinateShape source.val → owned.Pure
  | .inl bit => .Constant bit
  | .inr axis => .Parameter (U8.ofNatCore axis.val (Nat.lt_trans axis.isLt source.hmax))

/-- Read each actual target coordinate in order, retaining constants and repeated axes. -/
def table {source target : U8} (map : AdmittedCube (widen source) (widen target)) :
    Slice owned.Pure :=
  ⟨List.ofFn (fun axis => coordinate source (decodeCube map axis)), by
    have bound := map.val.coordinates.to_slice.property
    simpa only [Array.to_slice, Array.length_eq, List.length_ofFn] using bound⟩

theorem table_length {source target : U8}
    (map : AdmittedCube (widen source) (widen target)) :
    (table map).val.length = target.val := by simp [table, widen_val]

theorem table_substitution {source target : U8}
    (map : AdmittedCube (widen source) (widen target)) (bound : source.val ≤ 8) :
    Vav.Owned.Substitution source target (table map) := by
  refine ⟨bound, table_length map, ?_⟩
  intro term member
  obtain ⟨axis, rfl⟩ := List.mem_ofFn.mp member
  cases decodeCube map axis <;> simp [coordinate, Vav.Owned.PureScoped]

def toDesc : owned.Pure → desc.Term
  | .Constant bit => .Constant bit
  | .Parameter axis => .Axis (widen axis)

private theorem coordinate_toDesc (source : U8) (term : CoordinateShape source.val) :
    toDesc (coordinate source term) =
      CubeSubstitution.coordinate (encodeCoordinate (source := widen source) term) := by
  cases term with
  | inl bit => rfl
  | inr axis =>
    change desc.Term.Axis (widen (U8.ofNatCore axis.val _)) =
      desc.Term.Axis (Usize.ofNatCore axis.val _)
    congr 1

/-- The two tables are encodings for existing consumers of the same complete coordinate array. -/
theorem table_toDesc {source target : U8}
    (map : AdmittedCube (widen source) (widen target)) :
    (table map).val.map toDesc = (CubeSubstitution.table map.val).val := by
  have represented := congrArg
    (fun value : AdmittedCube (widen source) (widen target) =>
      (CubeSubstitution.table value.val).val) (encode_decode_cube map)
  rw [← represented]
  simp only [table, encodeCube, CubeSubstitution.table, List.map_ofFn]
  apply congrArg List.ofFn
  funext axis
  exact coordinate_toDesc source (decodeCube map axis)

private theorem coordinate_scoped (source : U8) (term : CoordinateShape source.val) :
    Vav.Owned.PureScoped source.val (coordinate source term) := by
  cases term <;> simp [coordinate, Vav.Owned.PureScoped]

private theorem coordinate_value (source : U8) (values : Array Bool (widen source))
    (term : CoordinateShape source.val) :
    Desc.Source.pureValue (AffectusProof.read values) (coordinate source term)
        (coordinate_scoped source term) =
      evalCoordinate (source := widen source) term values := by
  cases term <;> rfl

theorem inputImage_applied {source target : U8}
    (map : AdmittedCube (widen source) (widen target)) (bound : source.val ≤ 8)
    (values : Array Bool (widen source)) :
    Desc.Source.inputImage (table_substitution map bound) (read values) =
      read (CubeSubstitution.applied map values) := by
  funext axis
  simp only [Desc.Source.inputImage, table, CubeSubstitution.applied, tabulate,
    AffectusProof.read, List.getElem_ofFn]
  exact coordinate_value source values _

/-- The public owned checker retains its independent bound of eight, even for constant tables. -/
theorem check_table {source target : U8}
    (map : AdmittedCube (widen source) (widen target)) :
    owned.check_substitution source target (table map) =
      ok (if source.val ≤ 8 then .Ok () else .Err .SourceArity) := by
  by_cases bound : source.val ≤ 8
  · obtain ⟨result, returned, accepted⟩ := Vav.Owned.substitution_check source target (table map)
    rw [accepted.mpr (table_substitution map bound)] at returned
    simpa only [if_pos bound] using returned
  · have tooWide : source > 8#u8 := by simpa using Nat.lt_of_not_ge bound
    simp [owned.check_substitution, tooWide, bound]

/-- Both dimensions retain their actual public bounds; reindexing supplies a new admitted source. -/
theorem reindex_admission {rawSource : owned.Source} (checked : Desc.Source.Checked rawSource)
    {source : U8} (map : AdmittedCube (widen source) (widen checked.program.arity))
    (bound : source.val ≤ 8) :
    checked.program.arity.val ≤ 8 ∧
      owned.Program.reindex checked.program source (table map) =
        ok (.Ok (Desc.Source.pullback checked (table_substitution map bound)).program) ∧
      owned.Program.admit (Vav.Owned.quote
          (Desc.Source.pullback checked (table_substitution map bound)).program) =
        ok (.Ok (Desc.Source.pullback checked (table_substitution map bound)).program) :=
  ⟨checked.scope.1, Desc.Source.pullback_generated checked (table_substitution map bound),
    (Desc.Source.pullback checked (table_substitution map bound)).admitted⟩

/-- Both requests see the substituted input; the continuation reads the supplied actual return. -/
theorem stages_pullback {rawSource : owned.Source} (checked : Desc.Source.Checked rawSource)
    {source : U8} (map : AdmittedCube (widen source) (widen checked.program.arity))
    (bound : source.val ≤ 8) (values : Array Bool (widen source)) :
    Desc.Source.first (Desc.Source.pullback checked (table_substitution map bound)) (read values) =
        Desc.Source.first checked (read (CubeSubstitution.applied map values)) ∧
      (∀ outcome state,
        Desc.Source.next (Desc.Source.pullback checked (table_substitution map bound))
            (read values) outcome state =
          Desc.Source.next checked (read (CubeSubstitution.applied map values)) outcome state) ∧
      (∀ packet : Sigma Desc.Source.Cursor,
        Desc.SourceDependent.selected (Desc.Source.pullback checked (table_substitution map bound))
            (read values) packet =
          Desc.SourceDependent.selected checked (read (CubeSubstitution.applied map values)) packet) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Desc.Source.first_pullback, inputImage_applied map bound values]
  · intro outcome state
    rw [Desc.Source.next_pullback, inputImage_applied map bound values]
  · intro packet
    rw [Desc.SourceDependent.selected_pullback, inputImage_applied map bound values]

/-- Equality of complete source results includes both stages, all stops, failure and divergence. -/
theorem run_pullback {rawSource : owned.Source} (checked : Desc.Source.Checked rawSource)
    {source : U8} (map : AdmittedCube (widen source) (widen checked.program.arity))
    (bound : source.val ≤ 8) (values : Array Bool (widen source))
    (before : desc.Store) (owner : desc.Handle) :
    Desc.Source.run (Desc.Source.pullback checked (table_substitution map bound)) (read values) before owner =
      (do let target ← cube.CubeMap.apply map.val values
          Desc.Source.run checked (read target) before owner) := by
  rw [CubeSubstitution.apply_exact, bind_tc_ok, Desc.Source.run_pullback,
    inputImage_applied map bound values]

theorem ready_pullback {rawSource : owned.Source} (checked : Desc.Source.Checked rawSource)
    {source : U8} (map : AdmittedCube (widen source) (widen checked.program.arity))
    (bound : source.val ≤ 8) (values : Array Bool (widen source))
    {before : desc.Store} {origin : Desc.Claim} {frame : List Desc.Claim}
    (ready : Desc.Source.Ready checked (read (CubeSubstitution.applied map values)) before origin frame) :
    Desc.Source.Ready (Desc.Source.pullback checked (table_substitution map bound))
      (read values) before origin frame := by
  apply Desc.Source.Ready.pullback (table_substitution map bound)
  rw [inputImage_applied map bound values]
  exact ready

/-- The full dependent result retains its exact owner and actual terminal cursor on both paths. -/
theorem execute_pullback {rawSource : owned.Source} (checked : Desc.Source.Checked rawSource)
    {source : U8} (map : AdmittedCube (widen source) (widen checked.program.arity))
    (bound : source.val ≤ 8) (values : Array Bool (widen source))
    {before : desc.Store} {origin : Desc.Claim} {frame : List Desc.Claim}
    (ready : Desc.Source.Ready checked (read (CubeSubstitution.applied map values)) before origin frame) :
    Desc.SourceDependent.execute (ready_pullback checked map bound values ready) =
      Desc.SourceDependent.execute ready := by
  have ready' : Desc.Source.Ready checked
      (Desc.Source.inputImage (table_substitution map bound) (read values)) before origin frame := by
    rw [inputImage_applied map bound values]
    exact ready
  have equation := Desc.SourceDependent.execute_pullback (table_substitution map bound) ready'
  simpa only [inputImage_applied map bound values] using equation

end Minerva.Verification.CubeOwnedSubstitution

/-- info: 'Minerva.Verification.CubeOwnedSubstitution.widen' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.CubeOwnedSubstitution.widen

/-- info: 'Minerva.Verification.CubeOwnedSubstitution.widen_val' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.CubeOwnedSubstitution.widen_val

/-- info: 'Minerva.Verification.CubeOwnedSubstitution.coordinate' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.CubeOwnedSubstitution.coordinate

/-- info: 'Minerva.Verification.CubeOwnedSubstitution.table' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.CubeOwnedSubstitution.table

/-- info: 'Minerva.Verification.CubeOwnedSubstitution.table_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.CubeOwnedSubstitution.table_length

/-- info: 'Minerva.Verification.CubeOwnedSubstitution.table_substitution' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.CubeOwnedSubstitution.table_substitution

/-- info: 'Minerva.Verification.CubeOwnedSubstitution.toDesc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.CubeOwnedSubstitution.toDesc

/-- info: 'Minerva.Verification.CubeOwnedSubstitution.table_toDesc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.CubeOwnedSubstitution.table_toDesc

/-- info: 'Minerva.Verification.CubeOwnedSubstitution.inputImage_applied' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.CubeOwnedSubstitution.inputImage_applied

/-- info: 'Minerva.Verification.CubeOwnedSubstitution.check_table' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.CubeOwnedSubstitution.check_table

/-- info: 'Minerva.Verification.CubeOwnedSubstitution.reindex_admission' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.CubeOwnedSubstitution.reindex_admission

/-- info: 'Minerva.Verification.CubeOwnedSubstitution.stages_pullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.CubeOwnedSubstitution.stages_pullback

/-- info: 'Minerva.Verification.CubeOwnedSubstitution.run_pullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.CubeOwnedSubstitution.run_pullback

/-- info: 'Minerva.Verification.CubeOwnedSubstitution.ready_pullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.CubeOwnedSubstitution.ready_pullback

/-- info: 'Minerva.Verification.CubeOwnedSubstitution.execute_pullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.CubeOwnedSubstitution.execute_pullback
