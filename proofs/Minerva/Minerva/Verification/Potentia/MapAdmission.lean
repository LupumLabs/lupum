import Minerva.Verification.Potentia.Quiver
import Minerva.Verification.Potentia.Path
import Minerva.Verification.Potentia.Refinement

/-! The actual path-map constructor checks every vertex and generator image. -/
namespace Minerva.Verification.Potentia
open Aeneas Aeneas.Std Result ControlFlow WP potentia word_substitution path_mapping
open MinervaOrder.Spine

/-- Every source object is sent to an available target object. -/
def VertexImagesValid {V : Std.Usize} (W : Std.Usize) (vertices : Array Std.Usize V) : Prop :=
  ∀ (i : Nat) (bound : i < V.val), (vertices.val[i]'(by simpa using bound)).val < W.val

/-- Total notation for vertex substitution; proofs use it only in bounds. -/
def vertexImage {V : Std.Usize} (vertices : Array Std.Usize V) (vertex : Std.Usize) : Std.Usize :=
  if bound : vertex.val < V.val then vertices.val[vertex.val]'(by simpa using bound) else 0#usize

/-- Each generator image is a path between its two mapped endpoints. -/
def ImagePaths {T U : Type} {V A W B IMAGE : Std.Usize}
    (source : quiver.Quiv T V A) (target : quiver.Quiv U W B)
    (vertices : Array Std.Usize V) (s : WordSubstitution A IMAGE) : Prop :=
  ∀ (arrow : Std.Usize) (bound : arrow.val < A.val),
    (incidenceSystem target.arrows.val).Path (imageWord s arrow)
      (vertexImage vertices (source.arrows.val[arrow.val]'(by simpa using bound)).source)
      (vertexImage vertices (source.arrows.val[arrow.val]'(by simpa using bound)).target)

private abbrev Enumerated (α : Type) :=
  core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter α)

private theorem enumerate_at_next {α : Type} (items : Slice α) (position : Std.Usize)
    (before : position.val < items.val.length) :
    ∃ next : Std.Usize, next.val = position.val + 1 ∧
      core.iter.adapters.enumerate.IteratorEnumerate.next
        (core.iter.traits.iterator.IteratorSliceIter α)
        (⟨⟨items, position.val⟩, position⟩ : Enumerated α) =
          ok (some (position, items.val[position.val]),
            (⟨⟨items, next.val⟩, next⟩ : Enumerated α)) := by
  obtain ⟨next, added, value⟩ := spec_imp_exists
    (Std.Usize.add_spec (x := position) (y := 1#usize) (by have := items.property; scalar_tac))
  have nextValue : next.val = position.val + 1 := by simpa using value
  exact ⟨next, nextValue, by
    simp [core.iter.adapters.enumerate.IteratorEnumerate.next,
      core.slice.iter.IteratorSliceIter.next, before, added, nextValue]
    rfl⟩

private theorem vertices_loop_success_iff {V : Std.Usize} (W : Std.Usize)
    (vertices : Array Std.Usize V) (position : Std.Usize) :
    PathMap.validate_vertices_loop W
      (⟨⟨Array.to_slice vertices, position.val⟩, position⟩ : Enumerated Std.Usize) = ok (.Ok ()) ↔
      ∀ (i : Nat) (bound : i < V.val), position.val ≤ i → (vertices.val[i]'(by simpa using bound)).val < W.val := by
  rw [PathMap.validate_vertices_loop, loop.eq_1]
  simp only [PathMap.validate_vertices_loop.body]
  by_cases before : position.val < V.val
  · have positionBound : position.val < vertices.val.length := by simpa using before
    obtain ⟨next, nextValue, nextRun⟩ := enumerate_at_next (Array.to_slice vertices) position (by simpa using before)
    rw [nextRun]
    simp only [bind_tc_ok, Array.to_slice]
    dsimp! only
    by_cases bad : vertices.val[position.val] ≥ W
    · simp only [if_pos bad, Result.ok.injEq, reduceCtorEq, false_iff]
      intro valid
      have := valid position.val before (le_refl _)
      scalar_tac
    · simp only [if_neg bad]
      change PathMap.validate_vertices_loop W
        (⟨⟨Array.to_slice vertices, next.val⟩, next⟩ : Enumerated Std.Usize) = ok (.Ok ()) ↔ _
      rw [vertices_loop_success_iff]
      constructor
      · intro valid i bound after
        by_cases current : i = position.val
        · subst i; simpa using bad
        · exact valid i bound (by omega)
      · intro valid i bound after
        exact valid i bound (by omega)
  · have after : V.val ≤ position.val := by omega
    simp [core.iter.adapters.enumerate.IteratorEnumerate.next,
      core.slice.iter.IteratorSliceIter.next, Array.to_slice, before]
    intro i bound afterPosition
    omega
termination_by V.val - position.val
decreasing_by omega

/-- The generated vertex scan succeeds exactly when all object images fit. -/
theorem validate_vertices_success_iff (T U : Type) {V : Std.Usize} (A W B IMAGE : Std.Usize)
    (vertices : Array Std.Usize V) :
    PathMap.validate_vertices T U A W B IMAGE vertices = ok (.Ok ()) ↔
      VertexImagesValid W vertices := by
  simpa [PathMap.validate_vertices, lift, core.slice.Slice.iter,
    core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default, VertexImagesValid] using
    vertices_loop_success_iff W vertices 0#usize

private theorem images_loop_success_iff {T U : Type} {V A W B IMAGE : Std.Usize}
    (source : quiver.Quiv T V A) (target : quiver.Quiv U W B)
    (vertices : Array Std.Usize V) (s : WordSubstitution A IMAGE)
    (sourceValid : QuiverValid source) (imagesValid : ImagesValid s)
    (verticesValid : VertexImagesValid W vertices) (position : Std.Usize) :
    PathMap.validate_images_loop
      (⟨⟨Array.to_slice source.arrows, position.val⟩, position⟩ : Enumerated quiver.Incidence)
      target vertices s = ok (.Ok ()) ↔
      ∀ (arrow : Std.Usize) (bound : arrow.val < A.val), position.val ≤ arrow.val →
        (incidenceSystem target.arrows.val).Path (imageWord s arrow)
          (vertexImage vertices (source.arrows.val[arrow.val]'(by simpa using bound)).source)
          (vertexImage vertices (source.arrows.val[arrow.val]'(by simpa using bound)).target) := by
  by_cases before : position.val < A.val
  · have positionBound : position.val < source.arrows.val.length := by simpa using before
    obtain ⟨next, nextValue, nextRun⟩ := enumerate_at_next (Array.to_slice source.arrows) position (by simpa using before)
    obtain ⟨sourceBound, targetBound⟩ := sourceValid position.val before
    have sourceIndex : source.arrows.val[position.val].source.val < vertices.val.length := by simpa using sourceBound
    have targetIndex : source.arrows.val[position.val].target.val < vertices.val.length := by simpa using targetBound
    obtain ⟨mappedSource, sourceLookup, rfl⟩ := spec_imp_exists
      (Array.index_usize_spec vertices source.arrows.val[position.val].source sourceIndex)
    obtain ⟨mappedTarget, targetLookup, rfl⟩ := spec_imp_exists
      (Array.index_usize_spec vertices source.arrows.val[position.val].target targetIndex)
    obtain ⟨image, imageRun, imageValue⟩ := image_at_complete s imagesValid position before
    have capacity : image.val.length ≤ IMAGE.val := by
      rw [imageValue, imageWord_length s imagesValid]
      simpa [weight, before] using imagesValid position.val before
    have mappedSourceBound : vertices.val[source.arrows.val[position.val].source.val].val < W.val :=
      verticesValid _ sourceBound
    have currentIff :
        (∃ p, quiver.Quiv.path IMAGE target vertices.val[source.arrows.val[position.val].source.val] image = ok (.Ok p) ∧
          p.target = vertices.val[source.arrows.val[position.val].target.val]) ↔
        (incidenceSystem target.arrows.val).Path (imageWord s position)
          (vertexImage vertices source.arrows.val[position.val].source)
          (vertexImage vertices source.arrows.val[position.val].target) := by
      constructor
      · rintro ⟨p, returned, endpoint⟩
        have evidence := path_new_success IMAGE target _ image p returned
        simpa [imageValue, vertexImage, sourceBound, targetBound, endpoint] using evidence.2.2.2.2.2.2
      · intro path
        have connected : (incidenceSystem target.arrows.val).Path image.val
            vertices.val[source.arrows.val[position.val].source.val]
            vertices.val[source.arrows.val[position.val].target.val] := by
          simpa [imageValue, vertexImage, sourceBound, targetBound] using path
        obtain ⟨p, returned, _, _, endpoint, _⟩ := quiver_path_complete IMAGE target _ _ image mappedSourceBound capacity connected
        exact ⟨p, returned, endpoint⟩
    have recursive := images_loop_success_iff source target vertices s sourceValid imagesValid verticesValid next
    have suffixIff :
        ((incidenceSystem target.arrows.val).Path (imageWord s position)
          (vertexImage vertices source.arrows.val[position.val].source)
          (vertexImage vertices source.arrows.val[position.val].target) ∧
          ∀ (arrow : Std.Usize) (bound : arrow.val < A.val), next.val ≤ arrow.val →
            (incidenceSystem target.arrows.val).Path (imageWord s arrow)
              (vertexImage vertices (source.arrows.val[arrow.val]'(by simpa using bound)).source)
              (vertexImage vertices (source.arrows.val[arrow.val]'(by simpa using bound)).target)) ↔
        (∀ (arrow : Std.Usize) (bound : arrow.val < A.val), position.val ≤ arrow.val →
          (incidenceSystem target.arrows.val).Path (imageWord s arrow)
            (vertexImage vertices (source.arrows.val[arrow.val]'(by simpa using bound)).source)
            (vertexImage vertices (source.arrows.val[arrow.val]'(by simpa using bound)).target)) := by
      constructor
      · rintro ⟨current, rest⟩ arrow bound after
        by_cases same : arrow = position
        · subst arrow; exact current
        · apply rest arrow bound
          have : arrow.val ≠ position.val := by intro eq; exact same (UScalar.eq_of_val_eq eq)
          omega
      · intro all
        exact ⟨all position before (le_refl _), fun arrow bound after => all arrow bound (by omega)⟩
    rw [← suffixIff, ← currentIff, ← recursive]
    rw [PathMap.validate_images_loop, loop.eq_1]
    simp only [PathMap.validate_images_loop.body]
    rw [nextRun]
    simp only [bind_tc_ok, Array.to_slice]
    dsimp! only
    simp only [quiver.Incidence.impl.source, sourceLookup, imageRun, bind_tc_ok]
    cases pathRun : quiver.Quiv.path IMAGE target vertices.val[source.arrows.val[position.val].source.val] image with
    | fail error => simp
    | div => simp
    | ok result => cases result with
      | Err error => simp
      | Ok p =>
        simp only [bind_tc_ok, quiver.Incidence.impl.target, targetLookup,
          path.Path.impl.target, quiver.Vertex.impl.index]
        by_cases disconnected : p.target != vertices.val[source.arrows.val[position.val].target.val]
        · have different : p.target ≠ vertices.val[source.arrows.val[position.val].target.val] := by simpa using disconnected
          rw [if_pos disconnected]
          simp [different]
        · have same : p.target = vertices.val[source.arrows.val[position.val].target.val] :=
            UScalar.eq_of_val_eq (by simpa using disconnected)
          rw [if_neg disconnected]
          simp only [Result.ok.injEq, core.result.Result.Ok.injEq]
          exact ⟨fun run => ⟨⟨p, rfl, same⟩, run⟩, fun evidence => evidence.2⟩
  · rw [PathMap.validate_images_loop, loop.eq_1]
    simp [PathMap.validate_images_loop.body,
      core.iter.adapters.enumerate.IteratorEnumerate.next,
      core.slice.iter.IteratorSliceIter.next, Array.to_slice, before]
    intro arrow bound after
    omega
termination_by A.val - position.val
decreasing_by omega

/-- Given the source and image invariants supplied by their constructors, the
actual image scan succeeds exactly when every image has both mapped endpoints. -/
theorem validate_images_success_iff {T U : Type} {V A W B IMAGE : Std.Usize}
    (source : quiver.Quiv T V A) (target : quiver.Quiv U W B)
    (vertices : Array Std.Usize V) (s : WordSubstitution A IMAGE)
    (sourceValid : QuiverValid source) (imagesValid : ImagesValid s)
    (verticesValid : VertexImagesValid W vertices) :
    PathMap.validate_images source target vertices s = ok (.Ok ()) ↔
      ImagePaths source target vertices s := by
  simpa [PathMap.validate_images, quiver.Quiv.incidences, lift, core.slice.Slice.iter,
    core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default, ImagePaths] using
    images_loop_success_iff source target vertices s sourceValid imagesValid verticesValid 0#usize

/-- The exact source, target, arrays and substitution retained by a checked map
support the pointwise path interpretation of every generator. -/
structure PathMapWitness {T U : Type} {V A W B IMAGE : Std.Usize}
    (map : PathMap T U V A W B IMAGE) : Prop where
  sourceValid : QuiverValid map.source
  imagesValid : ImagesValid map.substitution
  verticesValid : VertexImagesValid W map.vertices
  paths : ImagePaths map.source map.target map.vertices map.substitution

private theorem path_map_new_components {T U : Type} {V A W B IMAGE : Std.Usize}
    (source : quiver.Quiv T V A) (target : quiver.Quiv U W B)
    (vertices : Array Std.Usize V) (s : WordSubstitution A IMAGE)
    (output : PathMap T U V A W B IMAGE) :
    PathMap.new source target vertices s = ok (.Ok output) ↔
      output = ⟨source, target, vertices, s⟩ ∧
      PathMap.validate_vertices T U A W B IMAGE vertices = ok (.Ok ()) ∧
      PathMap.validate_images source target vertices s = ok (.Ok ()) := by
  cases vertexRun : PathMap.validate_vertices T U A W B IMAGE vertices with
  | fail error => simp [PathMap.new, vertexRun]
  | div => simp [PathMap.new, vertexRun]
  | ok result => cases result with
    | Err error =>
      simp [PathMap.new, vertexRun, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
    | Ok value =>
      cases value
      cases imageRun : PathMap.validate_images source target vertices s with
      | fail error => simp [PathMap.new, vertexRun, imageRun, core.result.Result.Insts.CoreOpsTry.branch]
      | div => simp [PathMap.new, vertexRun, imageRun, core.result.Result.Insts.CoreOpsTry.branch]
      | ok result => cases result with
        | Err error =>
          simp [PathMap.new, vertexRun, imageRun, core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
        | Ok value =>
          cases value
          simp [PathMap.new, vertexRun, imageRun, core.result.Result.Insts.CoreOpsTry.branch, eq_comm]

/-- Under the source-quiver and image-prefix invariants, constructor success is
exactly retention of the supplied data with all map obligations checked. -/
theorem path_map_new_success_iff {T U : Type} {V A W B IMAGE : Std.Usize}
    (source : quiver.Quiv T V A) (target : quiver.Quiv U W B)
    (vertices : Array Std.Usize V) (s : WordSubstitution A IMAGE)
    (sourceValid : QuiverValid source) (imagesValid : ImagesValid s)
    (output : PathMap T U V A W B IMAGE) :
    PathMap.new source target vertices s = ok (.Ok output) ↔
      output = ⟨source, target, vertices, s⟩ ∧ PathMapWitness output := by
  rw [path_map_new_components]
  constructor
  · rintro ⟨rfl, vertexRun, imageRun⟩
    have verticesValid := (validate_vertices_success_iff T U A W B IMAGE vertices).mp vertexRun
    exact ⟨rfl, sourceValid, imagesValid, verticesValid,
      (validate_images_success_iff source target vertices s sourceValid imagesValid verticesValid).mp imageRun⟩
  · rintro ⟨rfl, witness⟩
    exact ⟨rfl, (validate_vertices_success_iff T U A W B IMAGE vertices).mpr witness.verticesValid,
      (validate_images_success_iff source target vertices s sourceValid imagesValid witness.verticesValid).mpr witness.paths⟩

open MinervaExtract.ResultModel.Dependent

/-- Refine the actual map constructor, consuming explicit quiver and image
invariants. The target quiver is retained as supplied. -/
def certifyPathMap {T U : Type} {V A W B IMAGE : Std.Usize}
    (source : {q : quiver.Quiv T V A // QuiverValid q}) (target : quiver.Quiv U W B)
    (vertices : Array Std.Usize V) (s : {raw : WordSubstitution A IMAGE // ImagesValid raw}) :
    Computation {map : PathMap T U V A W B IMAGE // PathMapWitness map} PathMapError :=
  certify PathMapWitness (PathMap.new source.val target vertices s.val)
    (fun output returned => ((path_map_new_success_iff source.val target vertices s.val
      source.property s.property output).mp returned).2)

/-- Forgetting map evidence recovers every original generated result branch. -/
theorem certifyPathMap_erases {T U : Type} {V A W B IMAGE : Std.Usize}
    (source : {q : quiver.Quiv T V A // QuiverValid q}) (target : quiver.Quiv U W B)
    (vertices : Array Std.Usize V) (s : {raw : WordSubstitution A IMAGE // ImagesValid raw}) :
    chain (certifyPathMap source target vertices s) (fun output => ok (.Ok output.val)) =
      PathMap.new source.val target vertices s.val := by
  exact certify_erases _ _ _

/-- The refinement's value is the exact map returned by the production constructor. -/
theorem certifyPathMap_success {T U : Type} {V A W B IMAGE : Std.Usize}
    (source : {q : quiver.Quiv T V A // QuiverValid q}) (target : quiver.Quiv U W B)
    (vertices : Array Std.Usize V) (s : {raw : WordSubstitution A IMAGE // ImagesValid raw})
    (output : {map : PathMap T U V A W B IMAGE // PathMapWitness map}) :
    certifyPathMap source target vertices s = ok (.Ok output) ↔
      PathMap.new source.val target vertices s.val = ok (.Ok output.val) := by
  exact certify_success _ _ _ _

end Minerva.Verification.Potentia

/-- info: 'Minerva.Verification.Potentia.VertexImagesValid' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.VertexImagesValid
/-- info: 'Minerva.Verification.Potentia.vertexImage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.vertexImage
/-- info: 'Minerva.Verification.Potentia.ImagePaths' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.ImagePaths
/-- info: 'Minerva.Verification.Potentia.validate_vertices_success_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.validate_vertices_success_iff
/-- info: 'Minerva.Verification.Potentia.validate_images_success_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.validate_images_success_iff
/-- info: 'Minerva.Verification.Potentia.PathMapWitness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.PathMapWitness
/-- info: 'Minerva.Verification.Potentia.path_map_new_success_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.path_map_new_success_iff
/-- info: 'Minerva.Verification.Potentia.certifyPathMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.certifyPathMap
/-- info: 'Minerva.Verification.Potentia.certifyPathMap_erases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.certifyPathMap_erases
/-- info: 'Minerva.Verification.Potentia.certifyPathMap_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.certifyPathMap_success
