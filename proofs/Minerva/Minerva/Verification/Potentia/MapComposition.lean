import Minerva.Verification.Potentia.Mapping
import Minerva.Verification.Potentia.Composition

/-! The actual composition helper called after the native carrier comparison.
The generated Boolean branch is explicit; native reference identity is a separate
contact, not inferred from equality of generated carrier values. -/
namespace Minerva.Verification.Potentia
open Aeneas Aeneas.Std Result ControlFlow WP potentia word_substitution path_mapping
open MinervaExtract.ResultModel.Dependent

/-- Pointwise object substitution, retaining the first source's array shape. -/
def composedVertices {V W : Std.Usize} (first : Array Std.Usize V) (next : Array Std.Usize W) :
    Array Std.Usize V := ⟨first.val.map (vertexImage next), by simp⟩

/-- The composed array reads the second image of the first image. -/
theorem composedVertices_image {V W : Std.Usize} (first : Array Std.Usize V) (next : Array Std.Usize W)
    (vertex : Std.Usize) (bound : vertex.val < V.val) :
    vertexImage (composedVertices first next) vertex = vertexImage next (vertexImage first vertex) := by
  simp [vertexImage, bound, composedVertices]

/-- Both supplied vertex bounds suffice for bounded composite images. -/
theorem composedVertices_valid {V W Z : Std.Usize} (first : Array Std.Usize V) (next : Array Std.Usize W)
    (firstValid : VertexImagesValid W first) (nextValid : VertexImagesValid Z next) :
    VertexImagesValid Z (composedVertices first next) := by
  intro i bound
  have within := firstValid i bound
  simpa [composedVertices, vertexImage, within] using nextValid (first.val[i]'(by simpa using bound)).val within

private theorem compose_vertices_loop_complete {V W : Std.Usize}
    (first : Array Std.Usize V) (next : Array Std.Usize W) (valid : VertexImagesValid W first)
    (current : Array Std.Usize V) (position : Std.Usize)
    (retained : ∀ (i : Nat) (bound : i < V.val), i < position.val →
      (current.val[i]'(by simpa using bound)) = vertexImage next (first.val[i]'(by simpa using bound))) :
    PathMap.compose_vertices_loop first next current position = ok (composedVertices first next) := by
  rw [PathMap.compose_vertices_loop, loop.eq_1]
  simp only [PathMap.compose_vertices_loop.body]
  by_cases before : position < V
  · have bound : position.val < V.val := by simpa using before
    have firstIndex : position.val < first.val.length := by simpa using bound
    obtain ⟨middle, firstRun, rfl⟩ := spec_imp_exists
      (Array.index_usize_spec first position (by simpa using bound))
    have middleBound := valid position.val bound
    have nextIndex : first.val[position.val].val < next.val.length := by simpa using middleBound
    obtain ⟨last, nextRun, rfl⟩ := spec_imp_exists
      (Array.index_usize_spec next first.val[position.val] (by simpa using middleBound))
    obtain ⟨updated, update, updateValue⟩ := spec_imp_exists
      (Array.update_spec current position next.val[(first.val[position.val]).val] (by simpa using bound))
    obtain ⟨after, increment, afterValue⟩ := spec_imp_exists
      (Std.Usize.add_spec (x := position) (y := 1#usize) (by scalar_tac))
    have afterVal : after.val = position.val + 1 := by simpa using afterValue
    have retained' : ∀ (i : Nat) (within : i < V.val), i < after.val →
        (updated.val[i]'(by simpa using within)) = vertexImage next (first.val[i]'(by simpa using within)) := by
      intro i within below
      rw [updateValue]
      by_cases same : i = position.val
      · subst i
        simp [vertexImage, middleBound]
      · simpa [List.getElem_set, Ne.symm same] using retained i within (by omega)
    simp only [if_pos before, firstRun, nextRun, update, increment, bind_tc_ok]
    exact compose_vertices_loop_complete first next valid updated after retained'
  · have after : V.val ≤ position.val := by simpa using before
    have complete : current = composedVertices first next := by
      apply Subtype.ext
      apply List.ext_getElem
      · simp [composedVertices]
      · intro i leftBound rightBound
        have within : i < V.val := by simpa using leftBound
        simpa [composedVertices] using retained i within (by omega)
    simp [before, complete]
termination_by V.val - position.val
decreasing_by scalar_tac

/-- The actual scalar loop computes the complete composed vertex array. -/
theorem compose_vertices_complete (T U : Type) {V W : Std.Usize} (A B IMAGE : Std.Usize)
    (first : Array Std.Usize V) (next : Array Std.Usize W) (valid : VertexImagesValid W first) :
    PathMap.compose_vertices T U A B IMAGE first next = ok (composedVertices first next) := by
  apply compose_vertices_loop_complete first next valid
  intro i bound before
  simp at before

/-- Only complete per-generator expansion sizes remain to be checked once both
maps are admitted and their intermediate carrier agrees. -/
def MapCompositionFits {T U X : Type} {V A W B IMAGE Z C NEXT : Std.Usize} (OUTPUT : Std.Usize)
    (first : PathMap T U V A W B IMAGE) (next : PathMap U X W B Z C NEXT) : Prop :=
  ∀ (arrow : Std.Usize), arrow.val < A.val →
    expandedLength next.substitution (imageWord first.substitution arrow) ≤ OUTPUT.val

/-- Exact owners, object images, generator substitution, and final incidence
admission are retained on the actual generated map result. -/
structure MapCompositionWitness {T U X : Type} {V A W B IMAGE Z C NEXT OUTPUT : Std.Usize}
    (first : PathMap T U V A W B IMAGE) (next : PathMap U X W B Z C NEXT)
    (output : PathMap T X V A Z C OUTPUT) : Prop where
  valid : PathMapWitness output
  source : output.source = first.source
  target : output.target = next.target
  vertices : output.vertices = composedVertices first.vertices next.vertices
  substitution : CompositionWitness first.substitution next.substitution output.substitution

/-- Incidence of first generator images supplies their validity as next inputs. -/
theorem map_composition_fits {T U X : Type} {V A W B IMAGE Z C NEXT : Std.Usize} (OUTPUT : Std.Usize)
    (first : PathMap T U V A W B IMAGE) (next : PathMap U X W B Z C NEXT)
    (firstValid : PathMapWitness first) (same : first.target = next.source)
    (fits : MapCompositionFits OUTPUT first next) : CompositionFits OUTPUT first.substitution next.substitution := by
  intro arrow bound
  refine ⟨?_, fits arrow bound⟩
  have path := firstValid.paths arrow bound
  rw [same] at path
  exact incidence_path_word_valid next.source path

/-- Composing both admitted generator paths establishes every incidence square
of the resulting map, including erased images and parallel occurrences. -/
theorem composed_map_valid {T U X : Type} {V A W B IMAGE Z C NEXT OUTPUT : Std.Usize}
    (first : PathMap T U V A W B IMAGE) (next : PathMap U X W B Z C NEXT)
    (firstValid : PathMapWitness first) (nextValid : PathMapWitness next)
    (same : first.target = next.source) (substitution : WordSubstitution A OUTPUT)
    (images : CompositionWitness first.substitution next.substitution substitution) :
    PathMapWitness (⟨first.source, next.target, composedVertices first.vertices next.vertices, substitution⟩ :
      PathMap T X V A Z C OUTPUT) := by
  refine ⟨firstValid.sourceValid, images.valid,
    composedVertices_valid first.vertices next.vertices firstValid.verticesValid nextValid.verticesValid, ?_⟩
  intro arrow bound
  have middlePath := firstValid.paths arrow bound
  rw [same] at middlePath
  have finalPath := mapped_incidence_path next nextValid middlePath
  have endpoints := firstValid.sourceValid arrow.val bound
  change (incidenceSystem next.target.arrows.val).Path (imageWord substitution arrow) _ _
  rw [images.images arrow bound,
    composedVertices_image first.vertices next.vertices _ endpoints.1,
    composedVertices_image first.vertices next.vertices _ endpoints.2]
  exact finalPath

/-- The actual helper refuses a foreign carrier before any composition or indexing. -/
theorem then_checked_false {T U X : Type} {V A W B IMAGE Z C NEXT : Std.Usize} (OUTPUT : Std.Usize)
    (first : PathMap T U V A W B IMAGE) (next : PathMap U X W B Z C NEXT) :
    PathMap.then_checked OUTPUT first next false = ok (.Err (.Map .WrongQuiv)) := rfl

/-- An owned-composition refusal keeps its generator index and precise source
error when propagated by the actual map helper. -/
theorem then_checked_image_refusal {T U X : Type} {V A W B IMAGE Z C NEXT : Std.Usize} (OUTPUT : Std.Usize)
    (first : PathMap T U V A W B IMAGE) (next : PathMap U X W B Z C NEXT) (error : ImageError)
    (refused : WordSubstitution.then OUTPUT first.substitution next.substitution = ok (.Err error)) :
    PathMap.then_checked OUTPUT first next true = ok (.Err (.ImagePath error.arrow error.source)) := by
  simp [PathMap.then_checked, refused]

/-- Admitted maps over the same intermediate carrier complete the actual helper
whenever every composed generator image fits. -/
theorem then_checked_complete {T U X : Type} {V A W B IMAGE Z C NEXT : Std.Usize} (OUTPUT : Std.Usize)
    (first : PathMap T U V A W B IMAGE) (next : PathMap U X W B Z C NEXT)
    (firstValid : PathMapWitness first) (nextValid : PathMapWitness next)
    (same : first.target = next.source) (fits : MapCompositionFits OUTPUT first next) :
    ∃ output, PathMap.then_checked OUTPUT first next true = ok (.Ok output) ∧
      MapCompositionWitness first next output := by
  obtain ⟨substitution, substitutionRun, images⟩ := then_complete OUTPUT first.substitution next.substitution
    firstValid.imagesValid nextValid.imagesValid (map_composition_fits OUTPUT first next firstValid same fits)
  have verticesRun := compose_vertices_complete T U A B IMAGE first.vertices next.vertices firstValid.verticesValid
  let output : PathMap T X V A Z C OUTPUT :=
    ⟨first.source, next.target, composedVertices first.vertices next.vertices, substitution⟩
  have valid : PathMapWitness output := composed_map_valid first next firstValid nextValid same substitution images
  have admitted : PathMap.new first.source next.target (composedVertices first.vertices next.vertices) substitution =
      ok (.Ok output) := (path_map_new_success_iff _ _ _ _ firstValid.sourceValid images.valid output).mpr ⟨rfl, valid⟩
  refine ⟨output, ?_, valid, rfl, rfl, rfl, images⟩
  simp [PathMap.then_checked, substitutionRun, verticesRun, admitted]

/-- Successful actual helper returns certify the complete map even without an
assumed relationship between the supplied Boolean and the generated carriers.
Native guard adequacy is required to relate that Boolean to reference identity. -/
theorem then_checked_success {T U X : Type} {V A W B IMAGE Z C NEXT OUTPUT : Std.Usize}
    (first : PathMap T U V A W B IMAGE) (next : PathMap U X W B Z C NEXT)
    (firstValid : PathMapWitness first) (nextValid : PathMapWitness next) (accepted : Bool)
    (output : PathMap T X V A Z C OUTPUT)
    (returned : PathMap.then_checked OUTPUT first next accepted = ok (.Ok output)) :
    accepted = true ∧ MapCompositionFits OUTPUT first next ∧ MapCompositionWitness first next output := by
  cases accepted with
  | false => simp [then_checked_false] at returned
  | true =>
    cases compositionRun : WordSubstitution.then OUTPUT first.substitution next.substitution with
    | fail error => simp [PathMap.then_checked, compositionRun] at returned
    | div => simp [PathMap.then_checked, compositionRun] at returned
    | ok result => cases result with
      | Err error => simp [PathMap.then_checked, compositionRun] at returned
      | Ok substitution =>
        obtain ⟨fits, images⟩ := then_success first.substitution next.substitution
          firstValid.imagesValid nextValid.imagesValid substitution compositionRun
        have verticesRun := compose_vertices_complete T U A B IMAGE first.vertices next.vertices firstValid.verticesValid
        have admitted : PathMap.new first.source next.target (composedVertices first.vertices next.vertices) substitution =
            ok (.Ok output) := by simpa [PathMap.then_checked, compositionRun, verticesRun] using returned
        obtain ⟨rfl, valid⟩ := (path_map_new_success_iff _ _ _ _ firstValid.sourceValid images.valid output).mp admitted
        exact ⟨rfl, fun arrow bound => (fits arrow bound).2, valid, rfl, rfl, rfl, images⟩

/-- With an agreed intermediate carrier, exact success is the accepted guard
and sufficient complete image capacities; final incidence is derived. -/
theorem then_checked_exists_iff {T U X : Type} {V A W B IMAGE Z C NEXT : Std.Usize} (OUTPUT : Std.Usize)
    (first : PathMap T U V A W B IMAGE) (next : PathMap U X W B Z C NEXT)
    (firstValid : PathMapWitness first) (nextValid : PathMapWitness next)
    (same : first.target = next.source) (accepted : Bool) :
    (∃ output, PathMap.then_checked OUTPUT first next accepted = ok (.Ok output)) ↔
      accepted = true ∧ MapCompositionFits OUTPUT first next := by
  constructor
  · rintro ⟨output, returned⟩
    have evidence := then_checked_success first next firstValid nextValid accepted output returned
    exact ⟨evidence.1, evidence.2.1⟩
  · rintro ⟨rfl, fits⟩
    obtain ⟨output, returned, _⟩ := then_checked_complete OUTPUT first next firstValid nextValid same fits
    exact ⟨output, returned⟩

/-- Applying an actually composed map completes the two substitutions on the
whole word and maps both endpoints through both object arrays. The direct
application budget need not accommodate a separately stored intermediate path. -/
theorem then_checked_map_word_complete {T U X : Type}
    {V A W B IMAGE Z C NEXT COMPOSED : Std.Usize} (INPUT OUTPUT : Std.Usize)
    (first : PathMap T U V A W B IMAGE) (next : PathMap U X W B Z C NEXT)
    (firstValid : PathMapWitness first) (nextValid : PathMapWitness next) (accepted : Bool)
    (composed : PathMap T X V A Z C COMPOSED)
    (compositionRun : PathMap.then_checked COMPOSED first next accepted = ok (.Ok composed))
    (source target : Std.Usize) (word : Slice Std.Usize)
    (sourceBound : source.val < V.val) (inputCapacity : word.val.length ≤ INPUT.val)
    (path : (incidenceSystem first.source.arrows.val).Path word.val source target)
    (capacity : expandedLength next.substitution (expandedWord first.substitution word.val) ≤ OUTPUT.val) :
    ∃ output, PathMap.map_word INPUT OUTPUT composed source word = ok (.Ok output) ∧
      output.quiv = next.target ∧
      output.source = vertexImage next.vertices (vertexImage first.vertices source) ∧
      output.target = vertexImage next.vertices (vertexImage first.vertices target) ∧
      output.length.val = expandedLength next.substitution (expandedWord first.substitution word.val) ∧
      output.word.val.take output.length.val = expandedWord next.substitution (expandedWord first.substitution word.val) := by
  have evidence := (then_checked_success first next firstValid nextValid accepted composed compositionRun).2.2
  have wordLaw := composition_expandedWord first.substitution next.substitution composed.substitution evidence.substitution
    word.val (incidence_path_word_valid first.source path)
  have lengthLaw : expandedLength composed.substitution word.val =
      expandedLength next.substitution (expandedWord first.substitution word.val) := by
    rw [← expandedWord_length composed.substitution evidence.valid.imagesValid, wordLaw,
      expandedWord_length next.substitution nextValid.imagesValid]
  have targetBound := incidence_path_target_bound first.source firstValid.sourceValid path sourceBound
  obtain ⟨output, run, owner, start, finish, length, _, exactWord⟩ :=
    map_word_complete INPUT OUTPUT composed evidence.valid source target word sourceBound inputCapacity
      (by simpa [evidence.source] using path) (by rw [lengthLaw]; exact capacity)
  refine ⟨output, run, owner.trans evidence.target, ?_, ?_, length.trans lengthLaw, exactWord.trans wordLaw⟩
  · rw [start, evidence.vertices, composedVertices_image first.vertices next.vertices source sourceBound]
  · rw [finish, evidence.vertices, composedVertices_image first.vertices next.vertices target targetBound]

/-- Attach the proved composition witness to every actual helper success.
The supplied guard remains a runtime input, and all refusal channels remain exact. -/
def certifyMapComposition {T U X : Type} {V A W B IMAGE Z C NEXT : Std.Usize} (OUTPUT : Std.Usize)
    (first : {raw : PathMap T U V A W B IMAGE // PathMapWitness raw})
    (next : {raw : PathMap U X W B Z C NEXT // PathMapWitness raw}) (accepted : Bool) :
    Computation {output : PathMap T X V A Z C OUTPUT // MapCompositionWitness first.val next.val output} PathMapError :=
  certify (MapCompositionWitness first.val next.val) (PathMap.then_checked OUTPUT first.val next.val accepted)
    (fun output returned => (then_checked_success first.val next.val first.property next.property accepted output returned).2.2)

/-- Forgetting composition evidence preserves the original complete helper computation. -/
theorem certifyMapComposition_erases {T U X : Type} {V A W B IMAGE Z C NEXT : Std.Usize} (OUTPUT : Std.Usize)
    (first : {raw : PathMap T U V A W B IMAGE // PathMapWitness raw})
    (next : {raw : PathMap U X W B Z C NEXT // PathMapWitness raw}) (accepted : Bool) :
    chain (certifyMapComposition OUTPUT first next accepted) (fun output => ok (.Ok output.val)) =
      PathMap.then_checked OUTPUT first.val next.val accepted := by
  exact certify_erases _ _ _

/-- The certified output is the same generated map returned by the helper. -/
theorem certifyMapComposition_success {T U X : Type} {V A W B IMAGE Z C NEXT OUTPUT : Std.Usize}
    (first : {raw : PathMap T U V A W B IMAGE // PathMapWitness raw})
    (next : {raw : PathMap U X W B Z C NEXT // PathMapWitness raw}) (accepted : Bool)
    (output : {raw : PathMap T X V A Z C OUTPUT // MapCompositionWitness first.val next.val raw}) :
    certifyMapComposition OUTPUT first next accepted = ok (.Ok output) ↔
      PathMap.then_checked OUTPUT first.val next.val accepted = ok (.Ok output.val) := by
  exact certify_success _ _ _ _

end Minerva.Verification.Potentia

/-- info: 'Minerva.Verification.Potentia.composedVertices' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.composedVertices
/-- info: 'Minerva.Verification.Potentia.composedVertices_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.composedVertices_image
/-- info: 'Minerva.Verification.Potentia.composedVertices_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.composedVertices_valid
/-- info: 'Minerva.Verification.Potentia.compose_vertices_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.compose_vertices_complete
/-- info: 'Minerva.Verification.Potentia.MapCompositionFits' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.MapCompositionFits
/-- info: 'Minerva.Verification.Potentia.MapCompositionWitness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.MapCompositionWitness
/-- info: 'Minerva.Verification.Potentia.map_composition_fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.map_composition_fits
/-- info: 'Minerva.Verification.Potentia.composed_map_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.composed_map_valid
/-- info: 'Minerva.Verification.Potentia.then_checked_false' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.then_checked_false
/-- info: 'Minerva.Verification.Potentia.then_checked_image_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.then_checked_image_refusal
/-- info: 'Minerva.Verification.Potentia.then_checked_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.then_checked_complete
/-- info: 'Minerva.Verification.Potentia.then_checked_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.then_checked_success
/-- info: 'Minerva.Verification.Potentia.then_checked_exists_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.then_checked_exists_iff
/-- info: 'Minerva.Verification.Potentia.then_checked_map_word_complete' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.then_checked_map_word_complete
/-- info: 'Minerva.Verification.Potentia.certifyMapComposition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.certifyMapComposition
/-- info: 'Minerva.Verification.Potentia.certifyMapComposition_erases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.certifyMapComposition_erases
/-- info: 'Minerva.Verification.Potentia.certifyMapComposition_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.certifyMapComposition_success
