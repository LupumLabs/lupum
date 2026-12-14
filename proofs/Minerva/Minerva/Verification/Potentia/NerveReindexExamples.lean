import Minerva.Verification.Potentia.NerveReindex

namespace Minerva.Verification.Potentia.NerveReindexExamples
open Aeneas Aeneas.Std Result potentia nerve
open MinervaOrder.Spine

private def carrier : quiver.Quiv Unit 5#usize 4#usize :=
  ⟨⟨[(), (), (), (), ()], by decide⟩,
    ⟨[⟨0#usize, 1#usize⟩, ⟨1#usize, 2#usize⟩, ⟨2#usize, 3#usize⟩,
      ⟨3#usize, 4#usize⟩], by decide⟩, 0#u8⟩
private def word : Slice Std.Usize := ⟨[0#usize, 1#usize, 2#usize, 3#usize], by simp; scalar_tac⟩
private def spineCuts : Array Std.Usize 4#usize := ⟨[0#usize, 1#usize, 3#usize, 4#usize], by decide⟩
private def face : affectus.simplex.SimplexMap 2#usize 4#usize := ⟨⟨[1#usize, 2#usize], by decide⟩⟩
private def repeatVertex : affectus.simplex.SimplexMap 2#usize 4#usize := ⟨⟨[1#usize, 1#usize], by decide⟩⟩

private theorem carrier_bounds : QuiverValid carrier := by
  intro i bound
  have : i < 4 := by simpa using bound
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;>
    simp [carrier]
private theorem carrier_admitted : quiver.Quiv.new carrier.vertices carrier.arrows = ok (.Ok carrier) :=
  (quiver_new_success_iff _ _ _).mpr ⟨rfl, carrier_bounds⟩
private theorem carrier_valid : QuiverValid carrier :=
  ((quiver_new_success_iff _ _ _).mp carrier_admitted).2

private theorem word_connected : (incidenceSystem carrier.arrows.val).Path word.val 0#usize 4#usize := by
  apply LTS.Path.cons (q := 1#usize)
  · exact ⟨by decide, rfl, rfl⟩
  · apply LTS.Path.cons (q := 2#usize)
    · exact ⟨by decide, rfl, rfl⟩
    · apply LTS.Path.cons (q := 3#usize)
      · exact ⟨by decide, rfl, rfl⟩
      · apply LTS.Path.cons (q := 4#usize)
        · exact ⟨by decide, rfl, rfl⟩
        · exact LTS.Path.nil _

private theorem spine_valid : NerveCutsValid 4#usize spineCuts := by
  refine ⟨by decide, ?_, ?_, rfl, rfl⟩
  · intro i bound
    have : i < 4 := by simpa using bound
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;>
      simp [spineCuts, nerveCut]
  · intro i bound positive
    have : i < 4 := by simpa using bound
    rcases (show i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl <;>
      simp [spineCuts, nerveCut]

private theorem face_bounds : SimplexMapValid face := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · intro i bound
    have : i = 0 ∨ i = 1 := by simp at bound; omega
    rcases this with rfl | rfl <;> simp [face, simplexImage]
  · intro i bound
    have : i = 0 := by simp at bound; omega
    subst i
    decide
private theorem face_admitted : affectus.simplex.SimplexMap.new 4#usize face.images = ok (.Ok face) :=
  (simplex_new_success_iff _ _ _).mpr ⟨rfl, face_bounds⟩
private theorem face_valid : SimplexMapValid face :=
  ((simplex_new_success_iff _ _ _).mp face_admitted).2
private theorem repeated_bounds : SimplexMapValid repeatVertex := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · intro i bound
    have : i = 0 ∨ i = 1 := by simp at bound; omega
    rcases this with rfl | rfl <;> simp [repeatVertex, simplexImage]
  · intro i bound
    have : i = 0 := by simp at bound; omega
    subst i
    decide
private theorem repeated_admitted :
    affectus.simplex.SimplexMap.new 4#usize repeatVertex.images = ok (.Ok repeatVertex) :=
  (simplex_new_success_iff _ _ _).mpr ⟨rfl, repeated_bounds⟩
private theorem repeated_valid : SimplexMapValid repeatVertex :=
  ((simplex_new_success_iff _ _ _).mp repeated_admitted).2

private theorem cuts_exact {POINTS : Std.Usize} (actual expected : Array Std.Usize POINTS)
    (entries : ∀ i, i < POINTS.val → (nerveCut actual i).val = (nerveCut expected i).val) :
    actual = expected := by
  apply Subtype.ext
  apply List.ext_getElem
  · simp
  · intro i leftBound rightBound
    have within : i < POINTS.val := by simpa using leftBound
    apply UScalar.eq_of_val_eq
    simpa only [nerveCut_eq actual i within, nerveCut_eq expected i within] using entries i within

private theorem chain_objects {CAP : Std.Usize} (path : potentia.path.Path Unit 5#usize 4#usize CAP)
    (owner : path.quiv = carrier) (meaningful : storedPathWord path = word.val) :
    pathObjectAt path 1 = 1#usize ∧ pathObjectAt path 3 = 3#usize := by
  constructor <;> unfold pathObjectAt <;> rw [owner, meaningful] <;> rfl

/-- Checked carrier, path, nerve, and ordinal constructors feed the actual action.
The two outer faces retain the interior word and every translated cut. -/
theorem checked_outer_faces :
    ∃ (path : potentia.path.Path Unit 5#usize 4#usize 5#usize)
      (input : Nerve Unit 5#usize 4#usize 4#usize 5#usize) (valid : StoredNerveValid input)
      (output : {raw : Nerve Unit 5#usize 4#usize 2#usize 5#usize // NerveReindexWitness input face raw}),
      quiver.Quiv.new carrier.vertices carrier.arrows = ok (.Ok carrier) ∧
      potentia.path.Path.new 5#usize carrier 0#usize word = ok (.Ok path) ∧
      Nerve.new path spineCuts = ok (.Ok input) ∧
      affectus.simplex.SimplexMap.new 4#usize face.images = ok (.Ok face) ∧
      certifyNerveReindex input valid face face_valid = ok output ∧
      output.val.path.quiv = carrier ∧ output.val.path.source = 1#usize ∧
      output.val.path.target = 3#usize ∧ output.val.path.length.val = 2 ∧
      storedPathWord output.val.path = [1#usize, 2#usize] ∧
      output.val.cuts.val = [0#usize, 2#usize] ∧
      (nerveCutOffset ⟨output.val, rfl, output.property.valid.cuts⟩ ⟨1, by decide⟩).val = 2 := by
  obtain ⟨path, pathRun, owner, _, _, length, _, meaningful, _⟩ :=
    path_new_complete 5#usize carrier 0#usize 4#usize word (by decide) (by simp [word]) word_connected
  change storedPathWord path = word.val at meaningful
  have lengthEq : path.length = 4#usize := UScalar.eq_of_val_eq (by
    simpa [word] using congrArg UScalar.val length)
  let input : Nerve Unit 5#usize 4#usize 4#usize 5#usize := ⟨path, spineCuts⟩
  have inputRun : Nerve.new path spineCuts = ok (.Ok input) :=
    (nerve_new_success_iff path spineCuts input).mpr ⟨rfl, by simpa [lengthEq] using spine_valid⟩
  have valid : StoredNerveValid input :=
    ⟨path_new_stored_valid _ _ _ _ _ pathRun, by simpa [input, owner] using carrier_valid,
      by simpa [input, lengthEq] using ((nerve_new_success_iff _ _ _).mp inputRun).2⟩
  obtain ⟨raw, run, witness⟩ := nerve_reindex_complete input valid face face_valid
  let output : {raw : Nerve Unit 5#usize 4#usize 2#usize 5#usize // NerveReindexWitness input face raw} :=
    ⟨raw, witness⟩
  have objects := chain_objects path owner meaningful
  refine ⟨path, input, valid, output, carrier_admitted, pathRun, inputRun, face_admitted,
    (certifyNerveReindex_success _ _ _ _ output).mpr run, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact witness.carrier.trans owner
  · simpa [input, nerveSelectedCut, face, spineCuts, simplexImage, nerveCut] using witness.source.trans objects.1
  · simpa [input, nerveSelectedCut, face, spineCuts, simplexImage, nerveCut] using witness.target.trans objects.2
  · simpa [input, nerveSelectedCut, face, spineCuts, simplexImage, nerveCut] using witness.length
  · simpa [input, nerveSelectedCut, face, spineCuts, simplexImage, nerveCut, meaningful, word] using witness.word
  · have exactCuts := cuts_exact raw.cuts (⟨[0#usize, 2#usize], by decide⟩ : Array Std.Usize 2#usize) (by
      intro i bound
      have law := witness.cuts i bound
      have : i = 0 ∨ i = 1 := by simp at bound; omega
      rcases this with rfl | rfl <;>
        simpa [input, nerveSelectedCut, face, spineCuts, simplexImage, nerveCut] using law)
    exact congrArg (·.val) exactCuts
  · simpa [nerveCutOffset, input, nerveSelectedCut, face, spineCuts, simplexImage, nerveCut] using witness.cuts 1 (by decide)

/-- Repeating the selected vertex produces the identity at object one, although
all five object labels are equal. -/
theorem repeated_vertex_identity :
    ∃ (input : Nerve Unit 5#usize 4#usize 4#usize 5#usize) (valid : StoredNerveValid input)
      (output : {raw : Nerve Unit 5#usize 4#usize 2#usize 5#usize // NerveReindexWitness input repeatVertex raw}),
      affectus.simplex.SimplexMap.new 4#usize repeatVertex.images = ok (.Ok repeatVertex) ∧
      certifyNerveReindex input valid repeatVertex repeated_valid = ok output ∧
      output.val.path.source = 1#usize ∧ output.val.path.target = 1#usize ∧
      output.val.path.length.val = 0 ∧ storedPathWord output.val.path = [] ∧
      output.val.cuts.val = [0#usize, 0#usize] := by
  obtain ⟨path, pathRun, owner, _, _, length, _, meaningful, _⟩ :=
    path_new_complete 5#usize carrier 0#usize 4#usize word (by decide) (by simp [word]) word_connected
  change storedPathWord path = word.val at meaningful
  have lengthEq : path.length = 4#usize := UScalar.eq_of_val_eq (by
    simpa [word] using congrArg UScalar.val length)
  let input : Nerve Unit 5#usize 4#usize 4#usize 5#usize := ⟨path, spineCuts⟩
  have inputRun : Nerve.new path spineCuts = ok (.Ok input) :=
    (nerve_new_success_iff path spineCuts input).mpr ⟨rfl, by simpa [lengthEq] using spine_valid⟩
  have valid : StoredNerveValid input :=
    ⟨path_new_stored_valid _ _ _ _ _ pathRun, by simpa [input, owner] using carrier_valid,
      ((nerve_new_success_iff _ _ _).mp inputRun).2⟩
  obtain ⟨raw, run, witness⟩ := nerve_reindex_complete input valid repeatVertex repeated_valid
  let output : {raw : Nerve Unit 5#usize 4#usize 2#usize 5#usize // NerveReindexWitness input repeatVertex raw} :=
    ⟨raw, witness⟩
  have object := (chain_objects path owner meaningful).1
  refine ⟨input, valid, output, repeated_admitted,
    (certifyNerveReindex_success _ _ _ _ output).mpr run, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [input, nerveSelectedCut, repeatVertex, spineCuts, simplexImage, nerveCut] using witness.source.trans object
  · simpa [input, nerveSelectedCut, repeatVertex, spineCuts, simplexImage, nerveCut] using witness.target.trans object
  · simpa [input, nerveSelectedCut, repeatVertex, spineCuts, simplexImage, nerveCut] using witness.length
  · simpa [input, nerveSelectedCut, repeatVertex, spineCuts, simplexImage, nerveCut] using witness.word
  · have exactCuts := cuts_exact raw.cuts (⟨[0#usize, 0#usize], by decide⟩ : Array Std.Usize 2#usize) (by
      intro i bound
      have law := witness.cuts i bound
      have : i = 0 ∨ i = 1 := by simp at bound; omega
      rcases this with rfl | rfl <;>
        simpa [input, nerveSelectedCut, repeatVertex, spineCuts, simplexImage, nerveCut] using law)
    exact congrArg (·.val) exactCuts

private def zeroCuts : Array Std.Usize 3#usize := ⟨[0#usize, 0#usize, 0#usize], by decide⟩
private def zeroMap : affectus.simplex.SimplexMap 4#usize 3#usize :=
  ⟨⟨[0#usize, 1#usize, 1#usize, 2#usize], by decide⟩⟩
private theorem zero_cuts_valid : NerveCutsValid 0#usize zeroCuts := by
  refine ⟨by decide, ?_, ?_, rfl, rfl⟩
  · intro i bound
    have : i = 0 ∨ i = 1 ∨ i = 2 := by simp at bound; omega
    rcases this with rfl | rfl | rfl <;> simp [zeroCuts, nerveCut]
  · intro i bound positive
    have : i = 1 ∨ i = 2 := by simp at bound; omega
    rcases this with rfl | rfl <;> simp [zeroCuts, nerveCut]
private theorem zero_map_bounds : SimplexMapValid zeroMap := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · intro i bound
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by simp at bound; omega
    rcases this with rfl | rfl | rfl | rfl <;> simp [zeroMap, simplexImage]
  · intro i bound
    have : i = 0 ∨ i = 1 ∨ i = 2 := by simp at bound; omega
    rcases this with rfl | rfl | rfl <;> simp [zeroMap, simplexImage]
private theorem zero_map_admitted : affectus.simplex.SimplexMap.new 3#usize zeroMap.images = ok (.Ok zeroMap) :=
  (simplex_new_success_iff _ _ _).mpr ⟨rfl, zero_map_bounds⟩
private theorem zero_map_valid : SimplexMapValid zeroMap :=
  ((simplex_new_success_iff _ _ _).mp zero_map_admitted).2

/-- Checked reindexing remains total at zero capacity with all-zero input cuts. -/
theorem zero_capacity_total :
    ∃ (path : potentia.path.Path Unit 5#usize 4#usize 0#usize)
      (input : Nerve Unit 5#usize 4#usize 3#usize 0#usize) (valid : StoredNerveValid input)
      (output : {raw : Nerve Unit 5#usize 4#usize 4#usize 0#usize // NerveReindexWitness input zeroMap raw}),
      potentia.path.Path.new 0#usize carrier 2#usize (⟨[], by simp⟩ : Slice Std.Usize) = ok (.Ok path) ∧
      Nerve.new path zeroCuts = ok (.Ok input) ∧
      affectus.simplex.SimplexMap.new 3#usize zeroMap.images = ok (.Ok zeroMap) ∧
      certifyNerveReindex input valid zeroMap zero_map_valid = ok output ∧
      output.val.path.source = 2#usize ∧ output.val.path.target = 2#usize ∧
      output.val.path.length.val = 0 ∧ storedPathWord output.val.path = [] ∧
      output.val.cuts.val = [0#usize, 0#usize, 0#usize, 0#usize] := by
  let empty : Slice Std.Usize := ⟨[], by simp⟩
  obtain ⟨path, pathRun, owner, _, target, length, _, meaningful, _⟩ :=
    path_new_complete 0#usize carrier 2#usize 2#usize empty (by decide) (by simp [empty]) (LTS.Path.nil _)
  change storedPathWord path = empty.val at meaningful
  have lengthEq : path.length = 0#usize := UScalar.eq_of_val_eq (by
    simpa [empty] using congrArg UScalar.val length)
  let input : Nerve Unit 5#usize 4#usize 3#usize 0#usize := ⟨path, zeroCuts⟩
  have inputRun : Nerve.new path zeroCuts = ok (.Ok input) :=
    (nerve_new_success_iff path zeroCuts input).mpr ⟨rfl, by simpa [lengthEq] using zero_cuts_valid⟩
  have valid : StoredNerveValid input :=
    ⟨path_new_stored_valid _ _ _ _ _ pathRun, by simpa [input, owner] using carrier_valid,
      ((nerve_new_success_iff _ _ _).mp inputRun).2⟩
  obtain ⟨raw, run, witness⟩ := nerve_reindex_complete input valid zeroMap zero_map_valid
  let output : {raw : Nerve Unit 5#usize 4#usize 4#usize 0#usize // NerveReindexWitness input zeroMap raw} :=
    ⟨raw, witness⟩
  have object : pathObjectAt path 0 = 2#usize := by
    unfold pathObjectAt
    rw [meaningful, target]
    rfl
  refine ⟨path, input, valid, output, pathRun, inputRun,
    zero_map_admitted,
    (certifyNerveReindex_success _ _ _ _ output).mpr run, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [input, nerveSelectedCut, zeroMap, zeroCuts, simplexImage, nerveCut] using witness.source.trans object
  · simpa [input, nerveSelectedCut, zeroMap, zeroCuts, simplexImage, nerveCut] using witness.target.trans object
  · simpa [input, nerveSelectedCut, zeroMap, zeroCuts, simplexImage, nerveCut] using witness.length
  · simpa [input, nerveSelectedCut, zeroMap, zeroCuts, simplexImage, nerveCut] using witness.word
  · have exactCuts := cuts_exact raw.cuts
        (⟨[0#usize, 0#usize, 0#usize, 0#usize], by decide⟩ : Array Std.Usize 4#usize) (by
      intro i bound
      have law := witness.cuts i bound
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by simp at bound; omega
      rcases this with rfl | rfl | rfl | rfl <;>
        simpa [input, nerveSelectedCut, zeroMap, zeroCuts, simplexImage, nerveCut] using law)
    exact congrArg (·.val) exactCuts

private def identityMap : affectus.simplex.SimplexMap 3#usize 3#usize :=
  ⟨⟨[0#usize, 1#usize, 2#usize], by decide⟩⟩
private def prefixCuts : Array Std.Usize 3#usize := ⟨[0#usize, 1#usize, 2#usize], by decide⟩
private def paddedPath (padding : Std.Usize) : potentia.path.Path Unit 5#usize 4#usize 3#usize :=
  ⟨carrier, 0#usize, 2#usize, ⟨[0#usize, 1#usize, padding], by simp⟩, 2#usize⟩
private def paddedNerve (padding : Std.Usize) : Nerve Unit 5#usize 4#usize 3#usize 3#usize :=
  ⟨paddedPath padding, prefixCuts⟩

private theorem identity_bounds : SimplexMapValid identityMap := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · intro i bound
    have : i = 0 ∨ i = 1 ∨ i = 2 := by simp at bound; omega
    rcases this with rfl | rfl | rfl <;> simp [identityMap, simplexImage]
  · intro i bound
    have : i = 0 ∨ i = 1 := by simp at bound; omega
    rcases this with rfl | rfl <;> simp [identityMap, simplexImage]
private theorem identity_admitted :
    affectus.simplex.SimplexMap.new 3#usize identityMap.images = ok (.Ok identityMap) :=
  (simplex_new_success_iff _ _ _).mpr ⟨rfl, identity_bounds⟩
private theorem identity_valid : SimplexMapValid identityMap :=
  ((simplex_new_success_iff _ _ _).mp identity_admitted).2

private theorem prefix_cuts_valid : NerveCutsValid 2#usize prefixCuts := by
  refine ⟨by decide, ?_, ?_, rfl, rfl⟩
  · intro i bound
    have : i = 0 ∨ i = 1 ∨ i = 2 := by simp at bound; omega
    rcases this with rfl | rfl | rfl <;> simp [prefixCuts, nerveCut]
  · intro i bound positive
    have : i = 1 ∨ i = 2 := by simp at bound; omega
    rcases this with rfl | rfl <;> simp [prefixCuts, nerveCut]

private theorem padded_valid (padding : Std.Usize) : StoredNerveValid (paddedNerve padding) := by
  refine ⟨⟨by simp [paddedNerve, paddedPath], by simp [paddedNerve, paddedPath], ?_⟩,
    carrier_valid, prefix_cuts_valid⟩
  change (incidenceSystem carrier.arrows.val).Path [0#usize, 1#usize] 0#usize 2#usize
  apply LTS.Path.cons (q := 1#usize)
  · exact ⟨by decide, rfl, rfl⟩
  · apply LTS.Path.cons (q := 2#usize)
    · exact ⟨by decide, rfl, rfl⟩
    · exact LTS.Path.nil _

/-- Arbitrary padding, including invalid generator indices, cannot change the
meaningful result. No equality with the input's complete buffer is asserted. -/
theorem ignored_padding (leftPadding rightPadding : Std.Usize) :
    ∃ (left : {raw : Nerve Unit 5#usize 4#usize 3#usize 3#usize //
        NerveReindexWitness (paddedNerve leftPadding) identityMap raw})
      (right : {raw : Nerve Unit 5#usize 4#usize 3#usize 3#usize //
        NerveReindexWitness (paddedNerve rightPadding) identityMap raw}),
      Nerve.new (paddedPath leftPadding) prefixCuts = ok (.Ok (paddedNerve leftPadding)) ∧
      Nerve.new (paddedPath rightPadding) prefixCuts = ok (.Ok (paddedNerve rightPadding)) ∧
      affectus.simplex.SimplexMap.new 3#usize identityMap.images = ok (.Ok identityMap) ∧
      certifyNerveReindex (paddedNerve leftPadding) (padded_valid leftPadding) identityMap identity_valid = ok left ∧
      certifyNerveReindex (paddedNerve rightPadding) (padded_valid rightPadding) identityMap identity_valid = ok right ∧
      storedPathWord left.val.path = [0#usize, 1#usize] ∧
      storedPathWord right.val.path = [0#usize, 1#usize] ∧
      left.val.cuts = right.val.cuts := by
  obtain ⟨leftRaw, leftRun, leftWitness⟩ :=
    nerve_reindex_complete (paddedNerve leftPadding) (padded_valid leftPadding) identityMap identity_valid
  obtain ⟨rightRaw, rightRun, rightWitness⟩ :=
    nerve_reindex_complete (paddedNerve rightPadding) (padded_valid rightPadding) identityMap identity_valid
  let left : {raw : Nerve Unit 5#usize 4#usize 3#usize 3#usize //
      NerveReindexWitness (paddedNerve leftPadding) identityMap raw} := ⟨leftRaw, leftWitness⟩
  let right : {raw : Nerve Unit 5#usize 4#usize 3#usize 3#usize //
      NerveReindexWitness (paddedNerve rightPadding) identityMap raw} := ⟨rightRaw, rightWitness⟩
  refine ⟨left, right,
    (nerve_new_success_iff _ _ _).mpr ⟨rfl, prefix_cuts_valid⟩,
    (nerve_new_success_iff _ _ _).mpr ⟨rfl, prefix_cuts_valid⟩, identity_admitted,
    (certifyNerveReindex_success _ _ _ _ left).mpr leftRun,
    (certifyNerveReindex_success _ _ _ _ right).mpr rightRun, ?_, ?_, ?_⟩
  · simpa [paddedNerve, paddedPath, identityMap, prefixCuts, nerveSelectedCut,
      simplexImage, nerveCut, storedPathWord] using leftWitness.word
  · simpa [paddedNerve, paddedPath, identityMap, prefixCuts, nerveSelectedCut,
      simplexImage, nerveCut, storedPathWord] using rightWitness.word
  · apply cuts_exact
    intro i bound
    rw [leftWitness.cuts i bound, rightWitness.cuts i bound]
    rfl

end Minerva.Verification.Potentia.NerveReindexExamples

/-- info: 'Minerva.Verification.Potentia.NerveReindexExamples.checked_outer_faces' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.NerveReindexExamples.checked_outer_faces
/-- info: 'Minerva.Verification.Potentia.NerveReindexExamples.repeated_vertex_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.NerveReindexExamples.repeated_vertex_identity
/-- info: 'Minerva.Verification.Potentia.NerveReindexExamples.zero_capacity_total' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.NerveReindexExamples.zero_capacity_total
/-- info: 'Minerva.Verification.Potentia.NerveReindexExamples.ignored_padding' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.NerveReindexExamples.ignored_padding
