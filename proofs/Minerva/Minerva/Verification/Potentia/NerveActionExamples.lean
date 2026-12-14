import Minerva.Verification.Potentia.NerveAction

/-! Constructor-fed controls for generated nerve actions. Observations retain
complete carriers and meaningful fields; they assert no native owner identity. -/
namespace Minerva.Verification.Potentia.NerveActionExamples
open Aeneas Aeneas.Std Result WP potentia nerve
open MinervaOrder.Spine

private def carrier : quiver.Quiv Unit 4#usize 3#usize :=
  ⟨⟨[(), (), (), ()], by decide⟩,
    ⟨[⟨0#usize, 1#usize⟩, ⟨1#usize, 2#usize⟩, ⟨2#usize, 3#usize⟩], by decide⟩, 0#u8⟩
private def word : Slice Std.Usize := ⟨[0#usize, 1#usize, 2#usize], by simp; scalar_tac⟩
private def spineCuts : Array Std.Usize 4#usize := ⟨[0#usize, 1#usize, 2#usize, 3#usize], by decide⟩
private def first : affectus.simplex.SimplexMap 3#usize 4#usize :=
  ⟨⟨[1#usize, 2#usize, 3#usize], by decide⟩⟩
private def next : affectus.simplex.SimplexMap 3#usize 3#usize :=
  ⟨⟨[1#usize, 1#usize, 2#usize], by decide⟩⟩
private def composed : affectus.simplex.SimplexMap 3#usize 4#usize :=
  ⟨⟨[2#usize, 2#usize, 3#usize], by decide⟩⟩
private def wrong : affectus.simplex.SimplexMap 3#usize 4#usize :=
  ⟨⟨[1#usize, 1#usize, 3#usize], by decide⟩⟩
private def identity : affectus.simplex.SimplexMap 4#usize 4#usize :=
  ⟨⟨[0#usize, 1#usize, 2#usize, 3#usize], by decide⟩⟩

private theorem carrier_bounds : QuiverValid carrier := by
  intro i bound
  have : i < 3 := by simpa using bound
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;> simp [carrier]
private theorem carrier_admitted : quiver.Quiv.new carrier.vertices carrier.arrows = ok (.Ok carrier) :=
  (quiver_new_success_iff _ _ _).mpr ⟨rfl, carrier_bounds⟩
private theorem carrier_valid : QuiverValid carrier :=
  ((quiver_new_success_iff _ _ _).mp carrier_admitted).2

private theorem word_connected : (incidenceSystem carrier.arrows.val).Path word.val 0#usize 3#usize := by
  apply LTS.Path.cons (q := 1#usize)
  · exact ⟨by decide, rfl, rfl⟩
  · apply LTS.Path.cons (q := 2#usize)
    · exact ⟨by decide, rfl, rfl⟩
    · apply LTS.Path.cons (q := 3#usize)
      · exact ⟨by decide, rfl, rfl⟩
      · exact LTS.Path.nil _

private theorem spine_valid : NerveCutsValid 3#usize spineCuts := by
  refine ⟨by decide, ?_, ?_, rfl, rfl⟩
  · intro i bound
    have : i < 4 := by simpa using bound
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;>
      simp [spineCuts, nerveCut]
  · intro i bound positive
    have : i < 4 := by simpa using bound
    rcases (show i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl <;>
      simp [spineCuts, nerveCut]

private theorem first_bounds : SimplexMapValid first := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · intro i bound
    have : i = 0 ∨ i = 1 ∨ i = 2 := by simp at bound; omega
    rcases this with rfl | rfl | rfl <;> simp [first, simplexImage]
  · intro i bound
    have : i = 0 ∨ i = 1 := by simp at bound; omega
    rcases this with rfl | rfl <;> simp [first, simplexImage]
private theorem first_admitted : affectus.simplex.SimplexMap.new 4#usize first.images = ok (.Ok first) :=
  (simplex_new_success_iff _ _ _).mpr ⟨rfl, first_bounds⟩
private theorem first_valid : SimplexMapValid first :=
  ((simplex_new_success_iff _ _ _).mp first_admitted).2

private theorem next_bounds : SimplexMapValid next := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · intro i bound
    have : i = 0 ∨ i = 1 ∨ i = 2 := by simp at bound; omega
    rcases this with rfl | rfl | rfl <;> simp [next, simplexImage]
  · intro i bound
    have : i = 0 ∨ i = 1 := by simp at bound; omega
    rcases this with rfl | rfl <;> simp [next, simplexImage]
private theorem next_admitted : affectus.simplex.SimplexMap.new 3#usize next.images = ok (.Ok next) :=
  (simplex_new_success_iff _ _ _).mpr ⟨rfl, next_bounds⟩
private theorem next_valid : SimplexMapValid next :=
  ((simplex_new_success_iff _ _ _).mp next_admitted).2

private theorem composed_bounds : SimplexMapValid composed := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · intro i bound
    have : i = 0 ∨ i = 1 ∨ i = 2 := by simp at bound; omega
    rcases this with rfl | rfl | rfl <;> simp [composed, simplexImage]
  · intro i bound
    have : i = 0 ∨ i = 1 := by simp at bound; omega
    rcases this with rfl | rfl <;> simp [composed, simplexImage]
private theorem composed_admitted :
    affectus.simplex.SimplexMap.new 4#usize composed.images = ok (.Ok composed) :=
  (simplex_new_success_iff _ _ _).mpr ⟨rfl, composed_bounds⟩
private theorem composed_valid : SimplexMapValid composed :=
  ((simplex_new_success_iff _ _ _).mp composed_admitted).2

private theorem wrong_bounds : SimplexMapValid wrong := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · intro i bound
    have : i = 0 ∨ i = 1 ∨ i = 2 := by simp at bound; omega
    rcases this with rfl | rfl | rfl <;> simp [wrong, simplexImage]
  · intro i bound
    have : i = 0 ∨ i = 1 := by simp at bound; omega
    rcases this with rfl | rfl <;> simp [wrong, simplexImage]
private theorem wrong_admitted : affectus.simplex.SimplexMap.new 4#usize wrong.images = ok (.Ok wrong) :=
  (simplex_new_success_iff _ _ _).mpr ⟨rfl, wrong_bounds⟩
private theorem wrong_valid : SimplexMapValid wrong :=
  ((simplex_new_success_iff _ _ _).mp wrong_admitted).2

private theorem identity_bounds : SimplexMapValid identity := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · intro i bound
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by simp at bound; omega
    rcases this with rfl | rfl | rfl | rfl <;> simp [identity, simplexImage]
  · intro i bound
    have : i = 0 ∨ i = 1 ∨ i = 2 := by simp at bound; omega
    rcases this with rfl | rfl | rfl <;> simp [identity, simplexImage]
private theorem identity_admitted :
    affectus.simplex.SimplexMap.new 4#usize identity.images = ok (.Ok identity) :=
  (simplex_new_success_iff _ _ _).mpr ⟨rfl, identity_bounds⟩
private theorem identity_valid : SimplexMapValid identity :=
  ((simplex_new_success_iff _ _ _).mp identity_admitted).2

private theorem images_compose (i : Nat) (bound : i < (3#usize).val) :
    (simplexImage composed.images i).val =
      (simplexImage first.images (simplexImage next.images i).val).val := by
  have : i = 0 ∨ i = 1 ∨ i = 2 := by simp at bound; omega
  rcases this with rfl | rfl | rfl <;> simp [composed, first, next, simplexImage]
private theorem identity_images (i : Nat) (bound : i < (4#usize).val) :
    (simplexImage identity.images i).val = i := by
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by simp at bound; omega
  rcases this with rfl | rfl | rfl | rfl <;> simp [identity, simplexImage]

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

private theorem input_complete (CAP : Std.Usize) (capacity : 3 ≤ CAP.val) :
    ∃ (input : Nerve Unit 4#usize 3#usize 4#usize CAP) (_ : StoredNerveValid input),
      quiver.Quiv.new carrier.vertices carrier.arrows = ok (.Ok carrier) ∧
      path.Path.new CAP carrier 0#usize word = ok (.Ok input.path) ∧
      Nerve.new input.path spineCuts = ok (.Ok input) ∧
      input.path.quiv = carrier ∧ input.path.source = 0#usize ∧ input.path.target = 3#usize ∧
      input.path.length = 3#usize ∧ storedPathWord input.path = word.val ∧ input.cuts = spineCuts := by
  obtain ⟨path, pathRun, owner, source, target, length, _, meaningful, _⟩ :=
    path_new_complete CAP carrier 0#usize 3#usize word (by decide) (by simpa [word] using capacity) word_connected
  change storedPathWord path = word.val at meaningful
  have lengthEq : path.length = 3#usize := UScalar.eq_of_val_eq (by
    simpa [word] using congrArg UScalar.val length)
  let input : Nerve Unit 4#usize 3#usize 4#usize CAP := ⟨path, spineCuts⟩
  have inputRun : Nerve.new path spineCuts = ok (.Ok input) :=
    (nerve_new_success_iff path spineCuts input).mpr ⟨rfl, by simpa [lengthEq] using spine_valid⟩
  have valid : StoredNerveValid input :=
    ⟨path_new_stored_valid _ _ _ _ _ pathRun, by simpa [input, owner] using carrier_valid,
      ((nerve_new_success_iff _ _ _).mp inputRun).2⟩
  exact ⟨input, valid, carrier_admitted, pathRun, inputRun, owner, source, target, lengthEq, meaningful, rfl⟩

private theorem composed_fields {CAP : Std.Usize}
    (input : Nerve Unit 4#usize 3#usize 4#usize CAP) (valid : StoredNerveValid input)
    (owner : input.path.quiv = carrier) (target : input.path.target = 3#usize)
    (meaningful : storedPathWord input.path = word.val) (cuts : input.cuts = spineCuts)
    (output : Nerve Unit 4#usize 3#usize 3#usize CAP) (run : Nerve.reindex input composed = ok output) :
    output.path.quiv = carrier ∧ output.path.source = 2#usize ∧ output.path.target = 3#usize ∧
      output.path.length.val = 1 ∧ storedPathWord output.path = [2#usize] ∧
      output.cuts.val = [0#usize, 0#usize, 1#usize] := by
  have witness := nerve_reindex_success input valid composed composed_valid output run
  have object2 : pathObjectAt input.path 2 = 2#usize := by
    unfold pathObjectAt
    rw [owner, meaningful]
    rfl
  have object3 : pathObjectAt input.path 3 = 3#usize := by
    unfold pathObjectAt
    rw [owner, meaningful, target]
    rfl
  refine ⟨witness.carrier.trans owner, ?_, ?_, ?_, ?_, ?_⟩
  · have selected : output.path.source = pathObjectAt input.path 2 := by
      simpa [nerveSelectedCut, composed, cuts, spineCuts, simplexImage, nerveCut] using witness.source
    exact selected.trans object2
  · have selected : output.path.target = pathObjectAt input.path 3 := by
      simpa [nerveSelectedCut, composed, cuts, spineCuts, simplexImage, nerveCut] using witness.target
    exact selected.trans object3
  · simpa [nerveSelectedCut, composed, cuts, spineCuts, simplexImage, nerveCut] using witness.length
  · simpa [nerveSelectedCut, composed, cuts, spineCuts, simplexImage, nerveCut, meaningful, word] using witness.word
  · have exactCuts := cuts_exact output.cuts
        (⟨[0#usize, 0#usize, 1#usize], by decide⟩ : Array Std.Usize 3#usize) (by
      intro i bound
      have law := witness.cuts i bound
      have : i = 0 ∨ i = 1 ∨ i = 2 := by simp at bound; omega
      rcases this with rfl | rfl | rfl <;>
        simpa [nerveSelectedCut, composed, cuts, spineCuts, simplexImage, nerveCut] using law)
    exact congrArg (·.val) exactCuts

/-- Nested outer trimming and repeated selection agree on all meaningful fields. -/
theorem nested_outer_repeated_selection :
    ∃ (input : Nerve Unit 4#usize 3#usize 4#usize 3#usize)
      (middle successive direct : Nerve Unit 4#usize 3#usize 3#usize 3#usize),
      quiver.Quiv.new carrier.vertices carrier.arrows = ok (.Ok carrier) ∧
      path.Path.new 3#usize carrier 0#usize word = ok (.Ok input.path) ∧
      Nerve.new input.path spineCuts = ok (.Ok input) ∧
      affectus.simplex.SimplexMap.new 4#usize first.images = ok (.Ok first) ∧
      affectus.simplex.SimplexMap.new 3#usize next.images = ok (.Ok next) ∧
      affectus.simplex.SimplexMap.new 4#usize composed.images = ok (.Ok composed) ∧
      Nerve.reindex input first = ok middle ∧ Nerve.reindex middle next = ok successive ∧
      Nerve.reindex input composed = ok direct ∧ SameNerveObservation successive direct ∧
      direct.path.quiv = carrier ∧ direct.path.source = 2#usize ∧ direct.path.target = 3#usize ∧
      direct.path.length.val = 1 ∧ storedPathWord direct.path = [2#usize] ∧
      direct.cuts.val = [0#usize, 0#usize, 1#usize] := by
  obtain ⟨input, valid, carrierRun, pathRun, inputRun, owner, _, target, _, meaningful, cuts⟩ :=
    input_complete 3#usize (by decide)
  obtain ⟨middle, successive, direct, firstRun, nextRun, directRun, observation⟩ :=
    reindex_composition_complete input valid first first_valid next next_valid composed composed_valid images_compose
  exact ⟨input, middle, successive, direct, carrierRun, pathRun, inputRun, first_admitted,
    next_admitted, composed_admitted, firstRun, nextRun, directRun, observation,
    composed_fields input valid owner target meaningful cuts direct directRun⟩

private def paddedPath (padding : Std.Usize) : path.Path Unit 4#usize 3#usize 4#usize :=
  ⟨carrier, 0#usize, 3#usize, ⟨[0#usize, 1#usize, 2#usize, padding], by simp⟩, 3#usize⟩
private def paddedNerve (padding : Std.Usize) : Nerve Unit 4#usize 3#usize 4#usize 4#usize :=
  ⟨paddedPath padding, spineCuts⟩
private theorem padded_valid (padding : Std.Usize) : StoredNerveValid (paddedNerve padding) := by
  refine ⟨⟨by simp [paddedNerve, paddedPath], by simp [paddedNerve, paddedPath], ?_⟩, carrier_valid, spine_valid⟩
  change (incidenceSystem carrier.arrows.val).Path word.val 0#usize 3#usize
  exact word_connected

private theorem padded_identity_run (padding : Std.Usize) :
    Nerve.reindex (paddedNerve padding) identity = ok (paddedNerve 0#usize) := by
  have cutsRun : Nerve.reindex_cuts Unit 4#usize 3#usize 4#usize spineCuts identity.images 0#usize = ok spineCuts := by
    obtain ⟨actual, run, entries⟩ := reindex_cuts_complete Unit 4#usize 3#usize 4#usize spineCuts identity.images 0#usize
      identity_valid.imageBound (by intro i bound; simp)
    have same := cuts_exact actual spineCuts (by
      intro i bound
      simpa [nerveSelectedCut, identity_images i bound] using entries i bound)
    exact run.trans (congrArg Result.ok same)
  have segmentRun : path.Path.segment (paddedPath padding) 0#usize 3#usize = ok (paddedPath 0#usize) := by
    have valid := (padded_valid padding).path
    have beginRun : path.Path.vertex_at (paddedPath padding) 0#usize = ok ⟨carrier, 0#usize⟩ :=
      vertex_at_complete (paddedPath padding) valid 0#usize (by simp [paddedPath])
    have endRun : path.Path.vertex_at (paddedPath padding) 3#usize = ok ⟨carrier, 3#usize⟩ :=
      vertex_at_complete (paddedPath padding) valid 3#usize (by simp [paddedPath])
    have owner : (paddedPath padding).quiv = carrier := rfl
    let initial : path.Path Unit 4#usize 3#usize 4#usize :=
      ⟨carrier, 0#usize, 0#usize, Array.repeat 4#usize 0#usize, 0#usize⟩
    have emptyRun : path.Path.empty 4#usize carrier 0#usize = ok initial := rfl
    obtain ⟨difference, subtract, differenceValue⟩ := spec_imp_exists
      (Std.Usize.sub_spec (x := 3#usize) (y := 0#usize) (by decide))
    have differenceEq : difference = 3#usize := UScalar.eq_of_val_eq (by simpa using differenceValue.1)
    subst difference
    obtain ⟨⟨destination, back⟩, destinationRun, _, destinationLength, backWord⟩ :=
      spec_imp_exists (Array.index_mut_SliceIndexRangeToUsizeSlice initial.word
        { «end» := 3#usize } (by decide))
    obtain ⟨copied, copiedRun, copiedWord, copiedLength⟩ := spec_imp_exists
      (Array.index_SliceIndexRangeUsizeSlice.step (paddedPath padding).word
        { start := 0#usize, «end» := 3#usize } (by decide) (by decide))
    have sameLength : destination.length = copied.length := by
      dsimp only at destinationLength copiedLength
      simpa only [UScalar.ofNatCore_val_eq, Nat.sub_zero] using destinationLength.trans copiedLength.symm
    obtain ⟨copy, copyRun, copyEq⟩ := spec_imp_exists
      (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyUsize destination copied sameLength)
    subst copy
    have wordEq : back copied = (paddedPath 0#usize).word := by
      apply Subtype.ext
      rw [backWord, copiedWord]
      simp [initial, paddedPath, Array.repeat, List.slice, List.setSlice!]
    simp only [path.Path.segment, beginRun, bind_tc_ok, owner, emptyRun, subtract,
      destinationRun, copiedRun, endRun]
    dsimp! only
    simp only [copyRun, bind_tc_ok]
    simpa only [wordEq] using (show
      ok { initial with target := 3#usize, word := (paddedPath 0#usize).word, length := 3#usize } =
        ok (paddedPath 0#usize) from rfl)
  obtain ⟨predecessor, subtract, predecessorValue⟩ := spec_imp_exists
    (Std.Usize.sub_spec (x := 4#usize) (y := 1#usize) (by decide))
  have predecessorEq : predecessor = 3#usize := UScalar.eq_of_val_eq (by simpa using predecessorValue.1)
  subst predecessor
  simp only [Nerve.reindex, affectus.simplex.SimplexMap.impl.images, bind_tc_ok,
    Array.index_usize, identity, paddedNerve, spineCuts, Array.getElem?_Usize_eq,
    UScalar.ofNatCore_val_eq, List.getElem?_cons_zero, List.getElem?_cons_succ,
    subtract, segmentRun]
  change (do
    let selected ← Nerve.reindex_cuts Unit 4#usize 3#usize 4#usize spineCuts identity.images 0#usize
    ok { path := paddedPath 0#usize, cuts := selected }) = ok (paddedNerve 0#usize)
  rw [cutsRun]
  rfl

/-- This raw-model control asserts no native reachability of arbitrary padding. -/
theorem identity_clears_raw_padding (padding : Std.Usize) :
    ∃ output : Nerve Unit 4#usize 3#usize 4#usize 4#usize,
      quiver.Quiv.new carrier.vertices carrier.arrows = ok (.Ok carrier) ∧
      Nerve.new (paddedPath padding) spineCuts = ok (.Ok (paddedNerve padding)) ∧
      affectus.simplex.SimplexMap.new 4#usize identity.images = ok (.Ok identity) ∧
      Nerve.reindex (paddedNerve padding) identity = ok output ∧
      SameNerveObservation output (paddedNerve padding) ∧
      output.path.word.val = [0#usize, 1#usize, 2#usize, 0#usize] ∧
      (padding ≠ 0#usize → output ≠ paddedNerve padding) := by
  have admitted : Nerve.new (paddedPath padding) spineCuts = ok (.Ok (paddedNerve padding)) :=
    (nerve_new_success_iff _ _ _).mpr ⟨rfl, spine_valid⟩
  have observation := reindex_identity_observation (paddedNerve padding) (padded_valid padding)
    identity identity_valid identity_images (paddedNerve 0#usize) (padded_identity_run padding)
  refine ⟨paddedNerve 0#usize, carrier_admitted, admitted, identity_admitted,
    padded_identity_run padding, observation, rfl, ?_⟩
  intro nonzero same
  have words := congrArg (fun x => x.path.word.val) same
  have last := congrArg (fun xs : List Std.Usize => xs[3]?.getD 0#usize) words
  exact nonzero (by simpa [paddedNerve, paddedPath] using last.symm)

private def zeroCuts : Array Std.Usize 4#usize := ⟨[0#usize, 0#usize, 0#usize, 0#usize], by decide⟩
private theorem zero_cuts_valid : NerveCutsValid 0#usize zeroCuts := by
  refine ⟨by decide, ?_, ?_, rfl, rfl⟩
  · intro i bound
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by simp at bound; omega
    rcases this with rfl | rfl | rfl | rfl <;> simp [zeroCuts, nerveCut]
  · intro i bound positive
    have : i = 1 ∨ i = 2 ∨ i = 3 := by simp at bound; omega
    rcases this with rfl | rfl | rfl <;> simp [zeroCuts, nerveCut]

/-- Zero word capacity admits identity and composed actions on repeated cuts. -/
theorem zero_capacity_actions :
    ∃ (input same : Nerve Unit 4#usize 3#usize 4#usize 0#usize)
      (middle successive direct : Nerve Unit 4#usize 3#usize 3#usize 0#usize),
      quiver.Quiv.new carrier.vertices carrier.arrows = ok (.Ok carrier) ∧
      path.Path.new 0#usize carrier 2#usize ⟨[], by simp⟩ = ok (.Ok input.path) ∧
      Nerve.new input.path zeroCuts = ok (.Ok input) ∧
      affectus.simplex.SimplexMap.new 4#usize identity.images = ok (.Ok identity) ∧
      affectus.simplex.SimplexMap.new 4#usize first.images = ok (.Ok first) ∧
      affectus.simplex.SimplexMap.new 3#usize next.images = ok (.Ok next) ∧
      affectus.simplex.SimplexMap.new 4#usize composed.images = ok (.Ok composed) ∧
      Nerve.reindex input identity = ok same ∧ SameNerveObservation same input ∧
      Nerve.reindex input first = ok middle ∧ Nerve.reindex middle next = ok successive ∧
      Nerve.reindex input composed = ok direct ∧ SameNerveObservation successive direct ∧
      direct.path.source = 2#usize ∧ direct.path.target = 2#usize ∧
      direct.path.length.val = 0 ∧ storedPathWord direct.path = [] ∧
      direct.cuts.val = [0#usize, 0#usize, 0#usize] := by
  let empty : Slice Std.Usize := ⟨[], by simp⟩
  obtain ⟨path, pathRun, owner, _, target, length, _, meaningful, _⟩ :=
    path_new_complete 0#usize carrier 2#usize 2#usize empty (by decide) (by simp [empty]) (LTS.Path.nil _)
  change storedPathWord path = empty.val at meaningful
  have lengthEq : path.length = 0#usize := UScalar.eq_of_val_eq (by
    simpa [empty] using congrArg UScalar.val length)
  let input : Nerve Unit 4#usize 3#usize 4#usize 0#usize := ⟨path, zeroCuts⟩
  have inputRun : Nerve.new path zeroCuts = ok (.Ok input) :=
    (nerve_new_success_iff _ _ _).mpr ⟨rfl, by simpa [lengthEq] using zero_cuts_valid⟩
  have valid : StoredNerveValid input :=
    ⟨path_new_stored_valid _ _ _ _ _ pathRun, by simpa [input, owner] using carrier_valid,
      ((nerve_new_success_iff _ _ _).mp inputRun).2⟩
  obtain ⟨same, identityRun, identityObservation⟩ :=
    reindex_identity_complete input valid identity identity_valid identity_images
  obtain ⟨middle, successive, direct, firstRun, nextRun, directRun, observation⟩ :=
    reindex_composition_complete input valid first first_valid next next_valid composed composed_valid images_compose
  have witness := nerve_reindex_success input valid composed composed_valid direct directRun
  have object : pathObjectAt path 0 = 2#usize := by
    unfold pathObjectAt
    rw [meaningful, target]
    rfl
  refine ⟨input, same, middle, successive, direct, carrier_admitted, pathRun, inputRun,
    identity_admitted, first_admitted, next_admitted, composed_admitted, identityRun,
    identityObservation, firstRun, nextRun, directRun, observation, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [input, nerveSelectedCut, composed, zeroCuts, simplexImage, nerveCut] using witness.source.trans object
  · simpa [input, nerveSelectedCut, composed, zeroCuts, simplexImage, nerveCut] using witness.target.trans object
  · simpa [input, nerveSelectedCut, composed, zeroCuts, simplexImage, nerveCut] using witness.length
  · simpa [input, nerveSelectedCut, composed, zeroCuts, simplexImage, nerveCut] using witness.word
  · have exactCuts := cuts_exact direct.cuts (⟨[0#usize, 0#usize, 0#usize], by decide⟩ : Array Std.Usize 3#usize) (by
      intro i bound
      have law := witness.cuts i bound
      have : i = 0 ∨ i = 1 ∨ i = 2 := by simp at bound; omega
      rcases this with rfl | rfl | rfl <;>
        simpa [input, nerveSelectedCut, composed, zeroCuts, simplexImage, nerveCut] using law)
    exact congrArg (·.val) exactCuts

/-- Admission alone cannot replace the composed-image premise. -/
theorem wrong_composed_images_separate :
    ∃ (input : Nerve Unit 4#usize 3#usize 4#usize 3#usize)
      (middle successive direct different : Nerve Unit 4#usize 3#usize 3#usize 3#usize),
      quiver.Quiv.new carrier.vertices carrier.arrows = ok (.Ok carrier) ∧
      path.Path.new 3#usize carrier 0#usize word = ok (.Ok input.path) ∧
      Nerve.new input.path spineCuts = ok (.Ok input) ∧
      affectus.simplex.SimplexMap.new 4#usize first.images = ok (.Ok first) ∧
      affectus.simplex.SimplexMap.new 3#usize next.images = ok (.Ok next) ∧
      affectus.simplex.SimplexMap.new 4#usize composed.images = ok (.Ok composed) ∧
      affectus.simplex.SimplexMap.new 4#usize wrong.images = ok (.Ok wrong) ∧
      Nerve.reindex input first = ok middle ∧ Nerve.reindex middle next = ok successive ∧
      Nerve.reindex input composed = ok direct ∧ Nerve.reindex input wrong = ok different ∧
      SameNerveObservation successive direct ∧ successive.path.length.val = 1 ∧
      different.path.length.val = 2 ∧ storedPathWord different.path = [1#usize, 2#usize] ∧
      ¬ SameNerveObservation successive different := by
  obtain ⟨input, valid, carrierRun, pathRun, inputRun, owner, _, target, _, meaningful, cuts⟩ :=
    input_complete 3#usize (by decide)
  obtain ⟨middle, successive, direct, firstRun, nextRun, directRun, observation⟩ :=
    reindex_composition_complete input valid first first_valid next next_valid composed composed_valid images_compose
  obtain ⟨different, wrongRun, wrongWitness⟩ := nerve_reindex_complete input valid wrong wrong_valid
  have directFields := composed_fields input valid owner target meaningful cuts direct directRun
  have successiveLength : successive.path.length.val = 1 := by rw [observation.length]; exact directFields.2.2.2.1
  have wrongLength : different.path.length.val = 2 := by
    simpa [nerveSelectedCut, wrong, cuts, spineCuts, simplexImage, nerveCut] using wrongWitness.length
  have wrongWord : storedPathWord different.path = [1#usize, 2#usize] := by
    simpa [nerveSelectedCut, wrong, cuts, spineCuts, simplexImage, nerveCut, meaningful, word] using wrongWitness.word
  refine ⟨input, middle, successive, direct, different, carrierRun, pathRun, inputRun,
    first_admitted, next_admitted, composed_admitted, wrong_admitted, firstRun,
    nextRun, directRun, wrongRun, observation, successiveLength, wrongLength, wrongWord, ?_⟩
  intro same
  have lengths := congrArg UScalar.val same.length
  rw [successiveLength, wrongLength] at lengths
  omega

end Minerva.Verification.Potentia.NerveActionExamples


/-- info: 'Minerva.Verification.Potentia.NerveActionExamples.nested_outer_repeated_selection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.NerveActionExamples.nested_outer_repeated_selection

/-- info: 'Minerva.Verification.Potentia.NerveActionExamples.identity_clears_raw_padding' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.NerveActionExamples.identity_clears_raw_padding

/-- info: 'Minerva.Verification.Potentia.NerveActionExamples.zero_capacity_actions' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.NerveActionExamples.zero_capacity_actions

/-- info: 'Minerva.Verification.Potentia.NerveActionExamples.wrong_composed_images_separate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.NerveActionExamples.wrong_composed_images_separate
