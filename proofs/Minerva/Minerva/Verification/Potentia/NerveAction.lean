import Minerva.Verification.Potentia.NerveReindex

/-! Observational laws for actual generated nerve actions. Complete carrier,
endpoints, meaningful word, length and cuts are retained. Padding and native
owner identity are outside this generated-value observation. -/

namespace Minerva.Verification.Potentia
open Aeneas Aeneas.Std Result potentia nerve

/-- Equality of all meaningful stored nerve data, independent of capacity padding. -/
structure SameNerveObservation {T : Type} {V A POINTS LEFT RIGHT : Std.Usize}
    (left : Nerve T V A POINTS LEFT) (right : Nerve T V A POINTS RIGHT) : Prop where
  carrier : left.path.quiv = right.path.quiv
  source : left.path.source = right.path.source
  target : left.path.target = right.path.target
  length : left.path.length = right.path.length
  word : storedPathWord left.path = storedPathWord right.path
  cuts : left.cuts = right.cuts

private theorem cuts_eq_of_values {POINTS : Std.Usize} (actual expected : Array Std.Usize POINTS)
    (entries : ∀ i, i < POINTS.val → (nerveCut actual i).val = (nerveCut expected i).val) :
    actual = expected := by
  apply Subtype.ext
  apply List.ext_getElem
  · simp
  · intro i leftBound rightBound
    have within : i < POINTS.val := by simpa using leftBound
    apply UScalar.eq_of_val_eq
    simpa only [nerveCut_eq actual i within, nerveCut_eq expected i within] using entries i within

/-- An actual identity-image action preserves every meaningful stored field. -/
theorem reindex_identity_observation {T : Type} {V A POINTS CAP : Std.Usize}
    (input : Nerve T V A POINTS CAP) (valid : StoredNerveValid input)
    (map : affectus.simplex.SimplexMap POINTS POINTS) (mapValid : SimplexMapValid map)
    (identityImages : ∀ i, i < POINTS.val → (simplexImage map.images i).val = i)
    (output : Nerve T V A POINTS CAP) (returned : Nerve.reindex input map = ok output) :
    SameNerveObservation output input := by
  have witness := nerve_reindex_success input valid map mapValid output returned
  have selected : ∀ i, i < POINTS.val → nerveSelectedCut input.cuts map.images i = nerveCut input.cuts i := by
    intro i bound
    simp only [nerveSelectedCut, identityImages i bound]
  have first : nerveSelectedCut input.cuts map.images 0 = 0#usize :=
    (selected 0 valid.cuts.nonempty).trans valid.cuts.first
  have lastBound : POINTS.val - 1 < POINTS.val := by have := valid.cuts.nonempty; omega
  have last : nerveSelectedCut input.cuts map.images (POINTS.val - 1) = input.path.length :=
    (selected _ lastBound).trans valid.cuts.last
  refine ⟨witness.carrier, ?_, ?_, ?_, ?_, ?_⟩
  · rw [witness.source, first]
    exact pathObjectAt_zero input.path valid.path
  · rw [witness.target, last]
    exact pathObjectAt_length input.path valid.path
  · apply UScalar.eq_of_val_eq
    simpa only [first, last, UScalar.ofNatCore_val_eq, Nat.sub_zero] using witness.length
  · rw [witness.word, first, last]
    simp only [UScalar.ofNatCore_val_eq, List.drop_zero, Nat.sub_zero]
    rw [← storedPathWord_length input.path valid.path, List.take_length]
  · apply cuts_eq_of_values
    intro i bound
    simpa only [first, selected i bound, UScalar.ofNatCore_val_eq, Nat.sub_zero] using witness.cuts i bound

/-- Offsets in the actual trimmed output name the corresponding input objects. -/
theorem reindex_pathObjectAt {T : Type} {V A POINTS SOURCE CAP : Std.Usize}
    (input : Nerve T V A POINTS CAP) (valid : StoredNerveValid input)
    (map : affectus.simplex.SimplexMap SOURCE POINTS) (mapValid : SimplexMapValid map)
    (output : Nerve T V A SOURCE CAP) (returned : Nerve.reindex input map = ok output)
    (position : Nat) (bound : position ≤ output.path.length.val) :
    pathObjectAt output.path position = pathObjectAt input.path
      ((nerveSelectedCut input.cuts map.images 0).val + position) := by
  have witness := nerve_reindex_success input valid map mapValid output returned
  have lastBound : SOURCE.val - 1 < SOURCE.val := by have := mapValid.sourcePositive; omega
  have ordered := valid.cuts.monotone
    (simplexImage_monotone map mapValid (Nat.zero_le (SOURCE.val - 1)) lastBound)
    (mapValid.imageBound _ lastBound)
  have endBound := valid.cuts.bounded _ (mapValid.imageBound _ lastBound)
  change (nerveSelectedCut input.cuts map.images 0).val ≤
    (nerveSelectedCut input.cuts map.images (SOURCE.val - 1)).val at ordered
  change (nerveSelectedCut input.cuts map.images (SOURCE.val - 1)).val ≤ input.path.length.val at endBound
  exact pathObjectAt_subword input.path output.path valid.path witness.valid.path
    (nerveSelectedCut input.cuts map.images 0).val
    (nerveSelectedCut input.cuts map.images (SOURCE.val - 1)).val ordered endBound
    witness.carrier witness.target witness.length witness.word position bound

private theorem nested_subword {α : Type} (word : List α) (a b c d : Nat)
    (ac : a ≤ c) (cd : c ≤ d) (db : d ≤ b) :
    ((((word.drop a).take (b - a)).drop (c - a)).take ((d - a) - (c - a))) =
      (word.drop c).take (d - c) := by
  rw [List.drop_take, List.drop_drop, List.take_take]
  have begin : a + (c - a) = c := by omega
  have length : (d - a) - (c - a) = d - c := by omega
  have available : (b - a) - (c - a) = b - c := by omega
  rw [begin, length, available, Nat.min_eq_left (by omega)]

/-- Actual successive actions agree with an admitted map having the composed images. -/
theorem reindex_composition_observation {T : Type}
    {V A POINTS MIDDLE SOURCE CAP : Std.Usize}
    (input : Nerve T V A POINTS CAP) (valid : StoredNerveValid input)
    (first : affectus.simplex.SimplexMap MIDDLE POINTS) (firstValid : SimplexMapValid first)
    (next : affectus.simplex.SimplexMap SOURCE MIDDLE) (nextValid : SimplexMapValid next)
    (composed : affectus.simplex.SimplexMap SOURCE POINTS) (composedValid : SimplexMapValid composed)
    (imagesCompose : ∀ i, i < SOURCE.val → (simplexImage composed.images i).val =
      (simplexImage first.images (simplexImage next.images i).val).val)
    (middle : Nerve T V A MIDDLE CAP) (firstRun : Nerve.reindex input first = ok middle)
    (successive direct : Nerve T V A SOURCE CAP)
    (nextRun : Nerve.reindex middle next = ok successive)
    (directRun : Nerve.reindex input composed = ok direct) :
    SameNerveObservation successive direct := by
  have firstWitness := nerve_reindex_success input valid first firstValid middle firstRun
  have nextWitness := nerve_reindex_success middle firstWitness.valid next nextValid successive nextRun
  have directWitness := nerve_reindex_success input valid composed composedValid direct directRun
  have lastBound : SOURCE.val - 1 < SOURCE.val := by have := nextValid.sourcePositive; omega
  have middleLastBound : MIDDLE.val - 1 < MIDDLE.val := by have := firstValid.sourcePositive; omega
  have selected : ∀ i, i < SOURCE.val → nerveSelectedCut input.cuts composed.images i =
      nerveSelectedCut input.cuts first.images (simplexImage next.images i).val := by
    intro i bound
    simp only [nerveSelectedCut, imagesCompose i bound]
  let a := (nerveSelectedCut input.cuts first.images 0).val
  let b := (nerveSelectedCut input.cuts first.images (MIDDLE.val - 1)).val
  let c := (nerveSelectedCut input.cuts composed.images 0).val
  let d := (nerveSelectedCut input.cuts composed.images (SOURCE.val - 1)).val
  have lower : ∀ i, i < SOURCE.val → a ≤ (nerveSelectedCut input.cuts composed.images i).val := by
    intro i bound
    rw [selected i bound]
    exact valid.cuts.monotone
      (simplexImage_monotone first firstValid (Nat.zero_le _) (nextValid.imageBound i bound))
      (firstValid.imageBound _ (nextValid.imageBound i bound))
  have upper : ∀ i, i < SOURCE.val → (nerveSelectedCut input.cuts composed.images i).val ≤ b := by
    intro i bound
    rw [selected i bound]
    have middleBound := nextValid.imageBound i bound
    exact valid.cuts.monotone
      (simplexImage_monotone first firstValid (by omega) middleLastBound)
      (firstValid.imageBound _ middleLastBound)
  have ac : a ≤ c := lower 0 nextValid.sourcePositive
  have cd : c ≤ d := valid.cuts.monotone
    (simplexImage_monotone composed composedValid (Nat.zero_le _) lastBound)
    (composedValid.imageBound _ lastBound)
  have db : d ≤ b := upper _ lastBound
  have stagedSelected : ∀ i, i < SOURCE.val →
      (nerveSelectedCut middle.cuts next.images i).val =
        (nerveSelectedCut input.cuts composed.images i).val - a := by
    intro i bound
    change (nerveCut middle.cuts (simplexImage next.images i).val).val = _
    rw [firstWitness.cuts _ (nextValid.imageBound i bound), ← selected i bound]
  refine ⟨nextWitness.carrier.trans (firstWitness.carrier.trans directWitness.carrier.symm),
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [nextWitness.source, directWitness.source]
    rw [reindex_pathObjectAt input valid first firstValid middle firstRun
      (nerveSelectedCut middle.cuts next.images 0).val
      (firstWitness.valid.cuts.bounded _ (nextValid.imageBound 0 nextValid.sourcePositive))]
    congr 1
    rw [stagedSelected 0 nextValid.sourcePositive]
    change a + (c - a) = c
    omega
  · rw [nextWitness.target, directWitness.target]
    rw [reindex_pathObjectAt input valid first firstValid middle firstRun
      (nerveSelectedCut middle.cuts next.images (SOURCE.val - 1)).val
      (firstWitness.valid.cuts.bounded _ (nextValid.imageBound _ lastBound))]
    congr 1
    rw [stagedSelected _ lastBound]
    change a + (d - a) = d
    omega
  · apply UScalar.eq_of_val_eq
    rw [nextWitness.length, directWitness.length,
      stagedSelected _ lastBound, stagedSelected 0 nextValid.sourcePositive]
    change (d - a) - (c - a) = d - c
    omega
  · rw [nextWitness.word, firstWitness.word, directWitness.word,
      stagedSelected _ lastBound, stagedSelected 0 nextValid.sourcePositive]
    exact nested_subword (storedPathWord input.path) a b c d ac cd db
  · apply cuts_eq_of_values
    intro i bound
    rw [nextWitness.cuts i bound, directWitness.cuts i bound,
      stagedSelected i bound, stagedSelected 0 nextValid.sourcePositive]
    change ((nerveSelectedCut input.cuts composed.images i).val - a) - (c - a) =
      (nerveSelectedCut input.cuts composed.images i).val - c
    omega

/-- Valid identity-image maps have an actual return with the complete observation law. -/
theorem reindex_identity_complete {T : Type} {V A POINTS CAP : Std.Usize}
    (input : Nerve T V A POINTS CAP) (valid : StoredNerveValid input)
    (map : affectus.simplex.SimplexMap POINTS POINTS) (mapValid : SimplexMapValid map)
    (identityImages : ∀ i, i < POINTS.val → (simplexImage map.images i).val = i) :
    ∃ output, Nerve.reindex input map = ok output ∧ SameNerveObservation output input := by
  obtain ⟨output, returned, _⟩ := nerve_reindex_complete input valid map mapValid
  exact ⟨output, returned, reindex_identity_observation input valid map mapValid identityImages output returned⟩

/-- Admitted image composition gives actual total actions and observational agreement. -/
theorem reindex_composition_complete {T : Type} {V A POINTS MIDDLE SOURCE CAP : Std.Usize}
    (input : Nerve T V A POINTS CAP) (valid : StoredNerveValid input)
    (first : affectus.simplex.SimplexMap MIDDLE POINTS) (firstValid : SimplexMapValid first)
    (next : affectus.simplex.SimplexMap SOURCE MIDDLE) (nextValid : SimplexMapValid next)
    (composed : affectus.simplex.SimplexMap SOURCE POINTS) (composedValid : SimplexMapValid composed)
    (imagesCompose : ∀ i, i < SOURCE.val → (simplexImage composed.images i).val =
      (simplexImage first.images (simplexImage next.images i).val).val) :
    ∃ (middle : Nerve T V A MIDDLE CAP) (successive direct : Nerve T V A SOURCE CAP),
      Nerve.reindex input first = ok middle ∧ Nerve.reindex middle next = ok successive ∧
      Nerve.reindex input composed = ok direct ∧ SameNerveObservation successive direct := by
  obtain ⟨middle, firstRun, firstWitness⟩ := nerve_reindex_complete input valid first firstValid
  obtain ⟨successive, nextRun, _⟩ := nerve_reindex_complete middle firstWitness.valid next nextValid
  obtain ⟨direct, directRun, _⟩ := nerve_reindex_complete input valid composed composedValid
  exact ⟨middle, successive, direct, firstRun, nextRun, directRun,
    reindex_composition_observation input valid first firstValid next nextValid composed composedValid
      imagesCompose middle firstRun successive direct nextRun directRun⟩

/-- info: 'Minerva.Verification.Potentia.SameNerveObservation' does not depend on any axioms -/
#guard_msgs in
#print axioms SameNerveObservation

/-- info: 'Minerva.Verification.Potentia.reindex_identity_observation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms reindex_identity_observation

/-- info: 'Minerva.Verification.Potentia.reindex_pathObjectAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms reindex_pathObjectAt

/-- info: 'Minerva.Verification.Potentia.reindex_composition_observation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms reindex_composition_observation

/-- info: 'Minerva.Verification.Potentia.reindex_identity_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms reindex_identity_complete

/-- info: 'Minerva.Verification.Potentia.reindex_composition_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms reindex_composition_complete

end Minerva.Verification.Potentia
