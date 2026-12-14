import Minerva.Verification.Potentia.NerveOwnerContact

/-! A complete zero-budget snapshot and equal-payload foreign-owner controls. -/
namespace Minerva.Verification.Potentia.NerveOwnerContactExamples
open Aeneas Aeneas.Std Result potentia path_mapping nerve word_substitution
open Minerva.Verification.KripkeQuiver
open Minerva.Verification.Potentia.NerveOwnerContact
open _root_.Potentia.OwnerContact

private def carrier : quiver.Quiv Unit 1#usize 0#usize :=
  ⟨⟨[()], by decide⟩, ⟨[], by decide⟩, 0#u8⟩
private def substitution : WordSubstitution 0#usize 0#usize :=
  ⟨⟨[], by decide⟩, ⟨[], by decide⟩⟩
private def mapping : PathMap Unit Unit 1#usize 0#usize 1#usize 0#usize 0#usize :=
  ⟨carrier, carrier, ⟨[0#usize], by decide⟩, substitution⟩
private def input : Nerve Unit 1#usize 0#usize 1#usize 0#usize :=
  ⟨⟨carrier, 0#usize, 0#usize, ⟨[], by decide⟩, 0#usize⟩,
    ⟨[0#usize], by decide⟩⟩
private def emptyWord : Slice Usize := ⟨[], by simp⟩

private def world : CarrierIdentity.World Nat Nat where
  locate := some
  separated := fun first second => Option.some.inj (first.trans second.symm)

private def native : CarrierIdentity.Native Nat Nat where
  valid := fun _ => True
  address := id
  guard := fun left right => decide (left = right)
  guard_spec := by intro left right _ _; simp

private def observedMap : MapRecord Nat :=
  ⟨0, 2, ⟨1#usize, mapping.vertices⟩, ⟨0#usize, 0#usize, substitution⟩⟩
private def observedNerve (reference : Nat) : NerveRecord Nat 1#usize 0#usize :=
  ⟨reference, input.path.source, input.path.target, input.path.word,
    input.path.length, input.cuts⟩
private def loadMap (_ : Unit) (_ : Nat) : Option (MapRecord Nat) := some observedMap
private def loadNerve (_ : Unit) (reference : Nat) :
    Option (NerveRecord Nat 1#usize 0#usize) := some (observedNerve reference)
private def changedNerve : NerveRecord Nat 1#usize 0#usize :=
  { observedNerve 0 with cuts := ⟨[1#usize], by decide⟩ }
private def loadChangedNerve (_ : Unit) (_ : Nat) :
    Option (NerveRecord Nat 1#usize 0#usize) := some changedNerve
private def decode (_ : Unit) (_ : Nat) : Option (quiver.Quiv Unit 1#usize 0#usize) :=
  some carrier

private theorem carrier_valid : QuiverValid carrier := by
  intro i bound
  simp at bound

private theorem mapping_valid : PathMapWitness mapping := by
  refine ⟨carrier_valid, ?_, ?_, ?_⟩
  · intro i bound
    simp at bound
  · intro i bound
    have same : i = 0 := by simp at bound; omega
    subst i
    simp [mapping]
  · intro arrow bound
    simp at bound

private theorem path_admitted :
    path.Path.new 0#usize carrier 0#usize emptyWord = ok (.Ok input.path) := by
  obtain ⟨output, returned, owner, source, target, length, _, _, _⟩ :=
    path_new_complete 0#usize carrier 0#usize 0#usize emptyWord
      (by decide) (by decide) (MinervaOrder.Spine.LTS.Path.nil _)
  have empty : output.word = input.path.word := by
    apply Subtype.ext
    have size : output.word.val.length = 0 := by simp
    simpa [input] using List.eq_nil_of_length_eq_zero size
  have lengthEq : output.length = input.path.length := by
    apply UScalar.eq_of_val_eq
    simpa [input, emptyWord, Slice.len] using congrArg UScalar.val length
  have same : output = input.path := by
    cases output
    simp_all [input]
  simpa only [same] using returned

private theorem nerve_admitted : Nerve.new input.path input.cuts = ok (.Ok input) := by
  apply (nerve_new_success_iff input.path input.cuts input).mpr
  refine ⟨rfl, by decide, ?_, ?_, rfl, rfl⟩
  · intro i bound
    have same : i = 0 := by simp at bound; omega
    subst i
    decide
  · intro i bound positive
    simp at bound
    omega

private theorem input_valid : StoredNerveValid input := by
  have pathRun := path_admitted
  have nerveRun := nerve_admitted
  exact ⟨path_new_stored_valid _ _ _ _ _ pathRun, carrier_valid,
    ((nerve_new_success_iff _ _ _).mp nerveRun).2⟩

private theorem map_related :
    Minerva.Verification.Potentia.OwnerContact.RelatedMap () loadMap decode decode
      10 observedMap mapping := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem nerve_related (reference : Nat) :
    RelatedNerve () loadNerve decode reference (observedNerve reference) input := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem targeted (reference : Nat) :
    CarrierIdentity.Targets world native reference reference := ⟨True.intro, rfl⟩

/-- Constructor evidence and one faithful owner snapshot feed a real mapped return. -/
theorem constructor_snapshot_complete :
    quiver.Quiv.new carrier.vertices carrier.arrows = ok (.Ok carrier) ∧
    PathMap.new carrier carrier mapping.vertices substitution = ok (.Ok mapping) ∧
    path.Path.new 0#usize carrier 0#usize emptyWord = ok (.Ok input.path) ∧
    Nerve.new input.path input.cuts = ok (.Ok input) ∧
    ∃ output, PathMap.map_nerve_checked 0#usize mapping input
        (native.guard observedMap.source (observedNerve 0).carrier) = ok (.Ok output) ∧
      NerveMappingWitness mapping input output := by
  have mapRun : PathMap.new carrier carrier mapping.vertices substitution = ok (.Ok mapping) :=
    (path_map_new_success_iff _ _ _ _ carrier_valid mapping_valid.imagesValid mapping).mpr
      ⟨rfl, mapping_valid⟩
  have carrierRun : quiver.Quiv.new carrier.vertices carrier.arrows = ok (.Ok carrier) :=
    (quiver_new_success_iff _ _ _).mpr ⟨rfl, carrier_valid⟩
  refine ⟨carrierRun, mapRun, path_admitted, nerve_admitted, ?_⟩
  apply grounded_complete 0#usize () loadMap loadNerve decode decode
    10 0 observedMap (observedNerve 0) mapping input map_related (nerve_related 0)
    world native (fun _ => carrier)
  · intro _ _ _
    rfl
  · exact targeted 0
  · exact targeted 0
  · rfl
  · exact mapping_valid
  · exact carrier_valid
  · exact input_valid
  · simp [mapping, input, storedPathWord, expandedLength]

/-- Equal decoded payloads do not authorize the foreign native carrier. -/
theorem equal_payload_foreign_refuses :
    decode () observedMap.source = decode () (observedNerve 1).carrier ∧
    PathMap.map_nerve_checked 0#usize mapping input
        (native.guard observedMap.source (observedNerve 1).carrier) =
      ok (.Err (.Map .WrongQuiv)) := by
  refine ⟨rfl, ?_⟩
  exact foreign_refuses 0#usize world native (targeted 0) (targeted 1)
    (by decide) mapping input

/-- A loaded record with different cuts cannot inhabit the complete relation. -/
theorem changed_cuts_rejected :
    loadChangedNerve () 0 = some changedNerve ∧
    ¬ RelatedNerve () loadChangedNerve decode 0 changedNerve input := by
  refine ⟨rfl, ?_⟩
  intro related
  have cuts := related.2.2.2.2.2.2
  have entries := congrArg (fun values => values.val) cuts
  simp [changedNerve, input] at entries

end Minerva.Verification.Potentia.NerveOwnerContactExamples

/-- info: 'Minerva.Verification.Potentia.NerveOwnerContactExamples.constructor_snapshot_complete' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.NerveOwnerContactExamples.constructor_snapshot_complete

/-- info: 'Minerva.Verification.Potentia.NerveOwnerContactExamples.equal_payload_foreign_refuses' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.NerveOwnerContactExamples.equal_payload_foreign_refuses

/-- info: 'Minerva.Verification.Potentia.NerveOwnerContactExamples.changed_cuts_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.NerveOwnerContactExamples.changed_cuts_rejected
