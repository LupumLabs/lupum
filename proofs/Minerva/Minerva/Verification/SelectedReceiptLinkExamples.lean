import Minerva.Verification.SelectedReceiptLink

/-!
# Finite controls for selected receipt links

One declared occurrence and receipt can have several immutable descriptions.
The protected origin is unchanged in every example.
-/

namespace Minerva.Verification.SelectedReceiptLink.Examples

open FiniteReceiptAlignment

private structure Origin where
  issuer : Nat
  occurrence : Nat
  activation : Nat
  receipt : Nat
  deriving DecidableEq

private def recorded : Origin := ⟨1, 3, 2, 8⟩

private def schema {M : Type} (width : M → Nat) : Fibres Origin where
  middle _ := M
  left _ m := Fin (width m)
  right _ m := Fin (width m)

private instance {M : Type} [DecidableEq M] (width : M → Nat) :
    DecidableEq (schema width).Middle :=
  inferInstanceAs (DecidableEq (Σ _ : Origin, M))

private instance {M : Type} [DecidableEq M] (width : M → Nat) :
    DecidableEq (schema width).Triple :=
  inferInstanceAs (DecidableEq (Σ m : (schema width).Middle, Fin (width m.2) × Fin (width m.2)))

private def arity (branch : Bool) : Nat := if branch then 2 else 1

private abbrev Rich := schema (fun m : Bool × Bool => arity m.1)
private abbrev Coded := schema (fun m : Option Bool => arity (m.getD false))
private abbrev Flat := schema (fun _ : Unit => 1)

private def lastSlot (branch : Bool) : Fin (arity branch) :=
  ⟨if branch then 1 else 0, by cases branch <;> decide⟩

private def firstSlot (branch : Bool) : Fin (arity branch) :=
  ⟨0, by cases branch <;> decide⟩

private def rich (branch tag : Bool) : Rich.Triple :=
  ⟨⟨recorded, (branch, tag)⟩, lastSlot branch, firstSlot branch⟩

private def coded (branch : Bool) : Coded.Triple :=
  ⟨⟨recorded, some branch⟩, lastSlot branch, firstSlot branch⟩

private def flat : Flat.Triple := ⟨⟨recorded, ()⟩, (0 : Fin 1), (0 : Fin 1)⟩

private def table {F : Fibres Origin} (rows : List F.Triple) : Table F where
  left := rows.map fun r => ⟨r.1, r.2.1⟩
  right := rows.map fun r => ⟨r.1, r.2.2⟩
  qualifies _ := true

private def identityLeg {F : Fibres Origin} (source : Table F) : Experiment F F where
  source := source
  transport := ⟨fun _ m => m, fun _ _ a => a, fun _ _ b => b⟩
  targetQualifies _ := true

private def eraseTag : Transport Rich Coded where
  middle _ m := some m.1
  left _ _ a := a
  right _ _ b := b

private def restoreTag (tag : Bool) : Coded.Triple → Option Rich.Triple
  | ⟨⟨_, none⟩, _, _⟩ => none
  | ⟨⟨caller, some branch⟩, a, b⟩ => some ⟨⟨caller, (branch, tag)⟩, a, b⟩

private def keep (tag : Bool) : Bridge Rich Coded := ⟨eraseTag, restoreTag tag⟩

private def richFirst : Experiment Rich Rich :=
  identityLeg (table [rich false false, rich false true, rich true false, rich true true])

private def codedLast : Experiment Coded Coded := identityLeg (table [coded false, coded true])

/-- Erasure merges two descriptions at each branch. Both dependent arm slots
survive and backward replay returns exactly the supplied description bit. -/
theorem dependent_replay (branch tag : Bool) :
    eraseTag.mapTriple (rich branch false) = eraseTag.mapTriple (rich branch true) ∧
    ∃ t, (keep tag).replay some some (coded branch) = some t ∧
      LegalPath richFirst (keep tag) codedLast t ∧
      t.right = coded branch ∧ t.left = rich branch tag ∧ t.source = rich branch tag ∧
      t.source.2.1.val = (if branch then 1 else 0) ∧ t.source.2.2.val = 0 := by
  have first := (richFirst.check_iff some).mp (by decide)
  have last := (codedLast.check_iff some).mp (by decide)
  have valid := ((keep tag).check_iff richFirst.target codedLast.source codedLast.target some).mp
    (by cases tag <;> decide)
  have eligible := (codedLast.target.mem_join_iff (coded branch)).mp (by cases branch <;> decide)
  obtain ⟨t, replay, path⟩ := valid.replay first last _ eligible
  obtain ⟨_, hr, hl, ha⟩ := ((keep tag).replay_eq_some_iff _ _ _ _).mp replay
  have right := (Option.some.inj hr).symm
  rw [right] at hl
  have left : t.left = rich branch tag := (Option.some.inj hl).symm
  have source : t.source = rich branch tag := (Option.some.inj ha).symm.trans left
  exact ⟨rfl, t, replay, path, right, left, source, by rw [source]; rfl, by rw [source]; rfl⟩

private def singleFirst : Experiment Flat Flat := identityLeg (table [flat])

private def embed : Transport Flat Coded where
  middle _ _ := some false
  left _ _ a := a
  right _ _ b := b

private def collapse {F : Fibres Origin} : Transport F Flat where
  middle _ _ := ()
  left _ _ _ := (0 : Fin 1)
  right _ _ _ := (0 : Fin 1)

private def collapsed (rows : List Coded.Triple) : Experiment Coded Flat where
  source := table rows
  transport := collapse
  targetQualifies _ := true

private def twoRight : Experiment Coded Flat := collapsed [coded false, coded true]

private def chooseRight (tag : Bool) (_ : Flat.Triple) : Option Coded.Triple := some (coded tag)

private def liftReached (r : Coded.Triple) : Option Flat.Triple :=
  if r = coded false then some flat else none

private def oneLift : Bridge Flat Coded := ⟨embed, liftReached⟩

private theorem no_preimage (x : Flat.Triple) : embed.mapTriple x ≠ coded true := by
  intro h
  have middle : some false = some true :=
    congrArg (fun row : Coded.Triple => row.1.2) h
  cases middle

/-- The unused eligible right row has an empty lift fibre. Choosing the reached
row accepts. Choosing the other one rejects every possible supplied lift while
preserving the outer alignments, forward legality and exact endpoint image. -/
theorem missed_selected_middle :
    singleFirst.Alignment some ∧ twoRight.Alignment (chooseRight true) ∧
    (∀ l, singleFirst.target.Eligible l → twoRight.source.Eligible (embed.mapTriple l)) ∧
    (∀ d, twoRight.target.Eligible d ↔ ∃ a, singleFirst.source.Eligible a ∧
      oneLift.map singleFirst.transport twoRight.transport a = d) ∧
    twoRight.source.Eligible (coded true) ∧
    (∀ x, embed.mapTriple x ≠ coded true) ∧
    oneLift.check singleFirst.target twoRight.source twoRight.target (chooseRight false) = true ∧
    (∀ k : Coded.Triple → Option Flat.Triple,
      (Bridge.mk embed k).check singleFirst.target twoRight.source twoRight.target (chooseRight true) = false) := by
  have first := (singleFirst.check_iff some).mp (by decide)
  have last := (twoRight.check_iff (chooseRight false)).mp (by decide)
  have good := (oneLift.check_iff singleFirst.target twoRight.source twoRight.target (chooseRight false)).mp
    (by decide)
  refine ⟨first, (twoRight.check_iff _).mp (by decide), good.forward, good.exact first last,
    (twoRight.source.mem_join_iff _).mp (by decide), no_preimage, by decide, fun k => ?_⟩
  let candidate : Bridge Flat Coded := ⟨embed, k⟩
  change candidate.check _ _ _ _ = false
  cases checked : candidate.check singleFirst.target twoRight.source twoRight.target (chooseRight true) with
  | false => rfl
  | true =>
    have valid := (candidate.check_iff _ _ _ _).mp checked
    have eligible := (twoRight.target.mem_join_iff flat).mp (by decide)
    obtain ⟨r, l, hr, _, _, mapped⟩ := valid.selected flat eligible
    exact False.elim (no_preimage l (mapped.trans (Option.some.inj hr).symm))

/-- Cardinalities are counted at eligible row equality, which ignores repeated
encodings produced when two right rows project to the same final row. -/
theorem missed_selection_sizes :
    (∀ a, singleFirst.source.Eligible a ↔ a = flat) ∧
    (∀ l, singleFirst.target.Eligible l ↔ l = flat) ∧
    (∀ r, twoRight.source.Eligible r ↔ r = coded false ∨ r = coded true) ∧
    (∀ d, twoRight.target.Eligible d ↔ d = flat) ∧ coded false ≠ coded true := by
  have a : singleFirst.source.join = [flat] := by decide
  have l : singleFirst.target.join = [flat] := by decide
  have r : twoRight.source.join = [coded false, coded true] := by decide
  have d : twoRight.target.join = [flat, flat, flat, flat] := by decide
  simp [← Table.mem_join_iff, a, l, r, d]
  decide

private def branches : Span Flat Coded where
  Witness := Bool
  permitted := [false, true]
  left _ := flat
  right := coded
  sameCaller _ := rfl
  lift r := r.1.2

private instance : DecidableEq branches.Witness := inferInstanceAs (DecidableEq Bool)

/-- A listed witness still needs two eligible endpoints when no selection uses it. -/
theorem span_rejects_ineligible_incidence :
    branches.check (table []) codedLast.source (table [] : Table Coded) some = false ∧
    branches.check singleFirst.target (table []) (table [] : Table Coded) some = false := by
  decide

/-- Both endpoint rows have stored witnesses from one left row. Even a function
allowed to inspect that entire row cannot realize the relational image. -/
theorem joint_span_exceeds_every_deterministic_choice :
    branches.Valid singleFirst.target codedLast.source codedLast.target some ∧
    (∀ d, codedLast.target.Eligible d ↔ ∃ a, singleFirst.source.Eligible a ∧
      branches.Relates singleFirst.transport codedLast.transport a d) ∧
    (∀ tag, branches.replay some some (coded tag) =
      some (tag, ⟨coded tag, coded tag, flat, flat⟩)) ∧
    ¬ (branches.asBridge embed).Valid singleFirst.target codedLast.source codedLast.target some ∧
    (∀ f : Flat.Triple → Coded.Triple, ¬ ∀ d, codedLast.target.Eligible d →
      ∃ a, singleFirst.source.Eligible a ∧ f a = d) := by
  have valid := (branches.check_iff singleFirst.target codedLast.source codedLast.target some).mp (by decide)
  have first := (singleFirst.check_iff some).mp (by decide)
  have last := (codedLast.check_iff some).mp (by decide)
  have eligible (b : Bool) : codedLast.target.Eligible (coded b) :=
    (codedLast.target.mem_join_iff _).mp (by cases b <;> decide)
  have chosen (l : Flat.Triple) (hl : singleFirst.target.Eligible l) :
      ∃ w ∈ branches.permitted, branches.left w = l ∧ branches.right w = embed.mapTriple l := by
    obtain rfl := (missed_selection_sizes.2.1 l).mp hl
    exact ⟨false, .head _, rfl, rfl⟩
  refine ⟨valid, valid.exact first last, fun _ => rfl, ?_, ?_⟩
  · intro mapValid
    have sync := (valid.asBridge_iff embed chosen).mp mapValid
    exact no_preimage flat (sync _ (eligible true) _ true rfl rfl)
  · intro f covers
    obtain ⟨a, ha, imageA⟩ := covers (coded false) (eligible false)
    obtain ⟨b, hb, imageB⟩ := covers (coded true) (eligible true)
    rw [(missed_selection_sizes.1 a).mp ha] at imageA
    rw [(missed_selection_sizes.1 b).mp hb] at imageB
    exact missed_selection_sizes.2.2.2.2 (imageA.symm.trans imageB)

private def diamondFirst : Experiment Rich Rich := identityLeg (table [rich true false, rich true true])

private def upperLast : Experiment Coded Flat := collapsed [coded true]
private def upper : Bridge Rich Coded := keep false

private def lower : Bridge Rich Flat := ⟨collapse, fun _ => some (rich true true)⟩
private def lowerLast : Experiment Flat Flat := identityLeg (table [flat])

private def upperSource (d : Flat.Triple) : Option Rich.Triple :=
  (upper.replay some (chooseRight true) d).map Trace.source

private def lowerSource (d : Flat.Triple) : Option Rich.Triple :=
  (lower.replay some some d).map Trace.source

/-- Both heterogeneous paths have certified replay and the same forward
effect. Their chosen source rows differ at the retained bit of one receipt. -/
theorem parallel_descriptions :
    upper.Contract diamondFirst upperLast some (chooseRight true) ∧
    lower.Contract diamondFirst lowerLast some some ∧ upperLast.target = lowerLast.target ∧
    (∀ a, upper.map diamondFirst.transport upperLast.transport a =
      lower.map diamondFirst.transport lowerLast.transport a) ∧
    upperLast.target.Eligible flat ∧
    upperSource flat = some (rich true false) ∧ lowerSource flat = some (rich true true) ∧
    (rich true false).1.1 = (rich true true).1.1 ∧ rich true false ≠ rich true true ∧
    agree upperLast.target upperSource lowerSource = false := by
  have first := (diamondFirst.check_iff some).mp (by decide)
  have up := (upperLast.check_iff (chooseRight true)).mp (by decide)
  have down := (lowerLast.check_iff some).mp (by decide)
  have upValid := (upper.check_iff _ _ _ _).mp
    (by decide : upper.check diamondFirst.target upperLast.source upperLast.target (chooseRight true) = true)
  have downValid := (lower.check_iff _ _ _ _).mp
    (by decide : lower.check diamondFirst.target lowerLast.source lowerLast.target some = true)
  exact ⟨(Bridge.valid_iff_contract first up).mp upValid, (Bridge.valid_iff_contract first down).mp downValid,
    rfl, fun _ => rfl, (upperLast.target.mem_join_iff _).mp (by decide), rfl, rfl, rfl, by decide, by decide⟩

end Minerva.Verification.SelectedReceiptLink.Examples

/-- info: 'Minerva.Verification.SelectedReceiptLink.Examples.dependent_replay' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.SelectedReceiptLink.Examples.dependent_replay

/-- info: 'Minerva.Verification.SelectedReceiptLink.Examples.missed_selected_middle' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.SelectedReceiptLink.Examples.missed_selected_middle

/-- info: 'Minerva.Verification.SelectedReceiptLink.Examples.missed_selection_sizes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.SelectedReceiptLink.Examples.missed_selection_sizes

/-- info: 'Minerva.Verification.SelectedReceiptLink.Examples.span_rejects_ineligible_incidence' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.SelectedReceiptLink.Examples.span_rejects_ineligible_incidence

/-- info: 'Minerva.Verification.SelectedReceiptLink.Examples.joint_span_exceeds_every_deterministic_choice' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.SelectedReceiptLink.Examples.joint_span_exceeds_every_deterministic_choice

/-- info: 'Minerva.Verification.SelectedReceiptLink.Examples.parallel_descriptions' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.SelectedReceiptLink.Examples.parallel_descriptions
