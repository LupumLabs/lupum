import Minerva.Verification.PetriEvent

/-!
# Aggregate bounds admit every row call in a finite event

The descriptors below package actual generated slices and successful source
validation. One bound on the complete nonnegative input/output sums suffices
for every intermediate call, starting with arbitrary existing rows. This is a
totality argument for the source-call trace, not for the descriptor loop that
must eventually construct that trace.
-/

namespace Minerva.Verification.PetriEventAdmission

open Aeneas Aeneas.Std Result
open minerva.metis.petri.assembly
open Minerva.Petri MinervaOrder.PetriNet
open Minerva.Verification.PetriAssembly Minerva.Verification.PetriEvent

/-- Checked source operands with the embedding supplied by their validated map. -/
structure AdmittedRows (width : Std.Usize) where
  component : Std.Usize
  map : Slice Std.Usize
  pre : Slice Std.U64
  post : Slice Std.U64
  localWidth : post.val.length = pre.val.length
  accepted : check_place_map component (Slice.len pre) map width = ok (.Ok ())
  place : Fin map.val.length ↪ Fin width.val
  coordinates : ∀ q, (place q).val = (placeAt map q.val).val

/-- Proof packaging of the existing source admission theorem; no native allocation. -/
noncomputable def AdmittedRows.ofChecked (width component : Std.Usize)
    (map : Slice Std.Usize) (pre post : Slice Std.U64)
    (localWidth : post.val.length = pre.val.length)
    (accepted : check_place_map component (Slice.len pre) map width = ok (.Ok ())) :
    AdmittedRows width :=
  let witness := place_map_embedding component (Slice.len pre) map width accepted
  ⟨component, map, pre, post, localWidth, accepted, Classical.choose witness,
    Classical.choose_spec witness⟩

def AdmittedRows.net {width : Std.Usize} (part : AdmittedRows width) : Net (Fin width.val) Unit :=
  contribution part.map part.pre part.post part.place

/-- Both accumulated sides fit independently; outputs cannot offset inputs. -/
def Fits {width : ℕ} (before : Rows) (parts : List (Net (Fin width) Unit)) : Prop :=
  ∀ p : Fin width,
    (cell before.1 0#u64 p.val).val + (synchronizeAll (fun _ => 0) parts).pre p () ≤ U64.max ∧
    (cell before.2 0#u64 p.val).val + (synchronizeAll (fun _ => 0) parts).post p () ≤ U64.max

theorem AdmittedRows.call {width : Std.Usize} (part : AdmittedRows width) (event : Std.Usize)
    (before : Rows) (preWidth : before.1.val.length = width.val)
    (postWidth : before.2.val.length = width.val)
    (fits : Fits before [part.net]) :
    ∃ after, RowCall width.val event part.net before after := by
  have dimensions : before.2.val.length = before.1.val.length := postWidth.trans preWidth.symm
  have lenEq : Slice.len before.1 = width := UScalar.eq_of_val_eq preWidth
  have rowsFit : RowsFit part.pre part.post part.map before.1 before.2 := by
    intro i inside
    have bounded := fits (part.place ⟨i, inside⟩)
    simpa only [AdmittedRows.net, contribution, align, Option.elim_some, synchronizeAll,
      synchronize, extendRow_at, Nat.add_zero, part.coordinates, rowSum] using bounded
  obtain ⟨nextPre, nextPost, call⟩ := RowCall.realizable event part.component part.map
    part.pre part.post before.1 before.2 part.place part.coordinates preWidth dimensions part.localWidth
    (by simpa only [lenEq] using part.accepted) rowsFit
  exact ⟨(nextPre, nextPost), call⟩

/-- A whole-event bound supplies every intermediate source-call overflow premise. -/
theorem trace_exists {width : Std.Usize} (parts : List (AdmittedRows width)) (event : Std.Usize)
    (before : Rows) (preWidth : before.1.val.length = width.val)
    (postWidth : before.2.val.length = width.val)
    (fits : Fits before (parts.map AdmittedRows.net)) :
    ∃ after, RowTrace width.val event (parts.map AdmittedRows.net) before after := by
  induction parts generalizing before with
  | nil => exact ⟨before, .nil before⟩
  | cons part rest ih =>
    have headFit : Fits before [part.net] := by
      intro p
      have bounded := fits p
      simp only [List.map_cons, synchronizeAll, synchronize] at bounded ⊢
      constructor <;> omega
    obtain ⟨middle, call⟩ := part.call event before preWidth postWidth headFit
    have middlePre : middle.1.val.length = width.val := call.equations.1.trans preWidth
    have middlePost : middle.2.val.length = width.val := call.equations.2.1.trans postWidth
    have tailFit : Fits middle (rest.map AdmittedRows.net) := by
      intro p
      obtain ⟨pre, post⟩ := call.equations.2.2 p
      have bounded := fits p
      simp only [List.map_cons, synchronizeAll, synchronize] at bounded
      rw [pre, post]
      simpa only [Nat.add_assoc] using bounded
    obtain ⟨after, tail⟩ := ih middle middlePre middlePost tailFit
    exact ⟨after, .cons call tail⟩

/-- Successful generated returns force the exact accumulated sums to fit. -/
theorem trace_fits {width : ℕ} {event : Std.Usize} {parts : List (Net (Fin width) Unit)}
    {before after : Rows} (trace : RowTrace width event parts before after) : Fits before parts := by
  intro p
  obtain ⟨pre, post⟩ := trace.equations.2.2 p
  rw [← pre, ← post]
  have preBound := (cell after.1 0#u64 p.val).hBounds
  have postBound := (cell after.2 0#u64 p.val).hBounds
  constructor <;> scalar_tac

theorem trace_exists_iff {width : Std.Usize} (parts : List (AdmittedRows width)) (event : Std.Usize)
    (before : Rows) (preWidth : before.1.val.length = width.val)
    (postWidth : before.2.val.length = width.val) :
    (∃ after, RowTrace width.val event (parts.map AdmittedRows.net) before after) ↔
      Fits before (parts.map AdmittedRows.net) := by
  constructor
  · rintro ⟨after, trace⟩; exact trace_fits trace
  · exact trace_exists parts event before preWidth postWidth

theorem fits_perm {width : ℕ} (before : Rows) {left right : List (Net (Fin width) Unit)}
    (permuted : left.Perm right) : Fits before left ↔ Fits before right := by
  unfold Fits
  rw [synchronizeAll_perm (fun _ => 0) permuted]

/-- With zeroed storage, the aggregate bound constructs the exact event net. -/
theorem bounded_compiles {width : Std.Usize} (parts : List (AdmittedRows width)) (event : Std.Usize)
    (before : Rows) (preWidth : before.1.val.length = width.val)
    (postWidth : before.2.val.length = width.val) (initial : Fin width.val → ℕ)
    (zero : ∀ p : Fin width.val, cell before.1 0#u64 p.val = 0#u64 ∧
      cell before.2 0#u64 p.val = 0#u64)
    (fits : Fits before (parts.map AdmittedRows.net)) :
    ∃ after, RowTrace width.val event (parts.map AdmittedRows.net) before after ∧
      after.1.val.length = width.val ∧ after.2.val.length = width.val ∧
      readRows initial after = synchronizeAll initial (parts.map AdmittedRows.net) := by
  obtain ⟨after, trace⟩ := trace_exists parts event before preWidth postWidth fits
  exact ⟨after, trace, trace.compiles initial preWidth postWidth zero⟩

end Minerva.Verification.PetriEventAdmission

/-- info: 'Minerva.Verification.PetriEventAdmission.AdmittedRows.ofChecked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriEventAdmission.AdmittedRows.ofChecked

/-- info: 'Minerva.Verification.PetriEventAdmission.AdmittedRows.call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriEventAdmission.AdmittedRows.call

/-- info: 'Minerva.Verification.PetriEventAdmission.trace_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriEventAdmission.trace_exists

/-- info: 'Minerva.Verification.PetriEventAdmission.trace_fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriEventAdmission.trace_fits

/-- info: 'Minerva.Verification.PetriEventAdmission.trace_exists_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriEventAdmission.trace_exists_iff

/-- info: 'Minerva.Verification.PetriEventAdmission.fits_perm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriEventAdmission.fits_perm

/-- info: 'Minerva.Verification.PetriEventAdmission.bounded_compiles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriEventAdmission.bounded_compiles
