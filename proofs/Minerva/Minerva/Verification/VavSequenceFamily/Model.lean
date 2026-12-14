import Minerva.Verification.VavFinite.Api

/-! Source-bound invariants for the actual generated finite sequence family.

The native cache stores data only. `SelectorsTotal` is a provenance/termination
premise for its existing selectors; no desired row or compatibility law is input.
-/

open Aeneas Aeneas.Std Result vav_core
open Minerva.Affect.DependentCode

namespace Minerva.Verification.VavSequenceFamily

def tailView (source : owned.sequence.Captured) (tail : owned.sequence.Tail) :
    owned.continuation.TailView :=
  ⟨tail.operation, tail.template, tail.consumer, alloc.vec.Vec.deref source.captures⟩

def SelectorsTotal (source : owned.sequence.Captured) : Prop :=
  ∀ tail ∈ source.program.source.tails.val, ∀ readout,
    ∃ bit, owned.continuation.TailView.select (tailView source tail) () readout = ok bit

/-- Every submitted tail contributes one ordered entry, using the original captures. -/
structure Row (source : owned.sequence.Captured) (readout : Bool) (bits : List Bool) : Prop where
  length : bits.length = source.program.source.tails.val.length
  selected : ∀ (i : Nat) (bound : i < source.program.source.tails.val.length),
      owned.continuation.TailView.select
        (tailView source source.program.source.tails.val[i]) () readout =
        ok (bits[i]'(by omega))

theorem Row.unique {source : owned.sequence.Captured} {readout : Bool} {left right : List Bool}
    (hl : Row source readout left) (hr : Row source readout right) : left = right := by
  apply List.ext_getElem (hl.length.trans hr.length.symm)
  intro i li ri
  have bound : i < source.program.source.tails.val.length := by rw [← hl.length]; exact li
  exact Result.ok.inj ((hl.selected i bound).symm.trans (hr.selected i bound))

structure Family.Wf (family : sequence_family.Family) : Prop where
  even_wf : VavFinite.Code.Wf family.even
  odd_wf : VavFinite.Code.Wf family.odd
  even_row : Row family.source false family.even_row.val
  odd_row : Row family.source true family.odd_row.val
  collapsed_eq : family.collapsed = decide (family.even_row.val = family.odd_row.val)
  compatible : family.collapsed = true →
    FiniteNormalizers.card (VavFinite.Code.code family.even) =
      FiniteNormalizers.card (VavFinite.Code.code family.odd)

def selectedCode (family : sequence_family.Family) (count : Usize) : finite.Code :=
  if count.val % 2 = 0 then family.even else family.odd

theorem Family.Wf.selected {family : sequence_family.Family} (wf : Family.Wf family)
    (count : Usize) : VavFinite.Code.Wf (selectedCode family count) := by
  unfold selectedCode
  split
  · exact wf.even_wf
  · exact wf.odd_wf

theorem Family.Wf.collapsed_iff {family : sequence_family.Family} (wf : Family.Wf family) :
    family.collapsed = true ↔ family.even_row.val = family.odd_row.val := by
  rw [wf.collapsed_eq]
  simp

end Minerva.Verification.VavSequenceFamily

/-- info: 'Minerva.Verification.VavSequenceFamily.tailView' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.VavSequenceFamily.tailView

/-- info: 'Minerva.Verification.VavSequenceFamily.SelectorsTotal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavSequenceFamily.SelectorsTotal

/-- info: 'Minerva.Verification.VavSequenceFamily.Row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavSequenceFamily.Row

/-- info: 'Minerva.Verification.VavSequenceFamily.Row.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavSequenceFamily.Row.unique

/-- info: 'Minerva.Verification.VavSequenceFamily.Family.Wf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavSequenceFamily.Family.Wf

/-- info: 'Minerva.Verification.VavSequenceFamily.selectedCode' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.VavSequenceFamily.selectedCode

/-- info: 'Minerva.Verification.VavSequenceFamily.Family.Wf.selected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavSequenceFamily.Family.Wf.selected

/-- info: 'Minerva.Verification.VavSequenceFamily.Family.Wf.collapsed_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavSequenceFamily.Family.Wf.collapsed_iff
