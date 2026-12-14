import MinervaOrder.IntuitionisticProgramIndex
import Mathlib.Logic.Equiv.Fin.Basic

/-! Boundary bits are numbered pending world first, then implication, as the runtime does. -/

namespace MinervaOrder.Intuitionistic.Finite.BoundaryAssignment

variable {a n k : ℕ} {F : Frame n}

/-- Number of pending worlds strictly before an observed world. -/
def pendingOrdinal (P : Presentation F) (w : Fin n) : ℕ :=
  (Finset.univ.filter fun v : PendingWorld P => v.val < w).card

theorem pendingOrdinal_lt (P : Presentation F) (p : PendingWorld P) :
    pendingOrdinal P p.val < Fintype.card (PendingWorld P) := by
  rw [pendingOrdinal, ← Finset.card_univ]
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
  exact ⟨p, Finset.mem_univ p, by simp⟩

theorem pendingOrdinal_strictMono (P : Presentation F) {p p' : PendingWorld P} (lt : p.val < p'.val) :
    pendingOrdinal P p.val < pendingOrdinal P p'.val := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, lt⟩, by simp⟩
  · intro v hv
    rw [Finset.mem_filter] at hv ⊢
    exact ⟨hv.1, lt_trans hv.2 lt⟩

theorem pendingOrdinal_injective (P : Presentation F) :
    Function.Injective fun p : PendingWorld P => pendingOrdinal P p.val := by
  intro p p' same
  by_contra different
  have values : p.val ≠ p'.val := fun equal => different (Subtype.ext equal)
  rcases lt_or_gt_of_ne values with lt | gt
  · exact absurd same (ne_of_lt (pendingOrdinal_strictMono P lt))
  · exact absurd same (ne_of_gt (pendingOrdinal_strictMono P gt))

/-- Pending worlds numbered by their order of observation. -/
noncomputable def pendingEquiv (P : Presentation F) :
    PendingWorld P ≃ Fin (Fintype.card (PendingWorld P)) :=
  Equiv.ofBijective (fun p => ⟨pendingOrdinal P p.val, pendingOrdinal_lt P p⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun p p' same => pendingOrdinal_injective P (congrArg Fin.val same), by rw [Fintype.card_fin]⟩)

theorem pendingEquiv_val (P : Presentation F) (p : PendingWorld P) :
    (pendingEquiv P p).val = pendingOrdinal P p.val := rfl

/-- Width of one boundary word: one bit per pending world and explicit implication. -/
abbrev width (P : Presentation F) (code : Program (Fin a) k) : ℕ :=
  Fintype.card (PendingWorld P) * code.impCount

/-- Bit `impOrdinal i + impCount * pendingOrdinal p` carries the implication `i` at `p`. -/
noncomputable def atomEquiv (P : Presentation F) (code : Program (Fin a) k) :
    PendingWorld P × code.Implications ≃ Fin (width P code) :=
  ((pendingEquiv P).prodCongr code.impEquiv).trans finProdFinEquiv

theorem atomEquiv_val (P : Presentation F) (code : Program (Fin a) k) (p : PendingWorld P)
    (i : code.Implications) :
    (atomEquiv P code (p, i)).val = code.impOrdinal i + code.impCount * pendingOrdinal P p.val := rfl

/-- The word read by the circuit for one assignment. -/
noncomputable def word (P : Presentation F) (code : Program (Fin a) k) (assignment : Assignment P code) :
    Fin (width P code) → Bool :=
  fun x => assignment (atomEquiv P code |>.symm x).1 (atomEquiv P code |>.symm x).2

/-- The assignment denoted by one word. -/
noncomputable def ofWord (P : Presentation F) (code : Program (Fin a) k)
    (values : Fin (width P code) → Bool) : Assignment P code :=
  fun p i => values (atomEquiv P code (p, i))

theorem word_ofWord (P : Presentation F) (code : Program (Fin a) k) (values : Fin (width P code) → Bool) :
    word P code (ofWord P code values) = values := by
  funext x
  simp [word, ofWord]

theorem ofWord_word (P : Presentation F) (code : Program (Fin a) k) (assignment : Assignment P code) :
    ofWord P code (word P code assignment) = assignment := by
  funext p i
  simp [word, ofWord]

theorem word_apply (P : Presentation F) (code : Program (Fin a) k) (assignment : Assignment P code)
    (p : PendingWorld P) (i : code.Implications) :
    word P code assignment (atomEquiv P code (p, i)) = assignment p i := by
  simp [word]

end MinervaOrder.Intuitionistic.Finite.BoundaryAssignment

/-- info: 'MinervaOrder.Intuitionistic.Finite.BoundaryAssignment.pendingOrdinal_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.BoundaryAssignment.pendingOrdinal_lt
/-- info: 'MinervaOrder.Intuitionistic.Finite.BoundaryAssignment.pendingOrdinal_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.BoundaryAssignment.pendingOrdinal_injective
/-- info: 'MinervaOrder.Intuitionistic.Finite.BoundaryAssignment.atomEquiv_val' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.BoundaryAssignment.atomEquiv_val
/-- info: 'MinervaOrder.Intuitionistic.Finite.BoundaryAssignment.word_ofWord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.BoundaryAssignment.word_ofWord
/-- info: 'MinervaOrder.Intuitionistic.Finite.BoundaryAssignment.ofWord_word' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.BoundaryAssignment.ofWord_word
/-- info: 'MinervaOrder.Intuitionistic.Finite.BoundaryAssignment.word_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.BoundaryAssignment.word_apply

/-- info: 'MinervaOrder.Intuitionistic.Finite.BoundaryAssignment.pendingEquiv_val' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.BoundaryAssignment.pendingEquiv_val
/-- info: 'MinervaOrder.Intuitionistic.Finite.BoundaryAssignment.pendingOrdinal_strictMono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.BoundaryAssignment.pendingOrdinal_strictMono
