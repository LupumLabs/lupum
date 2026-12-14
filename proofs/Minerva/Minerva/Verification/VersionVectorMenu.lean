import Lupum.Order.AdaptiveMenu
import Minerva.Verification.VersionVectorCapacity

/-!
# Realizing adaptive menus with eight station reads

Each seed fixes a labelling, a projection and a decoder. The all-facts
run must pass. A challenge removes one distinct fact. The scope here is
the generated constructor, merge and projected counters, without a sampler.
-/

noncomputable section

namespace Minerva.Verification.VersionVectorMenu

open Lupum.Order.JoinCapacity Lupum.Order.Menu VersionVector
open Minerva.Verification.VersionVectorCapacity
open Aeneas.Std Finset
open scoped Classical

/-- The decoder has no channel to the unobserved counters. -/
structure Observer where
  label : Fin 16 → Label
  keys : Fin 8 → Key
  accepted : Finset (Fin 8 → ℕ)
  complete : Accepts label keys accepted (univ : Finset (Fin 16)).toList

def protectedRow (o : Observer) : Finset (Fin 16) :=
  univ.filter fun i => ¬ Accepts o.label o.keys o.accepted (univ.erase i).toList

theorem protected_iff (o : Observer) (i : Fin 16) :
    i ∈ protectedRow o ↔ ¬ Accepts o.label o.keys o.accepted (univ.erase i).toList := by
  simp [protectedRow]

/-- No width or independence premise is needed for omissions. -/
theorem capacity (o : Observer) : (protectedRow o).card ≤ 8 := by
  have win := (accepts_iff ..).mp o.complete
  rw [toList_toFinset] at win
  have drop (i) (hi : i ∈ protectedRow o) :
      (univ.erase i).sup (weights o.label o.keys) ∉ o.accepted := by
    rw [protected_iff, accepts_iff, toList_toFinset] at hi
    exact hi
  simpa using omission_bound (weights o.label o.keys) univ (protectedRow o)
    (subset_univ _) win drop

private def station (i : Fin 16) : Key :=
  U32.ofNat i.val (le_trans i.isLt.le (by decide))

private def mark (B : Finset (Fin 16)) (i : Fin 16) : Label :=
  if i ∈ B then ⟨⟨⟨[(station i, U64.ofNat 1)]⟩⟩, ⟨⟨by decide, trivial⟩, .singleton _⟩⟩
  else ⟨⟨⟨[]⟩⟩, ⟨trivial, .nil⟩⟩

private theorem mark_read (B : Finset (Fin 16)) (e : Fin 8 ≃ ↥B) (i : Fin 16) (c : Fin 8) :
    weights (mark B) (fun j => station (e j)) i c =
      if i = (e c).val then 1 else 0 := by
  by_cases mem : i ∈ B
  · simp only [weights, readings, mark, if_pos mem, denoteNat]
    change (if i.val = (e c).val.val then 1 else 0) = _
    simp only [Fin.val_inj]
  · have ne : i ≠ (e c).val := fun eq => mem (eq.symm ▸ (e c).property)
    simp [weights, readings, mark, mem, denoteNat, ne]

private theorem watched (B : Finset (Fin 16)) (e : Fin 8 ≃ ↥B) (s : Finset (Fin 16)) :
    Accepts (mark B) (fun j => station (e j)) {fun _ => 1} s.toList ↔ B ⊆ s := by
  rw [accepts_iff, toList_toFinset, mem_singleton, funext_iff]
  have read (c : Fin 8) :
      s.sup (weights (mark B) (fun j => station (e j))) c = 1 ↔ (e c).val ∈ s := by
    rw [Finset.sup_apply]
    simp_rw [mark_read]
    constructor
    · intro one
      by_contra missing
      have zero : s.sup (fun i => if i = (e c).val then 1 else (0 : ℕ)) = ⊥ := by
        rw [Finset.sup_eq_bot_iff]
        intro i hi
        rw [if_neg (show i ≠ (e c).val from fun eq => missing (eq ▸ hi))]
        rfl
      rw [zero] at one
      contradiction
    · intro mem
      apply le_antisymm (Finset.sup_le fun i _ => by split <;> decide)
      simpa using Finset.le_sup (f := fun i => if i = (e c).val then 1 else (0 : ℕ)) mem
  simp_rw [read]
  constructor
  · intro all i hi
    obtain ⟨c,eq⟩ := e.surjective ⟨i, hi⟩
    simpa [eq] using all c
  · exact fun sub c => sub (e c).property

/-- There are no extra representability constraints on optimal rows.
Unwatched labels are empty and watched labels use one unit counter. -/
theorem realize (B : Finset (Fin 16)) (size : B.card = 8) :
    ∃ o : Observer, protectedRow o = B := by
  let e : Fin 8 ≃ ↥B := Fintype.equivOfCardEq (by simp [size])
  let o : Observer := ⟨mark B, fun j => station (e j), {fun _ => 1},
    (watched B e univ).mpr (subset_univ _)⟩
  refine ⟨o, ?_⟩
  ext i
  rw [protected_iff]
  change (¬ Accepts (mark B) (fun j => station (e j)) {fun _ => 1}
    (univ.erase i).toList) ↔ _
  rw [watched]
  exact ⟨fun h => by
    by_contra missing
    exact h (fun j hj => mem_erase.mpr ⟨fun eq => missing (eq ▸ hj), mem_univ _⟩),
    fun mem sub => notMem_erase i univ (sub mem)⟩

variable {ι : Type} [Fintype ι] [Nonempty ι]

/-- Four-choice optimality for generated folds and design existence at
the same population are equivalent, with no relaxation to rational seeds. -/
theorem optimal_iff :
    (∃ bank : ι → Observer, Guarantees (protectedRow ∘ bank) 4 26) ↔
      ∃ rows : ι → Finset (Fin 16), (∀ i, (rows i).card = 8) ∧
        ∃ m, 0 < m ∧ Fintype.card ι = 390 * m ∧ Uniform rows 4 (15 * m) := by
  constructor
  · rintro ⟨bank,h⟩
    obtain ⟨full, m, size, uniform⟩ := (four_iff (fun i => capacity (bank i))).mp h
    have pos := Fintype.card_pos (α := ι)
    exact ⟨protectedRow ∘ bank, full, m, by omega, size, uniform⟩
  · rintro ⟨rows,full,m,_,size,design⟩
    choose bank law using fun i => realize (rows i) (full i)
    have eq : protectedRow ∘ bank = rows := funext law
    refine ⟨bank, ?_⟩
    rw [eq]
    exact (four_iff (fun i => (full i).le)).mpr ⟨full, m, size, design⟩

end Minerva.Verification.VersionVectorMenu

/-- info: 'Minerva.Verification.VersionVectorMenu.Observer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VersionVectorMenu.Observer

/-- info: 'Minerva.Verification.VersionVectorMenu.protectedRow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VersionVectorMenu.protectedRow

/-- info: 'Minerva.Verification.VersionVectorMenu.protected_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VersionVectorMenu.protected_iff

/-- info: 'Minerva.Verification.VersionVectorMenu.capacity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VersionVectorMenu.capacity

/-- info: 'Minerva.Verification.VersionVectorMenu.realize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VersionVectorMenu.realize

/-- info: 'Minerva.Verification.VersionVectorMenu.optimal_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VersionVectorMenu.optimal_iff
