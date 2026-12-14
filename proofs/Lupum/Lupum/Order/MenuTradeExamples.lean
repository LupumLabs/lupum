import Lupum.Order.MenuTrade

/-!
# A sharp four-trade

Choose one label from each pair (0,1) through (8,9), and append 10, 11, 12.
The seed specifies the first four choices. The last choice forces the
requested parity. Switching the choice at an unused pair matches the two
sides on any menu of size at most four.
-/

namespace Lupum.Order.Menu.ParityTrade

open Finset

private def bit (odd : Bool) (s : Fin 16) (i : ℕ) : Bool :=
  if i = 4 then
    odd ^^ s.val.testBit 0 ^^ s.val.testBit 1 ^^ s.val.testBit 2 ^^ s.val.testBit 3
  else s.val.testBit i

/-- The two sides are indexed by the same sixteen seeds. -/
def side (odd : Bool) (s : Fin 16) : Finset (Fin 16) :=
  univ.filter fun x => if x.val < 10 then x.val % 2 = (bit odd s (x.val / 2)).toNat
    else x.val < 13

private def flip (j : Fin 5) (s : Fin 16) : Fin 16 :=
  s ^^^ ⟨2 ^ j.val % 16, Nat.mod_lt _ (by decide)⟩

private theorem involution : ∀ j s, flip j (flip j s) = s := by decide

private theorem unchanged : ∀ (j i : Fin 5) (s : Fin 16), i ≠ j →
    bit false s i.val = bit true (flip j s) i.val := by decide

theorem full : ∀ odd s, (side odd s).card = 8 := by decide

/-- Each side is simple. -/
theorem simple (odd : Bool) : Function.Injective (side odd) := by
  have h : ∀ (p : Bool) (s t : Fin 16), side p s = side p t → s = t := by decide
  exact fun _ _ => h odd _ _

/-- The two sides have no block in common. -/
theorem separated : ∀ s t, side false s ≠ side true t := by decide

private theorem unused (Q : Finset (Fin 16)) (hQ : Q.card ≤ 4) :
    ∃ j : Fin 5, ∀ x ∈ Q, x.val / 2 ≠ j.val := by
  by_contra! h
  have sub : (univ : Finset (Fin 5)).image Fin.val ⊆ Q.image (fun x => x.val / 2) := by
    intro a ha
    obtain ⟨j, _, rfl⟩ := mem_image.mp ha
    exact mem_image.mpr (h j)
  have le := (card_le_card sub).trans card_image_le
  rw [card_image_of_injective _ Fin.val_injective, card_univ, Fintype.card_fin] at le
  omega

/-- Flipping a free pair is a bijection on seed occurrences, including
when both sides have zero hits. -/
theorem agree (Q : Finset (Fin 16)) (hQ : Q.card ≤ 4) :
    hits (side false) Q = hits (side true) Q := by
  obtain ⟨j, free⟩ := unused Q hQ
  have eq (s : Fin 16) : Q ⊆ side false s ↔ Q ⊆ side true (flip j s) := by
    have mem (x : Fin 16) (hx : x ∈ Q) : x ∈ side false s ↔ x ∈ side true (flip j s) := by
      by_cases small : x.val < 10
      · have e := unchanged j ⟨x.val / 2, by omega⟩ s (fun h => free x hx (congrArg Fin.val h))
        simp [side, small, e]
      · simp [side, small]
    exact ⟨fun h x hx => (mem x hx).mp (h hx), fun h x hx => (mem x hx).mpr (h hx)⟩
  unfold hits
  refine card_bij' (fun s _ => flip j s) (fun s _ => flip j s) ?_ ?_
    (fun s _ => involution j s) (fun s _ => involution j s)
  · intro s hs
    exact mem_filter.mpr ⟨mem_univ _, (eq s).mp (mem_filter.mp hs).2⟩
  · intro s hs
    refine mem_filter.mpr ⟨mem_univ _, (eq (flip j s)).mpr ?_⟩
    rw [involution]
    exact (mem_filter.mp hs).2

/-- The all-even transversal detects the trade at order five. -/
theorem fifth :
    hits (side false) {0, 2, 4, 6, 8} = 1 ∧ hits (side true) {0, 2, 4, 6, 8} = 0 := by
  decide

/-- The general four-trade bound is attained by a change of sixteen
eight-element rows. These two sides need not be uniform designs. -/
theorem sharp :
    ∃ x y : Fin 16 → Finset (Fin 16),
      (∀ i, (x i).card = 8) ∧ (∀ i, (y i).card = 8) ∧
      (∀ Q : Finset (Fin 16), Q.card ≤ 4 → hits x Q = hits y Q) ∧
      (∃ B, multiplicity x B ≠ multiplicity y B) ∧
      (univ.filter fun i => x i ≠ y i).card = 2 ^ 4 := by
  have diff : ∃ B, multiplicity (side false) B ≠ multiplicity (side true) B := by
    by_contra! same
    have eq (Q : Finset (Fin 16)) : hits (side false) Q = hits (side true) Q := by
      simp only [hits_by_multiplicity, same]
    have impossible := eq {0, 2, 4, 6, 8}
    exact Nat.one_ne_zero (fifth.1.symm.trans (impossible.trans fifth.2))
  refine ⟨side false, side true, full false, full true, agree, diff, ?_⟩
  exact le_antisymm (card_filter_le _ _) (trade_edits agree diff)

end Lupum.Order.Menu.ParityTrade

/-- info: 'Lupum.Order.Menu.ParityTrade.side' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.Menu.ParityTrade.side

/-- info: 'Lupum.Order.Menu.ParityTrade.full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.Menu.ParityTrade.full

/-- info: 'Lupum.Order.Menu.ParityTrade.simple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.Menu.ParityTrade.simple

/-- info: 'Lupum.Order.Menu.ParityTrade.separated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.Menu.ParityTrade.separated

/-- info: 'Lupum.Order.Menu.ParityTrade.agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.Menu.ParityTrade.agree

/-- info: 'Lupum.Order.Menu.ParityTrade.fifth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.Menu.ParityTrade.fifth

/-- info: 'Lupum.Order.Menu.ParityTrade.sharp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.Menu.ParityTrade.sharp
