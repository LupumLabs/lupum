import Minerva.Experiments.AdditiveCapCertificates
import Minerva.Experiments.AdditiveCapPalette

/-! # A palette lower bound for three regions

If every choice of one refusal from each region recombines to three admitted
cells, a cap can reject cells in at most two regions. Child demand lower
bounds then constrain how many global caps a cover can use.
-/

namespace Minerva.Experiments.AdditiveCapComposition

open AdditiveCapCertificates AdditiveCapPalette

variable {nx ny nz : Nat}

/-- Colors of caps that reject at least one cell in the region. -/
def activeColors (caps : List (Cap nx ny nz)) (region : Finset (Cell nx ny nz)) :
    Finset (Fin caps.length) :=
  Finset.univ.filter fun i => ∃ p ∈ region, caps[i].threshold < caps[i].load p

private theorem mem_activeColors {caps : List (Cap nx ny nz)}
    {region : Finset (Cell nx ny nz)} {i : Fin caps.length} :
    i ∈ activeColors caps region ↔ ∃ p ∈ region, caps[i].Rejects p := by
  simp [activeColors, Cap.Rejects]

private theorem recombination_obstructs {cap : Cap nx ny nz} {p q r : Cell nx ny nz}
    (first : cap.Accepts (p.1, r.2.1, q.2.2))
    (second : cap.Accepts (q.1, p.2.1, r.2.2))
    (third : cap.Accepts (r.1, q.2.1, p.2.2))
    (pRejected : cap.Rejects p) (qRejected : cap.Rejects q) (rRejected : cap.Rejects r) : False := by
  simp only [Cap.Accepts, Cap.Rejects, Cap.load] at *
  omega

/-- Demands from each region give a lower bound on the size of the whole cover.
The premise checks the recombinations of complete coordinates, including any
fine coordinates within a region. -/
theorem lower_bound_of_recombination {table : Table nx ny nz} {caps : List (Cap nx ny nz)}
    (cover : Realizes table caps) {A B C : Finset (Cell nx ny nz)}
    (recombines : ∀ p ∈ A, ∀ q ∈ B, ∀ r ∈ C,
      table (p.1, r.2.1, q.2.2) = true ∧ table (q.1, p.2.1, r.2.2) = true ∧
        table (r.1, q.2.1, p.2.2) = true)
    {a b c : Nat}
    (aDemand : a ≤ (activeColors caps A).card) (bDemand : b ≤ (activeColors caps B).card)
    (cDemand : c ≤ (activeColors caps C).card) :
    minimumColors a b c ≤ caps.length := by
  let colorsA := activeColors caps A
  let colorsB := activeColors caps B
  let colorsC := activeColors caps C
  have disjoint : Disjoint (colorsA ∩ colorsB) colorsC := by
    apply Finset.disjoint_left.mpr
    intro i intersection last
    obtain ⟨first, second⟩ := Finset.mem_inter.mp intersection
    obtain ⟨p, pIn, pRejected⟩ := mem_activeColors.mp first
    obtain ⟨q, qIn, qRejected⟩ := mem_activeColors.mp second
    obtain ⟨r, rIn, rRejected⟩ := mem_activeColors.mp last
    obtain ⟨firstFits, secondFits, thirdFits⟩ := recombines p pIn q qIn r rIn
    have accepts (cell : Cell nx ny nz) (admitted : table cell = true) : caps[i].Accepts cell :=
      (cover.2 cell).mp admitted _ (List.get_mem caps i)
    exact recombination_obstructs (accepts _ firstFits) (accepts _ secondFits) (accepts _ thirdFits)
      pRejected qRejected rRejected
  have feasible : PaletteFits colorsA.card colorsB.card colorsC.card caps.length :=
    ⟨colorsA, colorsB, colorsC, rfl, rfl, rfl, disjoint⟩
  obtain ⟨ha, hb, hc, total⟩ := (paletteFits_iff ..).mp feasible
  apply (paletteFits_iff_minimumColors_le ..).mp
  apply (paletteFits_iff ..).mpr
  change a ≤ colorsA.card at aDemand
  change b ≤ colorsB.card at bDemand
  change c ≤ colorsC.card at cDemand
  exact ⟨aDemand.trans ha, bDemand.trans hb, cDemand.trans hc, by omega⟩

end Minerva.Experiments.AdditiveCapComposition

/-- info: 'Minerva.Experiments.AdditiveCapComposition.activeColors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.AdditiveCapComposition.activeColors

/--
info: 'Minerva.Experiments.AdditiveCapComposition.lower_bound_of_recombination' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.AdditiveCapComposition.lower_bound_of_recombination
