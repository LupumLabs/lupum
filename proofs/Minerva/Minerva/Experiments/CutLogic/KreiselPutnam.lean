import Minerva.Experiments.CutLogic.Antimatroids
import Minerva.Experiments.CutLogic.Medvedev

/-!
# The Kreisel-Putnam formula separates punctured cut frames from punctured antimatroids

The question. `KP = (¬p → q ∨ r) → (¬p → q) ∨ (¬p → r)`. The brief claims that `KP` is valid on
every `J(E) - {E}` and fails on the antimatroid `A0` without its top, so that `Log(F3j)` is
strictly smaller than `Log(F3d)` and than `ML`.

What the module owns:

* `forces_neg_inf`: in `J(E) - {E}`, for every preorder `E` and every formula `φ`, if two
  proper cuts force `¬φ`, so does their intersection. A proper cut `u` above the intersection
  misses an event `x`; the proper cut of the events not above `x` contains `u` and one of the
  two cuts. No finiteness is used, unlike the brief's argument through maximal worlds;
* `valid_kp_punctured`: `KP` with arbitrary formulas is valid on `J(E) - {E}` for every
  preorder `E`, finite or not; `valid_kp_of_orderTop`: and on every preorder with a greatest
  world, where `¬φ` holds everywhere or nowhere;
* the class statements, for arbitrary formulas: `KP` lies in `Log(F3d)`, `Log(F1)` and
  `medvedevLogic` (`kp_mem_puncturedCutLogic`, `kp_mem_cutLogic`, `kp_mem_medvedevLogic`);
* the countermodel on `A0 - {{a,b,e}}`: `p` true only at `{a,b}`, `q` only at `{a,e}`, `r`
  only at `{b,e}` (`a0KpModel`). The worlds forcing `¬p` are `{a,e}` and `{b,e}`
  (`a0_forces_neg_iff`), and the empty cut refutes `KP` (`a0_refutes_kp`), both by `decide`;
* `not_valid_kp_a0`, `kp_not_mem_puncturedAntimatroidLogic`: for three pairwise distinct atoms
  `p`, `q`, `r`, `KP` is not valid on `A0 - {{a,b,e}}` and not in `Log(F3j)`; hence, over an
  atom type with three pairwise distinct atoms, `Log(F3j) ≠ Log(F3d)`
  (`puncturedAntimatroidLogic_ne_puncturedCutLogic`) and `Log(F3j) ⊊ medvedevLogic`
  (`puncturedAntimatroidLogic_ssubset_medvedevLogic`).
-/

namespace Minerva.Experiments.CutLogic

open MinervaOrder.Intuitionistic MinervaOrder.FloorFamily

universe u a

variable {Atom : Type a}

/-- `(¬φ → ψ ∨ χ) → (¬φ → ψ) ∨ (¬φ → χ)`. -/
def kp (φ ψ χ : Formula Atom) : Formula Atom :=
  .imp (.imp φ.neg (.or ψ χ)) (.or (.imp φ.neg ψ) (.imp φ.neg χ))

section Punctured

variable {E : Type u} [Preorder E]

/-- A cut that misses `x` lies in the proper cut of the events not above `x`. -/
theorem le_compl_Ici {X : LowerSet E} {x : E} (absent : x ∉ X) : X ≤ (UpperSet.Ici x).compl :=
  fun _ member above => absent (X.lower above member)

/-- The intersection of two proper cuts, a world of `J(E) - {E}`. -/
def puncturedInf (y z : Punctured (LowerSet E)) : Punctured (LowerSet E) :=
  ⟨y.1 ⊓ z.1, ne_top_of_le_ne_top y.2 inf_le_left⟩

/-- In `J(E) - {E}`, the intersection of two cuts forcing `¬φ` forces `¬φ`. -/
theorem forces_neg_inf (M : Model (Punctured (LowerSet E)) Atom) {φ : Formula Atom}
    {y z : Punctured (LowerSet E)} (hy : M.Forces y φ.neg) (hz : M.Forces z φ.neg) :
    M.Forces (puncturedInf y z) φ.neg := by
  intro u below forced
  obtain ⟨x, absent⟩ := exists_not_mem_of_ne_top u.2
  let D : Punctured (LowerSet E) := ⟨(UpperSet.Ici x).compl, ne_top_of_not_mem (e := x)
    (by simp)⟩
  have above : M.Forces D φ := M.forces_mono φ (le_compl_Ici absent) forced
  have missing : x ∉ y.1 ⊓ z.1 := fun member => absent (below member)
  rw [LowerSet.mem_inf_iff, not_and_or] at missing
  rcases missing with outside | outside
  · exact hy D (le_compl_Ici outside) above
  · exact hz D (le_compl_Ici outside) above

/-- `KP` is valid on `J(E) - {E}` for every preorder `E`. -/
theorem valid_kp_punctured (E : Type u) [Preorder E] (φ ψ χ : Formula Atom) :
    Valid (Punctured (LowerSet E)) (kp φ ψ χ) := by
  classical
  intro M _ w _ premise
  by_contra fails
  change ¬(M.Forces w (.imp φ.neg ψ) ∨ M.Forces w (.imp φ.neg χ)) at fails
  rw [not_or] at fails
  obtain ⟨left, right⟩ := fails
  change ¬∀ v, w ≤ v → M.Forces v φ.neg → M.Forces v ψ at left
  change ¬∀ v, w ≤ v → M.Forces v φ.neg → M.Forces v χ at right
  push Not at left right
  obtain ⟨y, wy, hy, notψ⟩ := left
  obtain ⟨z, wz, hz, notχ⟩ := right
  have wm : w ≤ puncturedInf y z := show w.1 ≤ y.1 ⊓ z.1 from le_inf wy wz
  rcases premise _ wm (forces_neg_inf M hy hz) with forced | forced
  · exact notψ (M.forces_mono ψ (show y.1 ⊓ z.1 ≤ y.1 from inf_le_left) forced)
  · exact notχ (M.forces_mono χ (show y.1 ⊓ z.1 ≤ z.1 from inf_le_right) forced)

end Punctured

/-- `KP` is valid on every preorder with a greatest world. -/
theorem valid_kp_of_orderTop {W : Type u} [Preorder W] [OrderTop W] (φ ψ χ : Formula Atom) :
    Valid W (kp φ ψ χ) := by
  classical
  intro M _ w _ premise
  by_cases top : M.Forces ⊤ φ
  · exact Or.inl fun v _ negated => absurd top (negated ⊤ le_top)
  · have everywhere : ∀ v : W, M.Forces v φ.neg := fun v u _ forced =>
      top (M.forces_mono φ le_top forced)
    rcases premise w le_rfl (everywhere w) with forced | forced
    · exact Or.inl fun v wv _ => M.forces_mono ψ wv forced
    · exact Or.inr fun v wv _ => M.forces_mono χ wv forced

section Classes

variable (Atom)

theorem kp_mem_puncturedCutLogic (φ ψ χ : Formula Atom) :
    kp φ ψ χ ∈ puncturedCutLogic Atom :=
  fun E _ _ _ => valid_kp_punctured E φ ψ χ

theorem kp_mem_cutLogic (φ ψ χ : Formula Atom) : kp φ ψ χ ∈ cutLogic Atom :=
  fun _ _ _ => valid_kp_of_orderTop φ ψ χ

theorem kp_mem_medvedevLogic (φ ψ χ : Formula Atom) : kp φ ψ χ ∈ medvedevLogic Atom :=
  puncturedCutLogic_subset_medvedevLogic Atom (kp_mem_puncturedCutLogic Atom φ ψ χ)

end Classes

section A0

/-- The brief's valuation on `A0 - {{a,b,e}}`: `p = 0` only at `{a,b}`, `q = 1` only at
`{a,e}`, `r = 2` only at `{b,e}`. -/
def a0KpTest : Fin 3 → FeasiblePunctured A0 → Bool
  | 0, X => X.1 == {0, 1}
  | 1, X => X.1 == {0, 2}
  | _, X => X.1 == {1, 2}

theorem a0KpTest_upper (a : Fin 3) : IsUpperSet {X | a0KpTest a X = true} := by
  have closed : ∀ a (X Y : FeasiblePunctured A0), X ≤ Y → a0KpTest a X = true →
      a0KpTest a Y = true := by decide
  exact fun X Y below member => closed a X Y below member

/-- The countermodel to `KP` on `A0 - {{a,b,e}}`. -/
abbrev a0KpModel : Model (FeasiblePunctured A0) (Fin 3) :=
  modelOf (fun a => {X | a0KpTest a X = true}) a0KpTest_upper

/-- The empty cut of `A0 - {{a,b,e}}`. -/
def a0Root : FeasiblePunctured A0 := ⟨∅, by decide⟩

/-- The worlds forcing `¬p` are `{a,e}` and `{b,e}`. -/
theorem a0_forces_neg_iff :
    ∀ X : FeasiblePunctured A0,
      a0KpModel.Forces X (Formula.atom 0).neg ↔ X.1 = {0, 2} ∨ X.1 = {1, 2} := by
  decide

/-- The empty cut refutes `KP`. -/
theorem a0_refutes_kp : ¬a0KpModel.Forces a0Root (kp (.atom 0) (.atom 1) (.atom 2)) := by
  decide

/-- `KP` for three pairwise distinct atoms is not valid on `A0 - {{a,b,e}}`. -/
theorem not_valid_kp_a0 {p q r : Atom} (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r) :
    ¬Valid (FeasiblePunctured A0) (kp (.atom p) (.atom q) (.atom r)) := by
  classical
  intro valid
  let σ : Atom → Formula (Fin 3) := fun x =>
    if x = p then .atom 0 else if x = q then .atom 1 else .atom 2
  have renamed := valid.subst σ a0KpModel a0Root
  simp only [kp, substitute, Formula.neg, σ, if_neg pq.symm, if_neg pr.symm,
    if_neg qr.symm] at renamed
  exact a0_refutes_kp renamed

end A0

section Separation

variable (Atom)

/-- For three pairwise distinct atoms, `KP ∉ Log(F3j)`: the disjunctive enabling of `A0`
refutes it. -/
theorem kp_not_mem_puncturedAntimatroidLogic {p q r : Atom} (pq : p ≠ q) (pr : p ≠ r)
    (qr : q ≠ r) : kp (.atom p) (.atom q) (.atom r) ∉ puncturedAntimatroidLogic Atom :=
  fun valid => not_valid_kp_a0 pq pr qr
    (valid (Fin 3) A0 a0_rooted a0_antimatroid (by rw [a0_card]; norm_num))

/-- Over an atom type with three pairwise distinct atoms, `Log(F3j) ≠ Log(F3d)`. -/
theorem puncturedAntimatroidLogic_ne_puncturedCutLogic {p q r : Atom} (pq : p ≠ q)
    (pr : p ≠ r) (qr : q ≠ r) : puncturedAntimatroidLogic Atom ≠ puncturedCutLogic Atom :=
  fun equal => kp_not_mem_puncturedAntimatroidLogic Atom pq pr qr
    (equal ▸ kp_mem_puncturedCutLogic Atom _ _ _)

/-- Over an atom type with three pairwise distinct atoms, `Log(F3j) ⊊ medvedevLogic`. -/
theorem puncturedAntimatroidLogic_ssubset_medvedevLogic {p q r : Atom} (pq : p ≠ q)
    (pr : p ≠ r) (qr : q ≠ r) : puncturedAntimatroidLogic Atom ⊂ medvedevLogic Atom :=
  ⟨(puncturedAntimatroidLogic_subset_puncturedCutLogic Atom).trans
      (puncturedCutLogic_subset_medvedevLogic Atom),
    fun included => kp_not_mem_puncturedAntimatroidLogic Atom pq pr qr
      (included (kp_mem_medvedevLogic Atom _ _ _))⟩

end Separation

end Minerva.Experiments.CutLogic

/-- info: 'Minerva.Experiments.CutLogic.le_compl_Ici' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.le_compl_Ici

/-- info: 'Minerva.Experiments.CutLogic.forces_neg_inf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.forces_neg_inf

/-- info: 'Minerva.Experiments.CutLogic.valid_kp_punctured' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.valid_kp_punctured

/-- info: 'Minerva.Experiments.CutLogic.valid_kp_of_orderTop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.valid_kp_of_orderTop

/-- info: 'Minerva.Experiments.CutLogic.kp_mem_puncturedCutLogic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.kp_mem_puncturedCutLogic

/-- info: 'Minerva.Experiments.CutLogic.kp_mem_cutLogic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.kp_mem_cutLogic

/-- info: 'Minerva.Experiments.CutLogic.kp_mem_medvedevLogic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.kp_mem_medvedevLogic

/-- info: 'Minerva.Experiments.CutLogic.a0KpTest_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.a0KpTest_upper

/-- info: 'Minerva.Experiments.CutLogic.a0_forces_neg_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.a0_forces_neg_iff

/-- info: 'Minerva.Experiments.CutLogic.a0_refutes_kp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.a0_refutes_kp

/-- info: 'Minerva.Experiments.CutLogic.not_valid_kp_a0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.not_valid_kp_a0

/-- info: 'Minerva.Experiments.CutLogic.kp_not_mem_puncturedAntimatroidLogic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.kp_not_mem_puncturedAntimatroidLogic

/-- info: 'Minerva.Experiments.CutLogic.puncturedAntimatroidLogic_ne_puncturedCutLogic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.puncturedAntimatroidLogic_ne_puncturedCutLogic

/-- info: 'Minerva.Experiments.CutLogic.puncturedAntimatroidLogic_ssubset_medvedevLogic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.puncturedAntimatroidLogic_ssubset_medvedevLogic
