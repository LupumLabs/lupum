import MinervaOrder.FutureEvidenceCoefficientCompression
import MinervaOrder.FutureEvidencePolynomialLoci
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Set.Finite.Basic

/-!
# Positive coefficient formulas denote native unit evidence

An injective naming layout keeps every generator outside the root. Every
Boolean valuation has an actual future world, so Boolean separation is
exactly separation of native behaviors. Formula realization returns ordinary
seed words through the existing polynomial interpreter.
-/

namespace MinervaOrder.FutureEvidence.Polynomial.Coefficients

open CategoryTheory Seeds
open scoped Classical

universe u

variable {Atom : Type u} [DecidableEq Atom] {static fresh : Nat} {root : Finset Atom}

abbrev unitDisplay (Atom : Type u) : Finset Atom ⥤ Type u where
  obj _ := PUnit
  map _ := 𝟙 _
  map_id _ := rfl
  map_comp _ _ := rfl

structure Layout (Atom : Type u) (static fresh : Nat) (root : Finset Atom) where
  names : (Fin static ⊕ Fin fresh) ↪ Atom
  outside : ∀ i, names i ∉ root

def unitSeed (birth : Finset Atom) (after : root ⊆ birth) : Seed (unitDisplay Atom) root :=
  ⟨birth, after, PUnit.unit⟩

omit [DecidableEq Atom] in
theorem unitSeed_reaches (birth : Finset Atom) (after : root ⊆ birth) (target : Finset Atom) :
    (unitSeed birth after).Reaches target PUnit.unit ↔ birth ⊆ target := by
  constructor
  · rintro ⟨later, _⟩
    exact later
  · intro later
    exact ⟨later, Subsingleton.elim _ _⟩

def unitLoci : LocusProvider (unitDisplay Atom) root := fun s t =>
  ⟨[⟨s.birth ∪ t.birth, Finset.subset_union_left, Finset.subset_union_right,
    Subsingleton.elim _ _⟩], by
      intro target hs ht
      simp [Finset.union_subset hs ht, Subsingleton.elim (move _ hs s.value) (move _ ht t.value)]⟩

def Layout.seed (layout : Layout Atom static fresh root) (i : Fin static ⊕ Fin fresh) :
    Seed (unitDisplay Atom) root :=
  unitSeed (insert (layout.names i) root) (Finset.subset_insert _ _)

def Layout.constant (layout : Layout Atom static fresh root) :
    Option (Fin static) → Seed (unitDisplay Atom) root
  | none => unitSeed root (Finset.Subset.refl _)
  | some i => layout.seed (.inl i)

noncomputable def Formula.native (p : Formula static fresh)
    (layout : Layout Atom static fresh root) : Behavior (unitDisplay Atom) root :=
  Expr.eval (fun c => (layout.constant c).trajectory)
    (fun i => (layout.seed (.inr i)).trajectory) p

def Formula.word (p : Formula static fresh) (layout : Layout Atom static fresh root) :
    List (Seed (unitDisplay Atom) root) :=
  (p.map (fun c => [layout.constant c])).realize unitLoci (fun i => [layout.seed (.inr i)])

def Formula.wordLength : Formula static fresh → Nat
  | .var _ | .const _ => 1
  | .empty => 0
  | .union p q => wordLength p + wordLength q
  | .inter p q => wordLength p * wordLength q

theorem Formula.word_length (p : Formula static fresh) (layout : Layout Atom static fresh root) :
    (p.word layout).length = p.wordLength := by
  induction p with
  | var i | empty | const c => rfl
  | union p q hp hq =>
    simpa only [word, Expr.map, Expr.realize, List.length_append, wordLength] using congrArg₂ (· + ·) hp hq
  | inter p q hp hq =>
    change (intersect unitLoci (Formula.word p layout) (Formula.word q layout)).length = _
    rw [intersect_length]
    simpa [unitLoci, wordLength] using congrArg₂ (· * ·) hp hq

theorem Formula.word_realizes (p : Formula static fresh) (layout : Layout Atom static fresh root) :
    denote (p.word layout) = p.native layout := by
  classical
  rw [word, Expr.realize_realizes, Expr.eval_map]
  have singleton (s : Seed (unitDisplay Atom) root) : denote [s] = s.trajectory := by
    apply Behavior.ext
    intro target f
    ext b
    exact (mem_denote [s] f b).trans (by simpa using (s.mem_trajectory f b).symm)
  simp only [Function.comp_def, singleton, native]

theorem Formula.native_substitute {arity : Nat} (p : Formula static arity)
    (coefficients : Fin arity → Formula static fresh) (layout : Layout Atom static fresh root) :
    Formula.native (p.substitute coefficients) layout =
      Expr.eval (fun c => (layout.constant c).trajectory) (fun i => (coefficients i).native layout) p :=
  Expr.eval_substitute p _ _ _

theorem Layout.seed_observed (layout : Layout Atom static fresh root)
    (i : Fin static ⊕ Fin fresh) {target : Finset Atom} (later : root ⊆ target) :
    decide ((PUnit.unit : (unitDisplay Atom).obj target) ∈
      (layout.seed i).trajectory.app (homOfLE later)) =
      decide (layout.names i ∈ target) := by
  classical
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  rw [(layout.seed i).mem_trajectory]
  change (unitSeed _ _).Reaches target PUnit.unit ↔ _
  rw [unitSeed_reaches, Finset.insert_subset_iff]
  exact and_iff_left later

theorem Layout.constant_observed (layout : Layout Atom static fresh root)
    (i : Option (Fin static)) {target : Finset Atom} (later : root ⊆ target) :
    decide ((PUnit.unit : (unitDisplay Atom).obj target) ∈
      (layout.constant i).trajectory.app (homOfLE later)) =
      constantBits (fun j => decide (layout.names (.inl j) ∈ target)) i := by
  classical
  cases i with
  | none =>
    apply Bool.eq_iff_iff.mpr
    simp only [constantBits, iff_true, decide_eq_true_eq]
    exact ((layout.constant none).mem_trajectory _ _).mpr ⟨later, rfl⟩
  | some j => exact layout.seed_observed (.inl j) later

theorem Formula.mem_native (p : Formula static fresh) (layout : Layout Atom static fresh root)
    {target : Finset Atom} (later : root ⊆ target) :
    (PUnit.unit : (unitDisplay Atom).obj target) ∈ (p.native layout).app (homOfLE later) ↔
      p.eval (fun j => decide (layout.names (.inl j) ∈ target))
        (fun j => decide (layout.names (.inr j) ∈ target)) = true := by
  classical
  have member := p.mem_eval (fun c => (layout.constant c).trajectory)
    (fun i => (layout.seed (.inr i)).trajectory) (homOfLE later)
    (PUnit.unit : (unitDisplay Atom).obj target)
  refine member.trans (congrArg (· = true) ?_).to_iff
  apply congrArg₂ (fun c input => p.truth c input)
  · funext c
    calc
      _ = decide (PUnit.unit ∈ (layout.constant c).trajectory.app (homOfLE later)) :=
        decide_eq_decide.mpr Iff.rfl
      _ = _ := layout.constant_observed c later
  · funext i
    calc
      _ = decide (PUnit.unit ∈ (layout.seed (.inr i)).trajectory.app (homOfLE later)) :=
        decide_eq_decide.mpr Iff.rfl
      _ = _ := layout.seed_observed (.inr i) later

def Layout.world (layout : Layout Atom static fresh root)
    (fixed : Fin static → Bool) (input : Fin fresh → Bool) : Finset Atom :=
  root ∪ (Finset.univ.filter fun i => Sum.elim fixed input i).image layout.names

theorem Layout.root_subset_world (layout : Layout Atom static fresh root)
    (fixed : Fin static → Bool) (input : Fin fresh → Bool) :
    root ⊆ layout.world fixed input := Finset.subset_union_left

theorem Layout.observed_world (layout : Layout Atom static fresh root)
    (fixed : Fin static → Bool) (input : Fin fresh → Bool) (i : Fin static ⊕ Fin fresh) :
    decide (layout.names i ∈ layout.world fixed input) = Sum.elim fixed input i := by
  apply Bool.eq_iff_iff.mpr
  simp [world, layout.outside, layout.names.injective.eq_iff]

theorem Formula.native_eq_iff (p q : Formula static fresh)
    (layout : Layout Atom static fresh root) :
    p.native layout = q.native layout ↔ p.Equivalent q := by
  classical
  constructor
  · intro same fixed input
    let target := layout.world fixed input
    have later := layout.root_subset_world fixed input
    have members := congrArg (fun R : Behavior (unitDisplay Atom) root =>
      PUnit.unit ∈ R.app (homOfLE later)) same
    apply Bool.eq_iff_iff.mpr
    have observed := (p.mem_native layout later).symm.trans
      ((iff_of_eq members).trans (q.mem_native layout later))
    simpa only [Layout.observed_world, Sum.elim_inl, Sum.elim_inr] using observed
  · intro same
    apply Behavior.ext
    intro target f
    ext b
    have unit : b = PUnit.unit := Subsingleton.elim _ _
    subst b
    rw [show f = homOfLE (leOfHom f) from Subsingleton.elim _ _, mem_native, mem_native]
    rw [same]

theorem Formula.word_eq_iff (p q : Formula static fresh)
    (layout : Layout Atom static fresh root) :
    denote (p.word layout) = denote (q.word layout) ↔ p.Equivalent q := by
  rw [word_realizes, word_realizes, native_eq_iff]

theorem Formula.word_current (p : Formula static fresh)
    (layout : Layout Atom static fresh root) :
    decide (PUnit.unit ∈ (denote (p.word layout)).app (𝟙 root)) =
      p.eval (fun _ => false) (fun _ => false) := by
  classical
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  rw [word_realizes]
  have member := p.mem_native layout (Finset.Subset.refl root)
  rw [show homOfLE (Finset.Subset.refl root) = 𝟙 root from Subsingleton.elim _ _] at member
  simpa only [layout.outside, decide_false] using member

theorem Layout.exists_withFresh [Infinite Atom] (layout : Layout Atom static fresh root)
    (next : Nat) :
    ∃ other : Layout Atom static next root, ∀ i, other.names (.inl i) = layout.names (.inl i) := by
  classical
  let forbidden := root ∪ Finset.univ.image (fun i : Fin static => layout.names (.inl i))
  haveI : Infinite {a : Atom // a ∉ forbidden} :=
    Set.infinite_coe_iff.mpr forbidden.finite_toSet.infinite_compl
  let choose := Infinite.natEmbedding {a : Atom // a ∉ forbidden}
  let name (i : Fin next) : Atom := (choose i.val).val
  have apart (i : Fin next) : name i ∉ forbidden := (choose i.val).property
  have injective : Function.Injective name := by
    intro i j same
    exact Fin.ext (choose.injective (Subtype.ext same))
  have different (i : Fin static) (j : Fin next) : layout.names (.inl i) ≠ name j := by
    intro same
    apply apart j
    rw [← same]
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
  let names : (Fin static ⊕ Fin next) ↪ Atom :=
    ⟨Sum.elim (fun i => layout.names (.inl i)) name, by
      intro i j same
      cases i with
      | inl i =>
        cases j with
        | inl j => exact congrArg Sum.inl (Sum.inl.inj (layout.names.injective same))
        | inr j => exact False.elim (different i j same)
      | inr i =>
        cases j with
        | inl j => exact False.elim (different j i same.symm)
        | inr j => exact congrArg Sum.inr (injective same)⟩
  refine ⟨⟨names, ?_⟩, fun _ => rfl⟩
  intro i
  cases i with
  | inl i => exact layout.outside (.inl i)
  | inr i => exact fun member => apart i (Finset.mem_union_left _ member)

variable {arity clauses : Nat}

/-- These equations compare the denotations of the actual realized words. -/
def Equation.NativeHolds (e : Equation static arity)
    (coefficients : Fin arity → Formula static fresh) (layout : Layout Atom static fresh root) : Prop :=
  denote (Formula.word (e.left.substitute coefficients) layout) =
    denote (Formula.word (e.right.substitute coefficients) layout)

theorem Equation.nativeHolds_iff (e : Equation static arity)
    (coefficients : Fin arity → Formula static fresh) (layout : Layout Atom static fresh root) :
    e.NativeHolds coefficients layout ↔ e.Holds coefficients := by
  rw [NativeHolds, Formula.word_eq_iff, ← holds_iff_substitute]

structure System.NativeRealizes (system : System static arity clauses)
    (coefficients : Fin arity → Formula static fresh) (layout : Layout Atom static fresh root) : Prop where
  equations : ∀ e ∈ system.equations, e.NativeHolds coefficients layout
  negative : ∀ j, ∃ e ∈ system.negative j, ¬ e.NativeHolds coefficients layout
  current : ∀ observation ∈ system.current,
    decide (PUnit.unit ∈ (denote ((coefficients observation.1).word layout)).app (𝟙 root)) = observation.2

theorem System.nativeRealizes_iff (system : System static arity clauses)
    (coefficients : Fin arity → Formula static fresh) (layout : Layout Atom static fresh root) :
    system.NativeRealizes coefficients layout ↔ system.Realizes coefficients := by
  constructor
  · intro valid
    refine ⟨?_, ?_, ?_⟩
    · intro e member
      exact (e.nativeHolds_iff coefficients layout).mp (valid.equations e member)
    · intro j
      simpa only [Equation.nativeHolds_iff] using valid.negative j
    · intro observation member
      exact ((coefficients observation.1).word_current layout).symm.trans
        (valid.current observation member)
  · intro valid
    refine ⟨?_, ?_, ?_⟩
    · intro e member
      exact (e.nativeHolds_iff coefficients layout).mpr (valid.equations e member)
    · intro j
      simpa only [Equation.nativeHolds_iff] using valid.negative j
    · intro observation member
      exact ((coefficients observation.1).word_current layout).trans
        (valid.current observation member)

theorem System.NativeRealizes.exists_compressed [Infinite Atom]
    (system : System static arity clauses) (coefficients : Fin arity → Formula static fresh)
    (layout : Layout Atom static fresh root) (valid : system.NativeRealizes coefficients layout) :
    ∃ other : Layout Atom static clauses root,
      ∃ compressed : Fin arity → Formula static clauses,
        (∀ i, other.names (.inl i) = layout.names (.inl i)) ∧
        system.NativeRealizes compressed other ∧
        ∀ i, (denote ((compressed i).word other)).app (𝟙 root) =
          (denote ((coefficients i).word layout)).app (𝟙 root) := by
  classical
  obtain ⟨other, fixed⟩ := layout.exists_withFresh clauses
  obtain ⟨compressed, realizes, current⟩ :=
    ((system.nativeRealizes_iff coefficients layout).mp valid).exists_compressed system coefficients
  refine ⟨other, compressed, fixed, (system.nativeRealizes_iff compressed other).mpr realizes, ?_⟩
  intro i
  ext b
  have unit : b = PUnit.unit := Subsingleton.elim _ _
  subst b
  have same := ((compressed i).word_current other).trans
    ((current i (fun _ => false)).trans ((coefficients i).word_current layout).symm)
  simpa only [decide_eq_true_eq] using Bool.eq_iff_iff.mp same

end MinervaOrder.FutureEvidence.Polynomial.Coefficients

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.unitSeed_reaches' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.unitSeed_reaches

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Formula.word_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Formula.word_length

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Formula.word_realizes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Formula.word_realizes

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Formula.native_substitute' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Formula.native_substitute

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Layout.seed_observed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Layout.seed_observed

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Layout.constant_observed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Layout.constant_observed

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Formula.mem_native' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Formula.mem_native

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Layout.root_subset_world' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Layout.root_subset_world

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Layout.observed_world' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Layout.observed_world

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Formula.native_eq_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Formula.native_eq_iff

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Formula.word_eq_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Formula.word_eq_iff

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Formula.word_current' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Formula.word_current

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Layout.exists_withFresh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Layout.exists_withFresh

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Equation.nativeHolds_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Equation.nativeHolds_iff

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.System.nativeRealizes_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.System.nativeRealizes_iff

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.System.NativeRealizes.exists_compressed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.System.NativeRealizes.exists_compressed

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.unitSeed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.unitSeed

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.unitLoci' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.unitLoci

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Layout.seed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Layout.seed

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Layout.constant' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Layout.constant

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Formula.word' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Formula.word
