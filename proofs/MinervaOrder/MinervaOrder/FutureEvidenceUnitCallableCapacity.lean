import MinervaOrder.FutureEvidencePolynomialUnrestrictedCallable
import MinervaOrder.FutureEvidenceCoefficientNative

/-!
# Current tables and fresh unary unit callables

Table observations use actual native application. Fresh-delay programs supply
distinct whole identities with fixed current tables. Finite avoidance is
existential over semantic values.
-/

namespace MinervaOrder.FutureEvidence.Polynomial

theorem Expr.truth_mono {arity : Nat} {Constant : Type*} (p : Expr arity Constant)
    {lower upper : Constant → Bool} {left right : Fin arity → Bool}
    (constants : ∀ c, lower c ≤ upper c) (inputs : ∀ i, left i ≤ right i) :
    p.truth lower left ≤ p.truth upper right := by
  induction p with
  | var i => exact inputs i
  | empty => exact le_refl _
  | const c => exact constants c
  | union p q hp hq => exact sup_le_sup hp hq
  | inter p q hp hq => exact inf_le_inf hp hq

namespace Unrestricted.Callable.Unit

open CategoryTheory Seeds Coefficients

universe u

variable {Atom : Type u} [DecidableEq Atom] {root target : Finset Atom}

abbrev Unary (Atom : Type u) (root : Finset Atom) := Value (unitDisplay Atom) 1 root

noncomputable def bitInput (root : Finset Atom) (bit : Bool) : Input (unitDisplay Atom) 1 root :=
  probe PUnit.unit (fun _ => bit)

noncomputable def current (value : Unary Atom root) (bit : Bool) : Bool := by
  classical
  exact decide (PUnit.unit ∈ (value.apply (bitInput root bit)).app (𝟙 root))

omit [DecidableEq Atom] in
theorem Program.mem_meaning (p : Program (unitDisplay Atom) 1 root) (f : root ⟶ target)
    (input : Input (unitDisplay Atom) 1 target) {endpoint : Finset Atom} (g : target ⟶ endpoint) :
    PUnit.unit ∈ (p.meaning target f input).app g ↔
      p.truth (fun c : List (Seed (unitDisplay Atom) root) => decide (PUnit.unit ∈ (denote c).app (f ≫ g)))
        (fun i => decide (PUnit.unit ∈ (input i).app g)) = true := by
  classical
  refine (p.mem_eval (fun c => (denote c).restrict f) input g PUnit.unit).trans ?_
  apply Iff.of_eq
  apply congrArg (fun bit : Bool => bit = true)
  apply congrArg₂ (fun constants inputs => p.truth constants inputs)
  · funext c
    exact decide_eq_decide.mpr Iff.rfl
  · funext i
    exact decide_eq_decide.mpr Iff.rfl

omit [DecidableEq Atom] in
theorem current_decode (p : Program (unitDisplay Atom) 1 root) (bit : Bool) :
    current p.decode bit =
      p.truth (fun c : List (Seed (unitDisplay Atom) root) =>
        decide (PUnit.unit ∈ (denote c).app (𝟙 root))) (fun _ => bit) := by
  classical
  apply Bool.eq_iff_iff.mpr
  change decide (PUnit.unit ∈ (p.meaning root (𝟙 root) (bitInput root bit)).app (𝟙 root)) = true ↔ _
  rw [decide_eq_true_eq, Program.mem_meaning]
  simp only [Category.id_comp, bitInput]
  apply Iff.of_eq
  apply congrArg (fun value : Bool => value = true)
  apply congrArg (fun input => p.truth
    (fun c : List (Seed (unitDisplay Atom) root) => decide (PUnit.unit ∈ (denote c).app (𝟙 root))) input)
  funext i
  exact (decide_eq_decide.mpr Iff.rfl).trans
    (probe_current (B := unitDisplay Atom) (root := root) PUnit.unit (fun _ : Fin 1 => bit) i)

omit [DecidableEq Atom] in
theorem current_apply (value : Unary Atom root) (input : Behavior (unitDisplay Atom) root) :
    decide (PUnit.unit ∈ (value.apply (fun _ => input)).app (𝟙 root)) =
      current value (decide (PUnit.unit ∈ input.app (𝟙 root))) := by
  classical
  obtain ⟨p, rfl⟩ := Program.decode_surjective value
  rw [current_decode]
  apply Bool.eq_iff_iff.mpr
  change decide (PUnit.unit ∈ (p.meaning root (𝟙 root) (fun _ => input)).app (𝟙 root)) = true ↔ _
  rw [decide_eq_true_eq, Program.mem_meaning]
  simp only [Category.id_comp]

omit [DecidableEq Atom] in
theorem mem_unit_word (birth : Finset Atom) (after : root ⊆ birth) (f : root ⟶ target) :
    PUnit.unit ∈ (denote [unitSeed birth after]).app f ↔ birth ⊆ target := by
  rw [Seeds.mem_denote]
  simp [unitSeed_reaches]

def topProgram (root : Finset Atom) : Program (unitDisplay Atom) 1 root :=
  .const [unitSeed root (Finset.Subset.refl _)]

noncomputable def top (root : Finset Atom) : Unary Atom root := (topProgram root).decode

omit [DecidableEq Atom] in
theorem top_mem (f : root ⟶ target) (input : Input (unitDisplay Atom) 1 target)
    {endpoint : Finset Atom} (g : target ⟶ endpoint) :
    PUnit.unit ∈ ((top root).val target f input).app g := by
  classical
  change PUnit.unit ∈ ((topProgram root).meaning target f input).app g
  rw [Program.mem_meaning]
  change decide (PUnit.unit ∈ (denote [unitSeed root (Finset.Subset.refl _)]).app (f ≫ g)) = true
  exact decide_eq_true ((mem_unit_word _ _ _).mpr (leOfHom (f ≫ g)))

omit [DecidableEq Atom] in
theorem current_top (bit : Bool) : current (top root) bit = true :=
  decide_eq_true (top_mem (𝟙 root) (bitInput root bit) (𝟙 root))

omit [DecidableEq Atom] in
theorem top_unique (value : Unary Atom root) (active : current value false = true) : value = top root := by
  classical
  obtain ⟨p, rfl⟩ := Program.decode_surjective value
  rw [current_decode] at active
  apply Subtype.ext
  funext target f input
  apply Behavior.ext
  intro endpoint g
  apply Finset.ext
  intro value
  have unique : value = PUnit.unit := Subsingleton.elim _ _
  subst value
  have present : PUnit.unit ∈ (p.meaning target f input).app g := by
    apply (Program.mem_meaning p f input g).mpr
    apply Bool.le_iff_imp.mp (p.truth_mono ?_ (fun _ => Bool.false_le _)) active
    intro c
    apply Bool.le_iff_imp.mpr
    intro member
    apply decide_eq_true
    have transported := (denote c).transport (𝟙 root) (f ≫ g) (of_decide_eq_true member)
    simpa only [Category.id_comp, unitDisplay] using transported
  exact iff_of_true present (top_mem f input g)

omit [DecidableEq Atom] in
theorem current_cases (value : Unary Atom root) :
    current value = (fun _ => false) ∨ current value = id ∨ value = top root := by
  cases at_false : current value false with
  | true => exact Or.inr (Or.inr (top_unique value at_false))
  | false =>
    cases at_true : current value true with
    | false =>
      apply Or.inl
      funext bit
      cases bit <;> assumption
    | true =>
      apply Or.inr ∘ Or.inl
      funext bit
      cases bit <;> assumption

def delayedProgram (root : Finset Atom) (retainInput : Bool) (atom : Atom) :
    Program (unitDisplay Atom) 1 root :=
  let delayed := Expr.const [unitSeed (insert atom root) (Finset.subset_insert _ _)]
  if retainInput then .union delayed (.var 0) else delayed

noncomputable def delayed (root : Finset Atom) (retainInput : Bool) (atom : Atom) : Unary Atom root :=
  (delayedProgram root retainInput atom).decode

theorem current_delayed (retainInput bit : Bool) {atom : Atom} (fresh : atom ∉ root) :
    current (delayed root retainInput atom) bit = (retainInput && bit) := by
  classical
  rw [delayed, current_decode]
  have absent : decide (PUnit.unit ∈
      (denote [unitSeed (insert atom root) (Finset.subset_insert _ _)]).app (𝟙 root)) = false := by
    apply decide_eq_false
    rw [mem_unit_word]
    exact fun below => fresh (below (Finset.mem_insert_self _ _))
  cases retainInput <;>
    simp [delayedProgram, Expr.truth, absent]

theorem delayed_restrict_top (retainInput : Bool) {atom : Atom} (f : root ⟶ target)
    (active : atom ∈ target) : (delayed root retainInput atom).restrict f = top target := by
  classical
  apply top_unique
  change decide (PUnit.unit ∈ ((delayedProgram root retainInput atom).meaning target
    (f ≫ 𝟙 target) (bitInput target false)).app (𝟙 target)) = true
  apply decide_eq_true
  rw [Program.mem_meaning]
  have present : PUnit.unit ∈ (denote [unitSeed (insert atom root)
      (Finset.subset_insert _ _)]).app f :=
    (mem_unit_word _ _ _).mpr (Finset.insert_subset active (leOfHom f))
  cases retainInput <;> simp [delayedProgram, Expr.truth, present]

theorem delayed_injective (retainInput : Bool) :
    Function.Injective (fun atom : {atom : Atom // atom ∉ root} => delayed root retainInput atom.val) := by
  classical
  intro left right same
  apply Subtype.ext
  let endpoint := insert left.val root
  let f : root ⟶ endpoint := homOfLE (Finset.subset_insert _ _)
  have observations := congrArg (fun value : Unary Atom root =>
    PUnit.unit ∈ (value.val endpoint f (fun _ => Behavior.empty)).app (𝟙 endpoint)) same
  have present : PUnit.unit ∈ ((delayed root retainInput left.val).val endpoint f
      (fun _ => Behavior.empty)).app (𝟙 endpoint) := by
    change PUnit.unit ∈ ((delayedProgram root retainInput left.val).meaning endpoint f
      (fun _ => Behavior.empty)).app (𝟙 endpoint)
    rw [Program.mem_meaning]
    have seed_present : PUnit.unit ∈
        (denote [unitSeed (insert left.val root) (Finset.subset_insert _ _)]).app f :=
      (mem_unit_word _ _ _).mpr (Finset.Subset.refl _)
    cases retainInput <;>
      simp [delayedProgram, Expr.truth, Behavior.empty, seed_present]
  rw [observations] at present
  change PUnit.unit ∈ ((delayedProgram root retainInput right.val).meaning endpoint f
    (fun _ => Behavior.empty)).app (𝟙 endpoint) at present
  rw [Program.mem_meaning] at present
  have below : insert right.val root ⊆ endpoint := by
    apply (mem_unit_word _ _ f).mp
    cases retainInput <;> simpa [delayedProgram, Expr.truth, Behavior.empty] using present
  exact ((Finset.mem_insert.mp (below (Finset.mem_insert_self _ _))).resolve_right right.property).symm

theorem exists_fresh_family [Infinite Atom] (retainInput : Bool)
    (named : Finset (Unary Atom root)) (count : Nat) :
    ∃ values : Fin count → Unary Atom root, Function.Injective values ∧
      ∀ i, values i ∉ named ∧ current (values i) = fun bit => retainInput && bit := by
  classical
  let Fresh := {atom : Atom // atom ∉ root}
  haveI : Infinite Fresh := Set.infinite_coe_iff.mpr root.finite_toSet.infinite_compl
  let excluded : Set Fresh := {atom | delayed root retainInput atom.val ∈ named}
  have finite_excluded : excluded.Finite := named.finite_toSet.preimage (delayed_injective retainInput).injOn
  haveI : Infinite {atom : Fresh // atom ∉ excluded} :=
    Set.infinite_coe_iff.mpr finite_excluded.infinite_compl
  let atoms := Infinite.natEmbedding {atom : Fresh // atom ∉ excluded}
  let values (i : Fin count) := delayed root retainInput (atoms i.val).val.val
  refine ⟨values, ?_, ?_⟩
  · intro i j same
    apply Fin.ext
    apply atoms.injective
    apply Subtype.ext
    exact delayed_injective retainInput same
  · intro i
    refine ⟨(atoms i.val).property, ?_⟩
    funext bit
    exact current_delayed retainInput bit (atoms i.val).val.property

end Unrestricted.Callable.Unit
end MinervaOrder.FutureEvidence.Polynomial

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Expr.truth_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Expr.truth_mono

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Unrestricted.Callable.Unit.bitInput' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Unrestricted.Callable.Unit.bitInput

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Unrestricted.Callable.Unit.Program.mem_meaning' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Unrestricted.Callable.Unit.Program.mem_meaning

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Unrestricted.Callable.Unit.current_decode' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Unrestricted.Callable.Unit.current_decode

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Unrestricted.Callable.Unit.current_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Unrestricted.Callable.Unit.current_apply

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Unrestricted.Callable.Unit.mem_unit_word' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Unrestricted.Callable.Unit.mem_unit_word

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Unrestricted.Callable.Unit.topProgram' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Unrestricted.Callable.Unit.topProgram

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Unrestricted.Callable.Unit.top' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Unrestricted.Callable.Unit.top

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Unrestricted.Callable.Unit.top_mem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Unrestricted.Callable.Unit.top_mem

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Unrestricted.Callable.Unit.current_top' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Unrestricted.Callable.Unit.current_top

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Unrestricted.Callable.Unit.top_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Unrestricted.Callable.Unit.top_unique

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Unrestricted.Callable.Unit.current_cases' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Unrestricted.Callable.Unit.current_cases

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Unrestricted.Callable.Unit.delayedProgram' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Unrestricted.Callable.Unit.delayedProgram

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Unrestricted.Callable.Unit.delayed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Unrestricted.Callable.Unit.delayed

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Unrestricted.Callable.Unit.current_delayed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Unrestricted.Callable.Unit.current_delayed

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Unrestricted.Callable.Unit.delayed_restrict_top' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Unrestricted.Callable.Unit.delayed_restrict_top

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Unrestricted.Callable.Unit.delayed_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Unrestricted.Callable.Unit.delayed_injective

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Unrestricted.Callable.Unit.exists_fresh_family' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Unrestricted.Callable.Unit.exists_fresh_family
