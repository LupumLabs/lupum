import MinervaOrder.FutureEvidencePolynomialUnrestrictedCallable
import Minerva.Experiments.FutureEvidence.FutureEvidencePolynomialTotality

/-!
# Finite iteration of unrestricted polynomial callable displays

Each layer carries its actual display, certified entry and totality providers,
and a witness at every root. Delayed constants make each unrestricted lift
infinite, including a lift above the singleton empty-envelope layer.
-/

namespace MinervaOrder.FutureEvidence.Polynomial.Unrestricted.Callable

open CategoryTheory Seeds
open MinervaOrder.FutureEvidence.Polynomial.Callable (delayAtom)

universe u

variable {Atom : Type u} [DecidableEq Atom] {B : Finset Atom ⥤ Type u}
variable {root : Finset Atom} {arity : Nat}

def delayedConstant (s : Seed B root) (a : Atom) : Program B arity root :=
  .const [delayAtom s a]

theorem delayedConstant_injective (s : Seed B root) :
    Function.Injective (fun a : {a : Atom // a ∉ s.birth} =>
      (delayedConstant (arity := arity) s a.val).decode) := by
  intro a b same
  apply Subtype.ext
  let endpoint := insert a.val s.birth
  let f : root ⟶ endpoint := homOfLE (s.after.trans (Finset.subset_insert _ _))
  have current := congrArg (fun value : Value B arity root =>
    (value.val endpoint f (fun _ => Behavior.empty)).app (𝟙 endpoint)) same
  change ((denote [delayAtom s a.val]).restrict f).app (𝟙 endpoint) =
    ((denote [delayAtom s b.val]).restrict f).app (𝟙 endpoint) at current
  simp only [Behavior.restrict, Category.comp_id] at current
  have present : (delayAtom s a.val).value ∈ (denote [delayAtom s a.val]).app f :=
    (mem_denote _ _ _).mpr ⟨delayAtom s a.val, by simp, seed_at_birth _⟩
  rw [current] at present
  obtain ⟨t, ht, below, _⟩ := (mem_denote _ _ _).mp present
  obtain rfl := List.mem_singleton.mp ht
  have active : b.val ∈ insert a.val s.birth := below (Finset.mem_insert_self _ _)
  exact ((Finset.mem_insert.mp active).resolve_right b.property).symm

theorem infinite_of_witness [Infinite Atom] (b : B.obj root) (arity : Nat) :
    Infinite (Value B arity root) := by
  let seed : Seed B root := ⟨root, Finset.Subset.refl root, b⟩
  haveI : Infinite {a : Atom // a ∉ seed.birth} :=
    Set.infinite_coe_iff.mpr seed.birth.finite_toSet.infinite_compl
  exact Infinite.of_injective _ (delayedConstant_injective (arity := arity) seed)

noncomputable def totalityProvider [Infinite Atom] (witness : ∀ root, B.obj root)
    (arity : Nat) (root : Finset Atom) : Totality.Provider (diagram B arity) root :=
  Totality.of_infinite (fun w => infinite_of_witness (witness w) arity)

theorem totalityProvider_basis [Infinite Atom] (witness : ∀ root, B.obj root)
    (p : List (Seed (diagram B arity) root)) :
    (totalityProvider witness arity root p).basis = [] := rfl

end MinervaOrder.FutureEvidence.Polynomial.Unrestricted.Callable

namespace MinervaOrder.FutureEvidence.Polynomial

open CategoryTheory Seeds

universe u

variable {Atom : Type u} [DecidableEq Atom]

/-- Capabilities are proofs about this display, not independent admission flags. -/
structure Layer (Atom : Type u) [DecidableEq Atom] where
  display : Finset Atom ⥤ Type u
  entry : ∀ root, LocusProvider display root
  totality : ∀ root, Totality.Provider display root
  witness : ∀ root, display.obj root

noncomputable def Layer.ofEnvelope [Infinite Atom] {B : Finset Atom ⥤ Type u}
    (baseLoci : ∀ w, LocusProvider B w) (envelope : List (Seed B ∅)) (arity : Nat) :
    Layer Atom where
  display := Callable.diagram envelope arity
  entry := Callable.loci baseLoci
  totality := Callable.totalityProvider envelope arity
  witness := Callable.emptyValue envelope arity

noncomputable def Layer.lift [Infinite Atom] (layer : Layer Atom) (arity : Nat) : Layer Atom where
  display := Unrestricted.Callable.diagram layer.display arity
  entry := Unrestricted.Callable.loci layer.entry layer.totality
  totality := Unrestricted.Callable.totalityProvider layer.witness arity
  witness := Unrestricted.Callable.emptyValue layer.display arity

theorem Layer.lift_infinite [Infinite Atom] (layer : Layer Atom) (arity : Nat)
    (root : Finset Atom) : Infinite ((layer.lift arity).display.obj root) :=
  Unrestricted.Callable.infinite_of_witness (layer.witness root) arity

noncomputable def Layer.iterate [Infinite Atom] : Layer Atom → List Nat → Layer Atom
  | layer, [] => layer
  | layer, arity :: rest => (layer.lift arity).iterate rest

theorem Layer.iterate_append [Infinite Atom] (layer : Layer Atom) (left right : List Nat) :
    layer.iterate (left ++ right) = (layer.iterate left).iterate right := by
  induction left generalizing layer with
  | nil => rfl
  | cons arity rest ih => exact ih (layer.lift arity)

theorem Layer.iterate_infinite [Infinite Atom] (layer : Layer Atom) (arity : Nat)
    (rest : List Nat) (root : Finset Atom) :
    Infinite ((layer.iterate (arity :: rest)).display.obj root) := by
  induction rest generalizing layer arity with
  | nil => exact layer.lift_infinite arity root
  | cons next rest ih => exact ih (layer.lift arity) next

theorem Layer.iterate_totality_empty [Infinite Atom] (layer : Layer Atom) (arity : Nat)
    (rest : List Nat) (root : Finset Atom) :
    ∀ p, ((layer.iterate (arity :: rest)).totality root p).basis = [] := by
  induction rest generalizing layer arity with
  | nil => intro p; rfl
  | cons next rest ih => exact ih (layer.lift arity) next

end MinervaOrder.FutureEvidence.Polynomial

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Unrestricted.Callable.delayedConstant_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Unrestricted.Callable.delayedConstant_injective

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Unrestricted.Callable.infinite_of_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Unrestricted.Callable.infinite_of_witness

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Unrestricted.Callable.totalityProvider' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Unrestricted.Callable.totalityProvider

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Unrestricted.Callable.totalityProvider_basis' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Unrestricted.Callable.totalityProvider_basis

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Layer.ofEnvelope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Layer.ofEnvelope

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Layer.lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Layer.lift

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Layer.lift_infinite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Layer.lift_infinite

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Layer.iterate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Layer.iterate

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Layer.iterate_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Layer.iterate_append

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Layer.iterate_infinite' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Layer.iterate_infinite

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Layer.iterate_totality_empty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Layer.iterate_totality_empty
