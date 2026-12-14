import Minerva.Experiments.FutureEvidence.FutureEvidencePolynomialCallable
import MinervaOrder.FutureEvidenceTotality
import MinervaOrder.FutureEvidencePolynomialUnrestricted
import Mathlib.Data.Set.Finite.Basic

/-!
# Delayed constants give a callable totality provider

An inhabited represented envelope admits a different constant callable for
every fresh delay atom. Its callable fibres are infinite even when the current
envelope component is empty. The empty envelope instead gives singleton fibres.
-/

namespace MinervaOrder.FutureEvidence.Polynomial.Callable

open CategoryTheory Seeds Finite
open scoped Classical

universe u

variable {Atom : Type u} [DecidableEq Atom] {B : Finset Atom ⥤ Type u}
variable {envelope : List (Seed B ∅)} {arity : Nat} {root : Finset Atom}

def delayAtom (s : Seed B root) (a : Atom) : Seed B root :=
  ⟨insert a s.birth, s.after.trans (Finset.subset_insert _ _),
    move B (Finset.subset_insert _ _) s.value⟩

theorem delayed_below {p : List (Seed B root)} (s : Seed B root) (member : s ∈ p)
    (a : Atom) : Below (denote [delayAtom s a]) (denote p) := by
  apply (birth_lemma _ _).mpr
  intro t ht
  obtain rfl := List.mem_singleton.mp ht
  exact ⟨s, member, Finset.subset_insert _ _, rfl⟩

def delayedConstant (s : Seed B root) (member : s ∈ wordAt envelope root) (a : Atom) :
    Program envelope arity root := Code.const [delayAtom s a] (delayed_below s member a)

noncomputable def emptyInput (envelope : List (Seed B ∅)) (arity : Nat)
    (root : Finset Atom) : Input envelope arity root :=
  ⟨fun _ => Behavior.empty, fun _ _ _ => Finset.empty_subset _⟩

noncomputable def emptyValue (envelope : List (Seed B ∅)) (arity : Nat)
    (root : Finset Atom) : Value envelope arity root :=
  Program.decode (Code.empty : Program envelope arity root)

theorem delayedConstant_injective (s : Seed B root) (member : s ∈ wordAt envelope root) :
    Function.Injective (fun a : {a : Atom // a ∉ s.birth} =>
      (delayedConstant (arity := arity) s member a.val).decode) := by
  intro a b same
  apply Subtype.ext
  let endpoint := insert a.val s.birth
  let f : root ⟶ endpoint := homOfLE (s.after.trans (Finset.subset_insert _ _))
  have current := congrArg (fun value : Value envelope arity root =>
    (value.val endpoint f (emptyInput envelope arity endpoint)).val.app (𝟙 endpoint)) same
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

theorem empty_output (output : Output (B := B) [] root) : output.val = Behavior.empty := by
  apply Behavior.ext
  intro target f
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro b member
  have impossible : b ∈ (∅ : Finset (B.obj target)) := output.property target f member
  exact Finset.notMem_empty _ impossible

theorem empty_subsingleton (arity : Nat) (root : Finset Atom) :
    Subsingleton (Value (B := B) [] arity root) := by
  refine ⟨fun left right => ?_⟩
  apply Subtype.ext
  funext target f input
  apply Subtype.ext
  exact (empty_output _).trans (empty_output _).symm

theorem infinite_of_nonempty [Infinite Atom] (nonempty : envelope ≠ []) (arity : Nat)
    (root : Finset Atom) : Infinite (Value envelope arity root) := by
  obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil envelope nonempty
  let seed := s.atRoot root
  have member : seed ∈ wordAt envelope root :=
    List.mem_map.mpr ⟨s, hs, rfl⟩
  haveI : Infinite {a : Atom // a ∉ seed.birth} := by
    exact Set.infinite_coe_iff.mpr seed.birth.finite_toSet.infinite_compl
  exact Infinite.of_injective _ (delayedConstant_injective (arity := arity) seed member)

noncomputable def totalityBasis (envelope : List (Seed B ∅))
    (p : List (Seed (diagram envelope arity) root)) : List (Containment.Rooted root) :=
  if envelope.isEmpty then Totality.births p else []

theorem totalityBasis_realizes [Infinite Atom] (envelope : List (Seed B ∅))
    (p : List (Seed (diagram envelope arity) root)) (w : Containment.Rooted root) :
    Containment.Covers (totalityBasis envelope p) w.val ↔ Totality.Holds p w := by
  cases envelope with
  | nil =>
    exact Totality.births_realizes (empty_subsingleton arity)
      (fun root => ⟨emptyValue [] arity root⟩) p w
  | cons s rest =>
    have impossible := Totality.impossible_of_infinite
      (infinite_of_nonempty (by simp : s :: rest ≠ []) arity) p w
    simp [totalityBasis, Containment.Covers, impossible]

noncomputable def totalityProvider [Infinite Atom] (envelope : List (Seed B ∅)) (arity : Nat)
    (root : Finset Atom) : Totality.Provider (diagram envelope arity) root := fun p =>
  ⟨totalityBasis envelope p, totalityBasis_realizes envelope p⟩

theorem totalityBasis_length (envelope : List (Seed B ∅))
    (p : List (Seed (diagram envelope arity) root)) :
    (totalityBasis envelope p).length = if envelope.isEmpty then p.length else 0 := by
  cases envelope <;> simp [totalityBasis, Totality.births_length]

theorem totalityBasis_atRoot [Infinite Atom] (envelope : List (Seed B ∅))
    (p : List (Seed (diagram envelope arity) root)) (target : Containment.Rooted root)
    (w : Containment.Rooted target.val) :
    Containment.Covers (totalityBasis envelope (atRoot p target.val)) w.val ↔
      Containment.Covers (totalityBasis envelope p) w.val := by
  rw [totalityBasis_realizes, Totality.holds_atRoot]
  exact (totalityBasis_realizes envelope p ⟨w.val, target.property.trans w.property⟩).symm

noncomputable def unrestrictedEqualityBasis [Infinite Atom]
    (baseLoci : ∀ w, LocusProvider B w) (envelope : List (Seed B ∅)) (innerArity : Nat)
    {outerArity : Nat} (p q : Expr outerArity (List (Seed (diagram envelope innerArity) root))) :
    List (Containment.Rooted root) :=
  Unrestricted.equalityBasis (loci (envelope := envelope) (arity := innerArity) baseLoci root)
    (totalityProvider envelope innerArity root) p q

theorem unrestrictedEqualityBasis_realizes [Infinite Atom]
    (baseLoci : ∀ w, LocusProvider B w) (envelope : List (Seed B ∅)) (innerArity : Nat)
    {outerArity : Nat} (p q : Expr outerArity (List (Seed (diagram envelope innerArity) root)))
    (w : Containment.Rooted root) :
    Containment.Covers (unrestrictedEqualityBasis baseLoci envelope innerArity p q) w.val ↔
      Unrestricted.EqualAt p q w :=
  Unrestricted.equalityBasis_realizes _ _ p q w

theorem identity_clipping_ne [Infinite Atom] (nonempty : envelope ≠ [])
    (p : List (Seed (diagram envelope arity) root)) (w : Containment.Rooted root) :
    ¬ Unrestricted.EqualAt (.var 0 : Expr 1 (List (Seed (diagram envelope arity) root)))
      (.inter (.var 0) (.const p)) w := by
  rw [Unrestricted.identity_clipping_iff_totality]
  exact Totality.impossible_of_infinite (infinite_of_nonempty nonempty arity) p w

end MinervaOrder.FutureEvidence.Polynomial.Callable

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Callable.delayed_below' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Callable.delayed_below

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Callable.delayedConstant_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Callable.delayedConstant_injective

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Callable.empty_output' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Callable.empty_output

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Callable.empty_subsingleton' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Callable.empty_subsingleton

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Callable.infinite_of_nonempty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Callable.infinite_of_nonempty

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Callable.totalityBasis_realizes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Callable.totalityBasis_realizes

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Callable.totalityBasis_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Callable.totalityBasis_length

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Callable.totalityBasis_atRoot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Callable.totalityBasis_atRoot

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Callable.unrestrictedEqualityBasis_realizes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Callable.unrestrictedEqualityBasis_realizes

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Callable.identity_clipping_ne' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Callable.identity_clipping_ne

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Callable.totalityProvider' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Callable.totalityProvider

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Callable.unrestrictedEqualityBasis' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Callable.unrestrictedEqualityBasis
