import Minerva.Intuit.FiniteFuture
import MinervaOrder.IntuitionisticRenaming

/-!
# Validity on Kripke frames and its preservation

The question. Which intuitionistic formulas are forced at every world of every model on
the frames whose worlds are the cuts of a causal history? This module fixes the notion of
validity on a frame, its transport to p-morphic images and generated subframes, and its closure
under substitution and modus ponens. It reuses the forcing
relation of `MinervaOrder.Intuitionistic`: a frame is any preorder of worlds, larger meaning more
information, and an atom denotes an up-set (`Model.valuation` is a lower set of the dual order).

What the module owns:

* `Valid W φ`: every model on `W` forces `φ` at every world; `truthSet M φ` reads the
  denotation `Model.denote M φ` as a set of worlds, the worlds forcing `φ` (`mem_truthSet`),
  and is an up-set because the denotation is a lower set of the dual order
  (`isUpperSet_truthSet`);
* `modelOf V upper`: the model whose atoms hold exactly on the given up-sets, so frames are
  refuted by naming up-sets (`modelOf_forces_atom`);
* p-morphisms: `IsImage W V` says some monotone surjection with the back condition
  (`UpLift`) maps `W` onto `V`; validity passes from `W` to `V` (`Valid.of_isImage`), images
  compose (`IsImage.trans`), and every order isomorphism is one (`IsImage.of_orderIso`), so
  isomorphic frames validate the same formulas (`valid_congr_orderIso`);
* generated subframes: validity passes to the subframe on any up-set (`Valid.restrict`), and a
  frame is valid exactly when every cone is (`valid_iff_cones`);
* validity on a frame is closed under substitution (`Valid.subst`) and modus ponens
  (`Valid.mp`).

Reused, not owned: forcing and persistence (`Model.forces_mono`) from
`MinervaOrder.Intuitionistic`, the pullback along a monotone map with the back condition
(`Model.forces_pullback_iff`) from `MinervaOrder.IntuitionisticTransport`, the substitution
`substitute` and its forcing lemma `Model.forces_substitute` from
`MinervaOrder.IntuitionisticRenaming`, `forcingExact_of_atoms_uplift` (along a monotone map
with the back condition, atomic agreement gives agreement on every formula) from
`Minerva.Intuit.FiniteFuture`, and the inclusion `OrderHom.Subtype.val` from Mathlib. The
one-parameter substitution `instantiate` and its model `observedModel` of
`Minerva.Experiments.WeightedFrames.ResidualObservation` stay in that experiment on purpose:
`RelativePair.substitute_unit_eq_instantiate` proves `instantiate` equal to the shared
`substitute` with one parameter.

Forcing is decidable on a frame with a `Fintype` enumeration and a decidable order, in a model
whose atomic forcing is decidable at every world (`decidableForces`); `decide` replays
countermodels of that kind in the kernel. It is separate from the table checker
`MinervaOrder.Intuitionistic.Finite.evaluate` deliberately: that checker reads Bool access
tables over `Fin n`, while these countermodels live on finite preorders of event sets with a
decidable order, which would need an order isomorphism to a table frame for each one.

Non-claims. Validity here is over all persistent valuations (the regime V-all of the brief).
Restricted valuation regimes are stated where they are used.
-/

namespace Minerva.Experiments.CutLogic

open MinervaOrder.Intuitionistic MinervaOrder.ResidualReindexing Minerva.Intuit

universe u v z a b

section Validity

variable {W : Type u} {V : Type v} {Atom : Type a} [Preorder W] [Preorder V]

/-- `φ` is valid on the frame `W`: every model on `W` forces it at every world. -/
def Valid (W : Type u) [Preorder W] (φ : Formula Atom) : Prop :=
  ∀ (M : Model W Atom) (w : W), M.Forces w φ

/-- The worlds of `M` that force `φ`: the denotation `Model.denote M φ`, a lower set of the
dual order, read as a set of worlds. -/
def truthSet (M : Model W Atom) (φ : Formula Atom) : Set W :=
  OrderDual.toDual ⁻¹' (M.denote φ : Set Wᵒᵈ)

theorem mem_truthSet {M : Model W Atom} {φ : Formula Atom} {w : W} :
    w ∈ truthSet M φ ↔ M.Forces w φ :=
  (M.forces_iff_mem φ w).symm

/-- Every truth set is an up-set: the denotation is a lower set of the dual order. -/
theorem isUpperSet_truthSet (M : Model W Atom) (φ : Formula Atom) :
    IsUpperSet (truthSet M φ) :=
  isUpperSet_preimage_toDual_iff.mpr (M.denote φ).lower

/-- The model whose atom `a` holds exactly on the up-set `V a`. -/
def modelOf (V : Atom → Set W) (upper : ∀ a, IsUpperSet (V a)) : Model W Atom where
  valuation a := ⟨OrderDual.ofDual ⁻¹' V a, (upper a).toDual⟩

theorem modelOf_forces_atom (V : Atom → Set W) (upper : ∀ a, IsUpperSet (V a)) (w : W)
    (a : Atom) : (modelOf V upper).Forces w (.atom a) ↔ w ∈ V a :=
  Iff.rfl

/-- `V` is a p-morphic image of `W`: a monotone surjection whose image futures lift. -/
def IsImage (W : Type u) (V : Type v) [Preorder W] [Preorder V] : Prop :=
  ∃ f : W →o V, UpLift f ∧ Function.Surjective f

/-- A surjective p-morphism carries validity from its source to its image. -/
theorem Valid.of_isImage {φ : Formula Atom} (image : IsImage W V) (valid : Valid W φ) :
    Valid V φ := by
  obtain ⟨f, lifts, onto⟩ := image
  intro M v
  obtain ⟨w, rfl⟩ := onto v
  exact (M.forces_pullback_iff f lifts φ w).mp (valid _ w)

theorem IsImage.trans {U : Type z} [Preorder U] (first : IsImage W V) (second : IsImage V U) :
    IsImage W U := by
  obtain ⟨f, fLifts, fOnto⟩ := first
  obtain ⟨g, gLifts, gOnto⟩ := second
  exact ⟨g.comp f, gLifts.comp fLifts, gOnto.comp fOnto⟩

/-- An order isomorphism is a surjective p-morphism. -/
theorem IsImage.of_orderIso (e : W ≃o V) : IsImage W V := by
  refine ⟨e.toOrderEmbedding.toOrderHom, ?_, e.surjective⟩
  intro w q below
  refine ⟨e.symm q, ?_, e.apply_symm_apply q⟩
  exact (e.le_symm_apply).mpr below

/-- Isomorphic frames validate the same formulas. -/
theorem valid_congr_orderIso (e : W ≃o V) {φ : Formula Atom} : Valid W φ ↔ Valid V φ :=
  ⟨Valid.of_isImage (IsImage.of_orderIso e), Valid.of_isImage (IsImage.of_orderIso e.symm)⟩

/-- The inclusion of an up-set, Mathlib's `OrderHom.Subtype.val`, has the back condition. -/
theorem upLift_inclusion {U : Set W} (upper : IsUpperSet U) :
    UpLift (OrderHom.Subtype.val (· ∈ U)) := by
  intro p q below
  exact ⟨⟨q, upper below p.2⟩, below, rfl⟩

/-- The model on `W` that agrees with `N` on the up-set `U` and makes atoms false elsewhere. -/
def extendModel {U : Set W} (upper : IsUpperSet U) (N : Model U Atom) : Model W Atom :=
  modelOf (fun a => {w | ∃ h : w ∈ U, N.Forces ⟨w, h⟩ (.atom a)}) fun a => by
    rintro w w' below ⟨member, forced⟩
    exact ⟨upper below member, N.forces_mono (.atom a) (w := ⟨w, member⟩) below forced⟩

theorem forces_extendModel_iff {U : Set W} (upper : IsUpperSet U) (N : Model U Atom)
    (u : U) (φ : Formula Atom) : (extendModel upper N).Forces u φ ↔ N.Forces u φ := by
  refine (forcingExact_of_atoms_uplift N (extendModel upper N) (OrderHom.Subtype.val (· ∈ U)) ?_
    (upLift_inclusion upper) u φ).symm
  intro u a
  exact ⟨fun forced => ⟨u.2, forced⟩, fun ⟨_, forced⟩ => forced⟩

/-- Validity passes to the generated subframe on an up-set, such as the futures of a cut. -/
theorem Valid.restrict {U : Set W} (upper : IsUpperSet U) {φ : Formula Atom}
    (valid : Valid W φ) : Valid U φ :=
  fun N u => (forces_extendModel_iff upper N u φ).mp (valid _ u)

/-- A frame is valid exactly when the futures of each world form a valid frame. -/
theorem valid_iff_cones {φ : Formula Atom} : Valid W φ ↔ ∀ w : W, Valid (Set.Ici w) φ := by
  refine ⟨fun valid w => valid.restrict (isUpperSet_Ici w), fun cones M w => ?_⟩
  have lifts := upLift_inclusion (isUpperSet_Ici w)
  exact (M.forces_pullback_iff (OrderHom.Subtype.val (· ∈ Set.Ici w)) lifts φ ⟨w, le_rfl⟩).mp
    (cones w _ ⟨w, le_rfl⟩)

/-- Validity on a frame is closed under modus ponens. -/
theorem Valid.mp {φ ψ : Formula Atom} (implication : Valid W (.imp φ ψ))
    (antecedent : Valid W φ) : Valid W ψ :=
  fun M w => M.modus_ponens (implication M w) (antecedent M w)

end Validity

section Substitution

variable {Atom : Type a} {Atom' : Type b} {W : Type u} [Preorder W]

/-- Validity on a frame is closed under substitution: atoms range over all up-sets. -/
theorem Valid.subst {φ : Formula Atom} (valid : Valid W φ) (values : Atom → Formula Atom') :
    Valid W (substitute values φ) :=
  fun M w => (M.forces_substitute values φ w).mpr (valid _ w)

end Substitution

section Decidable

variable {W : Type u} {Atom : Type a} [Preorder W] [Fintype W] [DecidableRel (α := W) (· ≤ ·)]

/-- Forcing is decidable on a frame with a `Fintype` enumeration and a decidable order, given
decidable atomic forcing at every world. The kernel evaluates this instance, so `decide` checks
countermodels on such frames. -/
instance decidableForces (M : Model W Atom) [atoms : ∀ w a, Decidable (M.Forces w (.atom a))] :
    ∀ (w : W) (φ : Formula Atom), Decidable (M.Forces w φ)
  | w, .atom a => atoms w a
  | _, .bot => isFalse id
  | w, .and φ ψ => @instDecidableAnd _ _ (decidableForces M w φ) (decidableForces M w ψ)
  | w, .or φ ψ => @instDecidableOr _ _ (decidableForces M w φ) (decidableForces M w ψ)
  | w, .imp φ ψ =>
    haveI : ∀ v, Decidable (M.Forces v φ) := fun v => decidableForces M v φ
    haveI : ∀ v, Decidable (M.Forces v ψ) := fun v => decidableForces M v ψ
    inferInstanceAs (Decidable (∀ v, w ≤ v → M.Forces v φ → M.Forces v ψ))

/-- Atoms of a model given by Boolean tests are decidable. -/
instance decidableModelOfAtom (test : Atom → W → Bool)
    (upper : ∀ a, IsUpperSet {w | test a w = true}) (w : W) (a : Atom) :
    Decidable ((modelOf (fun a => {w | test a w = true}) upper).Forces w (.atom a)) :=
  inferInstanceAs (Decidable (test a w = true))

end Decidable

end Minerva.Experiments.CutLogic

/-- info: 'Minerva.Experiments.CutLogic.mem_truthSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.mem_truthSet

/-- info: 'Minerva.Experiments.CutLogic.isUpperSet_truthSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.isUpperSet_truthSet

/-- info: 'Minerva.Experiments.CutLogic.modelOf_forces_atom' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.modelOf_forces_atom

/-- info: 'Minerva.Experiments.CutLogic.Valid.of_isImage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.Valid.of_isImage

/-- info: 'Minerva.Experiments.CutLogic.IsImage.trans' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.IsImage.trans

/-- info: 'Minerva.Experiments.CutLogic.IsImage.of_orderIso' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.IsImage.of_orderIso

/-- info: 'Minerva.Experiments.CutLogic.valid_congr_orderIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.valid_congr_orderIso

/-- info: 'Minerva.Experiments.CutLogic.upLift_inclusion' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.upLift_inclusion

/-- info: 'Minerva.Experiments.CutLogic.forces_extendModel_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.forces_extendModel_iff

/-- info: 'Minerva.Experiments.CutLogic.Valid.restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.Valid.restrict

/-- info: 'Minerva.Experiments.CutLogic.valid_iff_cones' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.valid_iff_cones

/-- info: 'Minerva.Experiments.CutLogic.Valid.mp' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.Valid.mp

/-- info: 'Minerva.Experiments.CutLogic.Valid.subst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.Valid.subst
