import MinervaOrder.FutureEvidenceSafeCertificate

/-!
# Deciding safe and thin profiles on finite data

A restriction is the return of a value exactly when every component at a composite arrow is
the singleton of the transported value (`restrict_eq_pure_iff`). So safety is a statement
about finitely many finite sets when the world category, its arrows and the displayed values
are finite (`safe_iff_components`). Under these premises `Thin` and `Safe` are decidable
(`decidableThin`, `decidableSafe`), and so is the existence of a certificate
(`decidableCert`). The instances need finite objects and arrows, finite display carriers and
decidable equality of values; the profile itself is arbitrary.

The pins live on the world `0 ⟶ 1`. Its arrows and the carriers of `injection`, `merging` and
`growing` are finite (`worldHomFintype` and the carrier instances). The profiles P2, P3 and the
merge profile of `FutureEvidenceDiscardChart` use classical choice, so `decide` cannot evaluate
them. This module gives computable copies (`lateD`, `q1`, `q2`, `q3`, `mergeD`) with a union
that uses decidable equality (`Behavior.unionD`), and proves each copy equal to its original.
Then `decide` runs directly on the copies: Q1 and Q3 are thin, Q2 and the merge copy are not
(`q1_thin`, `q3_thin`, `q2_not_thin`, `mergeD_not_thin`); Q3 is safe and Q2 is not safe for
the identity display (`q3_safe_id`, `q2_not_safe_id`); the merge copy is safe for the late
display and not for the identity display (`mergeD_safe_late`, `mergeD_not_safe_id`). The
equalities carry these facts to P2, P3 and the merge profile (`p2_not_safe_decided`,
`merge_safe_late_decided`).

Claims: decidability of `Thin`, `Safe` and certificate existence on finite data, and the
evaluation of the pins by `decide` in the kernel. Non-claims: no complexity bound;
the decision procedure is the definition read through finite quantifiers, not an algorithm
in the extractable shape (`FutureEvidenceSafeTable`); no Rust twin.

Placement. This module extends the existing FutureEvidence family and adds no new family to
the flat `MinervaOrder` tree. It is a leaf after `FutureEvidenceSafeCertificate`. As in the
other modules of the family, the namespace is `FutureEvidence` followed by the rest of the
module name.
-/

namespace MinervaOrder.FutureEvidence.SafeDecision

open CategoryTheory DiscardChart SafeCertificate

universe u

variable {C : Type u} [Category.{u} C] {A X : C ⥤ Type u}

/-! ## Safety as finitely many set equalities -/

/-- A restriction is the return of a value exactly when every composite component is the
transported singleton. -/
theorem restrict_eq_pure_iff {c d : C} (R : Behavior A c) (f : c ⟶ d) (a : A.obj d) :
    R.restrict f = Behavior.pure a ↔ ∀ (e : C) (g : d ⟶ e), R.app (f ≫ g) = {A.map g a} := by
  constructor
  · intro same e g
    exact congrArg (fun S : Behavior A d => S.app g) same
  · intro components
    exact Behavior.ext components

/-- Safety in components: a displayed value in a component fixes every later component. -/
theorem safe_iff_components (π : X ⟶ A) {c : C} (R : Behavior A c) :
    Safe π R ↔ ∀ (d : C) (f : c ⟶ d) (x : X.obj d), π.app d x ∈ R.app f →
      ∀ (e : C) (g : d ⟶ e), R.app (f ≫ g) = {A.map g (π.app d x)} := by
  simp only [Safe, restrict_eq_pure_iff]

/-- Thinness in components. -/
theorem thin_iff_components {c : C} (R : Behavior A c) :
    Thin R ↔ ∀ (d : C) (f : c ⟶ d), (R.app f).card ≤ 1 :=
  Iff.rfl

/-- On finite worlds with finite arrows, thinness is decidable. -/
instance decidableThin [Fintype C] [∀ c d : C, Fintype (c ⟶ d)] {c : C} (R : Behavior A c) :
    Decidable (Thin R) :=
  decidable_of_iff _ (thin_iff_components R).symm

/-- On finite worlds with finite arrows, finite display carriers and decidable equality of
values, safety is decidable. -/
instance decidableSafe [Fintype C] [∀ c d : C, Fintype (c ⟶ d)] [∀ d, Fintype (X.obj d)]
    [∀ d, DecidableEq (A.obj d)] (π : X ⟶ A) {c : C} (R : Behavior A c) :
    Decidable (Safe π R) :=
  decidable_of_iff _ (safe_iff_components π R).symm

/-- On finite worlds with finite arrows, the existence of a certificate is decidable. -/
instance decidableCert [Fintype C] [∀ c d : C, Fintype (c ⟶ d)] (π : X ⟶ A) {c : C}
    (R : Behavior A c) : Decidable (Nonempty (SafeCert π R)) :=
  decidable_of_iff _ (nonempty_cert_iff π R).symm

/-- A union that uses decidable equality of values in place of classical choice. -/
def Behavior.unionD [∀ d, DecidableEq (A.obj d)] {c : C} (R S : Behavior A c) : Behavior A c where
  app f := R.app f ∪ S.app f
  transport := by
    intro d e f g b member
    rcases Finset.mem_union.mp member with member | member
    · exact Finset.mem_union_left _ (R.transport f g member)
    · exact Finset.mem_union_right _ (S.transport f g member)

/-- The decidable union is the union. -/
theorem Behavior.unionD_eq [∀ d, DecidableEq (A.obj d)] {c : C} (R S : Behavior A c) :
    Behavior.unionD R S = R.union S := by
  apply Behavior.ext_mem
  intro d f b
  rw [CurrentGenerated.mem_union_iff]
  exact Finset.mem_union

/-! ## Finite instances on the world `0 ⟶ 1` -/

open RestrictedEvidence.Examples (World step merging growing)

/-- The arrows of the world `0 ⟶ 1` are finite. -/
instance worldHomFintype (c d : World) : Fintype (c ⟶ d) :=
  inferInstanceAs (Fintype (ULift (PLift (c ≤ d))))

/-- The carriers of the injection diagram are finite. -/
instance injectionFintype : (d : World) → Fintype (injection.obj d)
  | ⟨0, _⟩ => inferInstanceAs (Fintype Unit)
  | ⟨1, _⟩ => inferInstanceAs (Fintype Bool)

/-- The carriers of the injection diagram have decidable equality. -/
instance injectionDecEq : (d : World) → DecidableEq (injection.obj d)
  | ⟨0, _⟩ => inferInstanceAs (DecidableEq Unit)
  | ⟨1, _⟩ => inferInstanceAs (DecidableEq Bool)

/-- The carriers of the merging diagram are finite. -/
instance mergingFintype : (d : World) → Fintype (merging.obj d)
  | ⟨0, _⟩ => inferInstanceAs (Fintype Bool)
  | ⟨1, _⟩ => inferInstanceAs (Fintype Unit)

/-- The carriers of the merging diagram have decidable equality. -/
instance mergingDecEq : (d : World) → DecidableEq (merging.obj d)
  | ⟨0, _⟩ => inferInstanceAs (DecidableEq Bool)
  | ⟨1, _⟩ => inferInstanceAs (DecidableEq Unit)

/-- The carriers of the growing diagram are finite. -/
instance growingFintype : (d : World) → Fintype (growing.obj d)
  | ⟨0, _⟩ => inferInstanceAs (Fintype Empty)
  | ⟨1, _⟩ => inferInstanceAs (Fintype Unit)

/-! ## Computable pins -/

/-- The late profile with a decidable test in place of classical choice. -/
def lateD (b : Bool) : Behavior injection 0 where
  app {d} _ := if h : (1 : World) ≤ d then {injection.map (homOfLE h) b} else ∅
  transport := by
    intro d e f g a member
    have le : (1 : World) ≤ d := by
      by_contra h
      rw [dif_neg h] at member
      exact Finset.notMem_empty _ member
    rw [dif_pos le, Finset.mem_singleton] at member
    have le' : (1 : World) ≤ e := le.trans (leOfHom g)
    change injection.map g a ∈ (if h : (1 : World) ≤ e then {injection.map (homOfLE h) b} else ∅)
    rw [dif_pos le', Finset.mem_singleton, member, ← Functor.map_comp_apply]
    rfl

/-- The decidable late profile is the late profile. -/
theorem lateD_eq (b : Bool) : lateD b = late b := by
  apply Behavior.ext
  intro d f
  change (if h : (1 : World) ≤ d then {injection.map (homOfLE h) b} else ∅) =
    (late b).app f
  simp only [late]

/-- Q1: the computable copy of P1. -/
def q1 : Behavior injection 0 := Behavior.pure (B := injection) (c := 0) ()

/-- Q2: the computable copy of P2. -/
def q2 : Behavior injection 0 := Behavior.unionD q1 (lateD true)

/-- Q3: the computable copy of P3. -/
def q3 : Behavior injection 0 := lateD true

/-- The computable copy of the merge profile. -/
def mergeD : Behavior merging 0 :=
  Behavior.unionD (Behavior.pure (B := merging) (c := 0) false)
    (Behavior.pure (B := merging) (c := 0) true)

/-- Q1 is P1. -/
theorem q1_eq : q1 = p1 := rfl

/-- Q2 is P2. -/
theorem q2_eq : q2 = p2 := by
  rw [q2, Behavior.unionD_eq, lateD_eq]
  rfl

/-- Q3 is P3. -/
theorem q3_eq : q3 = p3 := lateD_eq true

/-- The merge copy is the merge profile. -/
theorem mergeD_eq : mergeD = merge := Behavior.unionD_eq _ _

/-! ## Pins decided by evaluation -/

/-- Q1 is thin, by evaluation. -/
theorem q1_thin : Thin q1 := by decide

/-- Q3 is thin, by evaluation. -/
theorem q3_thin : Thin q3 := by decide

/-- Q2 is not thin, by evaluation. -/
theorem q2_not_thin : ¬ Thin q2 := by decide

/-- The merge copy is not thin, by evaluation. -/
theorem mergeD_not_thin : ¬ Thin mergeD := by decide

/-- Q3 is safe for the identity display, by evaluation. -/
theorem q3_safe_id : Safe (𝟙 injection) q3 := by decide

/-- Q2 is not safe for the identity display, by evaluation. -/
theorem q2_not_safe_id : ¬ Safe (𝟙 injection) q2 := by decide

/-- The merge copy is safe for the late display, by evaluation. -/
theorem mergeD_safe_late : Safe lateDisplay mergeD := by decide

/-- The merge copy is not safe for the identity display, by evaluation. -/
theorem mergeD_not_safe_id : ¬ Safe (𝟙 merging) mergeD := by decide

/-- Q2 has no certificate for the identity display, by evaluation. -/
theorem q2_no_cert : ¬ Nonempty (SafeCert (𝟙 injection) q2) := by decide

/-- P2 is not safe for the identity display: the evaluated fact, carried by `q2_eq`. -/
theorem p2_not_safe_decided : ¬ Safe (𝟙 injection) p2 :=
  q2_eq ▸ q2_not_safe_id

/-- The merge profile is safe for the late display: the evaluated fact, carried by
`mergeD_eq`. -/
theorem merge_safe_late_decided : Safe lateDisplay merge :=
  mergeD_eq ▸ mergeD_safe_late

end MinervaOrder.FutureEvidence.SafeDecision

/-- info: 'MinervaOrder.FutureEvidence.SafeDecision.restrict_eq_pure_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeDecision.restrict_eq_pure_iff

/-- info: 'MinervaOrder.FutureEvidence.SafeDecision.safe_iff_components' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeDecision.safe_iff_components

/-- info: 'MinervaOrder.FutureEvidence.SafeDecision.thin_iff_components' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeDecision.thin_iff_components

/-- info: 'MinervaOrder.FutureEvidence.SafeDecision.decidableThin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeDecision.decidableThin

/-- info: 'MinervaOrder.FutureEvidence.SafeDecision.decidableSafe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeDecision.decidableSafe

/-- info: 'MinervaOrder.FutureEvidence.SafeDecision.decidableCert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeDecision.decidableCert

/-- info: 'MinervaOrder.FutureEvidence.SafeDecision.Behavior.unionD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeDecision.Behavior.unionD

/-- info: 'MinervaOrder.FutureEvidence.SafeDecision.Behavior.unionD_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeDecision.Behavior.unionD_eq

/-- info: 'MinervaOrder.FutureEvidence.SafeDecision.worldHomFintype' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeDecision.worldHomFintype

/-- info: 'MinervaOrder.FutureEvidence.SafeDecision.injectionFintype' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeDecision.injectionFintype

/-- info: 'MinervaOrder.FutureEvidence.SafeDecision.injectionDecEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeDecision.injectionDecEq

/-- info: 'MinervaOrder.FutureEvidence.SafeDecision.mergingFintype' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeDecision.mergingFintype

/-- info: 'MinervaOrder.FutureEvidence.SafeDecision.mergingDecEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeDecision.mergingDecEq

/-- info: 'MinervaOrder.FutureEvidence.SafeDecision.growingFintype' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeDecision.growingFintype

/-- info: 'MinervaOrder.FutureEvidence.SafeDecision.lateD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeDecision.lateD

/-- info: 'MinervaOrder.FutureEvidence.SafeDecision.lateD_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeDecision.lateD_eq

/-- info: 'MinervaOrder.FutureEvidence.SafeDecision.q1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeDecision.q1

/-- info: 'MinervaOrder.FutureEvidence.SafeDecision.q2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeDecision.q2

/-- info: 'MinervaOrder.FutureEvidence.SafeDecision.q3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeDecision.q3

/-- info: 'MinervaOrder.FutureEvidence.SafeDecision.mergeD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeDecision.mergeD

/-- info: 'MinervaOrder.FutureEvidence.SafeDecision.q1_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeDecision.q1_eq

/-- info: 'MinervaOrder.FutureEvidence.SafeDecision.q2_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeDecision.q2_eq

/-- info: 'MinervaOrder.FutureEvidence.SafeDecision.q3_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeDecision.q3_eq

/-- info: 'MinervaOrder.FutureEvidence.SafeDecision.mergeD_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeDecision.mergeD_eq

/-- info: 'MinervaOrder.FutureEvidence.SafeDecision.q1_thin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeDecision.q1_thin

/-- info: 'MinervaOrder.FutureEvidence.SafeDecision.q3_thin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeDecision.q3_thin

/-- info: 'MinervaOrder.FutureEvidence.SafeDecision.q2_not_thin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeDecision.q2_not_thin

/-- info: 'MinervaOrder.FutureEvidence.SafeDecision.mergeD_not_thin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeDecision.mergeD_not_thin

/-- info: 'MinervaOrder.FutureEvidence.SafeDecision.q3_safe_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeDecision.q3_safe_id

/-- info: 'MinervaOrder.FutureEvidence.SafeDecision.q2_not_safe_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeDecision.q2_not_safe_id

/-- info: 'MinervaOrder.FutureEvidence.SafeDecision.mergeD_safe_late' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeDecision.mergeD_safe_late

/-- info: 'MinervaOrder.FutureEvidence.SafeDecision.mergeD_not_safe_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeDecision.mergeD_not_safe_id

/-- info: 'MinervaOrder.FutureEvidence.SafeDecision.q2_no_cert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeDecision.q2_no_cert

/-- info: 'MinervaOrder.FutureEvidence.SafeDecision.p2_not_safe_decided' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeDecision.p2_not_safe_decided

/-- info: 'MinervaOrder.FutureEvidence.SafeDecision.merge_safe_late_decided' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeDecision.merge_safe_late_decided
