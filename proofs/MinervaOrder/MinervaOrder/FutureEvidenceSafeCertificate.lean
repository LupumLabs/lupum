import MinervaOrder.FutureEvidenceThinMonad
import MinervaOrder.FutureEvidenceCertifiedErasure

/-!
# A certificate grammar for safe profiles

Fix a display `π : X ⟶ A`. A certificate `SafeCert π R` is a derivation of the safety of a
profile `R` from seven rules: a return (`SafeCert.pure`), the empty profile (`SafeCert.empty`), a
profile inside a certified profile (`SafeCert.included`), the restriction of a certified
profile (`SafeCert.restrict`), a thin profile (`SafeCert.thin`), a delayed singleton
(`SafeCert.delayed`), and the union of two delayed singletons whose births agree
(`SafeCert.unionDelayed`). Certificates are data.

Soundness: a certified profile is safe for the display (`sound`). The thin leaf is sound for
every display, because a thin profile with a value at an arrow restricts there to the return
of that value (`safe_of_thin_any`). Every rule keeps thinness, so a certified profile is thin
(`cert_thin`), and a profile has a certificate exactly when it is thin (`nonempty_cert_iff`).
The grammar therefore does not depend on the display (`transfer`). For the identity display
it is complete, because there safe is thin (`complete_id`, `nonempty_cert_iff_safe_id`). For
other displays it is not complete. The merge profile is safe for the display of the late value
of `merging` and is not thin (`merge_safe_without_cert`). P2 is safe for the empty display and
is not thin (`p2_safe_without_cert`); it has no certificate for any display
(`p2_uncertified`). The finite table of `FutureEvidenceSafeTable` is the completion. P1 is a
return and P3 is a delayed singleton (`p3_eq_delayed`), so both have certificates for every
display (`p1Cert`, `p3Cert`).

Derived rules: the profile of a partial element (`ofPartialCert`), the union of two certified
profiles with compatible partial elements (`unionCompatible`), value transport (`mapCert`),
restriction (`restrictCert`), and the Kleisli bind of a certified profile along a certified
kernel (`bindCert`). The bind rule does not contradict the remark that a forward Kleisli
image can break safety: that remark concerns safe profiles that are not thin.

Charts. A chart certificate gives a certificate at each profile that carries a tail value
(`ChartCert`). It gives a map to the safe chart (`certChart`), so discard and value erasure are
positive maps on the tail (`discard_positive_of_cert`, `valueErasure_positive_of_cert`). Chart
certificates pull back along maps of tails (`ChartCert.pullback`), and a chart has one exactly
when its profiles are thin (`nonempty_chartCert_iff`). For every display the thin chart maps to
the safe chart (`thinToSafe`), so discard is positive on the thin chart for every display
(`discard_positive_on_thin`).

Kernels. A kernel certificate gives a certificate at each value of a first-stage kernel
(`KernelCert`, `kernelCert_of_thin`). The kernel then factors through the safe chart (`pull`,
`pull_chartMap`): this is the Kleisli pull of certificates. Discard after the extension of
every body is the ordinary bind along the kernel (`pulled_erasing_law`).

Grammar and table. Both stay. The grammar is what an elaborator emits, and it is sound. The
table of `FutureEvidenceSafeTable` is the completion used by the checker. That the thin leaf
subsumes the other six rules is a known property of the grammar, not a defect: the other rules
name the shapes an elaborator produces.

Claims: the grammar is sound for every display, it certifies exactly the thin profiles, and a
certificate discharges the hypotheses of the chart theorem and of the kernel corollary.
Non-claims: the grammar is not complete for a display other than the identity; no decision
procedure is stated here (`FutureEvidenceSafeDecision`); the reassociation derivations (M5)
and the single-path realizer (M6) are not in this module; no surface syntax is fixed. No
Rust twin until the map syntax decision P7 and the certificate consumer P38 are decided and a
caller exists.

Placement. This module extends the existing FutureEvidence family and adds no new family to
the flat `MinervaOrder` tree. It is a leaf after `FutureEvidenceThinMonad` and
`FutureEvidenceCertifiedErasure`. As in the other modules of the family, the namespace is
`FutureEvidence` followed by the rest of the module name.
-/

namespace MinervaOrder.FutureEvidence.SafeCertificate

open CategoryTheory FunctorToTypesSlice RestrictedEvidence Refinement
open DiscardChart ErasingEquation SafeChart CertifiedErasure DependentExtension

universe u

variable {C : Type u} [Category.{u} C] {A X : C ⥤ Type u}

/-- A thin profile is safe for every display. -/
theorem safe_of_thin_any (π : X ⟶ A) {c : C} {R : Behavior A c} (thin : Thin R) : Safe π R :=
  fun _ f _ member => Behavior.restrict_eq_pure_of_sub thin f member

/-- A profile inside a thin profile is thin. -/
theorem thin_of_included {c : C} {S R : Behavior A c} (sub : S.Included R) (thin : Thin R) :
    Thin S :=
  fun d f => (Finset.card_le_card (sub d f)).trans (thin d f)

/-- The certificate grammar for safe profiles of a display. -/
inductive SafeCert (π : X ⟶ A) : {c : C} → Behavior A c → Type u
  /-- A return. -/
  | pure {c : C} (a : A.obj c) : SafeCert π (Behavior.pure a)
  /-- The empty profile. -/
  | empty {c : C} : SafeCert π (Behavior.empty (c := c))
  /-- A profile inside a certified profile. -/
  | included {c : C} {S R : Behavior A c} (sub : S.Included R) (cert : SafeCert π R) :
      SafeCert π S
  /-- The restriction of a certified profile. -/
  | restrict {c d : C} {R : Behavior A c} (f : c ⟶ d) (cert : SafeCert π R) :
      SafeCert π (R.restrict f)
  /-- A thin profile. -/
  | thin {c : C} {R : Behavior A c} (h : Thin R) : SafeCert π R
  /-- A delayed singleton. -/
  | delayed {c d : C} (fe : c ⟶ d) [Epi fe] (v : A.obj d) : SafeCert π (FutureEvidence.delayed fe v)
  /-- The union of two delayed singletons whose births agree. -/
  | unionDelayed {c d₁ d₂ : C} (f₁ : c ⟶ d₁) [Epi f₁] (f₂ : c ⟶ d₂) [Epi f₂]
      (v₁ : A.obj d₁) (v₂ : A.obj d₂) (agree : BirthsAgree f₁ f₂ v₁ v₂) :
      SafeCert π ((FutureEvidence.delayed f₁ v₁).union (FutureEvidence.delayed f₂ v₂))

variable {π : X ⟶ A}

/-- Every certified profile is thin. -/
theorem cert_thin {c : C} {R : Behavior A c} : SafeCert π R → Thin R
  | .pure a => thin_pure a
  | .empty => Behavior.empty_sub
  | .included sub cert => thin_of_included sub (cert_thin cert)
  | .restrict f cert => Behavior.Sub.restrict (cert_thin cert) f
  | .thin h => h
  | @SafeCert.delayed _ _ _ _ _ _ _ fe _ v => delayed_sub fe v
  | @SafeCert.unionDelayed _ _ _ _ _ _ _ _ f₁ _ f₂ _ v₁ v₂ agree => (union_delayed_sub_iff f₁ f₂ v₁ v₂).mpr agree

/-- Soundness: a certified profile is safe. -/
theorem sound {c : C} {R : Behavior A c} (cert : SafeCert π R) : Safe π R :=
  safe_of_thin_any π (cert_thin cert)

variable (π) in
/-- A profile has a certificate exactly when it is thin, for every display. -/
theorem nonempty_cert_iff {c : C} (R : Behavior A c) : Nonempty (SafeCert π R) ↔ Thin R :=
  ⟨fun ⟨cert⟩ => cert_thin cert, fun h => ⟨.thin h⟩⟩

/-- For the identity display the grammar is complete: a safe profile has a certificate. -/
def complete_id {c : C} {R : Behavior A c} (safe : Safe (𝟙 A) R) : SafeCert (𝟙 A) R :=
  .thin (thin_of_safe R safe)

/-- For the identity display, a profile has a certificate exactly when it is safe. -/
theorem nonempty_cert_iff_safe_id {c : C} (R : Behavior A c) :
    Nonempty (SafeCert (𝟙 A) R) ↔ Safe (𝟙 A) R :=
  (nonempty_cert_iff (𝟙 A) R).trans (safe_id_iff_thin R).symm

/-- The grammar does not depend on the display: a certificate for one display is a certificate
for every display. -/
def transfer {X' : C ⥤ Type u} (π' : X' ⟶ A) {c : C} {R : Behavior A c} (cert : SafeCert π R) :
    SafeCert π' R :=
  .thin (cert_thin cert)

/-- The profile of a partial element has a certificate. -/
noncomputable def ofPartialCert {c : C} (P : ThinMonad.PartialElement A c) : SafeCert π (ThinMonad.ofPartial P) :=
  .thin (ThinMonad.ofPartial_thin P)

/-- The union of two certified profiles with compatible partial elements has a certificate. -/
noncomputable def unionCompatible {c : C} {R S : Behavior A c} (certR : SafeCert π R) (certS : SafeCert π S)
    (compatible : (ThinMonad.toPartial ⟨R, cert_thin certR⟩).Compatible
      (ThinMonad.toPartial ⟨S, cert_thin certS⟩)) :
    SafeCert π (R.union S) :=
  .thin ((ThinMonad.union_thin_iff_compatible ⟨R, cert_thin certR⟩ ⟨S, cert_thin certS⟩).mpr
    compatible)

/-- Value transport keeps a certificate, for a display of the target diagram. -/
noncomputable def mapCert {B X' : C ⥤ Type u} (θ : A ⟶ B) (π' : X' ⟶ B) {c : C} {R : Behavior A c}
    (cert : SafeCert π R) : SafeCert π' (R.map θ) :=
  .thin (Behavior.Sub.map θ (cert_thin cert))

/-- The thin profile of a certified profile. -/
def certThin {c : C} {R : Behavior A c} (cert : SafeCert π R) : (ThinMonad.thinDiagram A).obj c :=
  ⟨R, cert_thin cert⟩

/-- A certificate restricts along a world arrow. -/
def restrictCert {c d : C} {R : Behavior A c} (f : c ⟶ d) (cert : SafeCert π R) :
    SafeCert π ((FutureEvidence.diagram A).map f R) :=
  .restrict f cert

/-! ## Chart certificates -/

section Chart

variable {Θ : (FutureEvidence.diagram A).Elements ⥤ Type u} (N : NegativeTail Θ)

variable (π Θ) in
/-- A chart certificate: a certificate at each profile that carries a tail value. -/
def ChartCert : Type u :=
  ∀ (c : C) (R : Behavior A c), Θ.obj ⟨c, R⟩ → SafeCert π R

/-- A chart certificate gives a map to the safe chart. -/
def certChart (cert : ChartCert π Θ) : NegativeMap N (safeTail π) :=
  toChart N fun c R δ => sound (cert c R δ)

/-- With a chart certificate, discard is a positive map on the tail. -/
theorem discard_positive_of_cert (cert : ChartCert π Θ) :
    ∃ m : PositiveMap (w2 π N) (target N ((Functor.const C).obj PUnit)),
      m.map = eraseOn π N (toUnit X) :=
  (discard_positive_iff π N).mpr fun c R δ => sound (cert c R δ)

/-- With a chart certificate, value erasure is a positive map on the tail. -/
theorem valueErasure_positive_of_cert (cert : ChartCert π Θ) :
    ∃ m : PositiveMap (w2 π N) (target N X), m.map = eraseOn π N (𝟙 X) :=
  (valueErasure_positive_iff π N).mpr fun c R δ => sound (cert c R δ)

/-- The safe chart has a chart certificate exactly for the identity display. -/
def safeChartCert : ChartCert (𝟙 A) (chart (𝟙 A)) :=
  fun _ _ δ => complete_id δ.down.down

/-- A chart certificate pulls back along a map of negative tails. -/
def ChartCert.pullback {Θ' : (FutureEvidence.diagram A).Elements ⥤ Type u} {N' : NegativeTail Θ'}
    (M : NegativeMap N' N) (cert : ChartCert π Θ) : ChartCert π Θ' :=
  fun c R δ => cert c R (M.map.app ⟨c, R⟩ δ)

variable (π Θ) in
/-- A chart has a chart certificate exactly when every profile with a tail value is thin. -/
theorem nonempty_chartCert_iff :
    Nonempty (ChartCert π Θ) ↔ ∀ (c : C) (R : Behavior A c), Θ.obj ⟨c, R⟩ → Thin R :=
  ⟨fun ⟨cert⟩ c R δ => cert_thin (cert c R δ), fun h => ⟨fun c R δ => .thin (h c R δ)⟩⟩

variable (π) in
/-- For every display, the thin chart maps to the safe chart. -/
def thinToSafe : NegativeMap (safeTail (𝟙 A)) (safeTail π) :=
  certChart (safeTail (𝟙 A)) fun _ _ δ => transfer π (complete_id δ.down.down)

variable (π) in
/-- For every display, discard is a positive map on the thin chart. -/
theorem discard_positive_on_thin :
    ∃ m : PositiveMap (w2 π (safeTail (𝟙 A))) (target (safeTail (𝟙 A)) ((Functor.const C).obj PUnit)),
      m.map = eraseOn π (safeTail (𝟙 A)) (toUnit X) :=
  discard_positive_of_cert (safeTail (𝟙 A)) fun _ _ δ => transfer π (complete_id δ.down.down)

end Chart

/-! ## Kernel certificates -/

section Kernel

variable {Y : C ⥤ Type u}

variable (π) in
/-- A kernel certificate: a certificate at each value of a first-stage kernel. -/
def KernelCert (g : Y ⟶ FutureEvidence.diagram A) : Type u :=
  ∀ (c : C) (y : Y.obj c), SafeCert π (g.app c y)

/-- A kernel with thin values has a kernel certificate. -/
def kernelCert_of_thin {g : Y ⟶ FutureEvidence.diagram A}
    (thin : ∀ (c : C) (y : Y.obj c), Thin (g.app c y)) : KernelCert π g :=
  fun c y => .thin (thin c y)

/-- Kleisli bind: the multiplication of a certified profile along a certified kernel has a
certificate. -/
noncomputable def bindCert {W : C ⥤ Type u} {ρ : W ⟶ Y} {g : Y ⟶ FutureEvidence.diagram A} {c : C}
    {R : Behavior Y c} (certR : SafeCert ρ R) (cert : KernelCert π g) :
    SafeCert π (R.map g).join := by
  refine .thin (Behavior.Sub.join (Behavior.Sub.map g (cert_thin certR)) ?_)
  intro d f r member
  obtain ⟨y, -, rfl⟩ := (CurrentGenerated.mem_map_iff _ _ _ _).mp member
  exact cert_thin (cert d y)

/-- A certified kernel factors through the safe chart. -/
def pull {g : Y ⟶ FutureEvidence.diagram A} (cert : KernelCert π g) :
    Y ⟶ totalFunctor (chart π) where
  app c := ↾fun y => ⟨g.app c y, ⟨⟨sound (cert c y)⟩⟩⟩
  naturality c d f := by
    apply ConcreteCategory.hom_ext
    intro y
    apply Sigma.ext
    · exact g.naturality_apply f y
    · apply heq_of_cast_eq (congrArg (fun R => (chart π).obj ⟨d, R⟩) (g.naturality_apply f y))
      exact (chart_subsingleton π _).elim _ _

/-- The factorization of a certified kernel composes with the base change to the kernel. -/
theorem pull_chartMap {g : Y ⟶ FutureEvidence.diagram A} (cert : KernelCert π g) :
    pull cert ≫ chartMap π = kernelPoint g := rfl

/-- Along a certified kernel, discard of the extension of every body is the ordinary bind of
its erased kernel. -/
theorem pulled_erasing_law {g : Y ⟶ FutureEvidence.diagram A} (cert : KernelCert π g)
    (b : Body (ReturnDisplay.positiveMotive π)) :
    Section.precompose.{u} (CategoryOfElements.map (kernelPoint g))
        (extend (ReturnDisplay.positiveFamily π) b ≫ (ErasingEquation.discard π).f) =
      Section.precompose.{u} (CategoryOfElements.map (kernelPoint g))
        (OrdinaryAgreement.ordinary unitMotive (kernel π b)) :=
  erasing_along_kernel π g (fun c y => sound (cert c y)) b

end Kernel

/-! ## Safe profiles outside the grammar -/

open RestrictedEvidence.Examples (World step merging growing)

/-- In the world `0 ⟶ 1` the arrow is an epimorphism. -/
instance epi_step : Epi step := ⟨fun _ _ _ => Subsingleton.elim _ _⟩

/-- P3 is the delayed singleton of `true` born along the arrow. -/
theorem p3_eq_delayed : p3 = FutureEvidence.delayed step true := by
  apply Behavior.ext_mem
  intro e f b
  rw [mem_delayed]
  change b ∈ (late true).app f ↔ _
  simp only [late]
  split_ifs with le
  · rw [Finset.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨homOfLE le, Subsingleton.elim _ _, rfl⟩
    · rintro ⟨k, -, rfl⟩
      rw [Subsingleton.elim k (homOfLE le)]
  · constructor
    · intro member
      exact absurd member (Finset.notMem_empty b)
    · rintro ⟨k, -, -⟩
      exact absurd (leOfHom k) le

/-- P1 has a certificate for every display: it is a return. -/
def p1Cert {X' : World ⥤ Type} (π' : X' ⟶ injection) : SafeCert π' p1 :=
  .pure (A := injection) (c := 0) ()

/-- P3 has a certificate for every display: it is a delayed singleton. -/
def p3Cert {X' : World ⥤ Type} (π' : X' ⟶ injection) : SafeCert π' p3 :=
  by
    rw [p3_eq_delayed]
    exact SafeCert.delayed (A := injection) (π := π') step (true : injection.obj 1)

/-- P2 has no certificate for any display. -/
theorem p2_uncertified {X' : World ⥤ Type} (π' : X' ⟶ injection) : IsEmpty (SafeCert π' p2) :=
  ⟨fun cert => p2_not_thin (cert_thin cert)⟩

/-- The empty display of the injection diagram. -/
def emptyDisplay : (Functor.const World).obj PEmpty ⟶ injection where
  app _ := ↾fun e => e.elim
  naturality _ _ _ := by
    ext e
    exact e.elim

/-- P2 is safe for the empty display and has no certificate. -/
theorem p2_safe_without_cert : Safe emptyDisplay p2 ∧ IsEmpty (SafeCert emptyDisplay p2) :=
  ⟨fun _ _ x => x.elim, ⟨fun cert => p2_not_thin (cert_thin cert)⟩⟩

/-- The display of the late value of `merging`: nothing at world `0`, the single value at
world `1`. -/
def lateDisplay : growing ⟶ merging :=
  ComposableArrows.homMk₁ (↾fun e => e.elim) (↾fun _ => ()) (by
    ext e
    exact e.elim)

/-- The merge profile is safe for the late display. -/
theorem merge_safe_late : Safe lateDisplay merge := by
  intro d f x member
  match d, f, x with
  | ⟨0, _⟩, _, x => exact (x : Empty).elim
  | ⟨1, _⟩, f, x =>
    have arrow : f = step := Subsingleton.elim _ _
    subst arrow
    exact merge_step

/-- The merge profile is safe for the late display and has no certificate. -/
theorem merge_safe_without_cert :
    Safe lateDisplay merge ∧ IsEmpty (SafeCert lateDisplay merge) :=
  ⟨merge_safe_late, ⟨fun cert => merge_not_thin (cert_thin cert)⟩⟩

end MinervaOrder.FutureEvidence.SafeCertificate

/-- info: 'MinervaOrder.FutureEvidence.SafeCertificate.safe_of_thin_any' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeCertificate.safe_of_thin_any

/-- info: 'MinervaOrder.FutureEvidence.SafeCertificate.thin_of_included' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeCertificate.thin_of_included

/-- info: 'MinervaOrder.FutureEvidence.SafeCertificate.SafeCert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeCertificate.SafeCert

/-- info: 'MinervaOrder.FutureEvidence.SafeCertificate.cert_thin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeCertificate.cert_thin

/-- info: 'MinervaOrder.FutureEvidence.SafeCertificate.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeCertificate.sound

/-- info: 'MinervaOrder.FutureEvidence.SafeCertificate.nonempty_cert_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeCertificate.nonempty_cert_iff

/-- info: 'MinervaOrder.FutureEvidence.SafeCertificate.complete_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeCertificate.complete_id

/-- info: 'MinervaOrder.FutureEvidence.SafeCertificate.nonempty_cert_iff_safe_id' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeCertificate.nonempty_cert_iff_safe_id

/-- info: 'MinervaOrder.FutureEvidence.SafeCertificate.transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeCertificate.transfer

/-- info: 'MinervaOrder.FutureEvidence.SafeCertificate.ofPartialCert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeCertificate.ofPartialCert

/-- info: 'MinervaOrder.FutureEvidence.SafeCertificate.unionCompatible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeCertificate.unionCompatible

/-- info: 'MinervaOrder.FutureEvidence.SafeCertificate.mapCert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeCertificate.mapCert

/-- info: 'MinervaOrder.FutureEvidence.SafeCertificate.certThin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeCertificate.certThin

/-- info: 'MinervaOrder.FutureEvidence.SafeCertificate.restrictCert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeCertificate.restrictCert

/-- info: 'MinervaOrder.FutureEvidence.SafeCertificate.ChartCert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeCertificate.ChartCert

/-- info: 'MinervaOrder.FutureEvidence.SafeCertificate.certChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeCertificate.certChart

/-- info: 'MinervaOrder.FutureEvidence.SafeCertificate.discard_positive_of_cert' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeCertificate.discard_positive_of_cert

/-- info: 'MinervaOrder.FutureEvidence.SafeCertificate.valueErasure_positive_of_cert' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeCertificate.valueErasure_positive_of_cert

/-- info: 'MinervaOrder.FutureEvidence.SafeCertificate.safeChartCert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeCertificate.safeChartCert

/-- info: 'MinervaOrder.FutureEvidence.SafeCertificate.ChartCert.pullback' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeCertificate.ChartCert.pullback

/-- info: 'MinervaOrder.FutureEvidence.SafeCertificate.nonempty_chartCert_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeCertificate.nonempty_chartCert_iff

/-- info: 'MinervaOrder.FutureEvidence.SafeCertificate.thinToSafe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeCertificate.thinToSafe

/-- info: 'MinervaOrder.FutureEvidence.SafeCertificate.discard_positive_on_thin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeCertificate.discard_positive_on_thin

/-- info: 'MinervaOrder.FutureEvidence.SafeCertificate.KernelCert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeCertificate.KernelCert

/-- info: 'MinervaOrder.FutureEvidence.SafeCertificate.kernelCert_of_thin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeCertificate.kernelCert_of_thin

/-- info: 'MinervaOrder.FutureEvidence.SafeCertificate.bindCert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeCertificate.bindCert

/-- info: 'MinervaOrder.FutureEvidence.SafeCertificate.pull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeCertificate.pull

/-- info: 'MinervaOrder.FutureEvidence.SafeCertificate.pull_chartMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeCertificate.pull_chartMap

/-- info: 'MinervaOrder.FutureEvidence.SafeCertificate.pulled_erasing_law' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeCertificate.pulled_erasing_law

/-- info: 'MinervaOrder.FutureEvidence.SafeCertificate.epi_step' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeCertificate.epi_step

/-- info: 'MinervaOrder.FutureEvidence.SafeCertificate.p3_eq_delayed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeCertificate.p3_eq_delayed

/-- info: 'MinervaOrder.FutureEvidence.SafeCertificate.p1Cert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeCertificate.p1Cert

/-- info: 'MinervaOrder.FutureEvidence.SafeCertificate.p3Cert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeCertificate.p3Cert

/-- info: 'MinervaOrder.FutureEvidence.SafeCertificate.p2_uncertified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeCertificate.p2_uncertified

/-- info: 'MinervaOrder.FutureEvidence.SafeCertificate.emptyDisplay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeCertificate.emptyDisplay

/-- info: 'MinervaOrder.FutureEvidence.SafeCertificate.p2_safe_without_cert' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeCertificate.p2_safe_without_cert

/-- info: 'MinervaOrder.FutureEvidence.SafeCertificate.lateDisplay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeCertificate.lateDisplay

/-- info: 'MinervaOrder.FutureEvidence.SafeCertificate.merge_safe_late' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeCertificate.merge_safe_late

/-- info: 'MinervaOrder.FutureEvidence.SafeCertificate.merge_safe_without_cert' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeCertificate.merge_safe_without_cert
