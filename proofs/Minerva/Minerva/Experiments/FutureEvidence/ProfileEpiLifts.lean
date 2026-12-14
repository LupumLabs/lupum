import Minerva.Experiments.FutureEvidence.ProfileAdmissible

/-!
An epi has at most one factorization through each future arrow. The resulting
principal is thin without finite outgoing futures. Its canonical thin action
is a section; leastness additionally uses the prescribed joins and cuts.
-/

namespace Minerva.Experiments.FutureEvidence.ProfileEpiLifts

open CategoryTheory
open MinervaOrder.FutureEvidence
open ProfileExtension ProfileAdmissible

universe u

variable {C : Type u} [Category.{u} C] {X : C ⥤ Type u}
variable {c d e : C}

theorem trace_subsingleton (f : c ⟶ d) [Epi f] (a : X.obj d) (h : c ⟶ e) :
    (trace f a h).Subsingleton := by
  rintro x ⟨g, hg, rfl⟩ y ⟨k, hk, rfl⟩
  have same : g = k := (cancel_epi f).mp (hg.trans hk.symm)
  rw [same]

theorem admissible_of_epi (f : c ⟶ d) [Epi f] (a : X.obj d) : Admissible f a := by
  intro e h
  exact (trace_subsingleton f a h).finite

theorem principal_sub_of_epi (f : c ⟶ d) [Epi f] (a : X.obj d) :
    (principal f a (admissible_of_epi f a)).Sub := by
  intro e h
  apply Finset.card_le_one.mpr
  intro x hx y hy
  exact trace_subsingleton f a h ((mem_principal _ _ _ _ _).mp hx)
    ((mem_principal _ _ _ _ _).mp hy)

/-- Evaluate the existing admissible principal with the entire given thin action. -/
noncomputable def delta (τ : ThinAlgebra C) (f : c ⟶ d) [Epi f]
    (a : τ.A.obj d) : τ.A.obj c :=
  τ.a.app c ⟨principal f a (admissible_of_epi f a), principal_sub_of_epi f a⟩

theorem map_delta (τ : ThinAlgebra C) (f : c ⟶ d) [Epi f] (a : τ.A.obj d) :
    τ.A.map f (delta τ f a) = a :=
  thin_restrict_value τ _ f (principal_contains f a (admissible_of_epi f a))

theorem map_surjective (τ : ThinAlgebra C) (f : c ⟶ d) [Epi f] :
    Function.Surjective (τ.A.map f) :=
  fun a => ⟨delta τ f a, map_delta τ f a⟩

theorem delta_id (τ : ThinAlgebra C) (a : τ.A.obj c) : delta τ (𝟙 c) a = a := by
  simpa only [τ.A.map_id_apply] using map_delta τ (𝟙 c) a

theorem delta_adjunction (τ : ThinAlgebra C) (J : Joins τ.A)
    (compatible : CutCompatible τ J) (f : c ⟶ d) [Epi f]
    (a : τ.A.obj d) (x : τ.A.obj c) :
    J.le (delta τ f a) x ↔ J.le a (τ.A.map f x) :=
  (thin_le_iff τ J compatible
    ⟨principal f a (admissible_of_epi f a), principal_sub_of_epi f a⟩ x).trans
    (principal_upperBound_iff J f a (admissible_of_epi f a) x)

theorem delta_mono (τ : ThinAlgebra C) (J : Joins τ.A)
    (compatible : CutCompatible τ J) (f : c ⟶ d) [Epi f]
    {a b : τ.A.obj d} (below : J.le a b) : J.le (delta τ f a) (delta τ f b) := by
  apply (delta_adjunction τ J compatible f _ _).mpr
  simpa only [map_delta] using below

theorem delta_le_delta_iff (τ : ThinAlgebra C) (J : Joins τ.A)
    (compatible : CutCompatible τ J) (f : c ⟶ d) [Epi f]
    (a b : τ.A.obj d) : J.le (delta τ f a) (delta τ f b) ↔ J.le a b := by
  rw [delta_adjunction τ J compatible, map_delta]

theorem delta_injective (τ : ThinAlgebra C) (f : c ⟶ d) [Epi f] :
    Function.Injective (delta τ f) :=
  Function.LeftInverse.injective (map_delta τ f)

noncomputable def deltaOrderEmbedding (τ : ThinAlgebra C) (J : Joins τ.A)
    (compatible : CutCompatible τ J) (f : c ⟶ d) [Epi f] :
    letI := J.order d
    letI := J.order c
    τ.A.obj d ↪o τ.A.obj c := by
  letI := J.order d
  letI := J.order c
  exact ⟨⟨delta τ f, delta_injective τ f⟩,
    fun {a b} => delta_le_delta_iff τ J compatible f a b⟩

theorem delta_bottom (τ : ThinAlgebra C) (J : Joins τ.A)
    (compatible : CutCompatible τ J) (f : c ⟶ d) [Epi f] :
    delta τ f (J.bottom d) = J.bottom c := by
  apply J.antisymm
  · exact (delta_adjunction τ J compatible f _ _).mpr (J.bottom_le _ _)
  · exact J.bottom_le _ _

theorem delta_sup (τ : ThinAlgebra C) (J : Joins τ.A)
    (compatible : CutCompatible τ J) (f : c ⟶ d) [Epi f] (a b : τ.A.obj d) :
    delta τ f (J.sup a b) = J.sup (delta τ f a) (delta τ f b) := by
  apply J.antisymm
  · apply (delta_adjunction τ J compatible f _ _).mpr
    rw [J.map_sup, map_delta, map_delta]
    exact J.refl _
  · apply (J.sup_le_iff _ _ _).mpr
    exact ⟨delta_mono τ J compatible f ((J.order d).le_sup_left a b),
      delta_mono τ J compatible f ((J.order d).le_sup_right a b)⟩

theorem delta_comp (τ : ThinAlgebra C) (J : Joins τ.A)
    (compatible : CutCompatible τ J) (f : c ⟶ d) (g : d ⟶ e) [Epi f] [Epi g]
    (a : τ.A.obj e) : delta τ (f ≫ g) a = delta τ f (delta τ g a) := by
  apply J.antisymm
  · apply (delta_adjunction τ J compatible (f ≫ g) _ _).mpr
    rw [τ.A.map_comp_apply, map_delta, map_delta]
    exact J.refl _
  · apply (delta_adjunction τ J compatible f _ _).mpr
    apply (delta_adjunction τ J compatible g _ _).mpr
    rw [← τ.A.map_comp_apply, map_delta]
    exact J.refl _

end Minerva.Experiments.FutureEvidence.ProfileEpiLifts

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileEpiLifts.trace_subsingleton' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileEpiLifts.trace_subsingleton

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileEpiLifts.admissible_of_epi' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileEpiLifts.admissible_of_epi

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileEpiLifts.principal_sub_of_epi' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileEpiLifts.principal_sub_of_epi

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileEpiLifts.delta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileEpiLifts.delta

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileEpiLifts.map_delta' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileEpiLifts.map_delta

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileEpiLifts.map_surjective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileEpiLifts.map_surjective

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileEpiLifts.delta_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileEpiLifts.delta_id

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileEpiLifts.delta_adjunction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileEpiLifts.delta_adjunction

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileEpiLifts.delta_mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileEpiLifts.delta_mono

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileEpiLifts.delta_le_delta_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileEpiLifts.delta_le_delta_iff

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileEpiLifts.delta_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileEpiLifts.delta_injective

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileEpiLifts.deltaOrderEmbedding' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileEpiLifts.deltaOrderEmbedding

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileEpiLifts.delta_bottom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileEpiLifts.delta_bottom

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileEpiLifts.delta_sup' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileEpiLifts.delta_sup

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileEpiLifts.delta_comp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileEpiLifts.delta_comp
