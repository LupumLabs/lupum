import Minerva.Experiments.FutureEvidence.ProfileClassifier
import MinervaOrder.FutureEvidenceProducts
import MinervaOrder.FutureEvidenceTransparentCore
import Mathlib.Data.Fintype.Powerset
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Ordered release and cleanup truth

Cleanup truth is contained in release truth at every future arrow. The
constraint is closed under restriction and the whole profile action. Both
observations are full algebra maps, with derived current prime laws.
-/

namespace Minerva.Experiments.FutureEvidence.ProfileOrderedTruth

open CategoryTheory CategoryTheory.Limits
open MinervaOrder.FutureEvidence

universe u

variable {C : Type u} [Category.{u} C]

private noncomputable def ambient (C : Type u) [Category.{u} C] : Algebra C :=
  Algebra.product (fun _ : ULift.{u} Bool => ProfileClassifier.algebra C)

private noncomputable def coordinate (cleanup : Bool) : ambient C ⟶ ProfileClassifier.algebra C :=
  Algebra.productProjection _ ⟨cleanup⟩

private def orderedSub (C : Type u) [Category.{u} C] : Algebra.Sub (ambient C) where
  mem _ q := (q ⟨true⟩).Le (q ⟨false⟩)
  map_mem := by
    intro c d f q member e g h
    exact member e (f ≫ g) h
  action_mem R members d f := by
    change (ProfileClassifier.action (R.map (coordinate true).f)).arrows f →
      (ProfileClassifier.action (R.map (coordinate false).f)).arrows f
    rintro ⟨S, member, current⟩
    obtain ⟨q, hq, rfl⟩ := (CurrentGenerated.mem_map_iff (coordinate true).f R f S).mp member
    refine ⟨q ⟨false⟩,
      (CurrentGenerated.mem_map_iff (coordinate false).f R f _).mpr ⟨q, hq, rfl⟩, ?_⟩
    exact members d f q hq d (𝟙 d) current

/-- The full subalgebra whose cleanup domain is included in its release domain. -/
noncomputable def algebra (C : Type u) [Category.{u} C] : Algebra C := (orderedSub C).algebra

noncomputable def release : algebra C ⟶ ProfileClassifier.algebra C :=
  (orderedSub C).incl ≫ coordinate false

noncomputable def cleanup : algebra C ⟶ ProfileClassifier.algebra C :=
  (orderedSub C).incl ≫ coordinate true

/-- Construct a pair only after proving the domain implication. -/
def pair {c : C} (S T : Cosieve c) (contained : T.Le S) : (algebra C).A.obj c :=
  ⟨fun i => if i.down then T else S, contained⟩

theorem release_pair {c : C} (S T : Cosieve c) (contained : T.Le S) :
    release.f.app c (pair S T contained) = S := rfl

theorem cleanup_pair {c : C} (S T : Cosieve c) (contained : T.Le S) :
    cleanup.f.app c (pair S T contained) = T := rfl

theorem cleanup_le_release {c : C} (q : (algebra C).A.obj c) :
    (cleanup.f.app c q).Le (release.f.app c q) := q.2

@[ext]
theorem ext {c : C} {q r : (algebra C).A.obj c}
    (released : release.f.app c q = release.f.app c r)
    (cleaned : cleanup.f.app c q = cleanup.f.app c r) : q = r := by
  apply Subtype.ext
  funext i
  rcases i with ⟨i⟩
  cases i
  · exact released
  · exact cleaned

theorem release_restrict {c d : C} (f : c ⟶ d) (q : (algebra C).A.obj c) :
    release.f.app d ((algebra C).A.map f q) = (release.f.app c q).restrict f :=
  release.f.naturality_apply f q

theorem cleanup_restrict {c d : C} (f : c ⟶ d) (q : (algebra C).A.obj c) :
    cleanup.f.app d ((algebra C).A.map f q) = (cleanup.f.app c q).restrict f :=
  cleanup.f.naturality_apply f q

private theorem classifier_bottom (c : C) :
    Algebra.bottom (ProfileClassifier.algebra C) c = Cosieve.bot c := by
  apply Cosieve.ext
  intro d f
  change (∃ S ∈ (Behavior.empty : Behavior (ProfileClassifier.cosieveDiagram C) c).app f,
    S.arrows (𝟙 d)) ↔ False
  simp [Behavior.empty]

theorem release_bottom (c : C) :
    release.f.app c (Algebra.bottom (algebra C) c) = Cosieve.bot c := by
  rw [Algebra.hom_bottom, classifier_bottom]

theorem cleanup_bottom (c : C) :
    cleanup.f.app c (Algebra.bottom (algebra C) c) = Cosieve.bot c := by
  rw [Algebra.hom_bottom, classifier_bottom]

private theorem current_of_fullMap {Q : Algebra C} (h : Q ⟶ ProfileClassifier.algebra C)
    {c : C} (R : Behavior Q.A c) :
    (h.f.app c (Q.a.app c R)).arrows (𝟙 c) ↔
      ∃ q ∈ R.app (𝟙 c), (h.f.app c q).arrows (𝟙 c) := by
  rw [Algebra.hom_action h]
  change (∃ S ∈ (R.map h.f).app (𝟙 c), S.arrows (𝟙 c)) ↔ _
  constructor
  · rintro ⟨S, member, current⟩
    obtain ⟨q, hq, rfl⟩ := (CurrentGenerated.mem_map_iff h.f R (𝟙 c) S).mp member
    exact ⟨q, hq, current⟩
  · rintro ⟨q, member, current⟩
    exact ⟨h.f.app c q, (CurrentGenerated.mem_map_iff h.f R (𝟙 c) _).mpr
      ⟨q, member, rfl⟩, current⟩

/-- Release observation satisfies the intrinsic current prime law on this algebra. -/
theorem release_prime {c : C} (R : Behavior (algebra C).A c) :
    (release.f.app c ((algebra C).a.app c R)).arrows (𝟙 c) ↔
      ∃ q ∈ R.app (𝟙 c), (release.f.app c q).arrows (𝟙 c) := current_of_fullMap release R

/-- Cleanup observation satisfies the same law, independently of freeness. -/
theorem cleanup_prime {c : C} (R : Behavior (algebra C).A c) :
    (cleanup.f.app c ((algebra C).a.app c R)).arrows (𝟙 c) ↔
      ∃ q ∈ R.app (𝟙 c), (cleanup.f.app c q).arrows (𝟙 c) := current_of_fullMap cleanup R

private theorem cosieve_eq_bot {c : C} (terminal : IsTerminal c) (S : Cosieve c)
    (absent : ¬ S.arrows (𝟙 c)) : S = Cosieve.bot c := by
  apply Cosieve.ext
  intro d f
  constructor
  · intro member
    have returned := S.closed (terminal.from d) member
    have same : f ≫ terminal.from d = 𝟙 c := terminal.hom_ext _ _
    exact (absent (same ▸ returned)).elim
  · exact False.elim

/-- The three possible truth pairs at a world with no nontrivial outgoing future. -/
def point (c : C) (i : Fin 3) : (algebra C).A.obj c :=
  if i.val = 0 then pair (Cosieve.bot c) (Cosieve.bot c) (fun _ _ h => h)
  else if i.val = 1 then pair (Cosieve.top c) (Cosieve.bot c) (fun _ _ h => h.elim)
  else pair (Cosieve.top c) (Cosieve.top c) (fun _ _ h => h)

private noncomputable def code {c : C} (q : (algebra C).A.obj c) : Fin 3 := by
  classical
  exact if (cleanup.f.app c q).arrows (𝟙 c) then 2
    else if (release.f.app c q).arrows (𝟙 c) then 1 else 0

/-- At a terminal world a nested pair of cosieves has exactly three possibilities. -/
noncomputable def terminalEquiv {c : C} (terminal : IsTerminal c) :
    (algebra C).A.obj c ≃ Fin 3 where
  toFun := code
  invFun := point c
  left_inv q := by
    classical
    by_cases hc : (cleanup.f.app c q).arrows (𝟙 c)
    · have hr := cleanup_le_release q c (𝟙 c) hc
      have hcode : code q = 2 := by simp [code, hc]
      rw [hcode]
      apply ext
      · change Cosieve.top c = release.f.app c q
        exact (Cosieve.eq_top_of_id _ hr).symm
      · change Cosieve.top c = cleanup.f.app c q
        exact (Cosieve.eq_top_of_id _ hc).symm
    · by_cases hr : (release.f.app c q).arrows (𝟙 c)
      · have hcode : code q = 1 := by simp [code, hc, hr]
        rw [hcode]
        apply ext
        · change Cosieve.top c = release.f.app c q
          exact (Cosieve.eq_top_of_id _ hr).symm
        · change Cosieve.bot c = cleanup.f.app c q
          exact (cosieve_eq_bot terminal _ hc).symm
      · have hcode : code q = 0 := by simp [code, hc, hr]
        rw [hcode]
        apply ext
        · change Cosieve.bot c = release.f.app c q
          exact (cosieve_eq_bot terminal _ hr).symm
        · change Cosieve.bot c = cleanup.f.app c q
          exact (cosieve_eq_bot terminal _ hc).symm
  right_inv i := by
    fin_cases i <;> simp [code, point, release_pair, cleanup_pair, Cosieve.top, Cosieve.bot]

theorem terminal_card {c : C} (terminal : IsTerminal c) :
    Nat.card ((algebra C).A.obj c) = 3 := by
  rw [Nat.card_congr (terminalEquiv terminal), Nat.card_fin]

section Top

variable {P : Type u} [PartialOrder P] [OrderTop P]

/-- At a greatest world of a poset, a complete profile is precisely its current finite set. -/
noncomputable def topProfileEquiv (B : P ⥤ Type u) :
    Behavior B (⊤ : P) ≃ Finset (B.obj ⊤) where
  toFun R := R.app (𝟙 ⊤)
  invFun := FreeTransport.generated
  left_inv R := by
    apply Behavior.ext
    intro d f
    have same : d = ⊤ := top_le_iff.mp (leOfHom f)
    subst d
    have arrow : f = 𝟙 ⊤ := Subsingleton.elim _ _
    subst f
    exact FreeTransport.generated_current _
  right_inv := FreeTransport.generated_current

private theorem pow_two_ne_three (n : Nat) : 2 ^ n ≠ 3 := by
  cases n with
  | zero => decide
  | succ n =>
    cases n with
    | zero => decide
    | succ n =>
      have lower : 4 ≤ 2 ^ (n + 1 + 1) := by
        calc
          4 = 2 ^ 2 := rfl
          _ ≤ 2 ^ (n + 1 + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      omega

/-- Nonfreeness uses the poset's greatest world, not a claim about arbitrary terminal objects. -/
theorem not_free_at_top :
    ¬ ∃ B : P ⥤ Type u, Nonempty (algebra P ≅ monad.free.obj B) := by
  classical
  rintro ⟨B, ⟨iso⟩⟩
  let fiber : (algebra P).A.obj ⊤ ≃ Behavior B ⊤ := {
    toFun := iso.hom.f.app ⊤
    invFun := iso.inv.f.app ⊤
    left_inv q := congrArg (fun h => h.f.app ⊤ q) iso.hom_inv_id
    right_inv R := congrArg (fun h => h.f.app ⊤ R) iso.inv_hom_id }
  let sets : Finset (B.obj ⊤) ≃ Fin 3 :=
    (topProfileEquiv B).symm.trans
      (fiber.symm.trans (terminalEquiv (LateWorld.ofOrderTop P).terminal))
  letI : Finite (Finset (B.obj ⊤)) := Finite.of_injective sets sets.injective
  letI : Finite (B.obj ⊤) :=
    Finite.of_injective (fun x => ({x} : Finset (B.obj ⊤))) Finset.singleton_injective
  letI : Fintype (B.obj ⊤) := Fintype.ofFinite _
  have card : 2 ^ Fintype.card (B.obj ⊤) = 3 := by
    simpa only [Fintype.card_finset, Fintype.card_fin] using Fintype.card_congr sets
  exact pow_two_ne_three _ card

end Top

end Minerva.Experiments.FutureEvidence.ProfileOrderedTruth

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileOrderedTruth.algebra' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileOrderedTruth.algebra

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileOrderedTruth.release' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileOrderedTruth.release

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileOrderedTruth.cleanup' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileOrderedTruth.cleanup

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileOrderedTruth.pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileOrderedTruth.pair

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileOrderedTruth.release_pair' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileOrderedTruth.release_pair

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileOrderedTruth.cleanup_pair' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileOrderedTruth.cleanup_pair

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileOrderedTruth.cleanup_le_release' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileOrderedTruth.cleanup_le_release

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileOrderedTruth.ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileOrderedTruth.ext

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileOrderedTruth.release_restrict' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileOrderedTruth.release_restrict

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileOrderedTruth.cleanup_restrict' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileOrderedTruth.cleanup_restrict

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileOrderedTruth.release_bottom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileOrderedTruth.release_bottom

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileOrderedTruth.cleanup_bottom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileOrderedTruth.cleanup_bottom

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileOrderedTruth.release_prime' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileOrderedTruth.release_prime

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileOrderedTruth.cleanup_prime' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileOrderedTruth.cleanup_prime

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileOrderedTruth.point' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileOrderedTruth.point

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileOrderedTruth.terminalEquiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileOrderedTruth.terminalEquiv

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileOrderedTruth.terminal_card' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileOrderedTruth.terminal_card

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileOrderedTruth.topProfileEquiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileOrderedTruth.topProfileEquiv

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileOrderedTruth.not_free_at_top' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileOrderedTruth.not_free_at_top
