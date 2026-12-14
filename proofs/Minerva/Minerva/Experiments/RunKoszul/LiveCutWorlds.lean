import Minerva.Experiments.RunKoszul.LiveHiding
import Minerva.Experiments.FutureEvidence.FutureEvidenceCoveredCore
import Minerva.Experiments.FutureEvidence.FutureEvidenceCoveredProfiles
import MinervaOrder.FutureEvidenceHullCertificate
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.Data.Finset.Powerset

/-!
# Forward worlds of live cuts

A world is an actual named cut. Inclusion gives its forward arrows, witnessed
by append paths. Erasure maps a hidden append to an identity. Move safety is
equivalent to coverage of future arrows for this choice of worlds. Safety also
gives a common lift over an abstract target, proving exactness of profile hulls.
-/

namespace Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.CutWorlds

open CategoryTheory MinervaOrder.FutureEvidence
open MinervaOrder.FutureEvidence.WorldLift
open Minerva.Experiments.FutureEvidence

universe u v

variable {State : Type u} {Event : Type v} [DecidableEq Event]
variable {A : Automaton State Event} {source : State}

/-- The forward worlds of a run class, ordered by inclusion of occurrence names. -/
abbrev Worlds (run : RunClass A source) := {X : Finset Event // IsCut run X}

theorem worlds_finite (run : RunClass A source) : Finite (Worlds run) :=
  Finite.of_injective
    (fun X : Worlds run =>
      (⟨X.val, Finset.mem_powerset.mpr (cut_subset X.property)⟩ : (occurrences run).powerset))
    (fun _ _ same => Subtype.ext (congrArg (fun X : (occurrences run).powerset => X.val) same))

variable [declarationDecidable : ∀ state a b, Decidable (A.declared state a b)]

include declarationDecidable in
/-- The cut order is the reachability relation of the witnessed forward appends. -/
theorem forward_iff_append_path (inverse : InverseCube A source)
    {run : RunClass A source} (distinct : Distinct run) (X Y : Worlds run) :
    Nonempty (X ⟶ Y) ↔
      Relation.ReflTransGen (fun S T => ∃ event, Append run event S T) X.val Y.val := by
  constructor
  · rintro ⟨arrow⟩
    exact append_path_of_subset inverse distinct X.property Y.property arrow.le
  · intro path
    have path_subset {S T : Finset Event}
        (moves : Relation.ReflTransGen (fun L R => ∃ event, Append run event L R) S T) :
        S ⊆ T := by
      induction moves with
      | refl => exact Finset.Subset.refl _
      | tail _ edge ih =>
        obtain ⟨event, step⟩ := edge
        exact ih.trans (step.added ▸ Finset.subset_insert event _)
    exact ⟨homOfLE (path_subset path)⟩

/-- Cardinality of the named cut is a clock for its forward arrows. -/
def rankClock (run : RunClass A source) : Worlds run ⥤ Nat :=
  Monotone.functor (f := fun X : Worlds run => X.val.card)
    (fun _ _ included => Finset.card_le_card included)

private theorem future_eq_of_target_eq {P : Type v} [Preorder P] {root left right : P}
    (same : left = right) (first : root ⟶ left) (second : root ⟶ right) :
    (⟨left, first⟩ : Σ target : P, root ⟶ target) = ⟨right, second⟩ := by
  subst right
  exact congrArg (Sigma.mk left) (Subsingleton.elim first second)

variable (inverse : InverseCube A source) {total residual : RunClass A source}
variable {hidden : Event} (distinct : Distinct total) (ending : Snoc residual hidden total)

include declarationDecidable inverse distinct ending

/-- Erase the hidden name while retaining actuality of the resulting cut. -/
def erasure : Worlds total ⥤ Worlds residual :=
  Monotone.functor
    (f := fun X : Worlds total => ⟨X.val.erase hidden, erase_cut inverse distinct ending X.property⟩)
    (fun _ _ included => Finset.erase_subset_erase hidden included)

@[simp] theorem erasure_obj_val (X : Worlds total) :
    ((erasure inverse distinct ending).obj X).val = X.val.erase hidden := rfl

/-- The endpoints of a hidden append have the same residual cut. -/
theorem erasure_hidden_append {X Y : Worlds total}
    (step : Append total hidden X.val Y.val) :
    (erasure inverse distinct ending).obj X = (erasure inverse distinct ending).obj Y :=
  Subtype.ext (Append.erase_silent step).symm

private theorem raises (upward : UpwardClosed total residual hidden)
    {X : Worlds total} {Y : Worlds residual} (present : hidden ∈ X.val)
    (above : (erasure inverse distinct ending).obj X ≤ Y) :
    IsCut total (insert hidden Y.val) := by
  apply upward ((erasure inverse distinct ending).obj X).property Y.property above
  change IsCut total (insert hidden (X.val.erase hidden))
  rw [Finset.insert_erase present]
  exact X.property

/-- Lift an abstract target above both concrete cuts. Keep the hidden name if
either starting cut already has it. -/
def commonTarget (upward : UpwardClosed total residual hidden)
    {X Z : Worlds total} {Y : Worlds residual}
    (left : (erasure inverse distinct ending).obj X ≤ Y)
    (right : (erasure inverse distinct ending).obj Z ≤ Y) : Worlds total :=
  if present : hidden ∈ X.val ∨ hidden ∈ Z.val then
    ⟨insert hidden Y.val,
      present.elim (fun h => raises inverse distinct ending upward h left)
        (fun h => raises inverse distinct ending upward h right)⟩
  else
    ⟨Y.val, ((residual_cut_iff inverse distinct ending).mp Y.property).1⟩

theorem common_target_spec (upward : UpwardClosed total residual hidden)
    {X Z : Worlds total} {Y : Worlds residual}
    (left : (erasure inverse distinct ending).obj X ≤ Y)
    (right : (erasure inverse distinct ending).obj Z ≤ Y) :
    X ≤ commonTarget inverse distinct ending upward left right ∧
    Z ≤ commonTarget inverse distinct ending upward left right ∧
    (erasure inverse distinct ending).obj (commonTarget inverse distinct ending upward left right) =
      Y := by
  have absent := ((residual_cut_iff inverse distinct ending).mp Y.property).2
  by_cases present : hidden ∈ X.val ∨ hidden ∈ Z.val
  · refine ⟨?_, ?_, Subtype.ext ?_⟩
    · change X.val ⊆ (commonTarget inverse distinct ending upward left right).val
      simpa only [commonTarget, dif_pos present] using Finset.subset_insert_iff.mpr left
    · change Z.val ⊆ (commonTarget inverse distinct ending upward left right).val
      simpa only [commonTarget, dif_pos present] using Finset.subset_insert_iff.mpr right
    · simpa only [erasure_obj_val, commonTarget, dif_pos present] using Finset.erase_insert absent
  · have absentX : hidden ∉ X.val := fun h => present (.inl h)
    have absentZ : hidden ∉ Z.val := fun h => present (.inr h)
    refine ⟨?_, ?_, Subtype.ext ?_⟩
    · change X.val ⊆ (commonTarget inverse distinct ending upward left right).val
      simp only [commonTarget, dif_neg present]
      simpa only [Finset.erase_eq_of_notMem absentX] using (show X.val.erase hidden ⊆ Y.val from left)
    · change Z.val ⊆ (commonTarget inverse distinct ending upward left right).val
      simp only [commonTarget, dif_neg present]
      simpa only [Finset.erase_eq_of_notMem absentZ] using (show Z.val.erase hidden ⊆ Y.val from right)
    · simpa only [erasure_obj_val, commonTarget, dif_neg present] using Finset.erase_eq_of_notMem absent

/-- Erasure covers the futures of every concrete cut exactly on safe histories. -/
theorem covered_iff_safe :
    CoveredProfiles.CoveredFutureMap (erasure inverse distinct ending) ↔
      Safe total residual hidden := by
  constructor
  · intro covered
    apply (safe_iff_upwardClosed inverse distinct ending).mpr
    intro X Y sourceCut targetCut included present
    let liftedSource : Worlds total := ⟨insert hidden X, present⟩
    let target : Worlds residual := ⟨Y, targetCut⟩
    have absent := ((residual_cut_iff inverse distinct ending).mp sourceCut).2
    have arrow : (erasure inverse distinct ending).obj liftedSource ⟶ target := homOfLE
      (by
        change (insert hidden X).erase hidden ⊆ Y
        rwa [Finset.erase_insert absent])
    obtain ⟨⟨lift, liftArrow⟩, projected⟩ := covered liftedSource ⟨target, arrow⟩
    have projection : lift.val.erase hidden = Y :=
      congrArg (fun p => p.1.val) projected
    have retained : hidden ∈ lift.val := liftArrow.le (Finset.mem_insert_self _ _)
    rw [← projection, Finset.insert_erase retained]
    exact lift.property
  · intro safe X
    let upward := (safe_iff_upwardClosed inverse distinct ending).mp safe
    rintro ⟨Y, arrow⟩
    let lifted := commonTarget inverse distinct ending upward arrow.le arrow.le
    obtain ⟨above, _, projected⟩ := common_target_spec inverse distinct ending upward arrow.le arrow.le
    refine ⟨⟨lifted, homOfLE above⟩, ?_⟩
    exact future_eq_of_target_eq projected _ _

/-- A right-hand factorization can move to a common concrete future over the
requested residual target. -/
theorem interpolation_of_safe (safe : Safe total residual hidden) :
    Interpolation (erasure inverse distinct ending) := by
  let upward := (safe_iff_upwardClosed inverse distinct ending).mp safe
  intro d e a c f p
  let lifted := commonTarget inverse distinct ending upward f.le p.right.le
  obtain ⟨fromE, fromP, projected⟩ := common_target_spec inverse distinct ending upward f.le p.right.le
  let q : Factorization (erasure inverse distinct ending) f :=
    ⟨lifted, homOfLE fromE, eqToHom projected, Subsingleton.elim _ _⟩
  exact ⟨q, homOfLE fromP, Subsingleton.elim _ _, Subsingleton.elim _ _⟩

theorem exact_of_safe (safe : Safe total residual hidden) :
    Exact (erasure inverse distinct ending) := by
  letI := worlds_finite total
  exact exact_of_certificates _ (finiteCover_of_finite _)
    (interpolation_of_safe inverse distinct ending safe)

/-- Restriction along safe erasure reconstructs precisely the profiles with
equal entries on futures over the same residual arrow. -/
theorem profile_descends_iff (safe : Safe total residual hidden) {B : Worlds residual ⥤ Type v}
    {X : Worlds total} (R : Behavior ((erasure inverse distinct ending) ⋙ B) X) :
    CoveredProfiles.FibreConstant (erasure inverse distinct ending) R ↔
      ∃ Q : Behavior B ((erasure inverse distinct ending).obj X),
        Q.precompose (erasure inverse distinct ending) = R :=
  CoveredProfiles.fibreConstant_iff_descends _
    ((covered_iff_safe inverse distinct ending).mpr safe) R

theorem core_mem_restrict_iff (safe : Safe total residual hidden)
    (B : Algebra (Worlds residual)) (H : Worlds residual ⥤ Type v)
    (X : Worlds total) (value : B.A.obj ((erasure inverse distinct ending).obj X)) :
    (core (restrictObj (erasure inverse distinct ending) (exact_of_safe inverse distinct ending safe) B)
      ((erasure inverse distinct ending) ⋙ H)).mem X value ↔
    (core B H).mem ((erasure inverse distinct ending).obj X) value :=
  CoveredCore.core_mem_restrict_iff_of_covered _
    ((covered_iff_safe inverse distinct ending).mpr safe)
    (exact_of_safe inverse distinct ending safe) B H (d := X) value

/-- A profile can first gain evidence at the hidden append, even though that
append projects to the identity of the residual cut. -/
theorem not_profileBijective : ¬ ProfileBijective (erasure inverse distinct ending) := by
  intro bijective
  let X : Worlds total :=
    ⟨occurrences residual, (Prefix.refl residual |>.of_snoc ending).isCut distinct⟩
  let Y : Worlds total := ⟨occurrences total, (Prefix.refl total).isCut distinct⟩
  have added : Y.val = insert hidden X.val := snoc_occurrences ending
  have step : Append total hidden X.val Y.val :=
    ⟨X.property, Y.property, snoc_fresh distinct ending, added⟩
  let forward : X ⟶ Y := homOfLE (by
    change X.val ⊆ Y.val
    rw [added]
    exact Finset.subset_insert _ _)
  have projects := erasure_hidden_append inverse distinct ending step
  have mapped :
      futureMap (erasure inverse distinct ending) X ⟨X, 𝟙 X⟩ =
        futureMap (erasure inverse distinct ending) X ⟨Y, forward⟩ :=
    future_eq_of_target_eq projects _ _
  let B : Worlds residual ⥤ Type v := (Functor.const _).obj PUnit
  let delayed : Behavior ((erasure inverse distinct ending) ⋙ B) X :=
    { app := fun {Z} _ => if hidden ∈ Z.val then {PUnit.unit} else ∅
      transport := by
        intro Z W f g value member
        by_cases present : hidden ∈ Z.val
        · have stillPresent : hidden ∈ W.val := g.le present
          rw [if_pos stillPresent]
          exact Finset.mem_singleton.mpr (Subsingleton.elim (α := PUnit.{v + 1}) _ _)
        · rw [if_neg present] at member
          exact (Finset.notMem_empty value member).elim }
  obtain ⟨R, restriction⟩ := (bijective B X).surjective delayed
  change R.precompose (erasure inverse distinct ending) = delayed at restriction
  have agrees := CoveredProfiles.precompose_fibreConstant (erasure inverse distinct ending) R
  rw [restriction] at agrees
  have same := congrArg
    (fun p : Σ Z : Worlds residual, Finset (B.obj Z) => (show Finset PUnit.{v + 1} from p.2))
    (agrees ⟨X, 𝟙 X⟩ ⟨Y, forward⟩ mapped)
  change delayed.app (𝟙 X) = delayed.app forward at same
  have present : hidden ∈ Y.val := by
    rw [added]
    exact Finset.mem_insert_self _ _
  have absent : hidden ∉ X.val := step.fresh
  simp only [delayed, if_neg absent, if_pos present] at same
  exact Finset.singleton_ne_empty _ same.symm

theorem not_uniqueFutureLift : ¬ UniqueFutureLift (erasure inverse distinct ending) :=
  fun lifts => not_profileBijective inverse distinct ending (profileBijective_of_uniqueFutureLift _ lifts)

end Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.CutWorlds

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.CutWorlds.Worlds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.CutWorlds.Worlds

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.CutWorlds.worlds_finite' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.CutWorlds.worlds_finite

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.CutWorlds.forward_iff_append_path' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.CutWorlds.forward_iff_append_path

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.CutWorlds.rankClock' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.CutWorlds.rankClock

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.CutWorlds.erasure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.CutWorlds.erasure

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.CutWorlds.erasure_obj_val' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.CutWorlds.erasure_obj_val

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.CutWorlds.erasure_hidden_append' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.CutWorlds.erasure_hidden_append

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.CutWorlds.commonTarget' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.CutWorlds.commonTarget

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.CutWorlds.common_target_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.CutWorlds.common_target_spec

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.CutWorlds.covered_iff_safe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.CutWorlds.covered_iff_safe

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.CutWorlds.interpolation_of_safe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.CutWorlds.interpolation_of_safe

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.CutWorlds.exact_of_safe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.CutWorlds.exact_of_safe

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.CutWorlds.profile_descends_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.CutWorlds.profile_descends_iff

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.CutWorlds.core_mem_restrict_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.CutWorlds.core_mem_restrict_iff

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.CutWorlds.not_profileBijective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.CutWorlds.not_profileBijective

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.CutWorlds.not_uniqueFutureLift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.CutWorlds.not_uniqueFutureLift
