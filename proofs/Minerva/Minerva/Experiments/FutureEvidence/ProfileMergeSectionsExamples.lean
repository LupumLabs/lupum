import Minerva.Experiments.FutureEvidence.ProfileMergeSections
import Minerva.Experiments.FutureEvidence.ProfileBirthSectionsExamples

/-!
# Three controls on overlap-basis admission

* `c2_refused`: on the diamond C2 of `ProfileBirthSectionsExamples`, the join basis has one
  member, the merge `Finset.univ` (`c2Basis_obj`). The seeds `false` and `true` differ there, so
  the pair and the family are refused.
* `nominated_merge_insufficient`: on the poset `∅ < {0}, {1} < {0, 1, 2}, {0, 1, 3}`, the two
  branches have two minimal common futures and no join. The seeds agree at the nominated merge
  `{0, 1, 2}` and differ at `{0, 1, 3}`. So one nominated merge is not a basis; the two minimal
  common futures are a basis (`mergeBasis`) and refuse the pair (`two_merges_refuse`).
* `equalizer_refused`: in the three-object category with two parallel epi births
  `root ⟶ mid` and one arrow `mid ⟶ top` that equalizes them, the one overlap is at `top`, and
  constant Boolean seeds `false` and `true` are refused there. Epi births do not prevent this.
-/

namespace Minerva.Experiments.FutureEvidence.ProfileMergeSectionsExamples

open CategoryTheory
open MinervaOrder.FutureEvidence
open ProfileBirthSections ProfileMergeSections ProfileBirthSectionsExamples

/-! ## C2 -/

/-- The join basis of the two C2 births. -/
def c2Basis (i j : Bool) : OverlapBasis (birth i) (birth j) := OverlapBasis.ofSup _ _

/-- The one member of the cross basis is the merge. -/
theorem c2Basis_obj : (c2Basis false true).obj PUnit.unit = Finset.univ := by decide

/-- C2 is refused at its one overlap, as a pair and as a family. -/
theorem c2_refused :
    ¬ BirthsAgree (B := bits) (birth false) (birth true) (seeds false) (seeds true) ∧
      ¬ BirthsCompatible (B := bits) birth seeds := by
  have pair : ¬ BirthsAgree (B := bits) (birth false) (birth true) (seeds false) (seeds true) :=
    fun agree => Bool.false_ne_true (((c2Basis false true).birthsAgree_iff _ _).mp agree
      PUnit.unit)
  refine ⟨pair, fun compatible => ?_⟩
  exact Bool.false_ne_true
    ((birthsCompatible_iff_of_overlapBasis birth c2Basis seeds).mp compatible false true
      PUnit.unit)

/-! ## Two minimal common futures -/

/-- A root, two branches and two incomparable merges. -/
def worlds : Finset (Finset (Fin 4)) := {∅, {0}, {1}, {0, 1, 2}, {0, 1, 3}}

/-- The worlds of the control, ordered by inclusion. -/
abbrev World := { s : Finset (Fin 4) // s ∈ worlds }

/-- The root `∅`. -/
def root : World := ⟨∅, by decide⟩

/-- The branch `{0}` (`false`) or `{1}` (`true`). -/
def side (b : Bool) : World := ⟨if b then {1} else {0}, by cases b <;> decide⟩

/-- The merge `{0, 1, 2}` (`false`) or `{0, 1, 3}` (`true`). -/
def top (b : Bool) : World := ⟨if b then {0, 1, 3} else {0, 1, 2}, by cases b <;> decide⟩

/-- The birth of a branch. -/
def sideBirth (b : Bool) : root ⟶ side b := homOfLE (by cases b <;> decide)

instance sideBirth_epi (b : Bool) : Epi (sideBirth b) := ⟨fun _ _ _ => Subsingleton.elim _ _⟩

/-- The arrow from a branch to a merge. -/
def toTop (m b : Bool) : side b ⟶ top m := homOfLE (by cases m <;> cases b <;> decide)

/-- Booleans that collapse to `false` in every world that holds `2`. -/
def collapse : World ⥤ Type where
  obj x := { b : Bool // 2 ∈ x.1 → b = false }
  map {_ y} _ := ↾fun b => ⟨if 2 ∈ y.1 then false else b.1, fun h => by rw [if_pos h]⟩
  map_id x := by
    ext b
    change (if 2 ∈ x.1 then false else b.1) = b.1
    by_cases h : 2 ∈ x.1
    · rw [if_pos h, b.2 h]
    · rw [if_neg h]
  map_comp {_ y z} _ g := by
    ext b
    change (if 2 ∈ z.1 then false else b.1) =
      (if 2 ∈ z.1 then false else (if 2 ∈ y.1 then false else b.1))
    by_cases hz : 2 ∈ z.1
    · rw [if_pos hz, if_pos hz]
    · have hy : 2 ∉ y.1 := fun hy => hz (leOfHom g hy)
      rw [if_neg hz, if_neg hz, if_neg hy]

/-- The seed `true` on `{0}` and `false` on `{1}`. -/
def sideSeed (b : Bool) : collapse.obj (side b) := ⟨!b, by cases b <;> decide⟩

/-- The value of a transport. -/
theorem collapse_map_val {x y : World} (f : x ⟶ y) (b : collapse.obj x) :
    (collapse.map f b).1 = if 2 ∈ y.1 then false else b.1 := rfl

/-- The seeds agree at the nominated merge `{0, 1, 2}` but not on every common future. -/
theorem nominated_merge_insufficient :
    collapse.map (toTop false false) (sideSeed false) =
        collapse.map (toTop false true) (sideSeed true) ∧
      ¬ BirthsAgree (B := collapse) (sideBirth false) (sideBirth true) (sideSeed false)
        (sideSeed true) := by
  refine ⟨Subtype.ext (by rw [collapse_map_val, collapse_map_val]; decide), fun agree => ?_⟩
  have atTop := congrArg Subtype.val
    (agree (top true) (toTop true false) (toTop true true) (Subsingleton.elim _ _))
  rw [collapse_map_val, collapse_map_val] at atTop
  exact absurd atTop (by decide)

/-- Every world above both branches is one of the two merges. -/
theorem worlds_above_sides (s : Finset (Fin 4)) (member : s ∈ worlds) (first : {0} ⊆ s)
    (second : {1} ⊆ s) : s = {0, 1, 2} ∨ s = {0, 1, 3} := by
  revert s
  decide

/-- The two minimal common futures of the branches are a basis. -/
def mergeBasis : OverlapBasis.{0, 0} (sideBirth false) (sideBirth true) where
  index := Bool
  obj := top
  left m := toTop m false
  right m := toTop m true
  comm _ := Subsingleton.elim _ _
  covers z l₁ l₂ _ := by
    obtain ⟨s, member⟩ := z
    rcases worlds_above_sides s member (leOfHom l₁) (leOfHom l₂) with rfl | rfl
    · exact ⟨false, homOfLE (show (top false).1 ⊆ ({0, 1, 2} : Finset (Fin 4)) by decide),
        Subsingleton.elim _ _, Subsingleton.elim _ _⟩
    · exact ⟨true, homOfLE (show (top true).1 ⊆ ({0, 1, 3} : Finset (Fin 4)) by decide),
        Subsingleton.elim _ _, Subsingleton.elim _ _⟩

/-- The two-member basis refuses the pair at `{0, 1, 3}`. -/
theorem two_merges_refuse :
    ¬ ∀ m, collapse.map (mergeBasis.left m) (sideSeed false) =
      collapse.map (mergeBasis.right m) (sideSeed true) := by
  intro basis
  have atTop := congrArg Subtype.val (basis true)
  change (collapse.map (toTop true false) (sideSeed false)).1 =
    (collapse.map (toTop true true) (sideSeed true)).1 at atTop
  rw [collapse_map_val, collapse_map_val] at atTop
  exact absurd atTop (by decide)

/-! ## The three-object equalizer -/

/-- A root, a middle world and a top world. -/
inductive Tri where
  | root
  | mid
  | top
  deriving DecidableEq

/-- Two parallel births into `mid`, one arrow `mid ⟶ top`, and the one arrow `root ⟶ top`. -/
inductive TriHom : Tri → Tri → Type where
  | id (x : Tri) : TriHom x x
  | birth (b : Bool) : TriHom .root .mid
  | close : TriHom .mid .top
  | through : TriHom .root .top

/-- Composition: both births followed by `close` give `through`. -/
def TriHom.comp : ∀ {x y z : Tri}, TriHom x y → TriHom y z → TriHom x z
  | _, _, _, .id _, g => g
  | _, _, _, .birth b, .id _ => .birth b
  | _, _, _, .birth _, .close => .through
  | _, _, _, .close, .id _ => .close
  | _, _, _, .through, .id _ => .through

instance triCategory : Category Tri where
  Hom := TriHom
  id := TriHom.id
  comp := TriHom.comp
  id_comp _ := rfl
  comp_id f := by cases f <;> rfl
  assoc f g h := by cases f <;> cases g <;> cases h <;> rfl

/-- A birth into `mid`. -/
def triBirth (b : Bool) : Tri.root ⟶ Tri.mid := TriHom.birth b

instance triBirth_epi (b : Bool) : Epi (triBirth b) :=
  ⟨fun g h _ => by cases g <;> cases h <;> rfl⟩

/-- The one overlap of the two births is at `top`. -/
def triBasis : OverlapBasis.{0, 0} (triBirth false) (triBirth true) where
  index := PUnit
  obj _ := Tri.top
  left _ := TriHom.close
  right _ := TriHom.close
  comm _ := rfl
  covers z l₁ l₂ same := by
    cases l₁ <;> cases l₂
    · exact absurd (TriHom.birth.inj same) Bool.false_ne_true
    · exact ⟨PUnit.unit, TriHom.id Tri.top, rfl, rfl⟩

/-- The equalized overlap refuses the constant Boolean seeds `false` and `true`. -/
theorem equalizer_refused :
    ¬ BirthsAgree (B := (Functor.const Tri).obj Bool) (triBirth false) (triBirth true)
      false true :=
  fun agree => Bool.false_ne_true ((triBasis.birthsAgree_iff _ _).mp agree PUnit.unit)

end Minerva.Experiments.FutureEvidence.ProfileMergeSectionsExamples

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileMergeSectionsExamples.c2Basis' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileMergeSectionsExamples.c2Basis

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileMergeSectionsExamples.c2Basis_obj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileMergeSectionsExamples.c2Basis_obj

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileMergeSectionsExamples.c2_refused' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileMergeSectionsExamples.c2_refused

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileMergeSectionsExamples.worlds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileMergeSectionsExamples.worlds

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileMergeSectionsExamples.World' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileMergeSectionsExamples.World

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileMergeSectionsExamples.root' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileMergeSectionsExamples.root

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileMergeSectionsExamples.side' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileMergeSectionsExamples.side

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileMergeSectionsExamples.top' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileMergeSectionsExamples.top

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileMergeSectionsExamples.sideBirth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileMergeSectionsExamples.sideBirth

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileMergeSectionsExamples.sideBirth_epi' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileMergeSectionsExamples.sideBirth_epi

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileMergeSectionsExamples.toTop' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileMergeSectionsExamples.toTop

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileMergeSectionsExamples.collapse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileMergeSectionsExamples.collapse

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileMergeSectionsExamples.sideSeed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileMergeSectionsExamples.sideSeed

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileMergeSectionsExamples.collapse_map_val' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileMergeSectionsExamples.collapse_map_val

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileMergeSectionsExamples.nominated_merge_insufficient' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileMergeSectionsExamples.nominated_merge_insufficient

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileMergeSectionsExamples.worlds_above_sides' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileMergeSectionsExamples.worlds_above_sides

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileMergeSectionsExamples.mergeBasis' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileMergeSectionsExamples.mergeBasis

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileMergeSectionsExamples.two_merges_refuse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileMergeSectionsExamples.two_merges_refuse

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileMergeSectionsExamples.Tri' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileMergeSectionsExamples.Tri

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileMergeSectionsExamples.TriHom' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileMergeSectionsExamples.TriHom

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileMergeSectionsExamples.TriHom.comp' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileMergeSectionsExamples.TriHom.comp

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileMergeSectionsExamples.triCategory' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileMergeSectionsExamples.triCategory

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileMergeSectionsExamples.triBirth' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileMergeSectionsExamples.triBirth

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileMergeSectionsExamples.triBirth_epi' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileMergeSectionsExamples.triBirth_epi

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileMergeSectionsExamples.triBasis' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileMergeSectionsExamples.triBasis

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileMergeSectionsExamples.equalizer_refused' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileMergeSectionsExamples.equalizer_refused
