import Minerva.Experiments.RunKoszul.LiveCutWorlds
import MinervaOrder.FutureEvidenceAssignment

/-!
# Dependent records of retained occurrence lengths

An admissible witness remembers its actual visible birth cut. Its assigned
length is that cut's cardinality, which remains fixed while the witness is
transported. The assignment tail yields a different record fibre for each
length. We compare extension entries by forgetting the proof that the witness
belongs to the input profile at the endpoint.
-/

namespace Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.Payload

open CategoryTheory MinervaOrder.FunctorToTypesSlice MinervaOrder.FutureEvidence
open Minerva.Experiments.FutureEvidence CutWorlds

universe u s

section SignedRecords

variable {C D : Type u} [Category.{u} C] [Category.{u} D]
  {A E V : C ⥤ Type u}

/-- A length readout that is stable as an individual witness moves forward. -/
abbrev Rank (A : C ⥤ Type u) := A ⟶ (Functor.const C).obj (ULift.{u} Nat)

abbrev RankedRecord (rank : Rank A) (V : C ⥤ Type u) (c : C) :=
  Σ a : A.obj c, Fin (rank.app c a).down → V.obj c

def assignment (rank : Rank A) {c : C} (R : Behavior A c) : Assignment R where
  app {d} _ a _ := (rank.app d a).down
  coherent _ g a _ := congrArg ULift.down (rank.naturality_apply g a)

private def point (rank : Rank A) {c : C} (R : Behavior A c) :
    (totalFunctor (Assignment.assign A)).Elements := ⟨c, ⟨R, assignment rank R⟩⟩

private def arrow (rank : Rank A) {c d : C} (R : Behavior A c) (f : c ⟶ d) :
    point rank R ⟶ point rank (R.restrict f) :=
  CategoryOfElements.homMk _ _ f rfl

private def readRecord (rank : Rank A) {c : C} (R : Behavior A c)
    (record : (Assignment.record V).obj (point rank R)) : RankedRecord rank V c :=
  ⟨record.1.val, record.2⟩

/-- The exact finite entry of the chosen signed extension of the admitted
filling body. Its child fibre is indexed by the assigned witness length. -/
noncomputable def recordExtension (rank : Rank A) (g : Section V) {c d : C}
    (R : Behavior A c) (f : c ⟶ d) : Finset (RankedRecord rank V d) := by
  classical
  exact (((Assignment.extend V (Assignment.fillBody V g)).app (point rank R)
    PUnit.unit).app (arrow rank R f)).image (readRecord rank _)

theorem mem_recordExtension (rank : Rank A) (g : Section V) {c d : C}
    (R : Behavior A c) (f : c ⟶ d) (r : RankedRecord rank V d) :
    r ∈ recordExtension rank g R f ↔
      ∃ a ∈ R.app f, (⟨a, fun _ => g.app d PUnit.unit⟩ : RankedRecord rank V d) = r := by
  classical
  unfold recordExtension
  rw [Finset.mem_image]
  constructor
  · rintro ⟨record, member, rfl⟩
    obtain ⟨w, rfl⟩ := (Assignment.mem_fill_extend_iff V g (arrow rank R f) record).mp member
    have supported : w.val ∈ R.app (f ≫ 𝟙 d) := w.property
    have same := congrArg (fun h : c ⟶ d => R.app h) (Category.comp_id f)
    exact ⟨w.val, same ▸ supported, rfl⟩
  · rintro ⟨a, member, rfl⟩
    let w : (MembershipTransport.generators (Assignment.assign A)).obj (point rank (R.restrict f)) :=
      ⟨a, by
        change a ∈ R.app (f ≫ 𝟙 d)
        simpa only [Category.comp_id] using member⟩
    exact ⟨(Assignment.fill V g).app _ w,
      (Assignment.mem_fill_extend_iff V g (arrow rank R f) _).mpr ⟨w, rfl⟩, rfl⟩

/-- Pull the filling body and the input profile along a world map. The local
entry and the projected entry have the same witnesses and exact record data. -/
theorem recordExtension_precompose (J : D ⥤ C) (rank : Rank A) (g : Section V)
    {x y : D} (R : Behavior A (J.obj x)) (f : x ⟶ y) :
    recordExtension (Functor.whiskerLeft J rank) (Functor.whiskerLeft J g) (R.precompose J) f =
      recordExtension rank g R (J.map f) := by
  ext r
  exact (mem_recordExtension (Functor.whiskerLeft J rank) (Functor.whiskerLeft J g)
    (R.precompose J) f r).trans (mem_recordExtension rank g R (J.map f) r).symm

/-- A typed source substitution is admitted with its pulled-back rank. Reading
the new witness uses the same payload at the same dependent index. -/
def substituteRecord (σ : E ⟶ A) (rank : Rank A) {d : C}
    (r : RankedRecord (σ ≫ rank) V d) : RankedRecord rank V d :=
  ⟨σ.app d r.1, r.2⟩

open scoped Classical in
theorem recordExtension_substitute (σ : E ⟶ A) (rank : Rank A) (g : Section V)
    {c d : C} (R : Behavior E c) (f : c ⟶ d) :
    (recordExtension (σ ≫ rank) g R f).image (substituteRecord σ rank) =
      recordExtension rank g (R.map σ) f := by
  ext r
  rw [Finset.mem_image, mem_recordExtension]
  constructor
  · rintro ⟨_, member, rfl⟩
    obtain ⟨a, ha, rfl⟩ := (mem_recordExtension (σ ≫ rank) g R f _).mp member
    exact ⟨σ.app d a, Finset.mem_image.mpr ⟨a, ha, rfl⟩, rfl⟩
  · rintro ⟨value, member, rfl⟩
    obtain ⟨a, ha, same⟩ := Finset.mem_image.mp member
    subst value
    exact ⟨⟨a, fun _ => g.app d PUnit.unit⟩,
      (mem_recordExtension (σ ≫ rank) g R f _).mpr ⟨a, ha, rfl⟩, rfl⟩

end SignedRecords

section Origins

variable {State : Type s} {Event : Type u} [DecidableEq Event]
  {automaton : Automaton State Event} {source : State}
  {total residual : RunClass automaton source} {hidden : Event}

/-- An origin stays named when transported. A new actual cut may admit a new
witness with a larger rank without changing any existing witness's length. -/
def origins (run : RunClass automaton source) : Worlds run ⥤ Type u where
  obj X := {O : Worlds run // O ≤ X}
  map f := ↾fun O => ⟨O.val, O.property.trans f.le⟩

def originRank (run : RunClass automaton source) : Rank (origins run) where
  app _ := ↾fun O => ⟨O.val.val.card⟩
  naturality _ _ _ := rfl

variable [∀ state a b, Decidable (automaton.declared state a b)]
  (inverse : InverseCube automaton source) (distinct : Distinct total)
  (ending : Snoc residual hidden total)

/-- Safe erasure determines the residual input uniquely on the admitted
fibre-constant fragment. The chosen signed record extensions agree at every
actual concrete future arrow, including those erased to identities. -/
theorem recordExtension_projects (safe : Safe total residual hidden)
    {V : Worlds residual ⥤ Type u} (g : Section V) {X Y : Worlds total}
    (R : CoveredProfiles.FibreConstantProfile (erasure inverse distinct ending) (origins residual) X)
    (f : X ⟶ Y) :
    recordExtension (Functor.whiskerLeft (erasure inverse distinct ending) (originRank residual))
        (Functor.whiskerLeft (erasure inverse distinct ending) g) R.val f =
      recordExtension (originRank residual) g
        (CoveredProfiles.reconstruct _ ((covered_iff_safe inverse distinct ending).mpr safe) R)
        ((erasure inverse distinct ending).map f) := by
  rw [← recordExtension_precompose, CoveredProfiles.precompose_reconstruct]

open scoped Classical in
/-- One square for an admitted source substitution and erasure, retaining the
assigned length of each substituted witness. -/
theorem recordExtension_projects_substitute (safe : Safe total residual hidden)
    {E V : Worlds residual ⥤ Type u} (σ : E ⟶ origins residual) (g : Section V)
    {X Y : Worlds total}
    (R : CoveredProfiles.FibreConstantProfile (erasure inverse distinct ending) E X)
    (f : X ⟶ Y) :
    (recordExtension
      (Functor.whiskerLeft (erasure inverse distinct ending) (σ ≫ originRank residual))
      (Functor.whiskerLeft (erasure inverse distinct ending) g) R.val f).image
        (substituteRecord σ (originRank residual)) =
      recordExtension (originRank residual) g
        ((CoveredProfiles.reconstruct _ ((covered_iff_safe inverse distinct ending).mpr safe) R).map σ)
        ((erasure inverse distinct ending).map f) := by
  rw [← recordExtension_substitute, ← recordExtension_precompose, CoveredProfiles.precompose_reconstruct]

end Origins

end Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.Payload

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.Payload.assignment' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.Payload.assignment

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.Payload.recordExtension' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.Payload.recordExtension

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.Payload.mem_recordExtension' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.Payload.mem_recordExtension

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.Payload.recordExtension_precompose' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.Payload.recordExtension_precompose

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.Payload.substituteRecord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.Payload.substituteRecord

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.Payload.recordExtension_substitute' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.Payload.recordExtension_substitute

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.Payload.origins' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.Payload.origins

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.Payload.originRank' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.Payload.originRank

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.Payload.recordExtension_projects' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.Payload.recordExtension_projects

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.Payload.recordExtension_projects_substitute' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.Payload.recordExtension_projects_substitute
