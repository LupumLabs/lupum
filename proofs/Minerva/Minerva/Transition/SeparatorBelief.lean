import MinervaOrder.Spine

/-!
# Beliefs over a shared hidden separator

An exact join represents every admitted combination of local values at each
separator mode. A segment with a known active factor keeps the separator and
all dormant values. The segment relation may already include silent closure
and filtering by a delivered observation. Locality must hold for the whole
relation, including every indistinguishable outcome.
-/

namespace Minerva.Transition.SeparatorBelief

open MinervaOrder.Spine (LTS)

universe u v w t a

variable {I : Type u} {Z : Type v} {X : I → Type w}

/-- Each factor has a fiber over the same separator. -/
abbrev Factors (Z : Type v) (X : I → Type w) := (i : I) → Z → X i → Prop

abbrev World (Z : Type v) (X : I → Type w) := Z × ((i : I) → X i)

def join (factors : Factors Z X) (world : World Z X) : Prop :=
  ∀ i, factors i world.1 (world.2 i)

/-- Project a joint support onto each separator and local-value pair. -/
def project (support : World Z X → Prop) : Factors Z X :=
  fun i mode x => ∃ values : (j : I) → X j, support (mode, values) ∧ values i = x

/-- If this schema admits any exact factors, its actual projections suffice. -/
theorem lossless_projection_iff (support : World Z X → Prop) :
    (∀ world, join (project support) world ↔ support world) ↔
      ∃ factors : Factors Z X, ∀ world, join factors world ↔ support world := by
  constructor
  · intro exactProjection
    exact ⟨project support, exactProjection⟩
  · rintro ⟨factors, exactFactors⟩ ⟨mode, values⟩
    constructor
    · intro member
      apply (exactFactors _).mp
      intro i
      obtain ⟨other, supported, same⟩ := member i
      have row := (exactFactors (mode, other)).mpr supported i
      exact same ▸ row
    · intro member i
      exact ⟨values, member, rfl⟩

def Supported (factors : Factors Z X) (mode : Z) : Prop :=
  ∀ i, ∃ x, factors i mode x

/-- Drop a mode from every factor if any of its fibers is empty. -/
def normalize (factors : Factors Z X) : Factors Z X :=
  fun i mode x => factors i mode x ∧ Supported factors mode

theorem join_normalize_iff (factors : Factors Z X) (world : World Z X) :
    join (normalize factors) world ↔ join factors world :=
  ⟨fun member i => (member i).1, fun member i => ⟨member i, fun j => ⟨world.2 j, member j⟩⟩⟩

theorem supported_iff_mode (factors : Factors Z X) (mode : Z) :
    Supported factors mode ↔ ∃ values : (i : I) → X i, join factors (mode, values) :=
  ⟨fun supported => ⟨fun i => Classical.choose (supported i),
      fun i => Classical.choose_spec (supported i)⟩,
    fun ⟨values, member⟩ i => ⟨values i, member i⟩⟩

/-- The normalized rows are exactly the coordinate projections of the join. -/
theorem normalize_iff_extendible (factors : Factors Z X) (i : I) (mode : Z) (x : X i) :
    normalize factors i mode x ↔
      ∃ world : World Z X, join factors world ∧ world.1 = mode ∧ world.2 i = x := by
  classical
  constructor
  · rintro ⟨row, supported⟩
    obtain ⟨values, member⟩ := (supported_iff_mode factors mode).mp supported
    refine ⟨(mode, Function.update values i x), ?_, rfl, Function.update_self i x values⟩
    intro j
    by_cases same : j = i
    · subst j
      simpa using row
    · change factors j mode (Function.update values i x j)
      rw [Function.update_of_ne same]
      exact member j
  · rintro ⟨⟨source, values⟩, member, rfl, rfl⟩
    exact ⟨member i, fun j => ⟨values j, member j⟩⟩

/-- The fixed-separator relation for a whole segment at one public active index. -/
structure Segment (Z : Type v) (X : I → Type w) where
  active : I
  row : Z → X active → X active → Prop

namespace Segment

def Step (segment : Segment Z X) (source target : World Z X) : Prop :=
  source.1 = target.1 ∧
    segment.row source.1 (source.2 segment.active) (target.2 segment.active) ∧
    ∀ i, i ≠ segment.active → target.2 i = source.2 i

/-- Take the active relational image and recompute the common mode support. -/
def update [DecidableEq I] (segment : Segment Z X) (factors : Factors Z X) : Factors Z X :=
  normalize (Function.update factors segment.active
    (fun mode after => ∃ before, factors segment.active mode before ∧ segment.row mode before after))

/-- The active predecessor and the dormant successor values form one admitted
source. Exactness does not require the input factors to be normalized. -/
theorem join_update_iff [DecidableEq I] (segment : Segment Z X) (factors : Factors Z X)
    (target : World Z X) :
    join (segment.update factors) target ↔
      ∃ source : World Z X, join factors source ∧ segment.Step source target := by
  rw [update, join_normalize_iff]
  rcases target with ⟨mode, current⟩
  constructor
  · intro member
    have active := member segment.active
    change Function.update factors segment.active _ segment.active mode (current segment.active) at active
    rw [Function.update_self] at active
    obtain ⟨before, row, moved⟩ := active
    let previous := Function.update current segment.active before
    refine ⟨(mode, previous), ?_, rfl, ?_, ?_⟩
    · intro i
      change factors i mode (previous i)
      by_cases same : i = segment.active
      · subst i
        simpa [previous] using row
      · have dormant := member i
        change Function.update factors segment.active _ i mode (current i) at dormant
        rw [Function.update_of_ne same] at dormant
        simpa [previous, Function.update_of_ne same] using dormant
    · change segment.row mode (previous segment.active) (current segment.active)
      simpa [previous] using moved
    · intro i dormant
      change current i = Function.update current segment.active before i
      rw [Function.update_of_ne dormant]
  · rintro ⟨⟨sourceMode, previous⟩, member, sameMode, moved, unchanged⟩
    change sourceMode = mode at sameMode
    subst sourceMode
    intro i
    change Function.update factors segment.active _ i mode (current i)
    by_cases same : i = segment.active
    · subst i
      rw [Function.update_self]
      exact ⟨previous segment.active, member segment.active, moved⟩
    · have unchangedValue : current i = previous i := unchanged i same
      rw [Function.update_of_ne same, unchangedValue]
      exact member i

private theorem has_step_iff [DecidableEq I] (segment : Segment Z X) (source : World Z X) :
    (∃ target : World Z X, segment.Step source target) ↔
      ∃ y, segment.row source.1 (source.2 segment.active) y := by
  constructor
  · rintro ⟨target, _, row, _⟩
    exact ⟨target.2 segment.active, row⟩
  · rintro ⟨y, row⟩
    refine ⟨(source.1, Function.update source.2 segment.active y), rfl, ?_, ?_⟩
    · change segment.row source.1 (source.2 segment.active)
        (Function.update source.2 segment.active y segment.active)
      simpa using row
    · intro i dormant
      exact Function.update_of_ne dormant _ _

/-- Check one selected action everywhere in the belief, including successor
existence. Use its complete relation, before filtering by an outcome. -/
theorem common_action_iff [DecidableEq I] (segment : Segment Z X) (factors : Factors Z X)
    (legal : Z → X segment.active → Prop) :
    (∀ source : World Z X, join factors source →
      legal source.1 (source.2 segment.active) ∧ ∃ target, segment.Step source target) ↔
    (∀ mode x, normalize factors segment.active mode x → legal mode x ∧ ∃ y, segment.row mode x y) := by
  constructor
  · intro common mode x row
    obtain ⟨source, member, rfl, rfl⟩ := (normalize_iff_extendible factors _ _ _).mp row
    obtain ⟨allowed, steps⟩ := common source member
    exact ⟨allowed, (segment.has_step_iff source).mp steps⟩
  · intro common source member
    obtain ⟨allowed, localStep⟩ := common source.1 (source.2 segment.active)
      ((normalize_iff_extendible factors _ _ _).mpr ⟨source, member, rfl, rfl⟩)
    exact ⟨allowed, (segment.has_step_iff source).mpr localStep⟩

end Segment

/-- Image of each factor under a deterministic change of separator. -/
def rename {Y : Type t} (transfer : Z → Y) (factors : Factors Z X) : Factors Y X :=
  fun i mode x => ∃ before, transfer before = mode ∧ factors i before x

/-- An injective renaming gives every row at an output mode the same predecessor.
A factor is needed to witness that the new mode lies in the image. -/
theorem join_rename_iff {Y : Type t} [Nonempty I] (transfer : Z → Y)
    (injective : Function.Injective transfer) (factors : Factors Z X) (target : World Y X) :
    join (rename transfer factors) target ↔
      ∃ mode, transfer mode = target.1 ∧ join factors (mode, target.2) := by
  constructor
  · intro rows
    have ⟨anchor⟩ := ‹Nonempty I›
    obtain ⟨mode, same, _⟩ := rows anchor
    refine ⟨mode, same, fun i => ?_⟩
    obtain ⟨before, equal, member⟩ := rows i
    have predecessor := injective (equal.trans same.symm)
    exact predecessor ▸ member
  · rintro ⟨mode, same, member⟩ i
    exact ⟨mode, same, member i⟩

variable {Label : Type a}

/-- The caller selects one segment for each public action and delivery label.
A label may include the public phase, including the known active index. -/
def follow [DecidableEq I] (describe : Label → Segment Z X) (initial : Factors Z X)
    (word : List Label) : Factors Z X :=
  word.foldl (fun factors label => (describe label).update factors) initial

theorem follow_append [DecidableEq I] (describe : Label → Segment Z X) (initial : Factors Z X)
    (earlier suffix : List Label) :
    follow describe initial (earlier ++ suffix) =
      follow describe (follow describe initial earlier) suffix :=
  List.foldl_append

/-- Every represented endpoint admits a compatible path from an admitted root,
and every endpoint of such a path is retained. The caller checks full locality
and observation correspondence for the supplied reference segments. -/
theorem join_follow_iff_rooted [DecidableEq I] (describe : Label → Segment Z X)
    (reference : LTS (World Z X) Label)
    (locality : ∀ source label target, reference.step source label target ↔
      (describe label).Step source target)
    (roots : World Z X → Prop) (initial : Factors Z X)
    (rootExact : ∀ source, roots source ↔ join initial source)
    (word : List Label) (target : World Z X) :
    join (follow describe initial word) target ↔
      ∃ source, roots source ∧ reference.Path word source target := by
  suffices exactPath : ∀ (factors : Factors Z X) (labels : List Label),
      join (follow describe factors labels) target ↔
        ∃ source, join factors source ∧ reference.Path labels source target by
    exact (exactPath initial word).trans
      ⟨fun ⟨source, member, path⟩ => ⟨source, (rootExact source).mpr member, path⟩,
        fun ⟨source, member, path⟩ => ⟨source, (rootExact source).mp member, path⟩⟩
  intro factors labels
  induction labels generalizing factors with
  | nil =>
    change join factors target ↔ ∃ source, join factors source ∧ reference.Path [] source target
    constructor
    · intro member
      exact ⟨target, member, .nil target⟩
    · rintro ⟨source, member, path⟩
      cases path
      exact member
  | cons label suffix ih =>
    change join (follow describe ((describe label).update factors) suffix) target ↔
      ∃ source, join factors source ∧ reference.Path (label :: suffix) source target
    rw [ih]
    constructor
    · rintro ⟨middle, member, suffixPath⟩
      obtain ⟨source, admitted, step⟩ := ((describe label).join_update_iff factors middle).mp member
      exact ⟨source, admitted, .cons ((locality source label middle).mpr step) suffixPath⟩
    · rintro ⟨source, admitted, path⟩
      obtain ⟨middle, step, suffixPath⟩ := (LTS.Path.cons_iff (T := reference)).mp path
      exact ⟨middle, ((describe label).join_update_iff factors middle).mpr
        ⟨source, admitted, (locality source label middle).mp step⟩, suffixPath⟩

end Minerva.Transition.SeparatorBelief

/-- info: 'Minerva.Transition.SeparatorBelief.lossless_projection_iff' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.SeparatorBelief.lossless_projection_iff

/-- info: 'Minerva.Transition.SeparatorBelief.join_normalize_iff' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.SeparatorBelief.join_normalize_iff

/-- info: 'Minerva.Transition.SeparatorBelief.supported_iff_mode' depends on axioms: [Classical.choice] -/
#guard_msgs in
#print axioms Minerva.Transition.SeparatorBelief.supported_iff_mode

/-- info: 'Minerva.Transition.SeparatorBelief.normalize_iff_extendible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.SeparatorBelief.normalize_iff_extendible

/-- info: 'Minerva.Transition.SeparatorBelief.Segment.join_update_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.SeparatorBelief.Segment.join_update_iff

/-- info: 'Minerva.Transition.SeparatorBelief.Segment.common_action_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.SeparatorBelief.Segment.common_action_iff

/-- info: 'Minerva.Transition.SeparatorBelief.join_rename_iff' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.SeparatorBelief.join_rename_iff

/-- info: 'Minerva.Transition.SeparatorBelief.follow_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.SeparatorBelief.follow_append

/-- info: 'Minerva.Transition.SeparatorBelief.join_follow_iff_rooted' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.SeparatorBelief.join_follow_iff_rooted
