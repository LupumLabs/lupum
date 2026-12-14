import Minerva.Experiments.FutureEvidence.ProfileEpiLifts
import Minerva.Experiments.FutureEvidence.ProfileCofinalExtensionExamples
import Minerva.Experiments.FutureEvidence.ProfileCofinalExtensionFinite

/-! Infinite outgoing futures, a nonleast diagonal section, and finite agreement. -/

namespace Minerva.Experiments.FutureEvidence.ProfileEpiLiftsExamples

open CategoryTheory
open MinervaOrder.FutureEvidence
open ProfileExtension ProfileAdmissible

universe u

theorem infinite_delta {c d : ProfileCofinalExtensionExamples.World} (f : c ⟶ d) (a : ℕ) :
    ProfileEpiLifts.delta ProfileCofinalExtensionExamples.thin f a = a := by
  exact ProfileEpiLifts.map_delta ProfileCofinalExtensionExamples.thin f a

theorem infinite_not_finiteFutures : ¬ FiniteFutures ProfileCofinalExtensionExamples.World :=
  ProfileCofinalExtensionExamples.not_finiteFutures

theorem infinite_adjunction {c d : ProfileCofinalExtensionExamples.World} (f : c ⟶ d) (a x : ℕ) :
    ProfileCofinalExtensionExamples.joins.le
      (ProfileEpiLifts.delta ProfileCofinalExtensionExamples.thin f a) x ↔ a ≤ x :=
  ProfileEpiLifts.delta_adjunction ProfileCofinalExtensionExamples.thin
    ProfileCofinalExtensionExamples.joins ProfileCofinalExtensionExamples.criterion.compatible f a x

theorem finite_delta_eq {C : Type u} [Category.{u} C] [FiniteFutures C] (τ : ThinAlgebra C)
    {c d : C} (f : c ⟶ d) [Epi f] (a : τ.A.obj d) :
    ProfileEpiLifts.delta τ f a = FiniteProfileExtension.epiDelta τ f inferInstance a := by
  apply congrArg (fun R => τ.a.app c R)
  apply Subtype.ext
  exact ProfileCofinalExtensionFinite.principal_eq f a (ProfileEpiLifts.admissible_of_epi f a)

namespace Diagonal

private theorem no_back (f : true ⟶ false) : False :=
  (by decide : ¬ (true ≤ false)) (leOfHom f)

abbrev up : false ⟶ true := homOfLE (by decide)

abbrev values : Bool ⥤ Type where
  obj c := match c with | false => Bool × Bool | true => Bool
  map {c d} f := by
    cases c <;> cases d
    · exact ↾id
    · exact ↾Prod.snd
    · exact (no_back f).elim
    · exact ↾id
  map_id c := by cases c <;> rfl
  map_comp {c d e} f g := by
    cases c <;> cases d <;> cases e <;>
      first | rfl | exact (no_back f).elim | exact (no_back g).elim

abbrev joins : Joins values where
  order c := by cases c <;> infer_instance
  bottom c := match c with | false => (false, false) | true => false
  bottom_le c x := by cases c <;> exact bot_le
  map_bottom {c d} f := by
    cases c <;> cases d <;> first | rfl | exact (no_back f).elim
  map_sup {c d} f x y := by
    cases c <;> cases d <;> first | rfl | exact (no_back f).elim

noncomputable def delayed {X : Bool ⥤ Type} (a : X.obj true) :
    ProfilePartialElements.ThinProfile X false :=
  ⟨principal up a (ProfileEpiLifts.admissible_of_epi up a),
    ProfileEpiLifts.principal_sub_of_epi up a⟩

private theorem delayed_current {X : Bool ⥤ Type} (a : X.obj true) :
    (delayed a).1.app (𝟙 false) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x member
  obtain ⟨g, _, _⟩ := (mem_principal _ _ _ _ _).mp member
  exact (no_back g).elim

private theorem delayed_future {X : Bool ⥤ Type} (a : X.obj true) :
    (delayed a).1.app up = {a} := by
  ext x
  change x ∈ (principal up a (ProfileEpiLifts.admissible_of_epi up a)).app up ↔ x ∈ {a}
  rw [mem_principal, Finset.mem_singleton]
  constructor
  · rintro ⟨g, _, value⟩
    have same : g = 𝟙 true := Subsingleton.elim _ _
    subst g
    simpa only [X.map_id_apply] using value.symm
  · intro same
    exact ⟨𝟙 true, Category.comp_id _, (X.map_id_apply _ _).trans same.symm⟩

private theorem terminal_cases {X : Bool ⥤ Type}
    (R : ProfilePartialElements.ThinProfile X true) :
    R = ⟨Behavior.empty, Behavior.empty_sub⟩ ∨ ∃ a, R = ProfilePartialElements.pure a := by
  by_cases current : (R.1.app (𝟙 true)).Nonempty
  · obtain ⟨a, member⟩ := current
    exact Or.inr ⟨a, Subtype.ext (Behavior.eq_pure_of_sub R.2 member)⟩
  · left
    apply Subtype.ext
    apply Behavior.ext_mem
    intro d f a
    cases d
    · exact (no_back f).elim
    · have same : f = 𝟙 true := Subsingleton.elim _ _
      subst f
      exact ⟨fun member => (current ⟨a, member⟩).elim,
        fun member => (Finset.notMem_empty _ member).elim⟩

private theorem initial_cases {X : Bool ⥤ Type}
    (R : ProfilePartialElements.ThinProfile X false) :
    R = ⟨Behavior.empty, Behavior.empty_sub⟩ ∨
      (∃ a, R = ProfilePartialElements.pure a) ∨ ∃ a, R = delayed a := by
  by_cases current : (R.1.app (𝟙 false)).Nonempty
  · obtain ⟨a, member⟩ := current
    exact Or.inr (Or.inl ⟨a, Subtype.ext (Behavior.eq_pure_of_sub R.2 member)⟩)
  · by_cases future : (R.1.app up).Nonempty
    · obtain ⟨a, member⟩ := future
      right; right
      refine ⟨a, Subtype.ext ?_⟩
      apply Behavior.ext_mem
      intro d f x
      cases d
      · have same : f = 𝟙 false := Subsingleton.elim _ _
        subst f
        rw [delayed_current]
        exact ⟨fun hx => (current ⟨x, hx⟩).elim,
          fun hx => (Finset.notMem_empty _ hx).elim⟩
      · have same : f = up := Subsingleton.elim _ _
        subst f
        rw [delayed_future, Finset.mem_singleton]
        exact ⟨fun hx => Finset.card_le_one.mp (R.2 true up) _ hx _ member,
          fun same => same ▸ member⟩
    · left
      apply Subtype.ext
      apply Behavior.ext_mem
      intro d f a
      cases d
      · have same : f = 𝟙 false := Subsingleton.elim _ _
        subst f
        exact ⟨fun hx => (current ⟨a, hx⟩).elim,
          fun hx => (Finset.notMem_empty _ hx).elim⟩
      · have same : f = up := Subsingleton.elim _ _
        subst f
        exact ⟨fun hx => (future ⟨a, hx⟩).elim,
          fun hx => (Finset.notMem_empty _ hx).elim⟩

private noncomputable def pick {A : Type} (F : Finset A) (fallback : A) : A :=
  if present : F.Nonempty then present.choose else fallback

private theorem pick_singleton {A : Type} (a fallback : A) : pick {a} fallback = a := by
  unfold pick
  rw [dif_pos (Finset.singleton_nonempty a)]
  exact Finset.mem_singleton.mp (Finset.singleton_nonempty a).choose_spec

private noncomputable def value : ∀ c, ProfilePartialElements.ThinProfile values c → values.obj c
  | false, R =>
    if (R.1.app (𝟙 false)).Nonempty then pick (R.1.app (𝟙 false)) (false, false)
    else (pick (R.1.app up) false, pick (R.1.app up) false)
  | true, R => pick (R.1.app (𝟙 true)) false

private theorem value_pure (c : Bool) (a : values.obj c) :
    value c (ProfilePartialElements.pure a) = a := by
  cases c <;> simp [value, ProfilePartialElements.pure, Behavior.pure_current, pick_singleton]

private theorem value_empty (c : Bool) :
    value c ⟨Behavior.empty, Behavior.empty_sub⟩ = joins.bottom c := by
  cases c <;> simp [value, pick, Behavior.empty]

private theorem value_delayed (a : Bool) : value false (delayed (X := values) a) = (a, a) := by
  simp [value, delayed_current, delayed_future, pick_singleton]

private theorem restrict_delayed {X : Bool ⥤ Type} (a : X.obj true) :
    (ProfilePartialElements.diagram X).map up (delayed a) = ProfilePartialElements.pure a := by
  apply Subtype.ext
  exact Behavior.restrict_eq_pure_of_sub (delayed a).2 up
    (by rw [delayed_future]; exact Finset.mem_singleton_self _)

private theorem map_empty {X Y : Bool ⥤ Type} (θ : X ⟶ Y) (c : Bool) :
    (ProfilePartialElements.map θ).app c ⟨Behavior.empty, Behavior.empty_sub⟩ =
      ⟨Behavior.empty, Behavior.empty_sub⟩ := by
  apply Subtype.ext
  apply Behavior.ext_mem
  intro d f a
  simp [ProfilePartialElements.mem_map, Behavior.empty]

private theorem map_pure {X Y : Bool ⥤ Type} (θ : X ⟶ Y) {c : Bool} (a : X.obj c) :
    (ProfilePartialElements.map θ).app c (ProfilePartialElements.pure a) =
      ProfilePartialElements.pure (θ.app c a) :=
  Subtype.ext (Behavior.map_pure θ a)

private theorem map_delayed {X Y : Bool ⥤ Type} (θ : X ⟶ Y) (a : X.obj true) :
    (ProfilePartialElements.map θ).app false (delayed a) = delayed (θ.app true a) := by
  apply Subtype.ext
  apply Behavior.ext_mem
  intro d f b
  cases d
  · have same : f = 𝟙 false := Subsingleton.elim _ _
    subst f
    simp [ProfilePartialElements.mem_map, delayed_current]
  · have same : f = up := Subsingleton.elim _ _
    subst f
    simp [ProfilePartialElements.mem_map, delayed_future, eq_comm]

private theorem join_empty (X : Bool ⥤ Type) (c : Bool) :
    ProfilePartialElements.join (⟨Behavior.empty, Behavior.empty_sub⟩ :
      ProfilePartialElements.ThinProfile (ProfilePartialElements.diagram X) c) =
        ⟨Behavior.empty, Behavior.empty_sub⟩ := by
  apply Subtype.ext
  apply Behavior.ext_mem
  intro d f a
  simp [ProfilePartialElements.mem_join, Behavior.empty]

private theorem join_delayed_empty (X : Bool ⥤ Type) :
    ProfilePartialElements.join (delayed (⟨Behavior.empty, Behavior.empty_sub⟩ :
      ProfilePartialElements.ThinProfile X true)) = ⟨Behavior.empty, Behavior.empty_sub⟩ := by
  apply Subtype.ext
  apply Behavior.ext_mem
  intro d f a
  cases d
  · have same : f = 𝟙 false := Subsingleton.elim _ _
    subst f
    simp [ProfilePartialElements.mem_join, delayed_current, Behavior.empty]
  · have same : f = up := Subsingleton.elim _ _
    subst f
    simp [ProfilePartialElements.mem_join, delayed_future, Behavior.empty]

private theorem join_delayed_pure {X : Bool ⥤ Type} (a : X.obj true) :
    ProfilePartialElements.join (delayed (ProfilePartialElements.pure a)) = delayed a := by
  apply Subtype.ext
  apply Behavior.ext_mem
  intro d f b
  cases d
  · have same : f = 𝟙 false := Subsingleton.elim _ _
    subst f
    simp [ProfilePartialElements.mem_join, delayed_current]
  · have same : f = up := Subsingleton.elim _ _
    subst f
    simp [ProfilePartialElements.mem_join, delayed_future, ProfilePartialElements.pure,
      Behavior.pure_current]

private noncomputable def action : ProfilePartialElements.diagram values ⟶ values where
  app c := ↾value c
  naturality c d f := by
    apply ConcreteCategory.hom_ext
    intro R
    change value d ((ProfilePartialElements.diagram values).map f R) = values.map f (value c R)
    cases c <;> cases d
    · have same : f = 𝟙 false := Subsingleton.elim _ _
      subst f
      rw [(ProfilePartialElements.diagram values).map_id_apply, values.map_id_apply]
    · have same : f = up := Subsingleton.elim _ _
      subst f
      rcases initial_cases R with rfl | ⟨a, rfl⟩ | ⟨a, rfl⟩
      · change value true ⟨Behavior.empty, _⟩ = (value false ⟨Behavior.empty, _⟩).2
        rw [value_empty, value_empty]
      · have same : (ProfilePartialElements.diagram values).map up (ProfilePartialElements.pure a) =
            ProfilePartialElements.pure (values.map up a) :=
          Subtype.ext (Behavior.restrict_pure a up)
        rw [same, value_pure, value_pure]
      · rw [restrict_delayed, value_pure, value_delayed]
        rfl
    · exact (no_back f).elim
    · have same : f = 𝟙 true := Subsingleton.elim _ _
      subst f
      rw [(ProfilePartialElements.diagram values).map_id_apply, values.map_id_apply]

private theorem action_apply (c : Bool) (R : ProfilePartialElements.ThinProfile values c) :
    action.app c R = value c R := rfl

private theorem value_assoc (c : Bool)
    (Z : ProfilePartialElements.ThinProfile (ProfilePartialElements.diagram values) c) :
    value c (ProfilePartialElements.join Z) =
      value c ((ProfilePartialElements.map action).app c Z) := by
  cases c
  · rcases initial_cases Z with rfl | ⟨R, rfl⟩ | ⟨R, rfl⟩
    · rw [join_empty, map_empty]
    · rw [ProfilePartialElements.join_pure, map_pure, value_pure]
      exact (action_apply false R).symm
    · rcases terminal_cases R with rfl | ⟨a, rfl⟩
      · rw [join_delayed_empty, map_delayed]
        rw [action_apply]
        rw [value_empty, value_empty, value_delayed]
      · rw [join_delayed_pure, map_delayed]
        rw [action_apply, value_pure]
  · rcases terminal_cases Z with rfl | ⟨R, rfl⟩
    · rw [join_empty, map_empty]
    · rw [ProfilePartialElements.join_pure, map_pure, value_pure]
      exact (action_apply true R).symm

/-- Actual empty, current-pure and delayed cases prove the endpoint-current laws. -/
noncomputable def thin : ThinAlgebra Bool where
  A := values
  a := action
  unit := by
    apply NatTrans.ext
    funext c
    apply ConcreteCategory.hom_ext
    exact value_pure c
  assoc := by
    apply NatTrans.ext
    funext c
    apply ConcreteCategory.hom_ext
    exact value_assoc c

theorem current_pure (a : Bool × Bool) :
    thin.a.app false (ProfilePartialElements.pure a) = a := value_pure false a

theorem empty_value (c : Bool) :
    thin.a.app c ⟨Behavior.empty, Behavior.empty_sub⟩ = joins.bottom c := value_empty c

theorem delta_diagonal (a : Bool) : ProfileEpiLifts.delta thin up a = (a, a) := value_delayed a

theorem diagonal_section (a : Bool) : values.map up (ProfileEpiLifts.delta thin up a) = a :=
  ProfileEpiLifts.map_delta thin up a

theorem diagonal_bottom : ProfileEpiLifts.delta thin up false = joins.bottom false := delta_diagonal false

theorem diagonal_sup (a b : Bool) :
    ProfileEpiLifts.delta thin up (joins.sup (c := true) a b) =
      joins.sup (ProfileEpiLifts.delta thin up a) (ProfileEpiLifts.delta thin up b) := by
  rw [delta_diagonal, delta_diagonal, delta_diagonal]
  rfl

theorem zero_prefix_adjunction (a : Bool) (x : Bool × Bool) :
    joins.le (c := false) (false, a) x ↔ a ≤ x.2 := by
  change (false ≤ x.1 ∧ a ≤ x.2) ↔ a ≤ x.2
  constructor
  · exact And.right
  · intro below
    exact ⟨by cases x.1 <;> decide, below⟩

theorem outer_present_inner_empty :
    thin.a.app false (ProfilePartialElements.join
      (ProfilePartialElements.pure (⟨Behavior.empty, Behavior.empty_sub⟩ :
        ProfilePartialElements.ThinProfile values false))) = (false, false) := by
  rw [ProfilePartialElements.join_pure]
  exact empty_value false

theorem future_present_inner_empty :
    thin.a.app false (ProfilePartialElements.join
      (delayed (⟨Behavior.empty, Behavior.empty_sub⟩ :
        ProfilePartialElements.ThinProfile values true))) = (false, false) := by
  change value false (ProfilePartialElements.join
    (delayed (⟨Behavior.empty, Behavior.empty_sub⟩ :
      ProfilePartialElements.ThinProfile values true))) = (false, false)
  rw [join_delayed_empty]
  exact empty_value false

noncomputable def future : Cosieve false :=
  ProfilePartialElements.support (delayed (X := values) true).1

private theorem masked_future (a : Bool × Bool) :
    masked values future a = delayed (X := values) a.2 := by
  apply Subtype.ext
  apply Behavior.ext_mem
  intro d f b
  cases d
  · have same : f = 𝟙 false := Subsingleton.elim _ _
    subst f
    change b ∈ ((Behavior.pure a).mask future).app (𝟙 false) ↔
      b ∈ (delayed a.2).1.app (𝟙 false)
    rw [Behavior.mem_mask, delayed_current]
    change ((delayed (X := values) true).1.app (𝟙 false)).Nonempty ∧ _ ↔ _
    simp only [delayed_current, Finset.not_nonempty_empty, false_and, Finset.notMem_empty]
  · have same : f = up := Subsingleton.elim _ _
    subst f
    change b ∈ ((Behavior.pure a).mask future).app up ↔ b ∈ (delayed a.2).1.app up
    rw [Behavior.mem_mask, delayed_future]
    change ((delayed (X := values) true).1.app up).Nonempty ∧ _ ↔ _
    simp only [delayed_future, Finset.singleton_nonempty, true_and]
    rfl

theorem cut_future (a : Bool × Bool) : cut thin future a = (a.2, a.2) := by
  change thin.a.app false (masked values future a) = _
  rw [masked_future]
  exact value_delayed a.2

theorem diagonal_not_least : ¬ joins.le (ProfileEpiLifts.delta thin up true) (false, true) := by
  rw [delta_diagonal]
  change ¬ (true ≤ false ∧ true ≤ true)
  decide

theorem not_cutCompatible : ¬ CutCompatible thin joins := by
  intro compatible
  have contracted := compatible.contract (c := false) future (false, true)
  rw [cut_future] at contracted
  have denied : ¬ joins.le (c := false) (true, true) (false, true) := by
    change ¬ (true ≤ false ∧ true ≤ true)
    decide
  exact denied contracted

theorem no_fixedExtension : ¬ Nonempty (FixedExtension thin joins) := by
  rintro ⟨E⟩
  exact not_cutCompatible (E.1.compatible joins E.2)

end Diagonal

end Minerva.Experiments.FutureEvidence.ProfileEpiLiftsExamples

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileEpiLiftsExamples.infinite_delta' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileEpiLiftsExamples.infinite_delta

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileEpiLiftsExamples.infinite_not_finiteFutures' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileEpiLiftsExamples.infinite_not_finiteFutures

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileEpiLiftsExamples.infinite_adjunction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileEpiLiftsExamples.infinite_adjunction

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileEpiLiftsExamples.finite_delta_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileEpiLiftsExamples.finite_delta_eq

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileEpiLiftsExamples.Diagonal.up' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileEpiLiftsExamples.Diagonal.up

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileEpiLiftsExamples.Diagonal.values' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileEpiLiftsExamples.Diagonal.values

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileEpiLiftsExamples.Diagonal.joins' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileEpiLiftsExamples.Diagonal.joins

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileEpiLiftsExamples.Diagonal.delayed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileEpiLiftsExamples.Diagonal.delayed

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileEpiLiftsExamples.Diagonal.thin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileEpiLiftsExamples.Diagonal.thin

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileEpiLiftsExamples.Diagonal.current_pure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileEpiLiftsExamples.Diagonal.current_pure

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileEpiLiftsExamples.Diagonal.empty_value' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileEpiLiftsExamples.Diagonal.empty_value

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileEpiLiftsExamples.Diagonal.delta_diagonal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileEpiLiftsExamples.Diagonal.delta_diagonal

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileEpiLiftsExamples.Diagonal.diagonal_section' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileEpiLiftsExamples.Diagonal.diagonal_section

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileEpiLiftsExamples.Diagonal.diagonal_bottom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileEpiLiftsExamples.Diagonal.diagonal_bottom

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileEpiLiftsExamples.Diagonal.diagonal_sup' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileEpiLiftsExamples.Diagonal.diagonal_sup

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileEpiLiftsExamples.Diagonal.zero_prefix_adjunction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileEpiLiftsExamples.Diagonal.zero_prefix_adjunction

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileEpiLiftsExamples.Diagonal.outer_present_inner_empty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileEpiLiftsExamples.Diagonal.outer_present_inner_empty

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileEpiLiftsExamples.Diagonal.future_present_inner_empty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileEpiLiftsExamples.Diagonal.future_present_inner_empty

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileEpiLiftsExamples.Diagonal.future' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileEpiLiftsExamples.Diagonal.future

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileEpiLiftsExamples.Diagonal.cut_future' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileEpiLiftsExamples.Diagonal.cut_future

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileEpiLiftsExamples.Diagonal.diagonal_not_least' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileEpiLiftsExamples.Diagonal.diagonal_not_least

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileEpiLiftsExamples.Diagonal.not_cutCompatible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileEpiLiftsExamples.Diagonal.not_cutCompatible

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileEpiLiftsExamples.Diagonal.no_fixedExtension' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileEpiLiftsExamples.Diagonal.no_fixedExtension
