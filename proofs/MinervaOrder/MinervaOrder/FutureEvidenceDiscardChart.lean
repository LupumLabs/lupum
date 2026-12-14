import MinervaOrder.FutureEvidenceReturnKernel
import MinervaOrder.FutureEvidenceCut
import MinervaOrder.RestrictedEvidenceExamples

/-!
# Safe and thin profiles for the discard of return witnesses

Fix a display `π : X ⟶ A`. A profile `R` is safe for `π` when a displayed value
at an endpoint forces the restriction of `R` to that endpoint to be the return
of the value (`Safe`). A profile is thin when every component has at most one
value (`Thin`). Both definitions quantify over every endpoint `d` and every
arrow `c ⟶ d`, with `d` explicit.

Safety is stable under world restriction and under inclusion of profiles
(`safe_restrict`, `safe_of_included`). Every return and the empty profile are
safe for every display. For the identity display, safety is thinness
(`safe_id_iff_thin`). A thin profile with a current value is a return
(`thin_current_eq_pure`). Thus the thin profiles are the returns and the delayed
thin profiles, whose current component is empty (`thin_iff_return_or_delayed`).

Safety is an equality of two upward cosieves of arrows (`safe_iff_cosieve_eq`).
The value cosieve holds the arrows where a displayed value is present. The
return cosieve holds the arrows where the restriction is a displayed return. The
return cosieve is always inside the value cosieve. Both cosieves commute with
world restriction.

The coverage law of a return kernel
(`ReturnDisplay.Kernel.projection_eq_pure_iff`) needs only the current component
(`projection_eq_pure_iff_current`). Persistence gives every future component
from it. A return fibre is inhabited at every future endpoint exactly when the
profile is a displayed return now (`return_future_iff_current`).

Pins use two worlds `0 ⟶ 1`. In the injection diagram the value of world `0`
maps to `false`, and `true` is a value that can appear at world `1` only. P1 is
the return of the current value. P2 adds `true` after the arrow. P3 holds
`true` after the arrow and nothing now. The merge profile of the merging
diagram holds both Booleans now and the single value after the arrow. P1 and P3
are thin, P2 and the merge profile are not, and P3 is not a return. World `0`
has two outgoing arrows, so P3 and the merge profile have the same return
cosieve. Only P3 is safe.

The merge profile is a local copy of the mixed profile of
`FutureEvidenceReturnPositiveExamples`. The copy keeps that example module out
of the import closure. Some proof closures in `verify-lean.sh` refuse example
controls that are not on an allowlist. `RestrictedEvidenceExamples` is on that
list, and `FutureEvidenceReturnPositiveExamples` is not.

The module states profile facts only. It states no positive map, no erasing
equation, and no associativity law.

Placement. This module extends the existing FutureEvidence family and adds no
new family to the flat `MinervaOrder` tree. It is a leaf after
`FutureEvidenceReturnKernel` and `FutureEvidenceCut`. As in the other modules of
the family, the namespace is `FutureEvidence` followed by the rest of the module
name.
-/

namespace MinervaOrder.FutureEvidence.DiscardChart

open CategoryTheory

universe u

variable {C : Type u} [Category.{u} C] {A X Y : C ⥤ Type u}

/-! ## Thin and safe profiles -/

/-- A thin profile has at most one value at every future arrow. -/
def Thin {c : C} (R : Behavior A c) : Prop :=
  ∀ (d : C) (f : c ⟶ d), (R.app f).card ≤ 1

/-- A safe profile: a displayed value at an endpoint forces the restriction to its return. -/
def Safe (π : X ⟶ A) {c : C} (R : Behavior A c) : Prop :=
  ∀ (d : C) (f : c ⟶ d) (x : X.obj d), π.app d x ∈ R.app f →
    R.restrict f = Behavior.pure (π.app d x)

/-- Restriction along the identity arrow is the identity. -/
theorem restrict_id {c : C} (R : Behavior A c) : R.restrict (𝟙 c) = R :=
  Behavior.ext fun d g => by simp [Behavior.restrict]

/-- Restriction along a composite is iterated restriction. -/
theorem restrict_comp {c d e : C} (R : Behavior A c) (f : c ⟶ d) (g : d ⟶ e) :
    R.restrict (f ≫ g) = (R.restrict f).restrict g :=
  Behavior.ext fun d' k => by simp [Behavior.restrict, Category.assoc]

/-- The current component of a restriction is the component at the arrow. -/
theorem restrict_current {c d : C} (R : Behavior A c) (f : c ⟶ d) :
    (R.restrict f).app (𝟙 d) = R.app f := by
  simp [Behavior.restrict]

/-- World restriction keeps safety. -/
theorem safe_restrict (π : X ⟶ A) {c d : C} (R : Behavior A c) (h : c ⟶ d) (hR : Safe π R) :
    Safe π (R.restrict h) := by
  intro e f x hx
  have := hR _ (h ≫ f) x hx
  apply Behavior.ext
  intro e' g
  have := congrArg (fun S : Behavior A e => S.app g) this
  simpa [Behavior.restrict, Category.assoc] using this

/-- A profile inside a safe profile is safe. -/
theorem safe_of_included (π : X ⟶ A) {c : C} {S R : Behavior A c} (sub : S.Included R)
    (hR : Safe π R) : Safe π S := by
  intro d f x hx
  have hr := hR _ f x (sub d f hx)
  apply Behavior.ext
  intro e g
  apply Finset.Subset.antisymm
  · intro b hb
    have : b ∈ (R.restrict f).app g := sub e (f ≫ g) hb
    rw [hr] at this
    exact this
  · intro b hb
    have hb' := (Behavior.pure_app_mem _ g b).mp hb
    subst hb'
    exact S.transport f g hx

/-- A safe profile with a displayed current value is the return of that value. -/
theorem Safe.eq_pure {π : X ⟶ A} {c : C} {R : Behavior A c} (hR : Safe π R) (x : X.obj c)
    (hx : π.app c x ∈ R.app (𝟙 c)) : R = Behavior.pure (π.app c x) := by
  have same := hR c (𝟙 c) x hx
  rwa [restrict_id] at same

/-- Every return is safe for every display. -/
theorem safe_pure (π : X ⟶ A) {c : C} (a : A.obj c) : Safe π (Behavior.pure (B := A) a) := by
  intro d f x hx
  rw [Behavior.restrict_pure]
  rw [Behavior.pure_app_mem] at hx
  rw [hx]

/-- The empty profile is safe for every display. -/
theorem safe_empty (π : X ⟶ A) (c : C) : Safe π (Behavior.empty (B := A) (c := c)) :=
  fun _ _ _ hx => absurd hx (Finset.notMem_empty _)

/-- For the identity display, a safe profile is thin. -/
theorem thin_of_safe {c : C} (R : Behavior A c) (h : Safe (𝟙 A) R) : Thin R := by
  intro d f
  rw [Finset.card_le_one]
  intro a ha b hb
  have e1 := congrArg (fun S : Behavior A d => S.app (𝟙 d)) (h _ f a ha)
  have e2 := congrArg (fun S : Behavior A d => S.app (𝟙 d)) (h _ f b hb)
  simp only [Behavior.restrict, Category.comp_id, Behavior.pure_current, NatTrans.id_app,
    types_id_apply] at e1 e2
  have : a ∈ ({b} : Finset (A.obj d)) := by rw [← e2, e1]; exact Finset.mem_singleton_self a
  exact Finset.mem_singleton.mp this

/-- For the identity display, a thin profile is safe. -/
theorem safe_of_thin {c : C} (R : Behavior A c) (h : Thin R) : Safe (𝟙 A) R := by
  intro d f x hx
  apply Behavior.ext
  intro e g
  have mem : A.map g x ∈ R.app (f ≫ g) := R.transport f g hx
  have card := h _ (f ≫ g)
  change R.app (f ≫ g) = (Behavior.pure ((𝟙 A : A ⟶ A).app d x)).app g
  rw [Finset.card_le_one] at card
  apply Finset.ext
  intro b
  rw [Behavior.pure_app_mem]
  constructor
  · intro hb
    simpa using card b hb _ mem
  · intro hb
    rw [hb]
    simpa using mem

/-- For the identity display, safety is thinness. -/
theorem safe_id_iff_thin {c : C} (R : Behavior A c) : Safe (𝟙 A) R ↔ Thin R :=
  ⟨thin_of_safe R, safe_of_thin R⟩

/-- A thin profile with a current value is a return. -/
theorem thin_current_eq_pure {c : C} (R : Behavior A c) (h : Thin R) (a : A.obj c)
    (ha : a ∈ R.app (𝟙 c)) : R = Behavior.pure a :=
  Safe.eq_pure (safe_of_thin R h) a ha

/-- Every return is thin. -/
theorem thin_pure {c : C} (a : A.obj c) : Thin (Behavior.pure (B := A) a) :=
  thin_of_safe _ (safe_pure (𝟙 A) a)

/-- Thin profiles are the returns and the thin profiles with an empty current component. -/
theorem thin_iff_return_or_delayed {c : C} (R : Behavior A c) :
    Thin R ↔ (∃ a, R = Behavior.pure a) ∨ (Thin R ∧ R.app (𝟙 c) = ∅) := by
  constructor
  · intro h
    rcases (R.app (𝟙 c)).eq_empty_or_nonempty with empty | ⟨a, ha⟩
    · exact Or.inr ⟨h, empty⟩
    · exact Or.inl ⟨a, thin_current_eq_pure R h a ha⟩
  · rintro (⟨a, rfl⟩ | ⟨h, _⟩)
    · exact thin_pure a
    · exact h

/-- A profile is thin exactly when, at every arrow, the component is nonempty exactly when
the restriction is a return. -/
theorem thin_iff_nonempty_iff_return {c : C} (R : Behavior A c) :
    Thin R ↔
      ∀ (d : C) (f : c ⟶ d), (R.app f).Nonempty ↔ ∃ a, R.restrict f = Behavior.pure a := by
  constructor
  · intro h d f
    constructor
    · rintro ⟨a, ha⟩
      exact ⟨a, safe_of_thin R h _ f a ha⟩
    · rintro ⟨a, same⟩
      refine ⟨a, ?_⟩
      rw [← restrict_current, same, Behavior.pure_current]
      exact Finset.mem_singleton_self a
  · intro h d f
    rcases (R.app f).eq_empty_or_nonempty with empty | nonempty
    · rw [empty]
      exact Nat.zero_le _
    · obtain ⟨a, same⟩ := (h d f).mp nonempty
      rw [← restrict_current, same, Behavior.pure_current, Finset.card_singleton]

/-- The current component is nonempty exactly when the profile is a return, if and only if
the current component is empty or the profile is a return. -/
theorem current_iff_empty_or_return {c : C} (R : Behavior A c) :
    ((R.app (𝟙 c)).Nonempty ↔ ∃ a, R = Behavior.pure a) ↔
      (R.app (𝟙 c) = ∅ ∨ ∃ a, R = Behavior.pure a) := by
  constructor
  · intro h
    rcases (R.app (𝟙 c)).eq_empty_or_nonempty with empty | nonempty
    · exact Or.inl empty
    · exact Or.inr (h.mp nonempty)
  · rintro (empty | ⟨a, same⟩)
    · constructor
      · intro nonempty
        rw [empty] at nonempty
        exact absurd nonempty Finset.not_nonempty_empty
      · rintro ⟨b, rfl⟩
        rw [Behavior.pure_current] at empty
        exact absurd empty (Finset.singleton_ne_empty b)
    · constructor
      · intro _
        exact ⟨a, same⟩
      · intro _
        refine ⟨a, ?_⟩
        rw [same, Behavior.pure_current]
        exact Finset.mem_singleton_self a

/-! ## The certificate as an equality of cosieves -/

/-- The arrows where a displayed value is present. -/
def valueCosieve (π : X ⟶ A) {c : C} (R : Behavior A c) : Cosieve c where
  arrows {d} f := ∃ x : X.obj d, π.app d x ∈ R.app f
  closed {d e f} g := by
    rintro ⟨x, hx⟩
    refine ⟨X.map g x, ?_⟩
    rw [π.naturality_apply]
    exact R.transport f g hx

/-- The arrows where the restriction is a displayed return. -/
def returnCosieve (π : X ⟶ A) {c : C} (R : Behavior A c) : Cosieve c where
  arrows {d} f := ∃ x : X.obj d, R.restrict f = Behavior.pure (π.app d x)
  closed {d e f} g := by
    rintro ⟨x, hx⟩
    refine ⟨X.map g x, ?_⟩
    rw [restrict_comp, hx, Behavior.restrict_pure, π.naturality_apply]

/-- The return cosieve is inside the value cosieve. -/
theorem returnCosieve_le (π : X ⟶ A) {c d : C} (R : Behavior A c) (f : c ⟶ d) :
    (returnCosieve π R).arrows f → (valueCosieve π R).arrows f := by
  rintro ⟨x, hx⟩
  refine ⟨x, ?_⟩
  rw [← restrict_current, hx, Behavior.pure_current]
  exact Finset.mem_singleton_self _

/-- Safety is the equality of the value and return cosieves. -/
theorem safe_iff_cosieve_eq (π : X ⟶ A) {c : C} (R : Behavior A c) :
    Safe π R ↔ valueCosieve π R = returnCosieve π R := by
  constructor
  · intro h
    apply Cosieve.ext
    intro d f
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨x, h _ f x hx⟩
    · exact returnCosieve_le π R f
  · intro same d f x hx
    have arrow : (returnCosieve π R).arrows f := by
      rw [← same]
      exact ⟨x, hx⟩
    obtain ⟨y, hy⟩ := arrow
    have member := hx
    rw [← restrict_current, hy, Behavior.pure_current, Finset.mem_singleton] at member
    rw [hy, member]

/-- The value cosieve of a restriction is the restriction of the value cosieve. -/
theorem valueCosieve_restrict (π : X ⟶ A) {c d : C} (R : Behavior A c) (h : c ⟶ d) :
    valueCosieve π (R.restrict h) = (valueCosieve π R).restrict h :=
  Cosieve.ext fun _ _ => Iff.rfl

/-- The return cosieve of a restriction is the restriction of the return cosieve. -/
theorem returnCosieve_restrict (π : X ⟶ A) {c d : C} (R : Behavior A c) (h : c ⟶ d) :
    returnCosieve π (R.restrict h) = (returnCosieve π R).restrict h := by
  apply Cosieve.ext
  intro e g
  change (∃ x, (R.restrict h).restrict g = _) ↔ (∃ x, R.restrict (h ≫ g) = _)
  rw [restrict_comp]

/-! ## Coverage laws need the current component only -/

/-- By persistence, every future component is nonempty exactly when the current one is. -/
theorem forall_nonempty_iff_current {c : C} (S : Behavior Y c) :
    (∀ (d : C) (f : c ⟶ d), (S.app f).Nonempty) ↔ (S.app (𝟙 c)).Nonempty := by
  constructor
  · intro h
    exact h c (𝟙 c)
  · rintro ⟨y, hy⟩ d f
    exact ⟨Y.map f y, by simpa only [Category.id_comp] using S.transport (𝟙 c) f hy⟩

/-- The projected output of a return kernel is the return exactly when its current component
is nonempty. -/
theorem projection_eq_pure_iff_current {π : X ⟶ A} {ρ : Y ⟶ A}
    (h : ReturnDisplay.Kernel π ρ) (c : C) (x : X.obj c) :
    (h.map.app c x).map ρ = Behavior.pure (π.app c x) ↔ ((h.map.app c x).app (𝟙 c)).Nonempty :=
  (h.projection_eq_pure_iff c x).trans (forall_nonempty_iff_current _)

/-- A return fibre is inhabited at every future endpoint exactly when it is inhabited now. -/
theorem return_future_iff_current (π : X ⟶ A) {c : C} (R : Behavior A c) :
    (∀ (d : C) (f : c ⟶ d), ∃ x : X.obj d, R.restrict f = Behavior.pure (π.app d x)) ↔
      ∃ x : X.obj c, R = Behavior.pure (π.app c x) := by
  constructor
  · intro h
    obtain ⟨x, hx⟩ := h c (𝟙 c)
    exact ⟨x, by rwa [restrict_id] at hx⟩
  · rintro ⟨x, rfl⟩ d f
    exact ⟨X.map f x, by rw [Behavior.restrict_pure, π.naturality_apply]⟩

/-! ## Two-world pins -/

open RestrictedEvidence.Examples (World merging step)

/-- The value of world `0` maps to `false`; `true` has no predecessor. -/
def injection : World ⥤ Type := ComposableArrows.mk₁ (↾fun _ : Unit ↦ false)

open scoped Classical in
/-- The profile that holds `b` after the arrow and nothing at world `0`. -/
noncomputable def late (b : Bool) : Behavior injection 0 where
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

/-- P1: the return of the current value. -/
noncomputable def p1 : Behavior injection 0 := Behavior.pure (B := injection) (c := 0) ()

/-- P2: the current value, and `true` after the arrow. -/
noncomputable def p2 : Behavior injection 0 := p1.union (late true)

/-- P3: nothing now, and `true` after the arrow. -/
noncomputable def p3 : Behavior injection 0 := late true

/-- The merge profile: both Booleans now, the single value after the arrow. A local copy of
the mixed profile of `FutureEvidenceReturnPositiveExamples`. -/
noncomputable def merge : Behavior merging 0 := (Behavior.pure false).union (Behavior.pure true)

/-- After the arrow the merge profile is the return of the single value. -/
theorem merge_step : merge.restrict step = Behavior.pure (B := merging) (c := 1) () := by
  rw [merge, Behavior.restrict_union, Behavior.restrict_pure, Behavior.restrict_pure]
  change (Behavior.pure (B := merging) (c := 1) ()).union (Behavior.pure (B := merging) (c := 1) ()) = _
  exact Behavior.union_self _

/-- A late value is absent at world `0`. -/
theorem late_current (b : Bool) : (late b).app (𝟙 (0 : World)) = ∅ := by
  simp only [late]
  rw [dif_neg (by decide)]

/-- A late value is present after the arrow. -/
theorem late_step (b : Bool) : (late b).app step = {b} := by
  change (if h : (1 : World) ≤ 1 then {injection.map (homOfLE h) b} else ∅) = {b}
  rw [dif_pos le_rfl]
  have arrow : (homOfLE (le_rfl : (1 : World) ≤ 1)) = 𝟙 1 := Subsingleton.elim _ _
  rw [arrow, Functor.map_id_apply]
  rfl

/-- P1 is thin. -/
theorem p1_thin : Thin p1 := thin_pure _

/-- P3 is thin. -/
theorem p3_thin : Thin p3 := by
  intro d f
  simp only [p3, late]
  split_ifs
  · exact (Finset.card_singleton _).le
  · exact Nat.zero_le _

/-- P3 is a delayed thin profile: it is not a return. -/
theorem p3_not_return : ¬ ∃ a, p3 = Behavior.pure a := by
  rintro ⟨a, same⟩
  have current := congrArg (fun R : Behavior injection 0 => R.app (𝟙 0)) same
  change (late true).app (𝟙 0) = _ at current
  rw [late_current, Behavior.pure_current] at current
  exact Finset.empty_ne_singleton a current

/-- P2 is not thin: it holds two values after the arrow. -/
theorem p2_not_thin : ¬ Thin p2 := by
  intro h
  have card := h _ step
  have hfalse : false ∈ p2.app step := by
    apply (CurrentGenerated.mem_union_iff _ _ _ _).mpr
    left
    exact (Behavior.pure_app_mem _ _ _).mpr rfl
  have htrue : true ∈ p2.app step := by
    apply (CurrentGenerated.mem_union_iff _ _ _ _).mpr
    right
    rw [late_step]
    exact Finset.mem_singleton_self _
  rw [Finset.card_le_one] at card
  exact Bool.noConfusion (card false hfalse true htrue)

/-- The merge profile is not thin: it holds two values now. -/
theorem merge_not_thin : ¬ Thin merge := by
  intro h
  have card := h _ (𝟙 (0 : World))
  have hfalse : false ∈ merge.app (𝟙 0) :=
    (CurrentGenerated.mem_union_iff _ _ _ _).mpr
      (Or.inl (by rw [Behavior.pure_current]; exact Finset.mem_singleton_self _))
  have htrue : true ∈ merge.app (𝟙 0) :=
    (CurrentGenerated.mem_union_iff _ _ _ _).mpr
      (Or.inr (by rw [Behavior.pure_current]; exact Finset.mem_singleton_self _))
  rw [Finset.card_le_one] at card
  exact Bool.noConfusion (card false hfalse true htrue)

/-- P3 has its return arrow after the step and not at the identity. -/
theorem p3_returnCosieve :
    (returnCosieve (𝟙 injection) p3).arrows step ∧
      ¬ (returnCosieve (𝟙 injection) p3).arrows (𝟙 (0 : World)) := by
  constructor
  · refine ⟨true, safe_of_thin p3 p3_thin _ step true ?_⟩
    change true ∈ (late true).app step
    rw [late_step]
    exact Finset.mem_singleton_self _
  · rintro ⟨a, same⟩
    exact p3_not_return ⟨a, by rwa [restrict_id] at same⟩

/-- Like P3, the merge profile returns after the step and not at the identity. It is not safe. -/
theorem merge_returnCosieve :
    (returnCosieve (𝟙 merging) merge).arrows step ∧
      ¬ (returnCosieve (𝟙 merging) merge).arrows (𝟙 (0 : World)) ∧
        ¬ Safe (𝟙 merging) merge := by
  refine ⟨⟨(), merge_step⟩, ?_, ?_⟩
  · rintro ⟨a, same⟩
    rw [restrict_id] at same
    exact merge_not_thin (same ▸ thin_pure _)
  · intro h
    exact merge_not_thin (thin_of_safe _ h)

end MinervaOrder.FutureEvidence.DiscardChart

/-- info: 'MinervaOrder.FutureEvidence.DiscardChart.Thin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DiscardChart.Thin

/-- info: 'MinervaOrder.FutureEvidence.DiscardChart.Safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DiscardChart.Safe

/-- info: 'MinervaOrder.FutureEvidence.DiscardChart.restrict_id' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DiscardChart.restrict_id

/-- info: 'MinervaOrder.FutureEvidence.DiscardChart.restrict_comp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DiscardChart.restrict_comp

/-- info: 'MinervaOrder.FutureEvidence.DiscardChart.restrict_current' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DiscardChart.restrict_current

/-- info: 'MinervaOrder.FutureEvidence.DiscardChart.safe_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DiscardChart.safe_restrict

/-- info: 'MinervaOrder.FutureEvidence.DiscardChart.safe_of_included' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DiscardChart.safe_of_included

/-- info: 'MinervaOrder.FutureEvidence.DiscardChart.Safe.eq_pure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DiscardChart.Safe.eq_pure

/-- info: 'MinervaOrder.FutureEvidence.DiscardChart.safe_pure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DiscardChart.safe_pure

/-- info: 'MinervaOrder.FutureEvidence.DiscardChart.safe_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DiscardChart.safe_empty

/-- info: 'MinervaOrder.FutureEvidence.DiscardChart.thin_of_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DiscardChart.thin_of_safe

/-- info: 'MinervaOrder.FutureEvidence.DiscardChart.safe_of_thin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DiscardChart.safe_of_thin

/-- info: 'MinervaOrder.FutureEvidence.DiscardChart.safe_id_iff_thin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DiscardChart.safe_id_iff_thin

/-- info: 'MinervaOrder.FutureEvidence.DiscardChart.thin_current_eq_pure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DiscardChart.thin_current_eq_pure

/-- info: 'MinervaOrder.FutureEvidence.DiscardChart.thin_pure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DiscardChart.thin_pure

/-- info: 'MinervaOrder.FutureEvidence.DiscardChart.thin_iff_return_or_delayed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DiscardChart.thin_iff_return_or_delayed

/-- info: 'MinervaOrder.FutureEvidence.DiscardChart.thin_iff_nonempty_iff_return' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DiscardChart.thin_iff_nonempty_iff_return

/-- info: 'MinervaOrder.FutureEvidence.DiscardChart.current_iff_empty_or_return' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DiscardChart.current_iff_empty_or_return

/-- info: 'MinervaOrder.FutureEvidence.DiscardChart.valueCosieve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DiscardChart.valueCosieve

/-- info: 'MinervaOrder.FutureEvidence.DiscardChart.returnCosieve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DiscardChart.returnCosieve

/-- info: 'MinervaOrder.FutureEvidence.DiscardChart.returnCosieve_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DiscardChart.returnCosieve_le

/-- info: 'MinervaOrder.FutureEvidence.DiscardChart.safe_iff_cosieve_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DiscardChart.safe_iff_cosieve_eq

/-- info: 'MinervaOrder.FutureEvidence.DiscardChart.valueCosieve_restrict' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DiscardChart.valueCosieve_restrict

/-- info: 'MinervaOrder.FutureEvidence.DiscardChart.returnCosieve_restrict' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DiscardChart.returnCosieve_restrict

/-- info: 'MinervaOrder.FutureEvidence.DiscardChart.forall_nonempty_iff_current' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DiscardChart.forall_nonempty_iff_current

/-- info: 'MinervaOrder.FutureEvidence.DiscardChart.projection_eq_pure_iff_current' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DiscardChart.projection_eq_pure_iff_current

/-- info: 'MinervaOrder.FutureEvidence.DiscardChart.return_future_iff_current' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DiscardChart.return_future_iff_current

/-- info: 'MinervaOrder.FutureEvidence.DiscardChart.injection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DiscardChart.injection

/-- info: 'MinervaOrder.FutureEvidence.DiscardChart.late' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DiscardChart.late

/-- info: 'MinervaOrder.FutureEvidence.DiscardChart.p1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DiscardChart.p1

/-- info: 'MinervaOrder.FutureEvidence.DiscardChart.p2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DiscardChart.p2

/-- info: 'MinervaOrder.FutureEvidence.DiscardChart.p3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DiscardChart.p3

/-- info: 'MinervaOrder.FutureEvidence.DiscardChart.merge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DiscardChart.merge

/-- info: 'MinervaOrder.FutureEvidence.DiscardChart.merge_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DiscardChart.merge_step

/-- info: 'MinervaOrder.FutureEvidence.DiscardChart.late_current' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DiscardChart.late_current

/-- info: 'MinervaOrder.FutureEvidence.DiscardChart.late_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DiscardChart.late_step

/-- info: 'MinervaOrder.FutureEvidence.DiscardChart.p1_thin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DiscardChart.p1_thin

/-- info: 'MinervaOrder.FutureEvidence.DiscardChart.p3_thin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DiscardChart.p3_thin

/-- info: 'MinervaOrder.FutureEvidence.DiscardChart.p3_not_return' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DiscardChart.p3_not_return

/-- info: 'MinervaOrder.FutureEvidence.DiscardChart.p2_not_thin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DiscardChart.p2_not_thin

/-- info: 'MinervaOrder.FutureEvidence.DiscardChart.merge_not_thin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DiscardChart.merge_not_thin

/-- info: 'MinervaOrder.FutureEvidence.DiscardChart.p3_returnCosieve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DiscardChart.p3_returnCosieve

/-- info: 'MinervaOrder.FutureEvidence.DiscardChart.merge_returnCosieve' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DiscardChart.merge_returnCosieve
