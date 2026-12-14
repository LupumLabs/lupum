import MinervaOrder.IntuitionisticCompletion
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum

/-!
# Finite filtrations with singleton known worlds

Known identities never share a block. Immediate edges are imaged before
reachability is computed, preserving exact closed rows. Anonymous blocks
agree on the selected formulas; filtered paths need not lift backwards.
-/

namespace MinervaOrder.Intuitionistic.Completion.Filtration

universe u v

variable {Known : Type u} {Atom : Type v} {P : Exploration Known Atom}
  (C : Completion P) {m : ℕ} (formulas : Fin m → Formula Atom)

noncomputable def profile (world : C.World) : Fin m → Bool := by
  classical
  exact fun i => decide (C.model.Forces ⟨world⟩ (formulas i))

noncomputable def tag (world : C.World) : Known ⊕ (Fin m → Bool) := by
  classical
  exact if known : ∃ k, C.embed k = world then .inl (Classical.choose known)
  else .inr (profile C formulas world)

theorem tag_eq_known_iff (world : C.World) (known : Known) :
    tag C formulas world = .inl known ↔ C.embed known = world := by
  classical
  unfold tag
  split
  · rename_i found
    have selected := Classical.choose_spec found
    simp only [Sum.inl.injEq]
    constructor
    · rintro rfl; exact selected
    · intro equal
      exact C.embed.injective (selected.trans equal.symm)
  · rename_i absent
    simp only [Sum.inr_ne_inl, false_iff]
    exact fun equal => absent ⟨known, equal⟩

theorem tag_known (known : Known) : tag C formulas (C.embed known) = .inl known :=
  (tag_eq_known_iff C formulas _ known).mpr rfl

abbrev World := Set.range (tag C formulas)

noncomputable def project (world : C.World) : World C formulas :=
  ⟨tag C formulas world, world, rfl⟩

theorem project_surjective : Function.Surjective (project C formulas) := by
  rintro ⟨_, world, rfl⟩
  exact ⟨world, rfl⟩

theorem project_eq_known_iff (world : C.World) (known : Known) :
    project C formulas world = project C formulas (C.embed known) ↔ world = C.embed known := by
  constructor
  · intro equal
    have tags := congrArg Subtype.val equal
    change tag C formulas world = tag C formulas (C.embed known) at tags
    rw [tag_known] at tags
    exact ((tag_eq_known_iff C formulas world known).mp tags).symm
  · rintro rfl; rfl

noncomputable def embed : Known ↪ World C formulas where
  toFun known := project C formulas (C.embed known)
  inj' := fun _ _ equal => C.embed.injective ((project_eq_known_iff C formulas _ _).mp equal)

noncomputable instance [Fintype Known] : Fintype (World C formulas) := Fintype.ofFinite _

theorem card_bound [Fintype Known] : Fintype.card (World C formulas) ≤ Fintype.card Known + 2 ^ m := by
  calc
    Fintype.card (World C formulas) ≤ Fintype.card (Known ⊕ (Fin m → Bool)) :=
      Fintype.card_le_of_injective Subtype.val Subtype.val_injective
    _ = Fintype.card Known + 2 ^ m := by simp

theorem uniform {first second : C.World}
    (equal : project C formulas first = project C formulas second) (i : Fin m) :
    C.model.Forces ⟨first⟩ (formulas i) ↔ C.model.Forces ⟨second⟩ (formulas i) := by
  classical
  by_cases known : ∃ k, C.embed k = second
  · obtain ⟨k, rfl⟩ := known
    have same := (project_eq_known_iff C formulas first k).mp equal
    rw [same]
  · have firstAnonymous : ¬∃ k, C.embed k = first := by
      rintro ⟨k, rfl⟩
      have same := (project_eq_known_iff C formulas second k).mp equal.symm
      exact known ⟨k, same.symm⟩
    have tags := congrArg Subtype.val equal
    change tag C formulas first = tag C formulas second at tags
    simp only [tag, firstAnonymous, known, dite_false, Sum.inr.injEq] at tags
    have entry := congrFun tags i
    simpa only [profile, Bool.decide_iff] using Bool.eq_iff_iff.mp entry

def system : Spine.LTS (World C formulas) Unit where
  step source _ target := ∃ first second, project C formulas first = source ∧
    project C formulas second = target ∧ C.system.step first () second

theorem step (first second : C.World) (edge : C.system.step first () second) :
    (system C formulas).step (project C formulas first) () (project C formulas second) :=
  ⟨first, second, rfl, rfl, edge⟩

theorem reach {first second : C.World} (path : C.system.Reach first second) :
    (system C formulas).Reach (project C formulas first) (project C formulas second) := by
  induction path with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ move ih =>
    obtain ⟨label, edge⟩ := move
    cases label
    exact Spine.LTS.Reach.tail ih (step C formulas _ _ edge)

theorem closed_row (known : Known) (closed : P.closed known) (target : World C formulas) :
    (system C formulas).step (embed C formulas known) () target ↔
      ∃ next, P.system.step known () next ∧ embed C formulas next = target := by
  constructor
  · rintro ⟨first, second, source, destination, edge⟩
    have same := (project_eq_known_iff C formulas first known).mp source
    subst first
    obtain ⟨next, recorded, rfl⟩ := C.closed known closed second edge
    exact ⟨next, recorded, destination⟩
  · rintro ⟨next, recorded, rfl⟩
    exact step C formulas _ _ (C.steps recorded)

theorem reach_forces {first second : C.World}
    (path : (system C formulas).Reach (project C formulas first) (project C formulas second))
    (i : Fin m) : C.model.Forces ⟨first⟩ (formulas i) → C.model.Forces ⟨second⟩ (formulas i) := by
  have transfer : ∀ {source target}, (system C formulas).Reach source target →
      ∀ x y, project C formulas x = source → project C formulas y = target →
        C.model.Forces ⟨x⟩ (formulas i) → C.model.Forces ⟨y⟩ (formulas i) := by
    intro source target reachable
    induction reachable with
    | refl =>
      intro x y hx hy
      exact (uniform C formulas (hx.trans hy.symm) i).mp
    | tail _ move ih =>
      obtain ⟨label, a, b, ha, hb, edge⟩ := move
      cases label
      intro x y hx hy forced
      have atSource := ih x a hx ha forced
      have atTarget := C.model.forces_mono (formulas i) (Spine.LTS.Reach.single edge) atSource
      exact (uniform C formulas (hb.trans hy.symm) i).mp atTarget
  exact transfer path first second rfl rfl

omit C in
/-- Every atom is retained, including atoms absent from the queried formula. -/
structure Adequate (formulas : Fin m → Formula Atom) : Prop where
  atoms : ∀ a, Formula.atom a ∈ Set.range formulas
  conjunction : ∀ {φ ψ}, Formula.and φ ψ ∈ Set.range formulas →
    φ ∈ Set.range formulas ∧ ψ ∈ Set.range formulas
  disjunction : ∀ {φ ψ}, Formula.or φ ψ ∈ Set.range formulas →
    φ ∈ Set.range formulas ∧ ψ ∈ Set.range formulas
  implication : ∀ {φ ψ}, Formula.imp φ ψ ∈ Set.range formulas →
    φ ∈ Set.range formulas ∧ ψ ∈ Set.range formulas

def atoms (a : Atom) (target : World C formulas) : Prop :=
  ∃ world, project C formulas world = target ∧ C.model.Forces ⟨world⟩ (.atom a)

theorem atoms_project (adequate : Adequate formulas) (a : Atom) (world : C.World) :
    atoms C formulas a (project C formulas world) ↔ C.model.Forces ⟨world⟩ (.atom a) := by
  obtain ⟨i, selected⟩ := adequate.atoms a
  constructor
  · rintro ⟨other, equal, forced⟩
    rw [← selected] at forced ⊢
    exact (uniform C formulas equal i).mp forced
  · intro forced; exact ⟨world, rfl, forced⟩

theorem atoms_persistent (adequate : Adequate formulas) (a : Atom) :
    (system C formulas).Persistent (atoms C formulas a) := by
  intro source target path forced
  obtain ⟨first, rfl⟩ := project_surjective C formulas source
  obtain ⟨second, rfl⟩ := project_surjective C formulas target
  rw [atoms_project C formulas adequate] at forced ⊢
  obtain ⟨i, selected⟩ := adequate.atoms a
  rw [← selected] at forced ⊢
  exact reach_forces C formulas path i forced

def model (adequate : Adequate formulas) : Model (SpineFrame.World (system C formulas)) Atom :=
  SpineFrame.model (system C formulas) (atoms C formulas) (atoms_persistent C formulas adequate)

noncomputable def completion (adequate : Adequate formulas) : Completion P where
  World := World C formulas
  system := system C formulas
  model := model C formulas adequate
  embed := embed C formulas
  steps edge := step C formulas _ _ (C.steps edge)
  atoms known a := (atoms_project C formulas adequate a (C.embed known)).trans (C.atoms known a)
  closed known closed target edge := (closed_row C formulas known closed target).mp edge

noncomputable instance [Fintype Known] (adequate : Adequate formulas) :
    Fintype (completion C formulas adequate).World := inferInstanceAs (Fintype (World C formulas))

theorem forces_iff (adequate : Adequate formulas) {φ : Formula Atom}
    (selected : φ ∈ Set.range formulas) (world : C.World) :
    (model C formulas adequate).Forces ⟨project C formulas world⟩ φ ↔
      C.model.Forces ⟨world⟩ φ := by
  induction φ generalizing world with
  | atom a => exact atoms_project C formulas adequate a world
  | bot => exact Iff.rfl
  | and φ ψ ihφ ihψ =>
    obtain ⟨left, right⟩ := adequate.conjunction selected
    exact and_congr (ihφ left world) (ihψ right world)
  | or φ ψ ihφ ihψ =>
    obtain ⟨left, right⟩ := adequate.disjunction selected
    exact or_congr (ihφ left world) (ihψ right world)
  | imp φ ψ ihφ ihψ =>
    obtain ⟨left, right⟩ := adequate.implication selected
    constructor
    · intro forced ⟨future⟩ path antecedent
      exact (ihψ right future).mp
        (forced ⟨project C formulas future⟩ (reach C formulas path)
          ((ihφ left future).mpr antecedent))
    · intro forced ⟨future⟩ path antecedent
      obtain ⟨other, rfl⟩ := project_surjective C formulas future
      obtain ⟨i, equal⟩ := selected
      have atFuture : C.model.Forces ⟨other⟩ (.imp φ ψ) := by
        rw [← equal] at forced ⊢
        exact reach_forces C formulas path i forced
      exact (ihψ right other).mpr
        (C.model.modus_ponens atFuture ((ihφ left other).mp antecedent))

theorem completion_forces_iff (adequate : Adequate formulas) {φ : Formula Atom}
    (selected : φ ∈ Set.range formulas) (known : Known) :
    (completion C formulas adequate).Forces known φ ↔ C.Forces known φ :=
  forces_iff C formulas adequate selected (C.embed known)

/-- Failure of negation needs a reachable witness for `φ`, not a profile for `φ.neg`. -/
theorem not_negation (adequate : Adequate formulas) {φ : Formula Atom}
    (selected : φ ∈ Set.range formulas) (known : Known) (failure : ¬C.Forces known φ.neg) :
    ¬(completion C formulas adequate).Forces known φ.neg := by
  classical
  change ¬(∀ future, C.system.Reach (C.embed known) future.state →
    C.model.Forces future φ → False) at failure
  push Not at failure
  obtain ⟨⟨future⟩, path, forced, _⟩ := failure
  intro negation
  exact negation ⟨project C formulas future⟩ (reach C formulas path)
    ((forces_iff C formulas adequate selected future).mpr forced)

omit C in
theorem forces_iff_finite [Fintype Known] (adequate : Adequate formulas)
    {φ : Formula Atom} (selected : φ ∈ Set.range formulas) (known : Known) :
    P.Forces known φ ↔ ∀ (D : Completion P) [Fintype D.World],
      Fintype.card D.World ≤ Fintype.card Known + 2 ^ m → D.Forces known φ := by
  constructor
  · intro stable D _ _; exact stable D
  · intro finite C
    exact (completion_forces_iff C formulas adequate selected known).mp
      (finite (completion C formulas adequate) (card_bound C formulas))

omit C in
theorem not_forces_iff_finite [Fintype Known] (adequate : Adequate formulas)
    {φ : Formula Atom} (selected : φ ∈ Set.range formulas) (known : Known) :
    P.NotForces known φ ↔ ∀ (D : Completion P) [Fintype D.World],
      Fintype.card D.World ≤ Fintype.card Known + 2 ^ m → ¬D.Forces known φ := by
  constructor
  · intro stable D _ _; exact stable D
  · intro finite C forced
    exact finite (completion C formulas adequate) (card_bound C formulas)
      ((completion_forces_iff C formulas adequate selected known).mpr forced)

omit C in
theorem forces_negation_iff_finite [Fintype Known] (adequate : Adequate formulas)
    {φ : Formula Atom} (selected : φ ∈ Set.range formulas) (known : Known) :
    P.Forces known φ.neg ↔ ∀ (D : Completion P) [Fintype D.World],
      Fintype.card D.World ≤ Fintype.card Known + 2 ^ m → D.Forces known φ.neg := by
  classical
  constructor
  · intro stable D _ _; exact stable D
  · intro finite C
    by_contra failure
    exact not_negation C formulas adequate selected known failure
      (finite (completion C formulas adequate) (card_bound C formulas))

end MinervaOrder.Intuitionistic.Completion.Filtration

/-- info: 'MinervaOrder.Intuitionistic.Completion.Filtration.tag_eq_known_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Completion.Filtration.tag_eq_known_iff

/-- info: 'MinervaOrder.Intuitionistic.Completion.Filtration.tag_known' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Completion.Filtration.tag_known

/-- info: 'MinervaOrder.Intuitionistic.Completion.Filtration.project_surjective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Completion.Filtration.project_surjective

/-- info: 'MinervaOrder.Intuitionistic.Completion.Filtration.project_eq_known_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Completion.Filtration.project_eq_known_iff

/-- info: 'MinervaOrder.Intuitionistic.Completion.Filtration.card_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Completion.Filtration.card_bound

/-- info: 'MinervaOrder.Intuitionistic.Completion.Filtration.uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Completion.Filtration.uniform

/-- info: 'MinervaOrder.Intuitionistic.Completion.Filtration.step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Completion.Filtration.step

/-- info: 'MinervaOrder.Intuitionistic.Completion.Filtration.reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Completion.Filtration.reach

/-- info: 'MinervaOrder.Intuitionistic.Completion.Filtration.closed_row' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Completion.Filtration.closed_row

/-- info: 'MinervaOrder.Intuitionistic.Completion.Filtration.reach_forces' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Completion.Filtration.reach_forces

/-- info: 'MinervaOrder.Intuitionistic.Completion.Filtration.atoms_project' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Completion.Filtration.atoms_project

/-- info: 'MinervaOrder.Intuitionistic.Completion.Filtration.atoms_persistent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Completion.Filtration.atoms_persistent

/-- info: 'MinervaOrder.Intuitionistic.Completion.Filtration.forces_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Completion.Filtration.forces_iff

/-- info: 'MinervaOrder.Intuitionistic.Completion.Filtration.completion_forces_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Completion.Filtration.completion_forces_iff

/-- info: 'MinervaOrder.Intuitionistic.Completion.Filtration.not_negation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Completion.Filtration.not_negation

/-- info: 'MinervaOrder.Intuitionistic.Completion.Filtration.forces_iff_finite' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Completion.Filtration.forces_iff_finite

/-- info: 'MinervaOrder.Intuitionistic.Completion.Filtration.not_forces_iff_finite' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Completion.Filtration.not_forces_iff_finite

/-- info: 'MinervaOrder.Intuitionistic.Completion.Filtration.forces_negation_iff_finite' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Completion.Filtration.forces_negation_iff_finite
