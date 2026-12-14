import MinervaOrder.FutureEvidenceSeeds
import MinervaOrder.FutureEvidenceMonad

/-!
# Finite presentations by natural partial sections

An entry supplies a value only on its persistent activation domain. Finite
lists bound each native component without requiring finitely many births.
-/

namespace MinervaOrder.FutureEvidence.PartialSections

open CategoryTheory

universe u

variable {C : Type u} [Category.{u} C] {B D : C ⥤ Type u} {root : C}

structure Domain (root : C) where
  app : ∀ {w}, (root ⟶ w) → Prop
  transport : ∀ {w z} (f : root ⟶ w) (g : w ⟶ z), app f → app (f ≫ g)

def Domain.restrict (G : Domain root) {later : C} (f : root ⟶ later) : Domain later where
  app g := G.app (f ≫ g)
  transport g h active := by simpa only [Category.assoc] using G.transport (f ≫ g) h active

structure Entry (B : C ⥤ Type u) (root : C) where
  domain : Domain root
  value : ∀ {w} (f : root ⟶ w), domain.app f → B.obj w
  naturality : ∀ {w z} (f : root ⟶ w) (g : w ⟶ z) (active : domain.app f),
    B.map g (value f active) = value (f ≫ g) (domain.transport f g active)

theorem Entry.value_proof_irrel (s : Entry B root) {w : C} (f : root ⟶ w)
    (h k : s.domain.app f) : s.value f h = s.value f k := rfl

theorem Entry.value_congr (s : Entry B root) {w : C} {f g : root ⟶ w}
    (same : f = g) (h : s.domain.app f) (k : s.domain.app g) :
    s.value f h = s.value g k := by cases same; rfl

def Entry.restrict (s : Entry B root) {later : C} (f : root ⟶ later) : Entry B later where
  domain := s.domain.restrict f
  value g active := s.value (f ≫ g) active
  naturality g h active := by
    simpa only [Domain.restrict, Category.assoc] using s.naturality (f ≫ g) h active

def Entry.map (s : Entry B root) (θ : B ⟶ D) : Entry D root where
  domain := s.domain
  value f active := θ.app _ (s.value f active)
  naturality f g active := by
    rw [← θ.naturality_apply g, s.naturality f g active]

noncomputable def Entry.behavior (s : Entry B root) : Behavior B root := by
  classical
  refine ⟨fun f => if h : s.domain.app f then {s.value f h} else ∅, ?_⟩
  intro w z f g b member
  dsimp at member ⊢
  split_ifs at member with h
  · obtain rfl := Finset.mem_singleton.mp member
    rw [dif_pos (s.domain.transport f g h)]
    exact Finset.mem_singleton.mpr (s.naturality f g h)
  · exact False.elim (Finset.notMem_empty _ member)

@[simp]
theorem Entry.mem_behavior (s : Entry B root) {w : C} (f : root ⟶ w) (b : B.obj w) :
    b ∈ s.behavior.app f ↔ ∃ h : s.domain.app f, s.value f h = b := by
  classical
  by_cases h : s.domain.app f <;> simp [Entry.behavior, h, eq_comm]

theorem Entry.behavior_app_of_active (s : Entry B root) {w : C} (f : root ⟶ w)
    (active : s.domain.app f) : s.behavior.app f = {s.value f active} := by
  classical
  simp [Entry.behavior, active]

theorem Entry.behavior_restrict (s : Entry B root) {later : C} (f : root ⟶ later) :
    (s.restrict f).behavior = s.behavior.restrict f := rfl

/-- Once active, naturality fixes the entire future behavior from the current value. -/
theorem Entry.behavior_restrict_of_active (s : Entry B root) {later : C}
    (f : root ⟶ later) (active : s.domain.app f) :
    s.behavior.restrict f = Behavior.pure (s.value f active) := by
  apply Behavior.ext
  intro w g
  change s.behavior.app (f ≫ g) = {B.map g (s.value f active)}
  rw [s.behavior_app_of_active (f ≫ g) (s.domain.transport f g active),
    s.naturality f g active]

theorem Entry.card_behavior_le (s : Entry B root) {w : C} (f : root ⟶ w) :
    (s.behavior.app f).card ≤ 1 := by
  classical
  by_cases h : s.domain.app f <;> simp [Entry.behavior, h]

noncomputable def denote : List (Entry B root) → Behavior B root
  | [] => Behavior.empty
  | s :: p => s.behavior.union (denote p)

@[simp]
theorem mem_denote (p : List (Entry B root)) {w : C} (f : root ⟶ w) (b : B.obj w) :
    b ∈ (denote p).app f ↔ ∃ s ∈ p, ∃ h : s.domain.app f, s.value f h = b := by
  classical
  induction p with
  | nil => simp [denote, Behavior.empty]
  | cons s p ih =>
    simp only [denote, Behavior.union, Finset.mem_union, Entry.mem_behavior, ih]
    simp

theorem card_denote_le (p : List (Entry B root)) {w : C} (f : root ⟶ w) :
    ((denote p).app f).card ≤ p.length := by
  classical
  induction p with
  | nil => simp [denote, Behavior.empty]
  | cons s p ih =>
    change (s.behavior.app f ∪ (denote p).app f).card ≤ p.length + 1
    exact (Finset.card_union_le _ _).trans (by have := s.card_behavior_le f; omega)

theorem denote_append (p q : List (Entry B root)) :
    denote (p ++ q) = (denote p).union (denote q) := by
  classical
  apply Behavior.ext
  intro w f
  ext b
  simp only [mem_denote, List.mem_append, Behavior.union, Finset.mem_union]
  aesop

theorem denote_restrict (p : List (Entry B root)) {later : C} (f : root ⟶ later) :
    denote (p.map (fun s => s.restrict f)) = (denote p).restrict f := by
  classical
  apply Behavior.ext
  intro w g
  ext b
  simp only [mem_denote, List.mem_map, Behavior.restrict]
  constructor
  · rintro ⟨s, ⟨t, ht, rfl⟩, active, same⟩
    exact ⟨t, ht, active, same⟩
  · rintro ⟨s, hs, active, same⟩
    exact ⟨s.restrict f, ⟨s, hs, rfl⟩, active, same⟩

theorem denote_map (p : List (Entry B root)) (θ : B ⟶ D) :
    denote (p.map (fun s => s.map θ)) = (denote p).map θ := by
  classical
  apply Behavior.ext
  intro w f
  ext d
  simp only [mem_denote, List.mem_map, Behavior.map, Finset.mem_image]
  constructor
  · rintro ⟨s, ⟨t, ht, rfl⟩, active, same⟩
    exact ⟨t.value f active, ⟨t, ht, active, rfl⟩, same⟩
  · rintro ⟨b, ⟨s, hs, active, rfl⟩, same⟩
    exact ⟨s.map θ, ⟨s, hs, rfl⟩, active, same⟩

variable {C' : Type u} [Category.{u} C']

def Domain.precompose (J : C' ⥤ C) {c : C'} (G : Domain (J.obj c)) : Domain c where
  app f := G.app (J.map f)
  transport f g active := by
    rw [J.map_comp]
    exact G.transport (J.map f) (J.map g) active

def Entry.precompose (J : C' ⥤ C) {c : C'} (s : Entry B (J.obj c)) : Entry (J ⋙ B) c where
  domain := s.domain.precompose J
  value f active := s.value (J.map f) active
  naturality f g active := by
    exact (s.naturality (J.map f) (J.map g) active).trans
      (s.value_congr (J.map_comp f g).symm _ _)

/-- Ordinary reindexing is sound without inverse future lifting or injectivity. -/
theorem denote_precompose (J : C' ⥤ C) {c : C'} (p : List (Entry B (J.obj c))) :
    denote (p.map (fun s => s.precompose J)) = (denote p).precompose J := by
  classical
  induction p with
  | nil => rfl
  | cons s p ih =>
    apply Behavior.ext
    intro w f
    exact congrArg (fun tail : Finset (B.obj (J.obj w)) => s.behavior.app (J.map f) ∪ tail)
      (congrArg (fun R : Behavior (J ⋙ B) c => R.app f) ih)

section Seeds

variable {W : Type u} [Preorder W] {E : W ⥤ Type u} {r : W}

/-- The seed contains the actual active value; it does not choose a value encoding. -/
def Entry.toSeed (s : Entry E r) {later : W} (f : r ⟶ later)
    (active : s.domain.app f) : Seeds.Seed E later where
  birth := later
  after := le_refl later
  value := s.value f active

theorem Entry.toSeed_trajectory (s : Entry E r) {later : W} (f : r ⟶ later)
    (active : s.domain.app f) :
    (s.toSeed f active).trajectory = s.behavior.restrict f := by
  rw [s.behavior_restrict_of_active f active]
  apply Behavior.ext
  intro w g
  classical
  simp [Seeds.Seed.trajectory, Entry.toSeed, leOfHom g, Behavior.pure, Seeds.move]
  exact congrArg (fun h : later ⟶ w => E.map h (s.value f active)) (Subsingleton.elim _ _)

theorem Entry.toSeed_denote (s : Entry E r) {later : W} (f : r ⟶ later)
    (active : s.domain.app f) :
    Seeds.denote [s.toSeed f active] = s.behavior.restrict f := by
  apply Behavior.ext
  intro w g
  simp [Seeds.denote, Behavior.union, Behavior.empty, s.toSeed_trajectory f active]

def ofSeed (s : Seeds.Seed E r) : Entry E r where
  domain := {
    app {w} _ := s.birth ≤ w
    transport _ g active := active.trans (leOfHom g)
  }
  value _ active := Seeds.move E active s.value
  naturality _ g active := Seeds.move_move E active (leOfHom g) s.value

theorem ofSeed_behavior (s : Seeds.Seed E r) : (ofSeed s).behavior = s.trajectory := rfl

theorem denote_seeds (p : List (Seeds.Seed E r)) :
    denote (p.map ofSeed) = Seeds.denote p := by
  induction p with
  | nil => rfl
  | cons s p ih => exact congrArg (fun R => s.trajectory.union R) ih

end Seeds

end MinervaOrder.FutureEvidence.PartialSections

/-- info: 'MinervaOrder.FutureEvidence.PartialSections.Entry.value_proof_irrel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.PartialSections.Entry.value_proof_irrel

/-- info: 'MinervaOrder.FutureEvidence.PartialSections.Entry.value_congr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.PartialSections.Entry.value_congr

/-- info: 'MinervaOrder.FutureEvidence.PartialSections.Entry.mem_behavior' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.PartialSections.Entry.mem_behavior

/-- info: 'MinervaOrder.FutureEvidence.PartialSections.Entry.card_behavior_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.PartialSections.Entry.card_behavior_le

/-- info: 'MinervaOrder.FutureEvidence.PartialSections.mem_denote' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.PartialSections.mem_denote

/-- info: 'MinervaOrder.FutureEvidence.PartialSections.card_denote_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.PartialSections.card_denote_le

/-- info: 'MinervaOrder.FutureEvidence.PartialSections.denote_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.PartialSections.denote_append

/-- info: 'MinervaOrder.FutureEvidence.PartialSections.denote_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.PartialSections.denote_restrict

/-- info: 'MinervaOrder.FutureEvidence.PartialSections.denote_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.PartialSections.denote_map

/-- info: 'MinervaOrder.FutureEvidence.PartialSections.denote_precompose' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.PartialSections.denote_precompose

/-- info: 'MinervaOrder.FutureEvidence.PartialSections.ofSeed_behavior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.PartialSections.ofSeed_behavior

/-- info: 'MinervaOrder.FutureEvidence.PartialSections.denote_seeds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.PartialSections.denote_seeds

/-- info: 'MinervaOrder.FutureEvidence.PartialSections.Domain.restrict' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.PartialSections.Domain.restrict

/-- info: 'MinervaOrder.FutureEvidence.PartialSections.Entry.restrict' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.PartialSections.Entry.restrict

/-- info: 'MinervaOrder.FutureEvidence.PartialSections.Entry.map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.PartialSections.Entry.map

/-- info: 'MinervaOrder.FutureEvidence.PartialSections.Entry.behavior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.PartialSections.Entry.behavior

/-- info: 'MinervaOrder.FutureEvidence.PartialSections.Domain.precompose' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.PartialSections.Domain.precompose

/-- info: 'MinervaOrder.FutureEvidence.PartialSections.Entry.precompose' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.PartialSections.Entry.precompose

/-- info: 'MinervaOrder.FutureEvidence.PartialSections.ofSeed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.PartialSections.ofSeed

/-- info: 'MinervaOrder.FutureEvidence.PartialSections.Entry.behavior_app_of_active' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.PartialSections.Entry.behavior_app_of_active

/-- info: 'MinervaOrder.FutureEvidence.PartialSections.Entry.behavior_restrict' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.PartialSections.Entry.behavior_restrict

/-- info: 'MinervaOrder.FutureEvidence.PartialSections.Entry.behavior_restrict_of_active' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.PartialSections.Entry.behavior_restrict_of_active

/-- info: 'MinervaOrder.FutureEvidence.PartialSections.Entry.toSeed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.PartialSections.Entry.toSeed

/-- info: 'MinervaOrder.FutureEvidence.PartialSections.Entry.toSeed_trajectory' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.PartialSections.Entry.toSeed_trajectory

/-- info: 'MinervaOrder.FutureEvidence.PartialSections.Entry.toSeed_denote' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.PartialSections.Entry.toSeed_denote
