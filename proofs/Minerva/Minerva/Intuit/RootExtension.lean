import Minerva.Intuit.FiniteFuture

/-! A fresh root reaches itself and a complete future-closed old set. Old
worlds retain their futures. Copy, clone, and birth refer to this old prefix;
they do not assert freshness against worlds forgotten before the prefix. -/

namespace Minerva.Intuit.RootExtension

open MinervaOrder.Intuitionistic
open MinervaOrder.ResidualReindexing

universe u a

variable {W : Type u} {Atom : Type a} [Preorder W]

inductive World (U : UpperSet W)
  | root
  | old (world : W)

private def Access (U : UpperSet W) : World U → World U → Prop
  | .root, .root => True
  | .root, .old w => w ∈ U
  | .old _, .root => False
  | .old w, .old v => w ≤ v

instance (U : UpperSet W) : Preorder (World U) where
  le := Access U
  le_refl x := by
    cases x with
    | root => trivial
    | old w => exact le_rfl
  le_trans x y z first second := by
    cases x with
    | root =>
        cases y with
        | root => exact second
        | old y =>
            cases z with
            | root => exact False.elim second
            | old z => exact U.upper second first
    | old x =>
        cases y with
        | root => exact False.elim first
        | old y =>
            cases z with
            | root => exact False.elim second
            | old z => exact first.trans second

@[simp] theorem root_le_old_iff (U : UpperSet W) (w : W) :
    (World.root : World U) ≤ .old w ↔ w ∈ U := Iff.rfl

@[simp] theorem old_le_old_iff (U : UpperSet W) (w v : W) :
    (World.old w : World U) ≤ .old v ↔ w ≤ v := Iff.rfl

@[simp] theorem not_old_le_root (U : UpperSet W) (w : W) :
    ¬(World.old w : World U) ≤ .root := id

def oldEmbedding (U : UpperSet W) : W →o World U where
  toFun := World.old
  monotone' _ _ extension := extension

theorem oldEmbedding_uplift (U : UpperSet W) : UpLift (oldEmbedding U) := by
  intro w q future
  cases q with
  | root => exact False.elim future
  | old v => exact ⟨v, future, rfl⟩

def model (N : Model W Atom) (U : UpperSet W) (S : Set Atom)
    (persistent : ∀ atom, atom ∈ S → ∀ w, w ∈ U → N.Forces w (.atom atom)) :
    Model (World U) Atom where
  valuation atom :=
    ⟨{world | match OrderDual.ofDual world with
      | .root => atom ∈ S
      | .old w => N.Forces w (.atom atom)}, by
      intro x y future truth
      cases x with
      | root =>
          cases y with
          | root => exact truth
          | old y => exact persistent atom truth y future
      | old x =>
          cases y with
          | root => exact False.elim future
          | old y => exact N.forces_mono (.atom atom) future truth⟩

variable (N : Model W Atom) (U : UpperSet W) (S : Set Atom)
variable (persistent : ∀ atom, atom ∈ S → ∀ w, w ∈ U → N.Forces w (.atom atom))

theorem old_forces_iff (w : W) (φ : Formula Atom) :
    (model N U S persistent).Forces (.old w) φ ↔ N.Forces w φ := by
  exact (forcingExact_of_atoms_uplift N (model N U S persistent) (oldEmbedding U)
    (fun _ _ => Iff.rfl) (oldEmbedding_uplift U) w φ).symm

theorem old_sameTheory (w : W) :
    SameTheory (model N U S persistent) N (.old w) w :=
  old_forces_iff N U S persistent w

theorem finite_root_cone (finite : (U : Set W).Finite) :
    (Set.Ici (World.root : World U)).Finite := by
  have cone : Set.Ici (World.root : World U) =
      insert World.root (World.old '' (U : Set W)) := by
    ext x
    cases x <;> simp [Set.mem_Ici]
  rw [cone]
  exact (finite.image World.old).insert World.root

/-- Collapse is a map of futures when the old candidate has exactly the
root's old futures together with itself. -/
def collapse (u : W) (cone : Set.Ici u = insert u (U : Set W)) : World U →o W where
  toFun
    | .root => u
    | .old w => w
  monotone' x y future := by
    cases x with
    | root =>
        cases y with
        | root => exact le_rfl
        | old y =>
            have member : y ∈ Set.Ici u := by
              rw [cone]
              exact Set.mem_insert_of_mem u future
            exact member
    | old x =>
        cases y with
        | root => exact False.elim future
        | old y => exact future

theorem collapse_uplift (u : W) (cone : Set.Ici u = insert u (U : Set W)) :
    UpLift (collapse U u cone) := by
  intro x y future
  cases x with
  | root =>
      have member : y ∈ insert u (U : Set W) := by
        rw [← cone]
        exact future
      rcases Set.mem_insert_iff.mp member with same | member
      · exact ⟨.root, le_rfl, same.symm⟩
      · exact ⟨.old y, member, rfl⟩
  | old x => exact ⟨.old y, future, rfl⟩

/-- Sufficiency uses collapse and forcing transport; it needs no finiteness
or logical reduction assumption. -/
theorem root_sameTheory_of_cone (u : W)
    (atoms : ∀ a, a ∈ S ↔ N.Forces u (.atom a))
    (cone : Set.Ici u = insert u (U : Set W)) :
    SameTheory (model N U S persistent) N .root u := by
  have agreement : AtomicAgreement (model N U S persistent) N (collapse U u cone) := by
    intro x atom
    cases x with
    | root => exact atoms atom
    | old w => exact Iff.rfl
  exact forcingExact_of_atoms_uplift (model N U S persistent) N (collapse U u cone)
    agreement (collapse_uplift U u cone) .root

theorem root_sameTheory_iff (u : W) (finiteU : (U : Set W).Finite)
    (finiteCone : (Set.Ici u).Finite) (reduced : LogicallyReduced N) :
    SameTheory (model N U S persistent) N .root u ↔
      (∀ a, a ∈ S ↔ N.Forces u (.atom a)) ∧
        Set.Ici u = insert u (U : Set W) := by
  constructor
  · intro same
    refine ⟨fun atom => same (.atom atom), ?_⟩
    have oldFuture : (U : Set W) ⊆ Set.Ici u := by
      intro z member
      have included : theory N u ⊆ theory N z := by
        intro φ forced
        exact (old_forces_iff N U S persistent z φ).mp
          ((model N U S persistent).forces_mono φ
            (show World.root ≤ World.old z from member) ((same φ).mpr forced))
      obtain ⟨z', future, sameOld⟩ :=
        (theory_subset_iff_future_sameTheory N N u z finiteCone).mp included
      exact (reduced sameOld) ▸ future
    apply Set.Subset.antisymm
    · intro z future
      have included : theory (model N U S persistent) .root ⊆ theory N z := by
        intro φ forced
        exact N.forces_mono φ future ((same φ).mp forced)
      obtain ⟨x, extension, matching⟩ :=
        (theory_subset_iff_future_sameTheory (model N U S persistent) N .root z
          (finite_root_cone U finiteU)).mp included
      cases x with
      | root =>
          have equal : u = z := reduced (fun φ => (same φ).symm.trans (matching φ))
          exact Set.mem_insert_iff.mpr (Or.inl equal.symm)
      | old x =>
          have equal : x = z := reduced (fun φ =>
            (old_forces_iff N U S persistent x φ).symm.trans (matching φ))
          exact Set.mem_insert_of_mem u (equal ▸ extension)
    · intro z member
      rcases Set.mem_insert_iff.mp member with rfl | member
      · exact le_rfl
      · exact oldFuture member
  · rintro ⟨atoms, cone⟩
    exact root_sameTheory_of_cone N U S persistent u atoms cone

theorem root_copy_iff (u : W) (member : u ∈ U) (finiteU : (U : Set W).Finite)
    (reduced : LogicallyReduced N) :
    SameTheory (model N U S persistent) N .root u ↔
      (∀ a, a ∈ S ↔ N.Forces u (.atom a)) ∧ Set.Ici u = (U : Set W) := by
  rw [root_sameTheory_iff N U S persistent u finiteU
    (finiteU.subset (U.upper.Ici_subset member)) reduced, Set.insert_eq_of_mem member]

private theorem cone_insert_iff_punctured (u : W) (outside : u ∉ U) :
    Set.Ici u = insert u (U : Set W) ↔ Set.Ici u \ {u} = (U : Set W) := by
  constructor
  · intro cone
    rw [cone]
    ext z
    constructor
    · rintro ⟨member, different⟩
      rcases Set.mem_insert_iff.mp member with same | member
      · exact False.elim (different same)
      · exact member
    · intro member
      exact ⟨Set.mem_insert_of_mem u member, fun same => outside (same ▸ member)⟩
  · intro punctured
    ext z
    constructor
    · intro future
      by_cases same : z = u
      · exact Set.mem_insert_iff.mpr (Or.inl same)
      · apply Set.mem_insert_of_mem
        rw [← punctured]
        exact ⟨future, same⟩
    · intro member
      rcases Set.mem_insert_iff.mp member with rfl | member
      · exact le_rfl
      · exact (show z ∈ Set.Ici u \ {u} by rw [punctured]; exact member).1

theorem root_clone_iff (u : W) (outside : u ∉ U) (finiteU : (U : Set W).Finite)
    (finiteCone : (Set.Ici u).Finite) (reduced : LogicallyReduced N) :
    SameTheory (model N U S persistent) N .root u ↔
      (∀ a, a ∈ S ↔ N.Forces u (.atom a)) ∧ Set.Ici u \ {u} = (U : Set W) := by
  rw [root_sameTheory_iff N U S persistent u finiteU finiteCone reduced,
    cone_insert_iff_punctured U u outside]

/-- Birth excludes every old candidate in this prefix. -/
theorem root_birth_iff (finiteU : (U : Set W).Finite)
    (finiteCones : ∀ u : W, (Set.Ici u).Finite) (reduced : LogicallyReduced N) :
    (∀ u, ¬SameTheory (model N U S persistent) N .root u) ↔
      ∀ u, ¬((∀ a, a ∈ S ↔ N.Forces u (.atom a)) ∧
        Set.Ici u = insert u (U : Set W)) := by
  constructor
  · intro birth u candidate
    exact birth u ((root_sameTheory_iff N U S persistent u finiteU (finiteCones u) reduced).mpr
      candidate)
  · intro excluded u same
    exact excluded u ((root_sameTheory_iff N U S persistent u finiteU (finiteCones u) reduced).mp
      same)

/-- Dominance characterizes a child copy only when the supplied old set is
the union of complete child cones. -/
theorem root_sameTheory_iff_dominant_child (children : Set W)
    (complete : (U : Set W) = ⋃ c ∈ children, Set.Ici c)
    (u : W) (child : u ∈ children) (finiteU : (U : Set W).Finite)
    (reduced : LogicallyReduced N) :
    SameTheory (model N U S persistent) N .root u ↔
      (∀ a, a ∈ S ↔ N.Forces u (.atom a)) ∧ ∀ c ∈ children, u ≤ c := by
  have member : u ∈ U := by
    change u ∈ (U : Set W)
    rw [complete]
    exact Set.mem_iUnion.mpr ⟨u, Set.mem_iUnion.mpr ⟨child, le_rfl⟩⟩
  rw [root_copy_iff N U S persistent u member finiteU reduced]
  apply and_congr_right
  intro _
  constructor
  · intro cone c childC
    have memberC : c ∈ U := by
      change c ∈ (U : Set W)
      rw [complete]
      exact Set.mem_iUnion.mpr ⟨c, Set.mem_iUnion.mpr ⟨childC, le_rfl⟩⟩
    change c ∈ (U : Set W) at memberC
    rw [← cone] at memberC
    exact memberC
  · intro dominates
    ext z
    constructor
    · intro future
      exact U.upper future member
    · intro memberZ
      rw [complete] at memberZ
      obtain ⟨c, memberZ⟩ := Set.mem_iUnion.mp memberZ
      obtain ⟨childC, future⟩ := Set.mem_iUnion.mp memberZ
      exact (dominates c childC).trans future

end Minerva.Intuit.RootExtension

/-- info: 'Minerva.Intuit.RootExtension.root_le_old_iff' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Intuit.RootExtension.root_le_old_iff
/-- info: 'Minerva.Intuit.RootExtension.old_le_old_iff' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Intuit.RootExtension.old_le_old_iff
/-- info: 'Minerva.Intuit.RootExtension.not_old_le_root' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Intuit.RootExtension.not_old_le_root
/-- info: 'Minerva.Intuit.RootExtension.oldEmbedding_uplift' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Intuit.RootExtension.oldEmbedding_uplift
/-- info: 'Minerva.Intuit.RootExtension.old_forces_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.RootExtension.old_forces_iff
/-- info: 'Minerva.Intuit.RootExtension.old_sameTheory' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.RootExtension.old_sameTheory
/-- info: 'Minerva.Intuit.RootExtension.finite_root_cone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.RootExtension.finite_root_cone
/-- info: 'Minerva.Intuit.RootExtension.collapse_uplift' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Intuit.RootExtension.collapse_uplift
/-- info: 'Minerva.Intuit.RootExtension.root_sameTheory_of_cone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.RootExtension.root_sameTheory_of_cone
/-- info: 'Minerva.Intuit.RootExtension.root_sameTheory_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.RootExtension.root_sameTheory_iff
/-- info: 'Minerva.Intuit.RootExtension.root_copy_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.RootExtension.root_copy_iff
/-- info: 'Minerva.Intuit.RootExtension.root_clone_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.RootExtension.root_clone_iff
/-- info: 'Minerva.Intuit.RootExtension.root_birth_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.RootExtension.root_birth_iff
/-- info: 'Minerva.Intuit.RootExtension.root_sameTheory_iff_dominant_child' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.RootExtension.root_sameTheory_iff_dominant_child
