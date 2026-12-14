import MinervaOrder.FutureEvidenceLoci

/-!
# Restricting represented evidence to a later root

Union of finite worlds is abstracted as a semilattice join. New seeds are
transported forward to the join of their actual birth and the new root. The
theorems concern every future component, including births outside any profile.
-/

namespace MinervaOrder.FutureEvidence.Seeds

open CategoryTheory

universe u

variable {W : Type u} [SemilatticeSup W] {B : W ⥤ Type u} {root : W}

def Seed.atRoot (s : Seed B root) (target : W) : Seed B target :=
  ⟨s.birth ⊔ target, le_sup_right, move B le_sup_left s.value⟩

theorem Seed.reaches_atRoot (s : Seed B root) {target w : W} (later : target ≤ w)
    (b : B.obj w) : (s.atRoot target).Reaches w b ↔ s.Reaches w b := by
  constructor
  · rintro ⟨h, same⟩
    have after : s.birth ≤ w := le_sup_left.trans h
    refine ⟨after, ?_⟩
    change move B h (move B le_sup_left s.value) = b at same
    rwa [move_move] at same
  · rintro ⟨h, same⟩
    refine ⟨sup_le h later, ?_⟩
    change move B (sup_le h later) (move B le_sup_left s.value) = b
    rw [move_move]
    exact same

def atRoot (p : List (Seed B root)) (target : W) : List (Seed B target) :=
  p.map fun s => s.atRoot target

theorem atRoot_realizes (p : List (Seed B root)) {target : W} (later : root ≤ target) :
    denote (atRoot p target) = (denote p).restrict (homOfLE later) := by
  apply Behavior.ext
  intro w f
  ext b
  change b ∈ (denote (atRoot p target)).app f ↔
    b ∈ (denote p).app (homOfLE later ≫ f)
  simp only [mem_denote, atRoot, List.mem_map]
  constructor
  · rintro ⟨s', ⟨s, hs, rfl⟩, reaches⟩
    exact ⟨s, hs, (s.reaches_atRoot (leOfHom f) b).mp reaches⟩
  · rintro ⟨s, hs, reaches⟩
    exact ⟨s.atRoot target, ⟨s, hs, rfl⟩,
      (s.reaches_atRoot (leOfHom f) b).mpr reaches⟩

theorem nativeMeet_restrict (R Q : Behavior B root) {target : W} (f : root ⟶ target) :
    (nativeMeet R Q).restrict f = nativeMeet (R.restrict f) (Q.restrict f) := rfl

/-- Basis choices may differ after restriction; their native meanings agree. -/
theorem intersect_atRoot (loci : LocusProvider B root) {target : W}
    (targetLoci : LocusProvider B target) (later : root ≤ target)
    (p q : List (Seed B root)) :
    denote (atRoot (intersect loci p q) target) =
      denote (intersect targetLoci (atRoot p target) (atRoot q target)) := by
  rw [atRoot_realizes _ later, intersect_realizes, nativeMeet_restrict,
    intersect_realizes, atRoot_realizes _ later, atRoot_realizes _ later]

end MinervaOrder.FutureEvidence.Seeds

/-- info: 'MinervaOrder.FutureEvidence.Seeds.Seed.reaches_atRoot' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Seeds.Seed.reaches_atRoot

/-- info: 'MinervaOrder.FutureEvidence.Seeds.atRoot_realizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Seeds.atRoot_realizes

/-- info: 'MinervaOrder.FutureEvidence.Seeds.nativeMeet_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Seeds.nativeMeet_restrict

/-- info: 'MinervaOrder.FutureEvidence.Seeds.intersect_atRoot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Seeds.intersect_atRoot
