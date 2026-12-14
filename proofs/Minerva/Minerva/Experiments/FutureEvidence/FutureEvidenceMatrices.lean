import MinervaOrder.FutureEvidenceLoci

/-!
# Finite native relation-matrix composition from middle-value loci

This realizes composition of represented matrices at all future endpoints.
It does not assume finite argument fibres or claim the free-hom graph
isomorphism without its separate pointwise-finiteness hypothesis.
-/

namespace MinervaOrder.FutureEvidence.Seeds

open CategoryTheory RestrictedEvidence


universe u

variable {W : Type u} [Preorder W] {A B D E : W ⥤ Type u} {root : W}

/-- Keep the actual product-display fibre explicit during elaboration. -/
def cell (A B : W ⥤ Type u) {w : W} (a : A.obj w) (b : B.obj w) :
    (product A B).obj w := (a, b)

def Seed.fst (s : Seed (product A B) root) : Seed A root :=
  ⟨s.birth, s.after, s.value.1⟩

def Seed.snd (s : Seed (product A B) root) : Seed B root :=
  ⟨s.birth, s.after, s.value.2⟩

theorem Seed.reaches_pair (s : Seed (product A B) root) (w : W)
    (a : A.obj w) (b : B.obj w) :
    s.Reaches w (cell A B a b) ↔ ∃ h : s.birth ≤ w,
      move A h s.value.1 = a ∧ move B h s.value.2 = b := by
  change (∃ h : s.birth ≤ w, (move A h s.value.1, move B h s.value.2) = (a, b)) ↔ _
  simp only [Prod.mk.injEq]

def composePair (s : Seed (product A B) root) (t : Seed (product B D) root)
    (locus : Locus s.snd t.fst) : List (Seed (product A D) root) :=
  locus.basis.map fun m => ⟨m.birth, s.after.trans m.left,
    (move A m.left s.value.1, move D m.right t.value.2)⟩

theorem composePair_realizes (s : Seed (product A B) root) (t : Seed (product B D) root)
    (locus : Locus s.snd t.fst) {w : W} (f : root ⟶ w)
    (a : A.obj w) (d : D.obj w) :
    cell A D a d ∈ (denote (composePair s t locus)).app f ↔
      ∃ b : B.obj w, s.Reaches w (cell A B a b) ∧ t.Reaches w (cell B D b d) := by
  rw [mem_denote]
  constructor
  · rintro ⟨out, member, reaches⟩
    obtain ⟨m, _, rfl⟩ := List.mem_map.mp member
    obtain ⟨h, ha, hd⟩ := (Seed.reaches_pair _ w a d).mp reaches
    change move A h (move A m.left s.value.1) = a at ha
    change move D h (move D m.right t.value.2) = d at hd
    rw [move_move] at ha hd
    refine ⟨move B (m.left.trans h) s.value.2,
      (s.reaches_pair w _ _).mpr ⟨m.left.trans h, ha, rfl⟩,
      (t.reaches_pair w _ _).mpr ⟨m.right.trans h, ?_, hd⟩⟩
    have same := congrArg (move B h) m.same
    change move B h (move B m.left s.value.2) =
      move B h (move B m.right t.value.1) at same
    change move B (m.right.trans h) t.value.1 = move B (m.left.trans h) s.value.2
    rw [move_move, move_move] at same
    exact same.symm
  · rintro ⟨b, sr, tr⟩
    obtain ⟨hs, ha, hb⟩ := (s.reaches_pair w a b).mp sr
    obtain ⟨ht, hc, hd⟩ := (t.reaches_pair w b d).mp tr
    obtain ⟨m, hm, h⟩ := (locus.cover w hs ht).mp (hb.trans hc.symm)
    refine ⟨_, List.mem_map.mpr ⟨m, hm, rfl⟩, ?_⟩
    apply (Seed.reaches_pair _ w a d).mpr
    refine ⟨h, ?_, ?_⟩
    · change move A h (move A m.left s.value.1) = a
      rw [move_move]
      exact ha
    · change move D h (move D m.right t.value.2) = d
      rw [move_move]
      exact hd

def compose (loci : LocusProvider B root) (p : List (Seed (product A B) root))
    (q : List (Seed (product B D) root)) : List (Seed (product A D) root) :=
  p.flatMap fun s => q.flatMap fun t => composePair s t (loci s.snd t.fst)

/-- Every endpoint is covered; a future merge need not occur at the union of births. -/
theorem compose_realizes (loci : LocusProvider B root)
    (p : List (Seed (product A B) root)) (q : List (Seed (product B D) root))
    {w : W} (f : root ⟶ w) (a : A.obj w) (d : D.obj w) :
    cell A D a d ∈ (denote (compose loci p q)).app f ↔
      ∃ b : B.obj w, cell A B a b ∈ (denote p).app f ∧ cell B D b d ∈ (denote q).app f := by
  have member : cell A D a d ∈ (denote (compose loci p q)).app f ↔
      ∃ s ∈ p, ∃ t ∈ q, cell A D a d ∈ (denote (composePair s t (loci s.snd t.fst))).app f := by
    simp only [mem_denote, compose, List.mem_flatMap]
    aesop
  rw [member]
  simp_rw [composePair_realizes]
  simp only [mem_denote]
  aesop

theorem compose_length (loci : LocusProvider B root)
    (p : List (Seed (product A B) root)) (q : List (Seed (product B D) root)) :
    (compose loci p q).length =
      (p.map fun s => (q.map fun t => (loci s.snd t.fst).basis.length).sum).sum := by
  simp [compose, composePair, List.length_flatMap]

/-- Association may change operational lists while preserving their full native meaning. -/
theorem compose_associative (middleB : LocusProvider B root) (middleD : LocusProvider D root)
    (p : List (Seed (product A B) root)) (q : List (Seed (product B D) root))
    (r : List (Seed (product D E) root)) :
    denote (compose middleD (compose middleB p q) r) =
      denote (compose middleB p (compose middleD q r)) := by
  apply Behavior.ext
  intro w f
  apply Finset.ext
  intro pair
  obtain ⟨a, e⟩ := pair
  change (cell A E a e ∈ _) ↔ (cell A E a e ∈ _)
  simp_rw [compose_realizes]
  aesop

end MinervaOrder.FutureEvidence.Seeds

/-- info: 'MinervaOrder.FutureEvidence.Seeds.Seed.reaches_pair' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Seeds.Seed.reaches_pair

/-- info: 'MinervaOrder.FutureEvidence.Seeds.composePair_realizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Seeds.composePair_realizes

/-- info: 'MinervaOrder.FutureEvidence.Seeds.compose_realizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Seeds.compose_realizes

/-- info: 'MinervaOrder.FutureEvidence.Seeds.compose_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Seeds.compose_length

/-- info: 'MinervaOrder.FutureEvidence.Seeds.compose_associative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Seeds.compose_associative
