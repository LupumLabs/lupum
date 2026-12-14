import MinervaOrder.FutureEvidenceSeeds

/-!
# Typed future equality loci realize finite intersection

The certificate covers every future endpoint. Its basis carries actual typed
equalities. The list operation retains all seed occurrences and basis entries;
only native denotation forgets multiplicity and order. Certificates here are
semantic data, not an algorithm inferring them for arbitrary displays.
-/

namespace MinervaOrder.FutureEvidence.Seeds

open CategoryTheory

universe u

variable {W : Type u} [Preorder W] {B : W ⥤ Type u} {root : W}

noncomputable def nativeMeet (R Q : Behavior B root) : Behavior B root := by
  classical
  refine ⟨fun f => R.app f ∩ Q.app f, ?_⟩
  intro w z f g b hb
  exact Finset.mem_inter.mpr
    ⟨R.transport f g (Finset.mem_inter.mp hb).1,
      Q.transport f g (Finset.mem_inter.mp hb).2⟩

structure Match (s t : Seed B root) where
  birth : W
  left : s.birth ≤ birth
  right : t.birth ≤ birth
  same : move B left s.value = move B right t.value

def Match.seed {s t : Seed B root} (m : Match s t) : Seed B root :=
  ⟨m.birth, s.after.trans m.left, move B m.left s.value⟩

structure Locus (s t : Seed B root) where
  basis : List (Match s t)
  cover : ∀ (w : W) (hs : s.birth ≤ w) (ht : t.birth ≤ w),
    move B hs s.value = move B ht t.value ↔ ∃ m ∈ basis, m.birth ≤ w

def Locus.output {s t : Seed B root} (locus : Locus s t) : List (Seed B root) :=
  locus.basis.map Match.seed

theorem Locus.mem_output {s t : Seed B root} (locus : Locus s t)
    {w : W} (f : root ⟶ w) (b : B.obj w) :
    b ∈ (denote locus.output).app f ↔ s.Reaches w b ∧ t.Reaches w b := by
  rw [mem_denote]
  constructor
  · rintro ⟨seed, member, h, hb⟩
    obtain ⟨m, _, rfl⟩ := List.mem_map.mp member
    change move B h (move B m.left s.value) = b at hb
    rw [move_move] at hb
    refine ⟨⟨m.left.trans h, hb⟩, ⟨m.right.trans h, ?_⟩⟩
    calc
      move B (m.right.trans h) t.value = move B h (move B m.right t.value) :=
        (move_move B m.right h t.value).symm
      _ = move B h (move B m.left s.value) := congrArg (move B h) m.same.symm
      _ = b := by rw [move_move]; exact hb
  · rintro ⟨⟨hs, hb⟩, ⟨ht, hc⟩⟩
    obtain ⟨m, hm, h⟩ := (locus.cover w hs ht).mp (hb.trans hc.symm)
    refine ⟨m.seed, List.mem_map.mpr ⟨m, hm, rfl⟩, h, ?_⟩
    change move B h (move B m.left s.value) = b
    rw [move_move]
    exact hb

theorem Locus.realizes {s t : Seed B root} (locus : Locus s t) :
    denote locus.output = nativeMeet s.trajectory t.trajectory := by
  classical
  apply Behavior.ext
  intro w f
  ext b
  simpa only [nativeMeet, Finset.mem_inter, Seed.mem_trajectory] using
    locus.mem_output f b

/-- Every exact finite trajectory intersection supplies a finite equality basis. -/
theorem finite_basis_of_intersection {s t : Seed B root} (p : List (Seed B root))
    (realizes : denote p = nativeMeet s.trajectory t.trajectory) :
    (∀ k ∈ p, ∃ (hs : s.birth ≤ k.birth) (ht : t.birth ≤ k.birth),
      move B hs s.value = move B ht t.value) ∧
    (∀ (w : W) (hs : s.birth ≤ w) (ht : t.birth ≤ w),
      move B hs s.value = move B ht t.value ↔ ∃ k ∈ p, k.birth ≤ w) := by
  classical
  have sound : ∀ k ∈ p, s.Reaches k.birth k.value ∧ t.Reaches k.birth k.value := by
    intro k hk
    have member := (mem_denote p (homOfLE k.after) k.value).mpr ⟨k, hk, seed_at_birth k⟩
    rw [realizes] at member
    simpa only [nativeMeet, Finset.mem_inter, Seed.mem_trajectory] using member
  constructor
  · intro k hk
    obtain ⟨⟨hs, hb⟩, ⟨ht, hc⟩⟩ := sound k hk
    exact ⟨hs, ht, hb.trans hc.symm⟩
  · intro w hs ht
    constructor
    · intro equal
      have member : move B hs s.value ∈ (denote p).app (homOfLE (s.after.trans hs)) := by
        rw [realizes]
        apply Finset.mem_inter.mpr
        exact ⟨(s.mem_trajectory _ _).mpr ⟨hs, rfl⟩,
          (t.mem_trajectory _ _).mpr ⟨ht, equal.symm⟩⟩
      obtain ⟨k, hk, h, _⟩ := (mem_denote p _ _).mp member
      exact ⟨k, hk, h⟩
    · rintro ⟨k, hk, h⟩
      obtain ⟨⟨hu, hb⟩, ⟨hv, hc⟩⟩ := sound k hk
      calc
        move B hs s.value = move B h (move B hu s.value) :=
          (move_move B hu h s.value).symm
        _ = move B h (move B hv t.value) := congrArg (move B h) (hb.trans hc.symm)
        _ = move B ht t.value := move_move B hv h t.value

/-- The provider is a separate admission capability, not a method-name promise. -/
abbrev LocusProvider (B : W ⥤ Type u) (root : W) :=
  ∀ s t : Seed B root, Locus s t

def intersect (loci : LocusProvider B root) (p q : List (Seed B root)) :
    List (Seed B root) :=
  p.flatMap fun s => q.flatMap fun t => (loci s t).output

theorem intersect_realizes (loci : LocusProvider B root) (p q : List (Seed B root)) :
    denote (intersect loci p q) = nativeMeet (denote p) (denote q) := by
  classical
  apply Behavior.ext
  intro w f
  ext b
  have member : b ∈ (denote (intersect loci p q)).app f ↔
      ∃ s ∈ p, ∃ t ∈ q, b ∈ (denote (loci s t).output).app f := by
    simp only [mem_denote, intersect, List.mem_flatMap]
    aesop
  rw [member]
  simp_rw [Locus.mem_output]
  simp only [nativeMeet, Finset.mem_inter, mem_denote]
  aesop

/-- An exact count of emitted occurrences, before any optional normalization. -/
theorem intersect_length (loci : LocusProvider B root) (p q : List (Seed B root)) :
    (intersect loci p q).length =
      (p.map fun s => (q.map fun t => (loci s t).basis.length).sum).sum := by
  simp [intersect, List.length_flatMap, Locus.output]

theorem intersect_respects_denotation (loci : LocusProvider B root)
    {p p' q q' : List (Seed B root)} (hp : denote p = denote p')
    (hq : denote q = denote q') :
    denote (intersect loci p q) = denote (intersect loci p' q') := by
  rw [intersect_realizes, intersect_realizes, hp, hq]

end MinervaOrder.FutureEvidence.Seeds

/-- info: 'MinervaOrder.FutureEvidence.Seeds.Locus.mem_output' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Seeds.Locus.mem_output

/-- info: 'MinervaOrder.FutureEvidence.Seeds.Locus.realizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Seeds.Locus.realizes

/-- info: 'MinervaOrder.FutureEvidence.Seeds.finite_basis_of_intersection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Seeds.finite_basis_of_intersection

/-- info: 'MinervaOrder.FutureEvidence.Seeds.intersect_realizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Seeds.intersect_realizes

/-- info: 'MinervaOrder.FutureEvidence.Seeds.intersect_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Seeds.intersect_length

/-- info: 'MinervaOrder.FutureEvidence.Seeds.intersect_respects_denotation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Seeds.intersect_respects_denotation
