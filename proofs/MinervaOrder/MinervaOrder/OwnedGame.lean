import MinervaOrder.Spine

/-!
# The owned game: ranks, traps, and the local rule (S832 intake)

The question. The report asked whether one priced arena decides every named
equivalence of the strong spectrum, or whether each name needs its own game. Its answer
is that the shared object is not the arena but the owned attractor kernel with two
certificate rules, one per polarity, and that every public name keeps its own arena and
its own theorem. This module is the kernel half of that answer.

The model. The kernel is `Attractor`: an existential player reaches a target, chooses at
a vertex it owns, and forces through every successor at a vertex it does not. A rank is
the height of a derivation. A trap is a set of vertices the opponent can hold forever:
no target inside, closed under every owned move, with one escaping move at every
opponent vertex. A ranked set is a set with a rank that satisfies the local rule at every
member: the target, or one owned successor of lower rank, or every opponent successor of
lower rank.

What the module owns:

* ranks: every attracted vertex of a finite arena has a rank (`Attractor.exists_rank`),
  the rank of every attracted vertex is at most the vertex count
  (`attractor_rank_le_card`), and on the bisimulation arena the attractor rank of a pair
  is exactly twice its apartness rank (`arena_attractorAt_iff`), one choice and one
  force per round;
* the trap, the positive certificate of the kernel: a trap refutes attraction
  (`IsTrap.not_attractor`), the complement of the attractor is a trap
  (`isTrap_not_attractor`), so a vertex is unattracted exactly when a trap holds it
  (`not_attractor_iff_trap`); on the bisimulation arena a bisimulation lifts to a trap
  (`Bisimulation.isTrap`) and a trap holding a pair is bisimilarity of the pair
  (`trap_pair_iff_bisimilar`);
* the local rule, the negative certificate of the kernel: a ranked set is attracted
  within one step of its rank (`Ranked.attractorAt`), and on a finite arena the attractor
  with its least rank is a ranked set (`ranked_attractor`), so the checker that recomputes
  one owned successor or every opponent successor and a strict rank decrease never solves
  the game;
* the trace arena, a second named instance on the same kernel: every vertex is owned,
  the states are set pairs, a move reads one label through the image, and the target is
  a nonemptiness mismatch; the attractor from two singletons is exactly a word one state
  reads and the other does not (`trace_attractor_singleton`), a trap is a set-pair
  invariant (`isTrap_trace_iff`), and bisimilar states are never attracted
  (`Bisimilar.not_trace_attractor`);
* the carrier: the trace-equal pair the spine decided apart at rank two is unattracted
  on the trace arena and attracted on the bisimulation arena at rank exactly four
  (`Counter.two_arenas_one_kernel`).

Non-claims. No energy, price, or budget enters this module; the priced kernel is
`PricedArena`. No decision procedure is stated: the Rust audit extracts and checks
certificates at bounded size. No trace relation ships.
-/

namespace MinervaOrder.Spine

universe u v w

/-! ## Ranks -/

section Kernel

variable {V : Type w} (own : V → Bool) (succ : V → V → Prop) (target : V → Prop)

/-- The attractor with a rank: the height of the derivation. A target vertex has every
rank. -/
inductive AttractorAt : ℕ → V → Prop
  | base {n : ℕ} {v : V} (h : target v) : AttractorAt n v
  | choose {n : ℕ} {v w : V} (ho : own v = true) (hs : succ v w) (hw : AttractorAt n w) :
      AttractorAt (n + 1) v
  | force {n : ℕ} {v : V} (ho : own v = false) (hw : ∀ w, succ v w → AttractorAt n w) :
      AttractorAt (n + 1) v

variable {own succ target}

theorem AttractorAt.mono {n m : ℕ} (hnm : n ≤ m) {v : V} (h : AttractorAt own succ target n v) :
    AttractorAt own succ target m v := by
  induction h generalizing m with
  | base h => exact AttractorAt.base h
  | @choose n _ _ ho hs _ ih =>
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    exact AttractorAt.choose ho hs (ih (by omega))
  | @force n _ ho _ ih =>
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    exact AttractorAt.force ho fun w hw => ih w hw (by omega)

theorem AttractorAt.attractor {n : ℕ} {v : V} (h : AttractorAt own succ target n v) :
    Attractor own succ target v := by
  induction h with
  | base h => exact Attractor.base h
  | choose ho hs _ ih => exact Attractor.choose ho hs ih
  | force ho _ ih => exact Attractor.force ho ih

/-- Rank zero is the target. -/
theorem attractorAt_zero_iff {v : V} : AttractorAt own succ target 0 v ↔ target v :=
  ⟨fun h => by cases h with | base h => exact h, AttractorAt.base⟩

/-- The successor rank is the kernel's operator applied to the current rank. -/
theorem attractorAt_succ_iff {n : ℕ} {v : V} :
    AttractorAt own succ target (n + 1) v ↔
      target v ∨ (own v = true ∧ ∃ w, succ v w ∧ AttractorAt own succ target n w) ∨
        (own v = false ∧ ∀ w, succ v w → AttractorAt own succ target n w) := by
  constructor
  · intro h
    cases h with
    | base h => exact Or.inl h
    | choose ho hs hw => exact Or.inr (Or.inl ⟨ho, _, hs, hw⟩)
    | force ho hw => exact Or.inr (Or.inr ⟨ho, hw⟩)
  · rintro (h | ⟨ho, w, hs, hw⟩ | ⟨ho, hw⟩)
    · exact AttractorAt.base h
    · exact AttractorAt.choose ho hs hw
    · exact AttractorAt.force ho hw

/-- On a finite arena every attracted vertex has a rank. -/
theorem Attractor.exists_rank [Finite V] {v : V} (h : Attractor own succ target v) :
    ∃ n, AttractorAt own succ target n v := by
  classical
  haveI := Fintype.ofFinite V
  induction h with
  | base h => exact ⟨0, AttractorAt.base h⟩
  | choose ho hs _ ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, AttractorAt.choose ho hs hn⟩
  | @force v ho _ ih =>
    choose f hf using fun w (hw : succ v w) => ih w hw
    refine ⟨(Finset.univ.sup fun w => if h : succ v w then f w h else 0) + 1, ?_⟩
    refine AttractorAt.force ho fun w hw => (hf w hw).mono ?_
    have := Finset.le_sup (f := fun w => if h : succ v w then f w h else 0) (Finset.mem_univ w)
    simpa [hw] using this

theorem attractor_iff_exists_rank [Finite V] {v : V} :
    Attractor own succ target v ↔ ∃ n, AttractorAt own succ target n v :=
  ⟨Attractor.exists_rank, fun ⟨_, h⟩ => h.attractor⟩

/-- Once two consecutive ranks agree, every later rank agrees with them. -/
theorem attractorAt_stable {n : ℕ}
    (h : ∀ v, AttractorAt own succ target n v ↔ AttractorAt own succ target (n + 1) v) :
    ∀ m, n ≤ m → ∀ v, AttractorAt own succ target m v ↔ AttractorAt own succ target n v := by
  intro m hm
  induction m with
  | zero =>
    intro v
    obtain rfl : n = 0 := by omega
    exact Iff.rfl
  | succ m ih =>
    intro v
    rcases Nat.lt_or_ge n (m + 1) with hlt | hge
    · have hnm : n ≤ m := by omega
      rw [attractorAt_succ_iff]
      constructor
      · rintro (ht | ⟨ho, w, hs, hw⟩ | ⟨ho, hw⟩)
        · exact AttractorAt.base ht
        · exact (h v).mpr (attractorAt_succ_iff.mpr (Or.inr (Or.inl ⟨ho, w, hs, (ih hnm w).mp hw⟩)))
        · exact (h v).mpr (attractorAt_succ_iff.mpr
            (Or.inr (Or.inr ⟨ho, fun w hw' => (ih hnm w).mp (hw w hw')⟩)))
      · intro hn
        rcases attractorAt_succ_iff.mp ((h v).mp hn) with ht | ⟨ho, w, hs, hw⟩ | ⟨ho, hw⟩
        · exact Or.inl ht
        · exact Or.inr (Or.inl ⟨ho, w, hs, (ih hnm w).mpr hw⟩)
        · exact Or.inr (Or.inr ⟨ho, fun w hw' => (ih hnm w).mpr (hw w hw')⟩)
    · obtain rfl : n = m + 1 := by omega
      exact Iff.rfl

/-- On a finite arena the rank of every attracted vertex is at most the vertex count: the
ranked regions form a chain of subsets of the arena, so two consecutive ranks agree within
that many steps, and from there every rank agrees. -/
theorem attractor_rank_le_card [Fintype V] {v : V} (h : Attractor own succ target v) :
    AttractorAt own succ target (Fintype.card V) v := by
  classical
  let A : ℕ → Finset V := fun n => Finset.univ.filter fun x => AttractorAt own succ target n x
  have hmono : ∀ n, A n ⊆ A (n + 1) := fun n x hx => by
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact hx.mono (Nat.le_succ n)
  have hcard : ∀ n, (∀ k < n, A k ≠ A (k + 1)) → n ≤ (A n).card := by
    intro n hn
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      have := ih fun k hk => hn k (by omega)
      have hlt : (A n).card < (A (n + 1)).card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hmono n, hn n (Nat.lt_succ_self n)⟩)
      omega
  set N := Fintype.card V with hN
  have hbound : (A (N + 1)).card ≤ N := Finset.card_le_univ _
  obtain ⟨n, hn, heq⟩ : ∃ n, n ≤ N ∧ A n = A (n + 1) := by
    by_contra hnone
    push Not at hnone
    have := hcard (N + 1) fun k hk => hnone k (by omega)
    omega
  have hstable : ∀ x, AttractorAt own succ target n x ↔ AttractorAt own succ target (n + 1) x := by
    intro x
    have := congrArg (fun s => x ∈ s) heq
    simpa [A] using this
  obtain ⟨m, hm⟩ := h.exists_rank
  rcases le_or_gt m n with hmn | hnm
  · exact (hm.mono hmn).mono hn
  · exact ((attractorAt_stable hstable m hnm.le v).mp hm).mono hn

/-! ## The trap: the positive certificate -/

variable (own succ target) in
/-- A trap: the opponent holds it forever. No target inside, closed under every owned
move, one escaping move at every opponent vertex. -/
structure IsTrap (Z : V → Prop) : Prop where
  safe : ∀ ⦃v⦄, Z v → ¬target v
  closed : ∀ ⦃v⦄, Z v → own v = true → ∀ ⦃w⦄, succ v w → Z w
  escape : ∀ ⦃v⦄, Z v → own v = false → ∃ w, succ v w ∧ Z w

/-- A trap refutes attraction: the positive certificate is sound. -/
theorem IsTrap.not_attractor {Z : V → Prop} (hZ : IsTrap own succ target Z) {v : V} (hv : Z v) :
    ¬Attractor own succ target v := by
  intro h
  induction h with
  | base h => exact hZ.safe hv h
  | choose ho hs _ ih => exact ih (hZ.closed hv ho hs)
  | force ho _ ih =>
    obtain ⟨w, hs, hw⟩ := hZ.escape hv ho
    exact ih w hs hw

/-- The complement of the attractor is a trap: the positive certificate is complete. -/
theorem isTrap_not_attractor :
    IsTrap own succ target fun v => ¬Attractor own succ target v where
  safe _ hv ht := hv (Attractor.base ht)
  closed _ hv ho _ hs hw := hv (Attractor.choose ho hs hw)
  escape v hv ho := by
    by_contra hnone
    refine hv (Attractor.force ho fun w hs => ?_)
    by_contra hw
    exact hnone ⟨w, hs, hw⟩

/-- A vertex is unattracted exactly when some trap holds it. -/
theorem not_attractor_iff_trap {v : V} :
    ¬Attractor own succ target v ↔ ∃ Z, IsTrap own succ target Z ∧ Z v :=
  ⟨fun h => ⟨_, isTrap_not_attractor, h⟩, fun ⟨_, hZ, hv⟩ => hZ.not_attractor hv⟩

/-! ## The local rule: the negative certificate -/

variable (own succ target) in
/-- A ranked set: every member is the target, or owned with one member successor of lower
rank, or the opponent's with every successor a member of lower rank. This is the rule a
checker recomputes at each node of a shared certificate; the rank replaces the tree. -/
def Ranked (Z : V → Prop) (r : V → ℕ) : Prop :=
  ∀ ⦃v⦄, Z v → target v ∨ (own v = true ∧ ∃ w, succ v w ∧ Z w ∧ r w < r v) ∨
    (own v = false ∧ ∀ w, succ v w → Z w ∧ r w < r v)

/-- A ranked set is attracted within one step of its rank: the negative certificate is
sound, and the checker never solves the game. The slack is the stuck opponent vertex, which
the local rule admits at rank zero and the kernel attracts at rank one. -/
theorem Ranked.attractorAt {Z : V → Prop} {r : V → ℕ} (h : Ranked own succ target Z r) {v : V}
    (hv : Z v) : AttractorAt own succ target (r v + 1) v := by
  induction hr : r v using Nat.strong_induction_on generalizing v with
  | _ n ih =>
    rcases h hv with ht | ⟨ho, w, hs, hw, hlt⟩ | ⟨ho, hall⟩
    · exact AttractorAt.base ht
    · exact AttractorAt.choose ho hs ((ih (r w) (by omega) hw rfl).mono (by omega))
    · exact AttractorAt.force ho fun w hs =>
        (ih (r w) (by have := (hall w hs).2; omega) (hall w hs).1 rfl).mono
          (by have := (hall w hs).2; omega)

theorem Ranked.attractor {Z : V → Prop} {r : V → ℕ} (h : Ranked own succ target Z r) {v : V}
    (hv : Z v) : Attractor own succ target v :=
  (h.attractorAt hv).attractor

open Classical in
/-- The least rank of a vertex on a finite arena, zero when it is not attracted. -/
noncomputable def leastRank [Finite V] (v : V) : ℕ :=
  if h : Attractor own succ target v then Nat.find h.exists_rank else 0

theorem leastRank_spec [Finite V] {v : V} (h : Attractor own succ target v) :
    AttractorAt own succ target (leastRank (own := own) (succ := succ) (target := target) v) v := by
  classical
  simp only [leastRank, dif_pos h]
  exact Nat.find_spec h.exists_rank

theorem leastRank_le [Finite V] {v : V} {n : ℕ} (h : AttractorAt own succ target n v) :
    leastRank (own := own) (succ := succ) (target := target) v ≤ n := by
  classical
  simp only [leastRank, dif_pos h.attractor]
  exact Nat.find_min' h.attractor.exists_rank h

/-- On a finite arena the attractor with its least rank is a ranked set: the negative
certificate is complete. -/
theorem ranked_attractor [Finite V] :
    Ranked own succ target (Attractor own succ target)
      (leastRank (own := own) (succ := succ) (target := target)) := by
  intro v hv
  have hspec := leastRank_spec hv
  generalize hn : leastRank (own := own) (succ := succ) (target := target) v = n at hspec
  cases n with
  | zero => exact Or.inl (attractorAt_zero_iff.mp hspec)
  | succ m =>
    rcases attractorAt_succ_iff.mp hspec with ht | ⟨ho, w, hs, hw⟩ | ⟨ho, hw⟩
    · exact Or.inl ht
    · exact Or.inr (Or.inl ⟨ho, w, hs, hw.attractor, by
        have := leastRank_le (own := own) (succ := succ) (target := target) hw
        omega⟩)
    · exact Or.inr (Or.inr ⟨ho, fun w hs => ⟨(hw w hs).attractor, by
        have := leastRank_le (own := own) (succ := succ) (target := target) (hw w hs)
        omega⟩⟩)

end Kernel

/-! ## The bisimulation arena: rank and trap -/

section Bisimulation

variable {S : Type u} {S' : Type w} {A : Type v} {T : LTS S A} {U : LTS S' A}

/-- No pair is apart at rank zero. -/
theorem not_apartAt_zero {p : S} {q : S'} : ¬ApartAt T U 0 p q := fun h => by cases h

/-- Rank on the bisimulation arena, vertex by vertex: a pair is attracted at rank `m`
exactly when it is apart at rank `m / 2`, and a challenge at rank `m` exactly when every
reply is apart at rank `(m - 1) / 2`. -/
theorem arena_attractorAt (m : ℕ) (v : Arena S S' A) :
    AttractorAt spoilerOwns (ArenaStep T U) (fun _ => False) m v ↔
      match v with
      | .pair p q => ApartAt T U (m / 2) p q
      | .leftChallenge a p' q => 1 ≤ m ∧ ∀ q', U.step q a q' → ApartAt T U ((m - 1) / 2) p' q'
      | .rightChallenge a p q' => 1 ≤ m ∧ ∀ p', T.step p a p' → ApartAt T U ((m - 1) / 2) p' q' := by
  induction m generalizing v with
  | zero =>
    rw [attractorAt_zero_iff]
    cases v with
    | pair p q => exact ⟨fun h => h.elim, fun h => not_apartAt_zero h⟩
    | leftChallenge a p' q => exact ⟨fun h => h.elim, fun h => by omega⟩
    | rightChallenge a p q' => exact ⟨fun h => h.elim, fun h => by omega⟩
  | succ m ih =>
    rw [attractorAt_succ_iff]
    cases v with
    | pair p q =>
      simp only [spoilerOwns, false_or, Bool.true_eq_false, false_and, or_false, true_and]
      constructor
      · rintro ⟨w, hs, hw⟩
        cases hs with
        | challengeL h =>
          obtain ⟨hm, hq⟩ := (ih _).mp hw
          obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
          simp only [Nat.add_sub_cancel] at hq
          rw [show (k + 1 + 1) / 2 = k / 2 + 1 by omega]
          exact ApartAt.left h hq
        | challengeR h =>
          obtain ⟨hm, hp⟩ := (ih _).mp hw
          obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
          simp only [Nat.add_sub_cancel] at hp
          rw [show (k + 1 + 1) / 2 = k / 2 + 1 by omega]
          exact ApartAt.right h hp
      · intro h
        cases m with
        | zero => exact absurd h not_apartAt_zero
        | succ k =>
          rw [show (k + 1 + 1) / 2 = k / 2 + 1 by omega] at h
          cases h with
          | left hstep hq =>
            refine ⟨_, ArenaStep.challengeL hstep, (ih _).mpr ⟨by omega, ?_⟩⟩
            simpa using hq
          | right hstep hp =>
            refine ⟨_, ArenaStep.challengeR hstep, (ih _).mpr ⟨by omega, ?_⟩⟩
            simpa using hp
    | leftChallenge a p' q =>
      simp only [spoilerOwns, false_or, Bool.false_eq_true, false_and, Nat.add_sub_cancel,
        true_and, Nat.one_le_iff_ne_zero, ne_eq, Nat.succ_ne_zero, not_false_eq_true]
      constructor
      · intro h q' hq'
        exact (ih _).mp (h _ (ArenaStep.replyL hq'))
      · intro h w hw
        cases hw with
        | replyL hq' => exact (ih _).mpr (h _ hq')
    | rightChallenge a p q' =>
      simp only [spoilerOwns, false_or, Bool.false_eq_true, false_and, Nat.add_sub_cancel,
        true_and, Nat.one_le_iff_ne_zero, ne_eq, Nat.succ_ne_zero, not_false_eq_true]
      constructor
      · intro h p' hp'
        exact (ih _).mp (h _ (ArenaStep.replyR hp'))
      · intro h w hw
        cases hw with
        | replyR hp' => exact (ih _).mpr (h _ hp')

/-- The attractor rank of a pair is twice its apartness rank: one choice and one force
per round. -/
theorem arena_attractorAt_iff (m : ℕ) (p : S) (q : S') :
    AttractorAt spoilerOwns (ArenaStep T U) (fun _ => False) m (.pair p q) ↔
      ApartAt T U (m / 2) p q :=
  arena_attractorAt m (.pair p q)

/-- The least attractor rank of an apart pair is exactly twice its least apartness rank. -/
theorem arena_least_rank (n : ℕ) (p : S) (q : S') (h : ApartAt T U (n + 1) p q)
    (hleast : ¬ApartAt T U n p q) :
    AttractorAt spoilerOwns (ArenaStep T U) (fun _ => False) (2 * (n + 1)) (.pair p q) ∧
      ¬AttractorAt spoilerOwns (ArenaStep T U) (fun _ => False) (2 * n + 1) (.pair p q) := by
  constructor
  · exact (arena_attractorAt_iff _ p q).mpr (by rwa [show 2 * (n + 1) / 2 = n + 1 by omega])
  · intro h'
    have := (arena_attractorAt_iff _ p q).mp h'
    rw [show (2 * n + 1) / 2 = n by omega] at this
    exact hleast this

/-- A bisimulation lifts to a trap on the arena: the pairs it relates, and the challenges
it can answer. -/
def arenaTrap (R : S → S' → Prop) : Arena S S' A → Prop
  | .pair p q => R p q
  | .leftChallenge a p' q => ∃ q', U.step q a q' ∧ R p' q'
  | .rightChallenge a p q' => ∃ p', T.step p a p' ∧ R p' q'

theorem Bisimulation.isTrap {R : S → S' → Prop} (h : Bisimulation T U R) :
    IsTrap spoilerOwns (ArenaStep T U) (fun _ => False) (arenaTrap (T := T) (U := U) R) where
  safe _ _ ht := ht
  closed v hv ho w hs := by
    cases hs with
    | challengeL hstep => exact h.1 hv hstep
    | challengeR hstep => exact h.2 hv hstep
    | replyL _ => simp [spoilerOwns] at ho
    | replyR _ => simp [spoilerOwns] at ho
  escape v hv ho := by
    cases v with
    | pair _ _ => simp [spoilerOwns] at ho
    | leftChallenge a p' q =>
      obtain ⟨q', hq', hR⟩ := hv
      exact ⟨.pair p' q', ArenaStep.replyL hq', hR⟩
    | rightChallenge a p q' =>
      obtain ⟨p', hp', hR⟩ := hv
      exact ⟨.pair p' q', ArenaStep.replyR hp', hR⟩

/-- A trap holds a pair exactly when the pair is bisimilar: the positive certificate of
the kernel is the positive certificate of the spine. -/
theorem trap_pair_iff_bisimilar (p : S) (q : S') :
    (∃ Z, IsTrap spoilerOwns (ArenaStep T U) (fun _ => False) Z ∧ Z (.pair p q)) ↔
      Bisimilar T U p q := by
  rw [← not_attractor_iff_trap, arena_attractor_iff_apart, apart_iff_not_bisimilar, not_not]

end Bisimulation

/-! ## The trace arena -/

section Trace

variable {S : Type u} {S' : Type w} {A : Type v}

/-- The image of a set under one label. -/
def LTS.post (T : LTS S A) (X : Set S) (a : A) : Set S := {q | ∃ p ∈ X, T.step p a q}

/-- A set reads a word: some member reads it to some state. -/
def LTS.Reads (T : LTS S A) (X : Set S) (w : List A) : Prop := ∃ p ∈ X, ∃ p', T.Path w p p'

theorem LTS.reads_nil (T : LTS S A) (X : Set S) : T.Reads X [] ↔ X.Nonempty := by
  simp only [LTS.Reads, LTS.Path.nil_iff, exists_eq', and_true, Set.Nonempty]

theorem LTS.reads_cons (T : LTS S A) (X : Set S) (a : A) (w : List A) :
    T.Reads X (a :: w) ↔ T.Reads (T.post X a) w := by
  simp only [LTS.Reads, LTS.post, LTS.Path.cons_iff, Set.mem_setOf_eq]
  constructor
  · rintro ⟨p, hp, p', q, hq, hw⟩
    exact ⟨q, ⟨p, hp, hq⟩, p', hw⟩
  · rintro ⟨q, ⟨p, hp, hq⟩, p', hw⟩
    exact ⟨p, hp, p', q, hq, hw⟩

/-- The target of the trace arena: one side is empty, the other is not. -/
def traceTarget : Set S × Set S' → Prop := fun x => ¬(x.1.Nonempty ↔ x.2.Nonempty)

variable (T : LTS S A) (U : LTS S' A)

/-- Moves of the trace arena: read one label through both images. -/
def traceStep : Set S × Set S' → Set S × Set S' → Prop :=
  fun x y => ∃ a, y = (T.post x.1 a, U.post x.2 a)

/-- The trace arena attracts a set pair exactly when some word is read by one side and
not the other. Every vertex is owned: the negative certificate is one word. -/
theorem trace_attractor_iff (X : Set S) (Y : Set S') :
    Attractor (fun _ => true) (traceStep T U) traceTarget (X, Y) ↔
      ∃ w, ¬(T.Reads X w ↔ U.Reads Y w) := by
  constructor
  · intro h
    suffices key : ∀ x, Attractor (fun _ => true) (traceStep T U) traceTarget x →
        ∃ w, ¬(T.Reads x.1 w ↔ U.Reads x.2 w) from key _ h
    intro x hx
    induction hx with
    | base h =>
      refine ⟨[], ?_⟩
      rwa [LTS.reads_nil, LTS.reads_nil]
    | choose _ hs _ ih =>
      obtain ⟨a, rfl⟩ := hs
      obtain ⟨w, hw⟩ := ih
      refine ⟨a :: w, ?_⟩
      rwa [LTS.reads_cons, LTS.reads_cons]
    | force ho _ _ => simp at ho
  · rintro ⟨w, hw⟩
    induction w generalizing X Y with
    | nil =>
      refine Attractor.base ?_
      rwa [LTS.reads_nil, LTS.reads_nil] at hw
    | cons a w ih =>
      rw [LTS.reads_cons, LTS.reads_cons] at hw
      exact Attractor.choose rfl ⟨a, rfl⟩ (ih _ _ hw)

/-- From two states: the attractor is exactly a word one reads and the other does not. -/
theorem trace_attractor_singleton (p : S) (q : S') :
    Attractor (fun _ => true) (traceStep T U) traceTarget ({p}, {q}) ↔
      ∃ w, ¬((∃ p', T.Path w p p') ↔ ∃ q', U.Path w q q') := by
  rw [trace_attractor_iff]
  simp only [LTS.Reads, Set.mem_singleton_iff, exists_eq_left]

/-- A trap of the trace arena is a set-pair invariant: nonemptiness agrees, and every
label keeps the pair inside. -/
theorem isTrap_trace_iff (Z : Set S × Set S' → Prop) :
    IsTrap (fun _ => true) (traceStep T U) traceTarget Z ↔
      (∀ x, Z x → (x.1.Nonempty ↔ x.2.Nonempty)) ∧
        ∀ x a, Z x → Z (T.post x.1 a, U.post x.2 a) := by
  constructor
  · intro h
    refine ⟨fun x hx => ?_, fun x a hx => h.closed hx rfl ⟨a, rfl⟩⟩
    have := h.safe hx
    simp only [traceTarget, not_not] at this
    exact this
  · rintro ⟨hsafe, hclosed⟩
    refine ⟨fun x hx ht => ht (hsafe x hx), fun x hx _ y hy => ?_, fun _ _ h => by simp at h⟩
    obtain ⟨a, rfl⟩ := hy
    exact hclosed x a hx

variable {T U}

/-- Bisimilar states read the same words, so the trace arena never attracts them. -/
theorem Bisimilar.not_trace_attractor {p : S} {q : S'} (h : Bisimilar T U p q) :
    ¬Attractor (fun _ => true) (traceStep T U) traceTarget ({p}, {q}) := by
  rw [trace_attractor_singleton]
  rintro ⟨w, hw⟩
  obtain ⟨R, hR, hpq⟩ := h
  refine hw ⟨fun ⟨p', hp'⟩ => ?_, fun ⟨q', hq'⟩ => ?_⟩
  · obtain ⟨q', hq', _⟩ := hR.1.path hpq hp'
    exact ⟨q', hq'⟩
  · obtain ⟨p', hp', _⟩ := hR.2.path (p := q) (q := p) hpq hq'
    exact ⟨p', hp'⟩

end Trace

/-! ## Carrier -/

namespace Counter

/-- The trace-equal pair `a.(b + c)` against `a.b + a.c`: unattracted on the trace arena,
attracted on the bisimulation arena at rank exactly four. One kernel, two arenas, two
names. -/
theorem two_arenas_one_kernel :
    ¬Attractor (fun _ => true) (traceStep branchLate branchEarly) traceTarget ({0}, {0}) ∧
      AttractorAt spoilerOwns (ArenaStep branchLate branchEarly) (fun _ => False) 4 (.pair 0 0) ∧
        ¬AttractorAt spoilerOwns (ArenaStep branchLate branchEarly) (fun _ => False) 3
          (.pair 0 0) := by
  obtain ⟨hwords, h2, h1⟩ := traces_not_branching
  refine ⟨?_, ?_, ?_⟩
  · rw [trace_attractor_singleton]
    rintro ⟨w, hw⟩
    exact hw (hwords w)
  · exact (arena_attractorAt_iff 4 0 0).mpr h2
  · intro h
    exact h1 ((arena_attractorAt_iff 3 0 0).mp h)

end Counter

/-! ## Axiom footprints -/

/-- info: 'MinervaOrder.Spine.AttractorAt.mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.AttractorAt.mono
/-- info: 'MinervaOrder.Spine.AttractorAt.attractor' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Spine.AttractorAt.attractor
/-- info: 'MinervaOrder.Spine.attractorAt_zero_iff' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Spine.attractorAt_zero_iff
/-- info: 'MinervaOrder.Spine.attractorAt_succ_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.attractorAt_succ_iff
/-- info: 'MinervaOrder.Spine.Attractor.exists_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.Attractor.exists_rank
/-- info: 'MinervaOrder.Spine.attractor_iff_exists_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.attractor_iff_exists_rank
/-- info: 'MinervaOrder.Spine.attractorAt_stable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.attractorAt_stable
/-- info: 'MinervaOrder.Spine.attractor_rank_le_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.attractor_rank_le_card
/-- info: 'MinervaOrder.Spine.IsTrap.not_attractor' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Spine.IsTrap.not_attractor
/-- info: 'MinervaOrder.Spine.isTrap_not_attractor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.isTrap_not_attractor
/-- info: 'MinervaOrder.Spine.not_attractor_iff_trap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.not_attractor_iff_trap
/-- info: 'MinervaOrder.Spine.Ranked.attractorAt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.Ranked.attractorAt
/-- info: 'MinervaOrder.Spine.Ranked.attractor' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.Ranked.attractor
/-- info: 'MinervaOrder.Spine.leastRank_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.leastRank_spec
/-- info: 'MinervaOrder.Spine.leastRank_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.leastRank_le
/-- info: 'MinervaOrder.Spine.ranked_attractor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.ranked_attractor
/-- info: 'MinervaOrder.Spine.not_apartAt_zero' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Spine.not_apartAt_zero
/-- info: 'MinervaOrder.Spine.arena_attractorAt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.arena_attractorAt
/-- info: 'MinervaOrder.Spine.arena_attractorAt_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.arena_attractorAt_iff
/-- info: 'MinervaOrder.Spine.arena_least_rank' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.arena_least_rank
/-- info: 'MinervaOrder.Spine.Bisimulation.isTrap' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.Bisimulation.isTrap
/-- info: 'MinervaOrder.Spine.trap_pair_iff_bisimilar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.trap_pair_iff_bisimilar
/-- info: 'MinervaOrder.Spine.LTS.reads_nil' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.LTS.reads_nil
/-- info: 'MinervaOrder.Spine.LTS.reads_cons' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.LTS.reads_cons
/-- info: 'MinervaOrder.Spine.trace_attractor_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.trace_attractor_iff
/-- info: 'MinervaOrder.Spine.trace_attractor_singleton' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.trace_attractor_singleton
/-- info: 'MinervaOrder.Spine.isTrap_trace_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.isTrap_trace_iff
/-- info: 'MinervaOrder.Spine.Bisimilar.not_trace_attractor' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.Bisimilar.not_trace_attractor
/-- info: 'MinervaOrder.Spine.Counter.two_arenas_one_kernel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.Counter.two_arenas_one_kernel

end MinervaOrder.Spine
