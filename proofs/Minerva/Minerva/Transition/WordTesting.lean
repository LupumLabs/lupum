import Minerva.Transition.RankedProjection

set_option autoImplicit false

/-!
# Word testing for deterministic systems

A labelled transition system `T` over the existing `LTS` has a state observation
`out : S → O`. The alphabet is the full label type `A`: every word over `A` has an outcome.

`obs T out s w` is the set of outcomes of the word `w` from `s`, in `Option O`. A run that
reaches its end gives `some (out e)`. A run that meets a label with no successor gives the
refusal mark `none`. So the alphabet is total and a refused word has a declared terminal
observation. Under determinism `obs` is a singleton; `Automaton.run` is its function form.

`Tree O A n` is the depth-`n` unfolding: the root observation and, per label, the set of
depth-`n - 1` successor trees. `unfold` builds it and `treeEq n s t` is literal equality of
two unfoldings. Set-valued branches are the extensional tree of a relational step; for a
nondeterministic system this is depth-`n` bisimilarity with observations, so the
determinism premise has content. A word-indexed function as the tree would make the main
law a tautology.

Claims:
* `words_of_treeEq`: equal depth-`n` trees give equal outcomes on every word of length at
  most `n`, with no determinism premise;
* `treeEq_iff_words`: under `Deterministic`, the converse also holds;
* `exists_shortest_difference`, `exists_first_difference`: unequal trees have a separating
  word of length at most `n`, of least length, and every proper prefix agrees;
* `treeEqAll_iff_words`: the limit form over all depths and all words;
* `Automaton`: a partial next-state function gives a deterministic `LTS`, and
  `treeEq_iff_run` states the law with the function `run : S → List A → Option O`;
* `Deterministic.of_projection`: the `C` field of `RankedProjection.Projection` gives it.

Pins. `Pins.determinism_needed`: a branching system has two states with equal outcomes on
every word and unequal depth-2 trees. `Pins.refusal_needed`: a deterministic system has
two states with equal outcomes on every word when a refused run reports its last
observation instead of `none`, and unequal depth-1 trees.

Non-claims. This module has no calculus: no reference machine, no eta law and no
contextual equivalence. It is the word-testing abstraction over the
existing `LTS`. A later tree slice must supply the system, `out` and the determinism
proof; this module does not check them for any reference machine. Trees of infinite
depth are not built; the limit form quantifies over all finite depths. A depth-h result
is bounded: it states no node-count bound and no evidence beyond depth h;
`ComparisonGraph` supplies the promotion rule.
-/

namespace Minerva.Transition

open MinervaOrder.Spine

universe u v x

namespace WordTesting

/-! ## Determinism -/

/-- One successor per state and label. -/
def Deterministic {S : Type u} {A : Type v} (T : LTS S A) : Prop :=
  ∀ {s s₁ s₂ : S} {a : A}, T.step s a s₁ → T.step s a s₂ → s₁ = s₂

/-- The `C` field of a ranked projection gives determinism per label. -/
theorem Deterministic.of_projection {S : Type u} {S' : Type x} {A : Type v}
    {D : LTS S' (Option A)} {C : LTS S A} {proj : S' → S}
    (H : RankedProjection.Projection D C proj) : Deterministic C :=
  fun first second => (H.deterministic first second).2

/-! ## Depth-n trees -/

/-- The depth-`n` tree: a root observation and, per label, a set of subtrees. -/
def Tree (O : Type x) (A : Type v) : Nat → Type (max x v)
  | 0 => ULift.{v} O
  | n + 1 => O × (A → Set (Tree O A n))

variable {S : Type u} {A : Type v} {O : Type x}

/-- The depth-`n` unfolding of a state. -/
def unfold (T : LTS S A) (out : S → O) : (n : Nat) → S → Tree O A n
  | 0, s => ULift.up (out s)
  | n + 1, s => (out s, fun a => {τ | ∃ s', T.step s a s' ∧ unfold T out n s' = τ})

/-- Literal equality of the depth-`n` unfoldings. -/
def treeEq (T : LTS S A) (out : S → O) (n : Nat) (s t : S) : Prop :=
  unfold T out n s = unfold T out n t

theorem treeEq_zero_iff (T : LTS S A) (out : S → O) (s t : S) :
    treeEq T out 0 s t ↔ out s = out t := by
  unfold treeEq unfold
  exact ⟨fun h => congrArg ULift.down h, fun h => congrArg ULift.up h⟩

theorem treeEq_succ_iff (T : LTS S A) (out : S → O) (n : Nat) (s t : S) :
    treeEq T out (n + 1) s t ↔ out s = out t ∧ ∀ a,
      {τ | ∃ s', T.step s a s' ∧ unfold T out n s' = τ} =
        {τ | ∃ t', T.step t a t' ∧ unfold T out n t' = τ} := by
  unfold treeEq
  simp only [unfold]
  change ((out s, _) : O × (A → Set (Tree O A n))) = (out t, _) ↔ _
  rw [Prod.mk.injEq, funext_iff]

/-! ## Word outcomes -/

/-- The outcomes of a word. `some o` is a completed run; `none` is the refusal mark. -/
def obs (T : LTS S A) (out : S → O) : S → List A → Set (Option O)
  | s, [] => {some (out s)}
  | s, a :: w =>
      {o | (o = none ∧ ∀ s', ¬ T.step s a s') ∨ ∃ s', T.step s a s' ∧ o ∈ obs T out s' w}

theorem obs_nil (T : LTS S A) (out : S → O) (s : S) : obs T out s [] = {some (out s)} := rfl

theorem obs_cons_of_stuck (T : LTS S A) (out : S → O) {s : S} {a : A} (w : List A)
    (stuck : ∀ s', ¬ T.step s a s') : obs T out s (a :: w) = {none} := by
  ext o
  simp only [obs, Set.mem_setOf_eq, Set.mem_singleton_iff]
  constructor
  · rintro (⟨rfl, -⟩ | ⟨s', step, -⟩)
    · rfl
    · exact absurd step (stuck s')
  · rintro rfl
    exact Or.inl ⟨rfl, stuck⟩

/-- One step with a unique successor reduces the word. -/
theorem obs_cons_of_unique (T : LTS S A) (out : S → O) {s s' : S} {a : A} (w : List A)
    (step : T.step s a s') (unique : ∀ s'', T.step s a s'' → s'' = s') :
    obs T out s (a :: w) = obs T out s' w := by
  ext o
  simp only [obs, Set.mem_setOf_eq]
  constructor
  · rintro (⟨-, stuck⟩ | ⟨s'', step'', mem⟩)
    · exact absurd step (stuck s')
    · rwa [← unique s'' step'']
  · exact fun mem => Or.inr ⟨s', step, mem⟩

theorem obs_cons_of_step {T : LTS S A} (out : S → O) (det : Deterministic T) {s s' : S} {a : A}
    (w : List A) (step : T.step s a s') : obs T out s (a :: w) = obs T out s' w :=
  obs_cons_of_unique T out w step fun _ step' => det step' step

/-! ## Trees determine words -/

/-- One inclusion of the word law from equal trees, for any system. -/
theorem obs_subset_of_treeEq (T : LTS S A) (out : S → O) :
    ∀ (n : Nat) (s t : S), treeEq T out n s t →
      ∀ w : List A, w.length ≤ n → obs T out s w ⊆ obs T out t w
  | 0, s, t, eq, [], _ => by
      rw [obs_nil, obs_nil, (treeEq_zero_iff T out s t).1 eq]
  | 0, _, _, _, _ :: _, length => absurd length (by simp)
  | n + 1, s, t, eq, [], _ => by
      rw [obs_nil, obs_nil, ((treeEq_succ_iff T out n s t).1 eq).1]
  | n + 1, s, t, eq, a :: w, length => by
      have branches := ((treeEq_succ_iff T out n s t).1 eq).2 a
      have length' : w.length ≤ n := Nat.le_of_succ_le_succ length
      intro o mem
      simp only [obs, Set.mem_setOf_eq] at mem ⊢
      rcases mem with ⟨rfl, stuck⟩ | ⟨s', step, mem⟩
      · refine Or.inl ⟨rfl, fun t' step' => ?_⟩
        have inT : unfold T out n t' ∈ {τ | ∃ t', T.step t a t' ∧ unfold T out n t' = τ} :=
          ⟨t', step', rfl⟩
        rw [← branches] at inT
        obtain ⟨s', step, -⟩ := inT
        exact stuck s' step
      · have inS : unfold T out n s' ∈ {τ | ∃ s', T.step s a s' ∧ unfold T out n s' = τ} :=
          ⟨s', step, rfl⟩
        rw [branches] at inS
        obtain ⟨t', step', same⟩ := inS
        exact Or.inr ⟨t', step', obs_subset_of_treeEq T out n s' t' same.symm w length' mem⟩

/-- Equal depth-`n` trees give equal outcomes on words of length at most `n`. -/
theorem words_of_treeEq (T : LTS S A) (out : S → O) {n : Nat} {s t : S}
    (eq : treeEq T out n s t) (w : List A) (length : w.length ≤ n) :
    obs T out s w = obs T out t w :=
  Set.Subset.antisymm (obs_subset_of_treeEq T out n s t eq w length)
    (obs_subset_of_treeEq T out n t s eq.symm w length)

/-! ## Words determine trees under determinism -/

/-- One branch inclusion from equal outcomes, under determinism. -/
theorem branch_subset {T : LTS S A} (out : S → O) (det : Deterministic T) {n : Nat}
    (ih : ∀ s t : S, (∀ w : List A, w.length ≤ n → obs T out s w = obs T out t w) →
      treeEq T out n s t)
    {s t : S} (words : ∀ w : List A, w.length ≤ n + 1 → obs T out s w = obs T out t w)
    (a : A) :
    {τ | ∃ s', T.step s a s' ∧ unfold T out n s' = τ} ⊆
      {τ | ∃ t', T.step t a t' ∧ unfold T out n t' = τ} := by
  rintro τ ⟨s', step, rfl⟩
  have word := words [a] (Nat.succ_le_succ (Nat.zero_le n))
  have mem : some (out s') ∈ obs T out t [a] := by
    rw [← word, obs_cons_of_step out det [] step]
    rfl
  rcases mem with ⟨refused, -⟩ | ⟨t', step', -⟩
  · cases refused
  refine ⟨t', step', (ih s' t' fun w length => ?_).symm⟩
  rw [← obs_cons_of_step out det w step, ← obs_cons_of_step out det w step']
  exact words (a :: w) (Nat.succ_le_succ length)

theorem treeEq_of_words {T : LTS S A} (out : S → O) (det : Deterministic T) :
    ∀ (n : Nat) (s t : S), (∀ w : List A, w.length ≤ n → obs T out s w = obs T out t w) →
      treeEq T out n s t
  | 0, s, t, words => by
      have root := words [] (Nat.le_refl 0)
      rw [obs_nil, obs_nil] at root
      exact (treeEq_zero_iff T out s t).2 (Option.some.inj (Set.singleton_eq_singleton_iff.1 root))
  | n + 1, s, t, words => by
      have root := words [] (Nat.zero_le _)
      rw [obs_nil, obs_nil] at root
      have ih := treeEq_of_words out det n
      refine (treeEq_succ_iff T out n s t).2
        ⟨Option.some.inj (Set.singleton_eq_singleton_iff.1 root), fun a => ?_⟩
      exact Set.Subset.antisymm (branch_subset out det ih words a)
        (branch_subset out det ih (fun w length => (words w length).symm) a)

/-- The word-testing law: under determinism, depth-`n` trees agree iff every word of length
at most `n` has the same outcomes. -/
theorem treeEq_iff_words {T : LTS S A} (out : S → O) (det : Deterministic T) (n : Nat)
    (s t : S) :
    treeEq T out n s t ↔ ∀ w : List A, w.length ≤ n → obs T out s w = obs T out t w :=
  ⟨fun eq => words_of_treeEq T out eq, treeEq_of_words out det n s t⟩

/-! ## First difference -/

/-- Unequal trees have a separating word of least length, at most `n`. -/
theorem exists_shortest_difference {T : LTS S A} (out : S → O) (det : Deterministic T)
    {n : Nat} {s t : S} (unequal : ¬ treeEq T out n s t) :
    ∃ w : List A, w.length ≤ n ∧ obs T out s w ≠ obs T out t w ∧
      ∀ w' : List A, w'.length < w.length → obs T out s w' = obs T out t w' := by
  classical
  have some : ∃ k, ∃ w : List A, w.length = k ∧ obs T out s w ≠ obs T out t w := by
    rw [treeEq_iff_words out det] at unequal
    simp only [not_forall] at unequal
    obtain ⟨w, -, differ⟩ := unequal
    exact ⟨w.length, w, rfl, differ⟩
  obtain ⟨w, length, differ⟩ := Nat.find_spec some
  refine ⟨w, ?_, differ, fun w' shorter => ?_⟩
  · refine Nat.le_of_not_lt fun longer => unequal ?_
    refine (treeEq_iff_words out det n s t).2 fun w' length' => ?_
    by_contra differ'
    have least := Nat.find_min' some ⟨w', rfl, differ'⟩
    omega
  · by_contra differ'
    have least := Nat.find_min' some ⟨w', rfl, differ'⟩
    omega

/-- Unequal trees have a separating word of length at most `n` whose proper prefixes agree. -/
theorem exists_first_difference {T : LTS S A} (out : S → O) (det : Deterministic T)
    {n : Nat} {s t : S} (unequal : ¬ treeEq T out n s t) :
    ∃ w : List A, w.length ≤ n ∧ obs T out s w ≠ obs T out t w ∧
      ∀ w' : List A, w' <+: w → w' ≠ w → obs T out s w' = obs T out t w' := by
  obtain ⟨w, length, differ, shortest⟩ := exists_shortest_difference out det unequal
  refine ⟨w, length, differ, fun w' pre proper => shortest w' ?_⟩
  exact Nat.lt_of_le_of_ne pre.length_le fun same => proper (pre.eq_of_length same)

/-! ## Limit form -/

/-- Tree equality at every finite depth. -/
def treeEqAll (T : LTS S A) (out : S → O) (s t : S) : Prop := ∀ n, treeEq T out n s t

theorem treeEqAll_iff_words {T : LTS S A} (out : S → O) (det : Deterministic T) (s t : S) :
    treeEqAll T out s t ↔ ∀ w : List A, obs T out s w = obs T out t w :=
  ⟨fun eq w => words_of_treeEq T out (eq w.length) w (Nat.le_refl _),
    fun words n => (treeEq_iff_words out det n s t).2 fun w _ => words w⟩

/-! ## Function form -/

/-- A partial next-state function and a state observation. -/
structure Automaton (S : Type u) (A : Type v) (O : Type x) where
  next : S → A → Option S
  out : S → O

namespace Automaton

variable (M : Automaton S A O)

/-- The relational system of an automaton. -/
def lts : LTS S A where
  step s a s' := M.next s a = some s'

theorem deterministic : Deterministic M.lts :=
  fun first second => Option.some.inj (first.symm.trans second)

/-- The outcome of a word: the final observation, or `none` at the first refused label. -/
def run : S → List A → Option O
  | s, [] => some (M.out s)
  | s, a :: w =>
      match M.next s a with
      | none => none
      | some s' => run s' w

theorem obs_eq_run : ∀ (s : S) (w : List A), obs M.lts M.out s w = {M.run s w}
  | s, [] => rfl
  | s, a :: w => by
      cases next : M.next s a with
      | none =>
          rw [obs_cons_of_stuck M.lts M.out w fun s' step => by
            change M.next s a = some s' at step
            rw [next] at step
            simp at step]
          simp only [run, next]
      | some s' =>
          rw [obs_cons_of_step M.out M.deterministic w (show M.next s a = some s' from next),
            obs_eq_run s' w]
          simp only [run, next]

/-- The word-testing law with the function form of outcomes. -/
theorem treeEq_iff_run (n : Nat) (s t : S) :
    treeEq M.lts M.out n s t ↔ ∀ w : List A, w.length ≤ n → M.run s w = M.run t w := by
  rw [treeEq_iff_words M.out M.deterministic]
  simp only [obs_eq_run, Set.singleton_eq_singleton_iff]

end Automaton

/-! ## Pins -/

namespace Pins

/-- States of the branching pin. `s` and `t` are compared. -/
inductive Node
  | s | t | m | l | u | v
  deriving DecidableEq

/-- `s → m`, `t → m`, `t → l`, `m → u`, `m → v`, `l → u`. -/
def branching : LTS Node Unit where
  step x _ y :=
    (x = .s ∧ y = .m) ∨ (x = .t ∧ y = .m) ∨ (x = .t ∧ y = .l) ∨
      (x = .m ∧ y = .u) ∨ (x = .m ∧ y = .v) ∨ (x = .l ∧ y = .u)

/-- Leaves `u` and `v` differ; every other state observes `0`. -/
def mark : Node → Nat
  | .u => 1
  | .v => 2
  | _ => 0

theorem step_s (y : Node) : branching.step .s () y ↔ y = .m := by
  cases y <;> simp [branching]

theorem step_t (y : Node) : branching.step .t () y ↔ y = .m ∨ y = .l := by
  cases y <;> simp [branching]

theorem step_m (y : Node) : branching.step .m () y ↔ y = .u ∨ y = .v := by
  cases y <;> simp [branching]

theorem step_l (y : Node) : branching.step .l () y ↔ y = .u := by
  cases y <;> simp [branching]

theorem branching_not_deterministic : ¬ Deterministic branching := by
  intro det
  have same : Node.m = Node.l := det ((step_t _).2 (Or.inl rfl)) ((step_t _).2 (Or.inr rfl))
  exact Node.noConfusion same

/-- Outcomes after the first step: `l` adds nothing to `m`. -/
theorem obs_l_subset_m (w : List Unit) : obs branching mark .l w ⊆ obs branching mark .m w := by
  cases w with
  | nil => intro o mem; simpa [obs, mark] using mem
  | cons a w =>
      cases a
      intro o mem
      simp only [obs, Set.mem_setOf_eq] at mem ⊢
      rcases mem with ⟨-, stuck⟩ | ⟨z, step, mem⟩
      · exact absurd ((step_l _).2 rfl) (stuck .u)
      · obtain rfl := (step_l z).1 step
        exact Or.inr ⟨.u, (step_m _).2 (Or.inl rfl), mem⟩

theorem obs_s (w : List Unit) : obs branching mark .s (() :: w) = obs branching mark .m w :=
  obs_cons_of_unique branching mark w ((step_s _).2 rfl) fun z step => (step_s z).1 step

theorem obs_t (w : List Unit) :
    obs branching mark .t (() :: w) = obs branching mark .m w ∪ obs branching mark .l w := by
  ext o
  simp only [obs, Set.mem_setOf_eq, Set.mem_union]
  constructor
  · rintro (⟨-, stuck⟩ | ⟨z, step, mem⟩)
    · exact absurd ((step_t _).2 (Or.inl rfl)) (stuck .m)
    · rcases (step_t z).1 step with rfl | rfl
      · exact Or.inl mem
      · exact Or.inr mem
  · rintro (mem | mem)
    · exact Or.inr ⟨.m, (step_t _).2 (Or.inl rfl), mem⟩
    · exact Or.inr ⟨.l, (step_t _).2 (Or.inr rfl), mem⟩

theorem branching_words (w : List Unit) : obs branching mark .s w = obs branching mark .t w := by
  cases w with
  | nil => rfl
  | cons a w =>
      cases a
      rw [obs_s, obs_t, Set.union_eq_left.2 (obs_l_subset_m w)]

theorem branching_trees : ¬ treeEq branching mark 2 .s .t := by
  intro eq
  have branches := ((treeEq_succ_iff branching mark 1 .s .t).1 eq).2 ()
  have inT : unfold branching mark 1 .l ∈
      {τ | ∃ y, branching.step .t () y ∧ unfold branching mark 1 y = τ} :=
    ⟨.l, (step_t _).2 (Or.inr rfl), rfl⟩
  rw [← branches] at inT
  obtain ⟨y, step, same⟩ := inT
  obtain rfl := (step_s y).1 step
  have leaves := ((treeEq_succ_iff branching mark 0 .m .l).1 same).2 ()
  have inM : unfold branching mark 0 .v ∈
      {τ | ∃ z, branching.step .m () z ∧ unfold branching mark 0 z = τ} :=
    ⟨.v, (step_m _).2 (Or.inr rfl), rfl⟩
  rw [leaves] at inM
  obtain ⟨z, step', leaf⟩ := inM
  obtain rfl := (step_l z).1 step'
  exact absurd (congrArg ULift.down leaf) (by decide)

/-- Pin: without determinism, equal outcomes on every word do not give equal trees. -/
theorem determinism_needed :
    ¬ Deterministic branching ∧ (∀ w, obs branching mark .s w = obs branching mark .t w) ∧
      ¬ treeEq branching mark 2 .s .t :=
  ⟨branching_not_deterministic, branching_words, branching_trees⟩

/-- Outcomes without the refusal mark: a refused run reports its last observation. -/
def obsStop {S : Type u} {A : Type v} {O : Type x} (T : LTS S A) (out : S → O) :
    S → List A → Set O
  | p, [] => {out p}
  | p, a :: w =>
      {o | ((∀ p', ¬ T.step p a p') ∧ o = out p) ∨
        ∃ p', T.step p a p' ∧ o ∈ obsStop T out p' w}

/-- `true` loops; `false` has no step. -/
def loopOrStop : LTS Bool Unit where
  step b _ b' := b = true ∧ b' = true

/-- Every state observes `0`. -/
def zero (_ : Bool) : Nat := 0

theorem loopOrStop_deterministic : Deterministic loopOrStop :=
  fun first second => first.2.trans second.2.symm

theorem obsStop_const (b : Bool) (w : List Unit) : obsStop loopOrStop zero b w = {0} := by
  induction w generalizing b with
  | nil => rfl
  | cons a w ih =>
      ext o
      simp only [obsStop, Set.mem_setOf_eq, Set.mem_singleton_iff, ih, zero]
      constructor
      · rintro (⟨-, h⟩ | ⟨-, -, h⟩) <;> exact h
      · rintro rfl
        cases b with
        | false => exact Or.inl ⟨fun _ step => Bool.noConfusion step.1, rfl⟩
        | true => exact Or.inr ⟨true, ⟨rfl, rfl⟩, rfl⟩

theorem loopOrStop_trees : ¬ treeEq loopOrStop zero 1 true false := by
  intro eq
  have branches := ((treeEq_succ_iff loopOrStop zero 0 true false).1 eq).2 ()
  have inTrue : unfold loopOrStop zero 0 true ∈
      {τ | ∃ b', loopOrStop.step true () b' ∧ unfold loopOrStop zero 0 b' = τ} :=
    ⟨true, ⟨rfl, rfl⟩, rfl⟩
  rw [branches] at inTrue
  obtain ⟨_, step, -⟩ := inTrue
  exact Bool.noConfusion step.1

theorem loopOrStop_refusal : obs loopOrStop zero true [()] ≠ obs loopOrStop zero false [()] := by
  rw [obs_cons_of_step zero loopOrStop_deterministic [] (show loopOrStop.step true () true from
      ⟨rfl, rfl⟩), obs_cons_of_stuck loopOrStop zero [] (fun _ step => Bool.noConfusion step.1),
    obs_nil]
  intro eq
  exact absurd (Set.singleton_eq_singleton_iff.1 eq) (by simp)

/-- Pin: with the refusal mark dropped, a deterministic system has two states with equal
outcomes on every word and unequal trees; the refusal mark separates them at `[()]`. -/
theorem refusal_needed :
    Deterministic loopOrStop ∧
      (∀ w, obsStop loopOrStop zero true w = obsStop loopOrStop zero false w) ∧
      ¬ treeEq loopOrStop zero 1 true false ∧
      obs loopOrStop zero true [()] ≠ obs loopOrStop zero false [()] :=
  ⟨loopOrStop_deterministic, fun w => (obsStop_const true w).trans (obsStop_const false w).symm,
    loopOrStop_trees, loopOrStop_refusal⟩

end Pins

end WordTesting

end Minerva.Transition

/-! ## Axiom guards -/

/-- info: 'Minerva.Transition.WordTesting.Deterministic' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.WordTesting.Deterministic

/-- info: 'Minerva.Transition.WordTesting.Deterministic.of_projection' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.WordTesting.Deterministic.of_projection

/-- info: 'Minerva.Transition.WordTesting.Tree' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.WordTesting.Tree

/-- info: 'Minerva.Transition.WordTesting.unfold' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.WordTesting.unfold

/-- info: 'Minerva.Transition.WordTesting.treeEq' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.WordTesting.treeEq

/-- info: 'Minerva.Transition.WordTesting.treeEq_zero_iff' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.WordTesting.treeEq_zero_iff

/-- info: 'Minerva.Transition.WordTesting.treeEq_succ_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.WordTesting.treeEq_succ_iff

/-- info: 'Minerva.Transition.WordTesting.obs' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.WordTesting.obs

/-- info: 'Minerva.Transition.WordTesting.obs_nil' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.WordTesting.obs_nil

/-- info: 'Minerva.Transition.WordTesting.obs_cons_of_stuck' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.WordTesting.obs_cons_of_stuck

/-- info: 'Minerva.Transition.WordTesting.obs_cons_of_unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.WordTesting.obs_cons_of_unique

/-- info: 'Minerva.Transition.WordTesting.obs_cons_of_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.WordTesting.obs_cons_of_step

/-- info: 'Minerva.Transition.WordTesting.obs_subset_of_treeEq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.WordTesting.obs_subset_of_treeEq

/-- info: 'Minerva.Transition.WordTesting.words_of_treeEq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.WordTesting.words_of_treeEq

/-- info: 'Minerva.Transition.WordTesting.branch_subset' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.WordTesting.branch_subset

/-- info: 'Minerva.Transition.WordTesting.treeEq_of_words' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.WordTesting.treeEq_of_words

/-- info: 'Minerva.Transition.WordTesting.treeEq_iff_words' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.WordTesting.treeEq_iff_words

/-- info: 'Minerva.Transition.WordTesting.exists_shortest_difference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.WordTesting.exists_shortest_difference

/-- info: 'Minerva.Transition.WordTesting.exists_first_difference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.WordTesting.exists_first_difference

/-- info: 'Minerva.Transition.WordTesting.treeEqAll' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.WordTesting.treeEqAll

/-- info: 'Minerva.Transition.WordTesting.treeEqAll_iff_words' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.WordTesting.treeEqAll_iff_words

/-- info: 'Minerva.Transition.WordTesting.Automaton' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.WordTesting.Automaton

/-- info: 'Minerva.Transition.WordTesting.Automaton.lts' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.WordTesting.Automaton.lts

/-- info: 'Minerva.Transition.WordTesting.Automaton.deterministic' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.WordTesting.Automaton.deterministic

/-- info: 'Minerva.Transition.WordTesting.Automaton.run' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.WordTesting.Automaton.run

/-- info: 'Minerva.Transition.WordTesting.Automaton.obs_eq_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.WordTesting.Automaton.obs_eq_run

/-- info: 'Minerva.Transition.WordTesting.Automaton.treeEq_iff_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.WordTesting.Automaton.treeEq_iff_run

/-- info: 'Minerva.Transition.WordTesting.Pins.Node' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.WordTesting.Pins.Node

/-- info: 'Minerva.Transition.WordTesting.Pins.branching' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.WordTesting.Pins.branching

/-- info: 'Minerva.Transition.WordTesting.Pins.mark' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.WordTesting.Pins.mark

/-- info: 'Minerva.Transition.WordTesting.Pins.step_s' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.WordTesting.Pins.step_s

/-- info: 'Minerva.Transition.WordTesting.Pins.step_t' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.WordTesting.Pins.step_t

/-- info: 'Minerva.Transition.WordTesting.Pins.step_m' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.WordTesting.Pins.step_m

/-- info: 'Minerva.Transition.WordTesting.Pins.step_l' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.WordTesting.Pins.step_l

/-- info: 'Minerva.Transition.WordTesting.Pins.branching_not_deterministic' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.WordTesting.Pins.branching_not_deterministic

/-- info: 'Minerva.Transition.WordTesting.Pins.obs_l_subset_m' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.WordTesting.Pins.obs_l_subset_m

/-- info: 'Minerva.Transition.WordTesting.Pins.obs_s' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.WordTesting.Pins.obs_s

/-- info: 'Minerva.Transition.WordTesting.Pins.obs_t' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.WordTesting.Pins.obs_t

/-- info: 'Minerva.Transition.WordTesting.Pins.branching_words' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.WordTesting.Pins.branching_words

/-- info: 'Minerva.Transition.WordTesting.Pins.branching_trees' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.WordTesting.Pins.branching_trees

/-- info: 'Minerva.Transition.WordTesting.Pins.determinism_needed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.WordTesting.Pins.determinism_needed

/-- info: 'Minerva.Transition.WordTesting.Pins.obsStop' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.WordTesting.Pins.obsStop

/-- info: 'Minerva.Transition.WordTesting.Pins.loopOrStop' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.WordTesting.Pins.loopOrStop

/-- info: 'Minerva.Transition.WordTesting.Pins.zero' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.WordTesting.Pins.zero

/-- info: 'Minerva.Transition.WordTesting.Pins.loopOrStop_deterministic' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.WordTesting.Pins.loopOrStop_deterministic

/-- info: 'Minerva.Transition.WordTesting.Pins.obsStop_const' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.WordTesting.Pins.obsStop_const

/-- info: 'Minerva.Transition.WordTesting.Pins.loopOrStop_trees' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.WordTesting.Pins.loopOrStop_trees

/-- info: 'Minerva.Transition.WordTesting.Pins.loopOrStop_refusal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.WordTesting.Pins.loopOrStop_refusal

/-- info: 'Minerva.Transition.WordTesting.Pins.refusal_needed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.WordTesting.Pins.refusal_needed
