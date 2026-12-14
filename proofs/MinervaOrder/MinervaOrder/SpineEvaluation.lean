import MinervaOrder.SpineBranching
import MinervaOrder.SpineReduction

/-!
# Bounded inert evaluation

Silent work preserves the decoded state and decreases a bounded counter.
At counter zero every source choice is available. No scheduler fairness or
choice of a future visible action is assumed.
-/

namespace MinervaOrder.Spine

variable {S Z A Q O : Type*}

structure Evaluation (implementation : LTS Z (Option A)) (source : LTS S A) where
  decode : Z → S
  delay : ℕ
  remaining : Z → ℕ
  bounded : ∀ z, remaining z ≤ delay
  silent : ∀ {z z'}, implementation.step z none z' →
    decode z' = decode z ∧ remaining z' < remaining z
  visible : ∀ {z a z'}, implementation.step z (some a) z' →
    source.step (decode z) a (decode z')
  progress : ∀ z, 0 < remaining z → ∃ z', implementation.step z none z'
  ready : ∀ z, remaining z = 0 → ∀ a s, source.step (decode z) a s →
    ∃ z', implementation.step z (some a) z' ∧ decode z' = s

namespace Evaluation

variable {T : LTS Z (Option A)} {U : LTS S A} (E : Evaluation T U)

theorem path_project {z z' : Z} {w : List (Option A)} (path : T.Path w z z') :
    U.Path (w.filterMap id) (E.decode z) (E.decode z') := by
  induction path with
  | nil z => exact .nil _
  | @cons a z y z' w step tail ih =>
    cases a with
    | none =>
      simpa only [List.filterMap_cons, id_eq, E.silent step |>.1] using ih
    | some a => exact .cons (E.visible step) ih

theorem silent_decode {z z' : Z} (path : T.TauStar none z z') :
    E.decode z' = E.decode z := by
  induction path with
  | refl => rfl
  | tail _ step ih => exact (E.silent step).1.trans ih

theorem silent_path {z z' : Z} {n : ℕ} (path : T.Path (List.replicate n none) z z') :
    T.TauStar none z z' := by
  induction n generalizing z with
  | zero => cases path; exact .refl
  | succ n ih =>
    obtain ⟨y, step, tail⟩ := (LTS.Path.cons_iff _).mp path
    exact Relation.ReflTransGen.head step (ih tail)

theorem normalize (z : Z) :
    ∃ n z', T.Path (List.replicate n none) z z' ∧
      n ≤ E.remaining z ∧ E.remaining z' = 0 := by
  have go : ∀ k z, E.remaining z = k →
      ∃ n z', T.Path (List.replicate n none) z z' ∧ n ≤ k ∧ E.remaining z' = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro z hk
      by_cases hz : k = 0
      · exact ⟨0, z, .nil _, by omega, hk.trans hz⟩
      · obtain ⟨y, step⟩ := E.progress z (by omega)
        have hy := (E.silent step).2
        obtain ⟨n, z', path, hn, hr⟩ := ih (E.remaining y)
          (hk ▸ hy) y rfl
        exact ⟨n + 1, z', .cons step path, by omega, hr⟩
  exact go (E.remaining z) z rfl

theorem step_lift (z : Z) {a : A} {s : S} (step : U.step (E.decode z) a s) :
    ∃ n y z', T.Path (List.replicate n none) z y ∧ n ≤ E.remaining z ∧
      E.decode y = E.decode z ∧ T.step y (some a) z' ∧ E.decode z' = s := by
  obtain ⟨n, y, path, hn, hr⟩ := E.normalize z
  have heq := E.silent_decode (silent_path path)
  obtain ⟨z', hz, hs⟩ := E.ready y hr a s (heq.symm ▸ step)
  exact ⟨n, y, z', path, hn, heq, hz, hs⟩

theorem path_lift (z : Z) {w : List A} {s : S} (path : U.Path w (E.decode z) s) :
    ∃ v z', T.Path v z z' ∧ v.filterMap id = w ∧ E.decode z' = s := by
  generalize heq : E.decode z = x at path
  induction path generalizing z with
  | nil x => exact ⟨[], z, .nil _, rfl, heq⟩
  | cons step tail ih =>
    obtain ⟨n, y, z', prelude, _, _, visible, decoded⟩ := E.step_lift z (heq.symm ▸ step)
    obtain ⟨v, last, suffix, hv, hl⟩ := ih z' decoded
    refine ⟨List.replicate n none ++ some _ :: v, last,
      prelude.append (.cons visible suffix), ?_, hl⟩
    simp
    exact hv

/-- All administrative choices pay from the same bounded potential. -/
theorem path_cost {z z' : Z} {w : List (Option A)} (path : T.Path w z z') :
    w.length + E.remaining z' ≤ (w.filterMap id).length * (E.delay + 1) + E.remaining z := by
  induction path with
  | nil z => simp
  | @cons a z y z' w step tail ih =>
    cases a with
    | none =>
      have hs := (E.silent step).2
      simpa only [List.length_cons, List.filterMap_cons, id_eq] using
        (show w.length + 1 + E.remaining z' ≤
          (w.filterMap id).length * (E.delay + 1) + E.remaining z by omega)
    | some a =>
      have hb := E.bounded y
      change w.length + 1 + E.remaining z' ≤
        ((w.filterMap id).length + 1) * (E.delay + 1) + E.remaining z
      rw [Nat.add_mul, Nat.one_mul]
      omega

theorem terminal_iff (z : Z) :
    T.Terminal z ↔ E.remaining z = 0 ∧ U.Terminal (E.decode z) := by
  constructor
  · intro ht
    have hr : E.remaining z = 0 := by
      by_contra hn
      obtain ⟨z', hz⟩ := E.progress z (Nat.pos_of_ne_zero hn)
      exact ht none z' hz
    refine ⟨hr, ?_⟩
    intro a s step
    obtain ⟨z', hz, _⟩ := E.ready z hr a s step
    exact ht (some a) z' hz
  · rintro ⟨hr, ht⟩ a z' step
    cases a with
    | none => have := (E.silent step).2; omega
    | some a => exact ht a _ (E.visible step)

theorem terminal_completion (z : Z) :
    U.Terminal (E.decode z) ↔ ∃ n z', T.Path (List.replicate n none) z z' ∧
      n ≤ E.remaining z ∧ T.Terminal z' := by
  constructor
  · intro ht
    obtain ⟨n, z', path, hn, hr⟩ := E.normalize z
    refine ⟨n, z', path, hn, (E.terminal_iff z').mpr ⟨hr, ?_⟩⟩
    rwa [E.silent_decode (silent_path path)]
  · rintro ⟨n, z', path, _, ht⟩
    have terminal := (E.terminal_iff z').mp ht |>.2
    rwa [E.silent_decode (silent_path path)] at terminal

theorem outcomes_eq (observe : S → O) (z : Z) :
    T.outcomes (observe ∘ E.decode) z = U.outcomes observe (E.decode z) := by
  ext o
  constructor
  · rintro ⟨z', reach, ht, ho⟩
    obtain ⟨w, path⟩ := (LTS.reach_iff_path _).mp reach
    exact ⟨E.decode z', (E.path_project path).reach, (E.terminal_iff z').mp ht |>.2, ho⟩
  · rintro ⟨s, reach, ht, ho⟩
    obtain ⟨w, path⟩ := (LTS.reach_iff_path _).mp reach
    obtain ⟨v, y, lifted, _, hy⟩ := E.path_lift z path
    obtain ⟨n, z', cleanup, _, hz⟩ := (E.terminal_completion y).mp (hy.symm ▸ ht)
    refine ⟨z', (lifted.append cleanup).reach, hz, ?_⟩
    change observe (E.decode z') = o
    rw [E.silent_decode (silent_path cleanup), hy]
    exact ho

theorem mustComplete (z : Z) (complete : U.MustComplete (E.decode z)) :
    T.MustComplete z := by
  have go : ∀ s, U.MustComplete s → ∀ z, E.decode z = s → T.MustComplete z := by
    intro s hs
    induction hs with
    | intro s _ ih =>
      have ready : ∀ k z, E.remaining z = k → E.decode z = s → T.MustComplete z := by
        intro k
        induction k using Nat.strong_induction_on with
        | h k inner =>
          intro z hk hz
          refine Acc.intro z ?_
          rintro y ⟨a, step⟩
          cases a with
          | none =>
            exact inner (E.remaining y) (hk ▸ (E.silent step).2) y rfl
              ((E.silent step).1.trans hz)
          | some a => exact ih (E.decode y) ⟨a, hz ▸ E.visible step⟩ y rfl
      exact fun z hz => ready (E.remaining z) z rfl hz
  exact go (E.decode z) complete z rfl

theorem mustComplete_of_path_bound (z : Z) (bound : ℕ)
    (bounded : ∀ w s, U.Path w (E.decode z) s → w.length ≤ bound) : T.MustComplete z := by
  have go : ∀ k s, (∀ w t, U.Path w s t → w.length ≤ k) → U.MustComplete s := by
    intro k
    induction k with
    | zero =>
      intro s hb
      refine Acc.intro s ?_
      rintro t ⟨a, step⟩
      have := hb [a] t (.cons step (.nil _))
      simp at this
    | succ k ih =>
      intro s hb
      refine Acc.intro s ?_
      rintro t ⟨a, step⟩
      apply ih t
      intro w last path
      have := hb (a :: w) last (.cons step path)
      simpa using this
  exact E.mustComplete z (go bound _ bounded)

include E in
theorem silent_mustComplete (z : Z) : (T.silent none).MustComplete z := by
  have go : ∀ k z, E.remaining z = k → (T.silent none).MustComplete z := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro z hz
      refine Acc.intro z ?_
      rintro z' ⟨_, step⟩
      exact ih (E.remaining z') (hz ▸ (E.silent step).2) z' rfl
  exact go (E.remaining z) z rfl

theorem branching : BranchingBisimulation T (U.relabel some) none
    (fun z s => E.decode z = s) := by
  constructor
  · rintro z s rfl a z' step
    cases a with
    | none => exact ⟨E.decode z, E.decode z, .refl, rfl,
        Or.inl ⟨rfl, rfl⟩, (E.silent step).1⟩
    | some a => exact ⟨E.decode z, E.decode z', .refl, rfl,
        Or.inr ⟨a, E.visible step, rfl⟩, rfl⟩
  · rintro s z rfl a s' ⟨b, step, rfl⟩
    obtain ⟨n, y, z', path, _, hy, hz, hs⟩ := E.step_lift z step
    exact ⟨y, z', silent_path path, hy, Or.inr hz, hs⟩

theorem explicit_divergence : DivergencePreservingBisimulation T (U.relabel some) none
    (fun z s => E.decode z = s) where
  branching := E.branching
  forward := by
    intro z s _ run _
    exact False.elim ((LTS.mustComplete_iff_no_infinite _ _).mp
      (E.silent_mustComplete z) ⟨run⟩)
  backward := by
    intro s z _ run _
    obtain ⟨_, a, _, impossible⟩ := run.next 0
    cases impossible

def observed (update : Q → S → A → S → Q) : LTS (Z × Q) (Option A) :=
  T.withMonitor (fun q z a z' => match a with
    | none => q
    | some a => update q (E.decode z) a (E.decode z'))

def withMonitor (update : Q → S → A → S → Q) :
    Evaluation (E.observed update) (U.withMonitor update) where
  decode z := (E.decode z.1, z.2)
  delay := E.delay
  remaining z := E.remaining z.1
  bounded z := E.bounded z.1
  silent step := ⟨Prod.ext (E.silent step.1).1 step.2, (E.silent step.1).2⟩
  visible step := ⟨E.visible step.1, step.2⟩
  progress z positive := by
    obtain ⟨z', step⟩ := E.progress z.1 positive
    exact ⟨(z', z.2), step, rfl⟩
  ready z zero a s step := by
    obtain ⟨z', hs, heq⟩ := E.ready z.1 zero a s.1 step.1
    exact ⟨(z', s.2), ⟨hs, by simpa only [heq] using step.2⟩, Prod.ext heq rfl⟩

end Evaluation

end MinervaOrder.Spine

/-- info: 'MinervaOrder.Spine.Evaluation.path_project' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.Evaluation.path_project

/-- info: 'MinervaOrder.Spine.Evaluation.silent_decode' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Spine.Evaluation.silent_decode

/-- info: 'MinervaOrder.Spine.Evaluation.silent_path' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Spine.Evaluation.silent_path

/-- info: 'MinervaOrder.Spine.Evaluation.normalize' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.Evaluation.normalize

/-- info: 'MinervaOrder.Spine.Evaluation.step_lift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.Evaluation.step_lift

/-- info: 'MinervaOrder.Spine.Evaluation.path_lift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.Evaluation.path_lift

/-- info: 'MinervaOrder.Spine.Evaluation.path_cost' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.Evaluation.path_cost

/-- info: 'MinervaOrder.Spine.Evaluation.terminal_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.Evaluation.terminal_iff

/-- info: 'MinervaOrder.Spine.Evaluation.terminal_completion' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.Evaluation.terminal_completion

/-- info: 'MinervaOrder.Spine.Evaluation.outcomes_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.Evaluation.outcomes_eq

/-- info: 'MinervaOrder.Spine.Evaluation.mustComplete' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Spine.Evaluation.mustComplete

/-- info: 'MinervaOrder.Spine.Evaluation.mustComplete_of_path_bound' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.Evaluation.mustComplete_of_path_bound

/-- info: 'MinervaOrder.Spine.Evaluation.silent_mustComplete' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Spine.Evaluation.silent_mustComplete

/-- info: 'MinervaOrder.Spine.Evaluation.branching' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.Evaluation.branching

/-- info: 'MinervaOrder.Spine.Evaluation.explicit_divergence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.Evaluation.explicit_divergence

/-- info: 'MinervaOrder.Spine.Evaluation.withMonitor' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Spine.Evaluation.withMonitor
