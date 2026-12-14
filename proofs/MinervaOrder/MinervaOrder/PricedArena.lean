import MinervaOrder.OwnedGame

/-!
# The priced arena: energy, the sink, and the side-switch instance (S832 intake)

The question. The report pinned the spectroscopy energy game as an owned attractor
over an arena expanded by an energy vector, with underflow routed to a sink the defender
wins, and attacker-winning budgets upward closed. It also said that the polynomial names,
simulation through nested simulation to bisimulation, live on the pair arena with one
price coordinate, the count of side switches. This module is that kernel and that
instance, with no set-valued arena and no six-dimensional vector.

The model. A priced arena is an owned arena whose moves update an energy or underflow.
Its expansion is an owned arena on configurations, a vertex with its energy, plus one
sink that every underflow reaches. The sink is owned by the existential player and has
no move, so a stuck owner loses there. The side-switch arena is the bisimulation arena
with a side: a challenge from the current side is free, a challenge from the other side
costs one switch, and a reply keeps the side. Observation-constrained nested simulation
at level `n + 1` is a simulation avoiding the observation whose every pair is nested at
level `n` in the reverse direction.

What the module owns:

* the expansion: the sink is never attracted (`Priced.sink_not_attractor`); under
  monotone prices a winning energy stays winning above it (`Priced.win_mono`), so the
  defender's energies are downward closed; at a free energy the priced game is the
  unpriced one (`Priced.win_free`); pruning underflow moves instead of routing them to
  the sink attracts at least as much (`Priced.Win.pruned`), and strictly more on a
  one-move carrier (`Counter.underflow_escapes`);
* the side-switch arena decides nested simulation at every budget: the attacker wins
  from a pair on the left at budget `k` exactly when the pair is not nested at level
  `k + 1` (`nested_win_iff`), and symmetrically from the right (`nested_win_iff_right`);
* the named instances on that one arena, one theorem each: budget zero is simulation
  (`sim_win_iff`), budget zero under the enabled-set observation is ready simulation
  (`ready_win_iff`), budget one is two-nested simulation (`two_nested_win_iff`), and on
  finite carriers no budget wins exactly when the pair is bisimilar
  (`bisimilar_iff_never_win`), because the levels of nested simulation meet in
  bisimilarity there (`nestedSim_forall_iff`, `bisimilar_iff_forall_nestedSim`);
* the carrier: `a.b + a` against `a.b` is similar both ways and not two-nested, so the
  attacker wins at budget one and not at budget zero (`Counter.nested_strict`); the
  switch budget is load-bearing.

Non-claims. No energy vector beyond one natural number is instantiated; the set-valued
spectroscopy arena, the trace family's decorated names, and every weak relation are
outside this module. No decision procedure is stated: the Rust audit expands and solves
at bounded size. Nothing ships.
-/

namespace MinervaOrder.Spine

universe u v w e

/-! ## The priced kernel -/

/-- A priced arena: an owned arena whose moves update an energy, or underflow. -/
structure Priced (V : Type w) (E : Type e) where
  own : V → Bool
  succ : V → V → Prop
  target : V → Prop
  price : V → V → E → Option E

namespace Priced

variable {V : Type w} {E : Type e} (G : Priced V E)

/-- The owner of a configuration; the sink is owned by the existential player. -/
def expOwn : Option (V × E) → Bool
  | none => true
  | some x => G.own x.1

/-- Moves of the expansion: a move with its updated energy, or an underflow into the sink.
The sink has no move. -/
def expSucc : Option (V × E) → Option (V × E) → Prop
  | some x, some y => G.succ x.1 y.1 ∧ G.price x.1 y.1 x.2 = some y.2
  | some x, none => ∃ w, G.succ x.1 w ∧ G.price x.1 w x.2 = none
  | none, _ => False

/-- The target of the expansion; the sink is never a target. -/
def expTarget : Option (V × E) → Prop
  | none => False
  | some x => G.target x.1

/-- The existential player wins from a vertex at an energy. -/
def Win (v : V) (e : E) : Prop := Attractor G.expOwn G.expSucc G.expTarget (some (v, e))

/-- The sink is never attracted: a stuck owner loses. -/
theorem sink_not_attractor : ¬Attractor G.expOwn G.expSucc G.expTarget none := by
  intro h
  cases h with
  | base h => exact h
  | choose _ hs _ => exact hs
  | force ho _ => simp [expOwn] at ho

/-- Monotone prices: more energy never underflows where less did not, and lands higher. -/
def MonotonePrice [Preorder E] : Prop :=
  ∀ v w e f e', e ≤ f → G.price v w e = some e' → ∃ f', G.price v w f = some f' ∧ e' ≤ f'

/-- Upward closure: under monotone prices a winning energy stays winning above it. The
defender's energies are therefore downward closed. -/
theorem win_mono [Preorder E] (hm : G.MonotonePrice) {v : V} {e f : E} (h : G.Win v e)
    (hef : e ≤ f) : G.Win v f := by
  suffices key : ∀ x, Attractor G.expOwn G.expSucc G.expTarget x →
      ∀ v e, x = some (v, e) → ∀ f, e ≤ f →
        Attractor G.expOwn G.expSucc G.expTarget (some (v, f)) from key _ h v e rfl f hef
  intro x hx
  induction hx with
  | base h =>
    rintro v e rfl f _
    exact Attractor.base h
  | @choose x y ho hs hw ih =>
    rintro v e rfl f hef
    cases y with
    | none => exact absurd hw G.sink_not_attractor
    | some y =>
      obtain ⟨hs, hp⟩ := hs
      obtain ⟨f', hf', hle⟩ := hm _ _ _ _ _ hef hp
      exact Attractor.choose (w := some (y.1, f')) ho ⟨hs, hf'⟩ (ih y.1 y.2 rfl f' hle)
  | @force x ho hw ih =>
    rintro v e rfl f hef
    refine Attractor.force ho fun y hy => ?_
    cases y with
    | none =>
      obtain ⟨w, hs, hp⟩ := hy
      exfalso
      rcases hpe : G.price v w e with _ | e'
      · exact G.sink_not_attractor (hw none ⟨w, hs, hpe⟩)
      · obtain ⟨f', hf', _⟩ := hm _ _ _ _ _ hef hpe
        rw [hf'] at hp
        exact nomatch hp
    | some y =>
      obtain ⟨hs, hp⟩ := hy
      rcases hpe : G.price v y.1 e with _ | e'
      · exact absurd (hw none ⟨y.1, hs, hpe⟩) G.sink_not_attractor
      · obtain ⟨f', hf', hle⟩ := hm _ _ _ _ _ hef hpe
        rw [hf'] at hp
        obtain rfl := Option.some.inj hp
        exact ih (some (y.1, e')) ⟨hs, hpe⟩ y.1 e' rfl _ hle

/-- The contrapositive: a losing energy stays losing below it. -/
theorem not_win_mono [Preorder E] (hm : G.MonotonePrice) {v : V} {e f : E} (h : ¬G.Win v f)
    (hef : e ≤ f) : ¬G.Win v e :=
  fun hw => h (G.win_mono hm hw hef)

/-- A free energy: every move keeps it. An unbounded coordinate. -/
def Free (top : E) : Prop := ∀ v w, G.succ v w → G.price v w top = some top

/-- At a free energy the priced game is the unpriced one. -/
theorem win_free {top : E} (h : G.Free top) {v : V} :
    G.Win v top ↔ Attractor G.own G.succ G.target v := by
  constructor
  · intro hw
    suffices key : ∀ x, Attractor G.expOwn G.expSucc G.expTarget x →
        ∀ v, x = some (v, top) → Attractor G.own G.succ G.target v from key _ hw v rfl
    intro x hx
    induction hx with
    | base ht =>
      rintro v rfl
      exact Attractor.base ht
    | @choose x y ho hs hw ih =>
      rintro v rfl
      cases y with
      | none => exact absurd hw G.sink_not_attractor
      | some y =>
        obtain ⟨w, f⟩ := y
        obtain ⟨hs, hp⟩ := hs
        rw [h _ _ hs] at hp
        obtain rfl := Option.some.inj hp
        exact Attractor.choose ho hs (ih w rfl)
    | @force x ho hw ih =>
      rintro v rfl
      exact Attractor.force ho fun w hs => ih (some (w, top)) ⟨hs, h _ _ hs⟩ w rfl
  · intro hv
    induction hv with
    | base ht => exact Attractor.base ht
    | @choose v w ho hs _ ih => exact Attractor.choose (w := some (w, top)) ho ⟨hs, h _ _ hs⟩ ih
    | @force v ho _ ih =>
      refine Attractor.force ho fun y hy => ?_
      cases y with
      | none =>
        obtain ⟨w, hs, hp⟩ := hy
        rw [h _ _ hs] at hp
        exact nomatch hp
      | some y =>
        obtain ⟨w, f⟩ := y
        obtain ⟨hs, hp⟩ := hy
        rw [h _ _ hs] at hp
        obtain rfl := Option.some.inj hp
        exact ih w hs

/-! ### Pruning underflow is unsound -/

/-- The pruned expansion: underflowing moves are deleted instead of reaching the sink. -/
def prunedSucc : V × E → V × E → Prop :=
  fun x y => G.succ x.1 y.1 ∧ G.price x.1 y.1 x.2 = some y.2

/-- The owner of a pruned configuration. -/
def prunedOwn : V × E → Bool := fun x => G.own x.1

/-- The target of a pruned configuration. -/
def prunedTarget : V × E → Prop := fun x => G.target x.1

/-- Pruning attracts at least as much as the sink: every win survives it. -/
theorem Win.pruned {v : V} {e : E} (h : G.Win v e) :
    Attractor G.prunedOwn G.prunedSucc G.prunedTarget (v, e) := by
  suffices key : ∀ x, Attractor G.expOwn G.expSucc G.expTarget x →
      ∀ v e, x = some (v, e) → Attractor G.prunedOwn G.prunedSucc G.prunedTarget (v, e) from
    key _ h v e rfl
  intro x hx
  induction hx with
  | base ht =>
    rintro v e rfl
    exact Attractor.base ht
  | @choose x y ho hs hw ih =>
    rintro v e rfl
    cases y with
    | none => exact absurd hw G.sink_not_attractor
    | some y => exact Attractor.choose ho hs (ih y.1 y.2 rfl)
  | @force x ho hw ih =>
    rintro v e rfl
    exact Attractor.force ho fun y hy => ih (some y) hy y.1 y.2 rfl

end Priced

/-! ## The side-switch arena -/

/-- Which side the attacker challenges from. -/
inductive Side
  | left
  | right
  deriving DecidableEq

/-- The side a move lands on: a challenge fixes the side, a reply keeps it. -/
def sideAfter {S : Type u} {S' : Type w} {A : Type v} : Arena S S' A → Side → Side
  | .pair _ _, s => s
  | .leftChallenge _ _ _, _ => .left
  | .rightChallenge _ _ _, _ => .right

/-- An observation read at a pair, and nowhere else. -/
def pairObs {S : Type u} {S' : Type w} {A : Type v} (obs : S → S' → Prop) : Arena S S' A → Prop
  | .pair p q => obs p q
  | _ => False

section Nested

variable {S S' : Type u} {A : Type v}

/-- The side-switch arena over an observation: the bisimulation arena with a side, where
a challenge from the current side is free, a challenge from the other side costs one
switch, a reply keeps the side, and a pair satisfying the observation is the target. -/
def nested (T : LTS S A) (U : LTS S' A) (obs : S → S' → Prop) :
    Priced (Arena S S' A × Side) ℕ where
  own x := spoilerOwns x.1
  succ x y := ArenaStep T U x.1 y.1 ∧ y.2 = sideAfter y.1 x.2
  target x := pairObs obs x.1
  price x y k := if x.2 = y.2 then some k else match k with | 0 => none | k + 1 => some k

variable (T : LTS S A) (U : LTS S' A) (obs : S → S' → Prop)

theorem nested_price_same (ar ar' : Arena S S' A) (s : Side) (k : ℕ) :
    (nested T U obs).price (ar, s) (ar', s) k = some k := by
  simp [nested]

theorem nested_price_switch_zero (ar ar' : Arena S S' A) {s s' : Side} (h : s ≠ s') :
    (nested T U obs).price (ar, s) (ar', s') 0 = none := by
  simp [nested, h]

theorem nested_price_switch_succ (ar ar' : Arena S S' A) {s s' : Side} (h : s ≠ s') (k : ℕ) :
    (nested T U obs).price (ar, s) (ar', s') (k + 1) = some k := by
  simp [nested, h]

/-- The switch price is monotone. -/
theorem nested_monotonePrice : (nested T U obs).MonotonePrice := by
  rintro ⟨ar, s⟩ ⟨ar', s'⟩ k k' e' hle hp
  by_cases h : s = s'
  · subst h
    rw [nested_price_same T U obs] at hp
    obtain rfl := Option.some.inj hp
    exact ⟨k', nested_price_same T U obs ar ar' s k', hle⟩
  · cases k with
    | zero => rw [nested_price_switch_zero T U obs ar ar' h] at hp; exact nomatch hp
    | succ k =>
      rw [nested_price_switch_succ T U obs ar ar' h] at hp
      obtain rfl := Option.some.inj hp
      obtain ⟨k', rfl⟩ : ∃ j, k' = j + 1 := ⟨k' - 1, by omega⟩
      exact ⟨k', nested_price_switch_succ T U obs ar ar' h k', by omega⟩

/-- Observation-constrained nested simulation. Level zero is everything; level `n + 1` is
a simulation avoiding the observation whose every pair is nested at level `n` in the
reverse direction under the flipped observation. Level one is simulation, level two is
two-nested simulation. -/
def NestedSim : (n : ℕ) → {S S' : Type u} → (S → S' → Prop) → LTS S A → LTS S' A → S → S' → Prop
  | 0, _, _, _, _, _, _, _ => True
  | n + 1, _, _, obs, T, U, p, q =>
    ∃ R, Simulation T U R ∧ R p q ∧ (∀ p' q', R p' q' → ¬obs p' q') ∧
      ∀ p' q', R p' q' → NestedSim n (flip obs) U T q' p'

variable {T U obs}

theorem nestedSim_succ_iff {n : ℕ} {p : S} {q : S'} :
    NestedSim (n + 1) obs T U p q ↔
      ∃ R, Simulation T U R ∧ R p q ∧ (∀ p' q', R p' q' → ¬obs p' q') ∧
        ∀ p' q', R p' q' → NestedSim n (flip obs) U T q' p' :=
  Iff.rfl

/-- A nested pair is nested one level down in the reverse direction. -/
theorem NestedSim.unwrap {n : ℕ} {p : S} {q : S'} (h : NestedSim (n + 1) obs T U p q) :
    NestedSim n (flip obs) U T q p :=
  let ⟨_, _, hpq, _, hnest⟩ := h
  hnest p q hpq

/-- A nested pair avoids the observation. -/
theorem NestedSim.avoid {n : ℕ} {p : S} {q : S'} (h : NestedSim (n + 1) obs T U p q) :
    ¬obs p q :=
  let ⟨_, _, hpq, havoid, _⟩ := h
  havoid p q hpq

/-- The levels decrease. -/
theorem NestedSim.antitone :
    ∀ (n : ℕ) {S S' : Type u} {obs : S → S' → Prop} {T : LTS S A} {U : LTS S' A} {p : S}
      {q : S'}, NestedSim (n + 1) obs T U p q → NestedSim n obs T U p q := by
  intro n
  induction n with
  | zero => intros; trivial
  | succ n ih =>
    intro S S' obs T U p q h
    obtain ⟨R, hR, hpq, havoid, hnest⟩ := h
    exact ⟨R, hR, hpq, havoid, fun p' q' h => ih (hnest p' q' h)⟩

theorem NestedSim.antitone_le {n m : ℕ} (hnm : n ≤ m) {p : S} {q : S'}
    (h : NestedSim m obs T U p q) : NestedSim n obs T U p q := by
  induction hnm with
  | refl => exact h
  | step _ ih => exact ih (NestedSim.antitone _ h)

/-- A bisimulation avoiding the observation is nested at every level. -/
theorem Bisimulation.nestedSim :
    ∀ (n : ℕ) {S S' : Type u} {obs : S → S' → Prop} {T : LTS S A} {U : LTS S' A}
      {R : S → S' → Prop}, Bisimulation T U R → (∀ p q, R p q → ¬obs p q) →
      ∀ {p : S} {q : S'}, R p q → NestedSim n obs T U p q := by
  intro n
  induction n with
  | zero => intros; trivial
  | succ n ih =>
    intro S S' obs T U R hR havoid p q hpq
    exact ⟨R, hR.1, hpq, havoid, fun p' q' h => ih hR.flip (fun q p h => havoid p q h) h⟩

/-! ### The attacker wins exactly when the pair is not nested -/

/-- A same-side challenge is attracted once every reply is. -/
theorem nested_challengeL_attractor {a : A} {p' : S} {q : S'} {s : Side} {k : ℕ}
    (h : ∀ q', U.step q a q' → (nested T U obs).Win (.pair p' q', s) k) :
    Attractor (nested T U obs).expOwn (nested T U obs).expSucc (nested T U obs).expTarget
      (some ((.leftChallenge a p' q, s), k)) := by
  refine Attractor.force rfl fun y hy => ?_
  cases y with
  | none =>
    obtain ⟨⟨w, s'⟩, ⟨hs, hside⟩, hp⟩ := hy
    cases hs with
    | replyL hq' =>
      simp only [sideAfter] at hside
      subst hside
      dsimp only at hp
      rw [nested_price_same T U obs] at hp
      exact nomatch hp
  | some y =>
    obtain ⟨⟨w, s'⟩, k'⟩ := y
    obtain ⟨⟨hs, hside⟩, hp⟩ := hy
    cases hs with
    | replyL hq' =>
      simp only [sideAfter] at hside
      subst hside
      dsimp only at hp
      rw [nested_price_same T U obs] at hp
      obtain rfl := Option.some.inj hp
      exact h _ hq'

theorem nested_challengeR_attractor {a : A} {p : S} {q' : S'} {s : Side} {k : ℕ}
    (h : ∀ p', T.step p a p' → (nested T U obs).Win (.pair p' q', s) k) :
    Attractor (nested T U obs).expOwn (nested T U obs).expSucc (nested T U obs).expTarget
      (some ((.rightChallenge a p q', s), k)) := by
  refine Attractor.force rfl fun y hy => ?_
  cases y with
  | none =>
    obtain ⟨⟨w, s'⟩, ⟨hs, hside⟩, hp⟩ := hy
    cases hs with
    | replyR hp' =>
      simp only [sideAfter] at hside
      subst hside
      dsimp only at hp
      rw [nested_price_same T U obs] at hp
      exact nomatch hp
  | some y =>
    obtain ⟨⟨w, s'⟩, k'⟩ := y
    obtain ⟨⟨hs, hside⟩, hp⟩ := hy
    cases hs with
    | replyR hp' =>
      simp only [sideAfter] at hside
      subst hside
      dsimp only at hp
      rw [nested_price_same T U obs] at hp
      obtain rfl := Option.some.inj hp
      exact h _ hp'

/-- The observation wins at once. -/
theorem nested_win_of_obs {p : S} {q : S'} {s : Side} {k : ℕ} (h : obs p q) :
    (nested T U obs).Win (.pair p q, s) k :=
  Attractor.base h

/-- A free challenge from the left. -/
theorem nested_win_of_challengeL {p : S} {q : S'} {k : ℕ} {a : A} {p' : S} (h : T.step p a p')
    (hc : Attractor (nested T U obs).expOwn (nested T U obs).expSucc (nested T U obs).expTarget
      (some ((.leftChallenge a p' q, .left), k))) :
    (nested T U obs).Win (.pair p q, .left) k :=
  Attractor.choose (w := some ((.leftChallenge a p' q, .left), k)) rfl
    ⟨⟨ArenaStep.challengeL h, rfl⟩, nested_price_same T U obs _ _ _ k⟩ hc

/-- A free challenge from the right. -/
theorem nested_win_of_challengeR {p : S} {q : S'} {k : ℕ} {a : A} {q' : S'} (h : U.step q a q')
    (hc : Attractor (nested T U obs).expOwn (nested T U obs).expSucc (nested T U obs).expTarget
      (some ((.rightChallenge a p q', .right), k))) :
    (nested T U obs).Win (.pair p q, .right) k :=
  Attractor.choose (w := some ((.rightChallenge a p q', .right), k)) rfl
    ⟨⟨ArenaStep.challengeR h, rfl⟩, nested_price_same T U obs _ _ _ k⟩ hc

/-- A switch to the right costs one. -/
theorem nested_win_of_switchR {p : S} {q : S'} {k : ℕ} {a : A} {q' : S'} (h : U.step q a q')
    (hc : Attractor (nested T U obs).expOwn (nested T U obs).expSucc (nested T U obs).expTarget
      (some ((.rightChallenge a p q', .right), k))) :
    (nested T U obs).Win (.pair p q, .left) (k + 1) :=
  Attractor.choose (w := some ((.rightChallenge a p q', .right), k)) rfl
    ⟨⟨ArenaStep.challengeR h, rfl⟩, nested_price_switch_succ T U obs _ _ (by decide) k⟩ hc

/-- A switch to the left costs one. -/
theorem nested_win_of_switchL {p : S} {q : S'} {k : ℕ} {a : A} {p' : S} (h : T.step p a p')
    (hc : Attractor (nested T U obs).expOwn (nested T U obs).expSucc (nested T U obs).expTarget
      (some ((.leftChallenge a p' q, .left), k))) :
    (nested T U obs).Win (.pair p q, .right) (k + 1) :=
  Attractor.choose (w := some ((.leftChallenge a p' q, .left), k)) rfl
    ⟨⟨ArenaStep.challengeL h, rfl⟩, nested_price_switch_succ T U obs _ _ (by decide) k⟩ hc

/-- The reading of every attracted configuration: a pair on the left at budget `k` is not
nested at level `k + 1`, a pair on the right is not nested in the reverse direction, and a
challenge says so of every reply. -/
theorem nested_attractor_reading :
    ∀ x, Attractor (nested T U obs).expOwn (nested T U obs).expSucc (nested T U obs).expTarget x →
      match x with
      | none => True
      | some ((.pair p q, .left), k) => ¬NestedSim (k + 1) obs T U p q
      | some ((.pair p q, .right), k) => ¬NestedSim (k + 1) (flip obs) U T q p
      | some ((.leftChallenge a p' q, .left), k) =>
          ∀ q', U.step q a q' → ¬NestedSim (k + 1) obs T U p' q'
      | some ((.leftChallenge a p' q, .right), k) =>
          ∀ q', U.step q a q' → ¬NestedSim (k + 1) (flip obs) U T q' p'
      | some ((.rightChallenge a p q', .left), k) =>
          ∀ p', T.step p a p' → ¬NestedSim (k + 1) obs T U p' q'
      | some ((.rightChallenge a p q', .right), k) =>
          ∀ p', T.step p a p' → ¬NestedSim (k + 1) (flip obs) U T q' p' := by
  intro x hx
  induction hx with
  | @base x ht =>
    cases x with
    | none => trivial
    | some x =>
      obtain ⟨⟨ar, s⟩, k⟩ := x
      cases ar with
      | pair p q =>
        cases s with
        | left => exact fun h => h.avoid ht
        | right => exact fun h => h.avoid ht
      | leftChallenge a p' q => exact ht.elim
      | rightChallenge a p q' => exact ht.elim
  | @choose x y ho hs hw ih =>
    cases x with
    | none => exact hs.elim
    | some x =>
      obtain ⟨⟨ar, s⟩, k⟩ := x
      cases y with
      | none => exact absurd hw (nested T U obs).sink_not_attractor
      | some y =>
        obtain ⟨⟨ar', s'⟩, k'⟩ := y
        obtain ⟨⟨hstep, hside⟩, hp⟩ := hs
        cases hstep with
        | @challengeL p q a p' h =>
          simp only [sideAfter] at hside
          subst hside
          dsimp only at hp
          cases s with
          | left =>
            rw [nested_price_same T U obs] at hp
            obtain rfl := Option.some.inj hp
            intro hn
            obtain ⟨R, hR, hpq, havoid, hnest⟩ := hn
            obtain ⟨q', hq', hR'⟩ := hR hpq h
            exact ih q' hq' ⟨R, hR, hR', havoid, hnest⟩
          | right =>
            cases k with
            | zero =>
              rw [nested_price_switch_zero T U obs _ _ (by decide)] at hp
              exact nomatch hp
            | succ k =>
              rw [nested_price_switch_succ T U obs _ _ (by decide)] at hp
              obtain rfl := Option.some.inj hp
              intro hn
              obtain ⟨R, hR, hpq, havoid, hnest⟩ := hn.unwrap
              obtain ⟨q', hq', hR'⟩ := hR hpq h
              exact ih q' hq' ⟨R, hR, hR', havoid, hnest⟩
        | @challengeR p q a q' h =>
          simp only [sideAfter] at hside
          subst hside
          dsimp only at hp
          cases s with
          | right =>
            rw [nested_price_same T U obs] at hp
            obtain rfl := Option.some.inj hp
            intro hn
            obtain ⟨R, hR, hqp, havoid, hnest⟩ := hn
            obtain ⟨p', hp', hR'⟩ := hR hqp h
            exact ih p' hp' ⟨R, hR, hR', havoid, hnest⟩
          | left =>
            cases k with
            | zero =>
              rw [nested_price_switch_zero T U obs _ _ (by decide)] at hp
              exact nomatch hp
            | succ k =>
              rw [nested_price_switch_succ T U obs _ _ (by decide)] at hp
              obtain rfl := Option.some.inj hp
              intro hn
              obtain ⟨R, hR, hqp, havoid, hnest⟩ := hn.unwrap
              obtain ⟨p', hp', hR'⟩ := hR hqp h
              exact ih p' hp' ⟨R, hR, hR', havoid, hnest⟩
        | replyL _ => simp [Priced.expOwn, nested, spoilerOwns] at ho
        | replyR _ => simp [Priced.expOwn, nested, spoilerOwns] at ho
  | @force x ho hw ih =>
    cases x with
    | none => simp [Priced.expOwn] at ho
    | some x =>
      obtain ⟨⟨ar, s⟩, k⟩ := x
      cases ar with
      | pair p q => simp [Priced.expOwn, nested, spoilerOwns] at ho
      | leftChallenge a p' q =>
        cases s with
        | left =>
          exact fun q' hq' => ih (some ((.pair p' q', .left), k))
            ⟨⟨ArenaStep.replyL hq', rfl⟩, nested_price_same T U obs _ _ _ k⟩
        | right =>
          exact fun q' hq' => ih (some ((.pair p' q', .right), k))
            ⟨⟨ArenaStep.replyL hq', rfl⟩, nested_price_same T U obs _ _ _ k⟩
      | rightChallenge a p q' =>
        cases s with
        | left =>
          exact fun p' hp' => ih (some ((.pair p' q', .left), k))
            ⟨⟨ArenaStep.replyR hp', rfl⟩, nested_price_same T U obs _ _ _ k⟩
        | right =>
          exact fun p' hp' => ih (some ((.pair p' q', .right), k))
            ⟨⟨ArenaStep.replyR hp', rfl⟩, nested_price_same T U obs _ _ _ k⟩

/-- Soundness: a win at budget `k` from the left refutes nesting at level `k + 1`. -/
theorem nested_win_not {p : S} {q : S'} {k : ℕ} (h : (nested T U obs).Win (.pair p q, .left) k) :
    ¬NestedSim (k + 1) obs T U p q :=
  nested_attractor_reading _ h

theorem nested_win_not_right {p : S} {q : S'} {k : ℕ}
    (h : (nested T U obs).Win (.pair p q, .right) k) : ¬NestedSim (k + 1) (flip obs) U T q p :=
  nested_attractor_reading _ h

/-- Completeness at every budget, both sides at once: an unattracted pair is nested. -/
theorem nestedSim_of_not_win :
    ∀ k : ℕ, (∀ (p : S) (q : S'), ¬(nested T U obs).Win (.pair p q, .left) k →
        NestedSim (k + 1) obs T U p q) ∧
      ∀ (p : S) (q : S'), ¬(nested T U obs).Win (.pair p q, .right) k →
        NestedSim (k + 1) (flip obs) U T q p := by
  intro k
  induction k with
  | zero =>
    constructor
    · intro p q hpq
      refine ⟨fun p q => ¬(nested T U obs).Win (.pair p q, .left) 0, ?_, hpq, ?_, fun _ _ _ => trivial⟩
      · intro p q hpq a p' hp'
        by_contra hnone
        push Not at hnone
        exact hpq (nested_win_of_challengeL hp' (nested_challengeL_attractor hnone))
      · exact fun p q hpq h => hpq (nested_win_of_obs h)
    · intro p q hpq
      refine ⟨fun q p => ¬(nested T U obs).Win (.pair p q, .right) 0, ?_, hpq, ?_, fun _ _ _ => trivial⟩
      · intro q p hpq a q' hq'
        by_contra hnone
        push Not at hnone
        exact hpq (nested_win_of_challengeR hq' (nested_challengeR_attractor hnone))
      · exact fun q p hpq h => hpq (nested_win_of_obs h)
  | succ k ih =>
    constructor
    · intro p q hpq
      refine ⟨fun p q => ¬(nested T U obs).Win (.pair p q, .left) (k + 1), ?_, hpq, ?_, ?_⟩
      · intro p q hpq a p' hp'
        by_contra hnone
        push Not at hnone
        exact hpq (nested_win_of_challengeL hp' (nested_challengeL_attractor hnone))
      · exact fun p q hpq h => hpq (nested_win_of_obs h)
      · intro p q hpq
        refine ⟨fun q p => ¬(nested T U obs).Win (.pair p q, .left) (k + 1) ∨
          ¬(nested T U obs).Win (.pair p q, .right) k, ?_, Or.inl hpq, ?_, ?_⟩
        · rintro q p (hpq | hpq) a q' hq'
          · by_contra hnone
            push Not at hnone
            exact hpq (nested_win_of_switchR hq' (nested_challengeR_attractor fun p' hp' =>
              (hnone p' hp').2))
          · by_contra hnone
            push Not at hnone
            exact hpq (nested_win_of_challengeR hq' (nested_challengeR_attractor fun p' hp' =>
              (hnone p' hp').2))
        · rintro q p (hpq | hpq) h
          · exact hpq (nested_win_of_obs h)
          · exact hpq (nested_win_of_obs h)
        · rintro q p (hpq | hpq)
          · exact NestedSim.antitone _
              (ih.1 p q ((nested T U obs).not_win_mono (nested_monotonePrice T U obs) hpq (Nat.le_succ k)))
          · exact (ih.2 p q hpq).unwrap
    · intro p q hpq
      refine ⟨fun q p => ¬(nested T U obs).Win (.pair p q, .right) (k + 1), ?_, hpq, ?_, ?_⟩
      · intro q p hpq a q' hq'
        by_contra hnone
        push Not at hnone
        exact hpq (nested_win_of_challengeR hq' (nested_challengeR_attractor hnone))
      · exact fun q p hpq h => hpq (nested_win_of_obs h)
      · intro q p hpq
        refine ⟨fun p q => ¬(nested T U obs).Win (.pair p q, .right) (k + 1) ∨
          ¬(nested T U obs).Win (.pair p q, .left) k, ?_, Or.inl hpq, ?_, ?_⟩
        · rintro p q (hpq | hpq) a p' hp'
          · by_contra hnone
            push Not at hnone
            exact hpq (nested_win_of_switchL hp' (nested_challengeL_attractor fun q' hq' =>
              (hnone q' hq').2))
          · by_contra hnone
            push Not at hnone
            exact hpq (nested_win_of_challengeL hp' (nested_challengeL_attractor fun q' hq' =>
              (hnone q' hq').2))
        · rintro p q (hpq | hpq) h
          · exact hpq (nested_win_of_obs h)
          · exact hpq (nested_win_of_obs h)
        · rintro p q (hpq | hpq)
          · exact NestedSim.antitone _
              (ih.2 p q ((nested T U obs).not_win_mono (nested_monotonePrice T U obs) hpq (Nat.le_succ k)))
          · exact (ih.1 p q hpq).unwrap

/-- The side-switch arena decides nested simulation: the attacker wins from a pair on the
left at budget `k` exactly when the pair is not nested at level `k + 1`. -/
theorem nested_win_iff (p : S) (q : S') (k : ℕ) :
    (nested T U obs).Win (.pair p q, .left) k ↔ ¬NestedSim (k + 1) obs T U p q :=
  ⟨nested_win_not, fun h => by
    by_contra hw
    exact h ((nestedSim_of_not_win k).1 p q hw)⟩

/-- From the right the arena decides the reverse direction under the flipped observation. -/
theorem nested_win_iff_right (p : S) (q : S') (k : ℕ) :
    (nested T U obs).Win (.pair p q, .right) k ↔ ¬NestedSim (k + 1) (flip obs) U T q p :=
  ⟨nested_win_not_right, fun h => by
    by_contra hw
    exact h ((nestedSim_of_not_win k).2 p q hw)⟩

/-! ### Named instances -/

/-- Similarity: some simulation relates the two states. -/
def Similar (T : LTS S A) (U : LTS S' A) (p : S) (q : S') : Prop := ∃ R, Simulation T U R ∧ R p q

/-- Level one is simulation avoiding the observation. -/
theorem nestedSim_one_iff {p : S} {q : S'} :
    NestedSim 1 obs T U p q ↔ ∃ R, Simulation T U R ∧ R p q ∧ ∀ p' q', R p' q' → ¬obs p' q' := by
  rw [nestedSim_succ_iff]
  constructor
  · rintro ⟨R, hR, hpq, havoid, _⟩
    exact ⟨R, hR, hpq, havoid⟩
  · rintro ⟨R, hR, hpq, havoid⟩
    exact ⟨R, hR, hpq, havoid, fun _ _ _ => trivial⟩

theorem similar_iff_nestedSim {p : S} {q : S'} :
    Similar T U p q ↔ NestedSim 1 (fun _ _ => False) T U p q := by
  rw [nestedSim_one_iff]
  constructor
  · rintro ⟨R, hR, hpq⟩
    exact ⟨R, hR, hpq, fun _ _ _ h => h⟩
  · rintro ⟨R, hR, hpq, _⟩
    exact ⟨R, hR, hpq⟩

/-- Budget zero, no observation: simulation. -/
theorem sim_win_iff (p : S) (q : S') :
    (nested T U fun _ _ => False).Win (.pair p q, .left) 0 ↔ ¬Similar T U p q := by
  rw [nested_win_iff, similar_iff_nestedSim]

/-- The enabled-set observation: some label is enabled on one side only. -/
def ReadyMismatch (T : LTS S A) (U : LTS S' A) (p : S) (q : S') : Prop :=
  ∃ a, ¬((∃ p', T.step p a p') ↔ ∃ q', U.step q a q')

/-- Ready similarity: a simulation whose every pair enables the same labels. -/
def ReadySimilar (T : LTS S A) (U : LTS S' A) (p : S) (q : S') : Prop :=
  ∃ R, Simulation T U R ∧ R p q ∧ ∀ p' q', R p' q' → ¬ReadyMismatch T U p' q'

/-- Budget zero under the enabled-set observation: ready simulation. -/
theorem ready_win_iff (p : S) (q : S') :
    (nested T U (ReadyMismatch T U)).Win (.pair p q, .left) 0 ↔ ¬ReadySimilar T U p q := by
  rw [nested_win_iff, nestedSim_one_iff]
  rfl

/-- Budget one, no observation: two-nested simulation. -/
theorem two_nested_win_iff (p : S) (q : S') :
    (nested T U fun _ _ => False).Win (.pair p q, .left) 1 ↔
      ¬NestedSim 2 (fun _ _ => False) T U p q :=
  nested_win_iff p q 1

/-! ### The limit on finite carriers -/

/-- A decreasing family of properties over a finite type with a witness at every level has
one witness for all levels. -/
theorem exists_forall_of_antitone {β : Type*} [Finite β] (P : ℕ → β → Prop)
    (hanti : ∀ n b, P (n + 1) b → P n b) (h : ∀ n, ∃ b, P n b) : ∃ b, ∀ n, P n b := by
  classical
  haveI := Fintype.ofFinite β
  have hle : ∀ m n b, m ≤ n → P n b → P m b := by
    intro m n b hmn
    induction hmn with
    | refl => exact id
    | step _ ih => exact fun h => ih (hanti _ b h)
  by_contra hnone
  push Not at hnone
  choose f hf using hnone
  obtain ⟨b, hb⟩ := h (Finset.univ.sup f)
  exact hf b (hle _ _ b (Finset.le_sup (Finset.mem_univ b)) hb)

/-- On finite carriers the levels of nested simulation meet in a bisimulation avoiding the
observation: the pairs nested at every level are one. -/
theorem nestedSim_forall_iff [Finite S] [Finite S'] {p : S} {q : S'} :
    (∀ n, NestedSim n obs T U p q) ↔
      ∃ R, Bisimulation T U R ∧ R p q ∧ ∀ p' q', R p' q' → ¬obs p' q' := by
  constructor
  · intro h
    refine ⟨fun p q => ∀ n, NestedSim (n + 1) obs T U p q, ⟨?_, ?_⟩, fun n => h (n + 1),
      fun p q hpq => (hpq 0).avoid⟩
    · intro p q hpq a p' hp'
      obtain ⟨q', hq'⟩ := exists_forall_of_antitone
        (fun n q' => U.step q a q' ∧ NestedSim (n + 1) obs T U p' q')
        (fun n q' h => ⟨h.1, NestedSim.antitone _ h.2⟩) fun n => by
          obtain ⟨R, hR, hR0, havoid, hnest⟩ := hpq n
          obtain ⟨q', hq', hR'⟩ := hR hR0 hp'
          exact ⟨q', hq', R, hR, hR', havoid, hnest⟩
      exact ⟨q', (hq' 0).1, fun n => (hq' n).2⟩
    · intro q p hpq a q' hq'
      obtain ⟨p', hp'⟩ := exists_forall_of_antitone
        (fun n p' => T.step p a p' ∧ NestedSim (n + 1) obs T U p' q')
        (fun n p' h => ⟨h.1, NestedSim.antitone _ h.2⟩) fun n => by
          obtain ⟨R, hR, hR0, havoid, hnest⟩ := (hpq (n + 2)).unwrap
          obtain ⟨p', hp', hR'⟩ := hR hR0 hq'
          exact ⟨p', hp', (hnest q' p' hR' : NestedSim (n + 1) (flip (flip obs)) T U p' q')⟩
      exact ⟨p', (hp' 0).1, fun n => (hp' n).2⟩
  · rintro ⟨R, hR, hpq, havoid⟩ n
    exact Bisimulation.nestedSim n hR havoid hpq

/-- On finite carriers bisimilarity is nesting at every level. -/
theorem bisimilar_iff_forall_nestedSim [Finite S] [Finite S'] {p : S} {q : S'} :
    Bisimilar T U p q ↔ ∀ n, NestedSim n (fun _ _ => False) T U p q := by
  rw [nestedSim_forall_iff]
  constructor
  · rintro ⟨R, hR, hpq⟩
    exact ⟨R, hR, hpq, fun _ _ _ h => h⟩
  · rintro ⟨R, hR, hpq, _⟩
    exact ⟨R, hR, hpq⟩

/-- On finite carriers no switch budget wins exactly when the pair is bisimilar: the
unbounded coordinate is bisimulation. -/
theorem bisimilar_iff_never_win [Finite S] [Finite S'] (p : S) (q : S') :
    Bisimilar T U p q ↔ ∀ k, ¬(nested T U fun _ _ => False).Win (.pair p q, .left) k := by
  rw [bisimilar_iff_forall_nestedSim]
  constructor
  · intro h k hw
    exact nested_win_not hw (h (k + 1))
  · intro h n
    cases n with
    | zero => trivial
    | succ k =>
      by_contra hn
      exact h k ((nested_win_iff p q k).mpr hn)

end Nested

/-! ## Carriers -/

namespace Counter

/-- A defender vertex with one move to the target, costing one. -/
def underflow : Priced Bool ℕ where
  own v := v
  succ v w := v = false ∧ w = true
  target v := v = true
  price _ _ e := match e with | 0 => none | e + 1 => some e

/-- At budget zero the only move underflows: the sink saves the defender, while pruning
the move leaves the defender stuck and attracted. At budget one the attacker wins. -/
theorem underflow_escapes :
    ¬underflow.Win false 0 ∧ underflow.Win false 1 ∧
      Attractor underflow.prunedOwn underflow.prunedSucc underflow.prunedTarget (false, 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    cases h with
    | base h => exact Bool.false_ne_true h
    | choose ho _ _ => exact Bool.false_ne_true ho
    | force _ hw => exact underflow.sink_not_attractor (hw none ⟨true, ⟨rfl, rfl⟩, rfl⟩)
  · refine Attractor.force rfl fun y hy => ?_
    cases y with
    | none =>
      obtain ⟨w, _, hp⟩ := hy
      simp [underflow] at hp
    | some y =>
      obtain ⟨w, f⟩ := y
      obtain ⟨⟨_, rfl⟩, hp⟩ := hy
      simp [underflow] at hp
      subst hp
      exact Attractor.base rfl
  · refine Attractor.force rfl fun y hy => ?_
    obtain ⟨_, hp⟩ := hy
    simp [underflow] at hp

/-- `a.b + a`: the root reads `a` to a state that reads `b`, or to a terminal state. -/
abbrev sumAB : LTS (Fin 4) (Fin 2) :=
  ⟨fun p a q => (p = 0 ∧ a = 0 ∧ q = 1) ∨ (p = 0 ∧ a = 0 ∧ q = 2) ∨ (p = 1 ∧ a = 1 ∧ q = 3)⟩

/-- `a.b`. -/
abbrev seqAB : LTS (Fin 3) (Fin 2) :=
  ⟨fun p a q => (p = 0 ∧ a = 0 ∧ q = 1) ∨ (p = 1 ∧ a = 1 ∧ q = 2)⟩

/-- The simulation of the sum by the sequence. -/
def sumBySeq (p : Fin 4) (q : Fin 3) : Prop :=
  (p = 0 ∧ q = 0) ∨ (p = 1 ∧ q = 1) ∨ (p = 2 ∧ q = 1) ∨ (p = 3 ∧ q = 2)

instance : DecidableRel sumBySeq := fun p q => by unfold sumBySeq; infer_instance

/-- The simulation of the sequence by the sum. -/
def seqBySum (q : Fin 3) (p : Fin 4) : Prop := (q = 0 ∧ p = 0) ∨ (q = 1 ∧ p = 1) ∨ (q = 2 ∧ p = 3)

instance : DecidableRel seqBySum := fun p q => by unfold seqBySum; infer_instance

theorem sumBySeq_simulation : Simulation sumAB seqAB sumBySeq := by
  unfold Simulation
  decide

theorem seqBySum_simulation : Simulation seqAB sumAB seqBySum := by
  unfold Simulation
  decide

/-- `a.b + a` and `a.b` are similar both ways and not two-nested: the terminal `a`-successor
must be matched by the state that still reads `b`, and no simulation the other way relates
those two. The attacker wins at budget one and not at budget zero: the switch is
load-bearing. -/
theorem nested_strict :
    Similar sumAB seqAB 0 0 ∧ Similar seqAB sumAB 0 0 ∧
      ¬NestedSim 2 (fun _ _ => False) sumAB seqAB 0 0 ∧
      (nested sumAB seqAB fun _ _ => False).Win (.pair 0 0, .left) 1 ∧
      ¬(nested sumAB seqAB fun _ _ => False).Win (.pair 0 0, .left) 0 := by
  have hnot : ¬NestedSim 2 (fun _ _ => False) sumAB seqAB 0 0 := by
    rintro ⟨R, hR, h00, _, hnest⟩
    obtain ⟨q', hq', hR2⟩ := hR h00 (show sumAB.step 0 0 2 from Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
    have hq : q' = 1 := by
      rcases hq' with ⟨_, _, rfl⟩ | ⟨h, _⟩
      · rfl
      · exact absurd h (by decide)
    subst hq
    obtain ⟨R', hR', h12, _, _⟩ := hnest 2 1 hR2
    obtain ⟨p', hp', _⟩ := hR' h12 (show seqAB.step 1 1 2 from Or.inr ⟨rfl, rfl, rfl⟩)
    rcases hp' with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> exact absurd h (by decide)
  refine ⟨⟨sumBySeq, sumBySeq_simulation, Or.inl ⟨rfl, rfl⟩⟩,
    ⟨seqBySum, seqBySum_simulation, Or.inl ⟨rfl, rfl⟩⟩, hnot, ?_, ?_⟩
  · exact (two_nested_win_iff 0 0).mpr hnot
  · rw [sim_win_iff, not_not]
    exact ⟨sumBySeq, sumBySeq_simulation, Or.inl ⟨rfl, rfl⟩⟩

end Counter

/-! ## Axiom footprints -/

/-- info: 'MinervaOrder.Spine.Priced.sink_not_attractor' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.Priced.sink_not_attractor
/-- info: 'MinervaOrder.Spine.Priced.win_mono' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.Priced.win_mono
/-- info: 'MinervaOrder.Spine.Priced.not_win_mono' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.Priced.not_win_mono
/-- info: 'MinervaOrder.Spine.Priced.win_free' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.Priced.win_free
/-- info: 'MinervaOrder.Spine.Priced.Win.pruned' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.Priced.Win.pruned
/-- info: 'MinervaOrder.Spine.nested_price_same' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.nested_price_same
/-- info: 'MinervaOrder.Spine.nested_price_switch_zero' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.nested_price_switch_zero
/-- info: 'MinervaOrder.Spine.nested_price_switch_succ' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.nested_price_switch_succ
/-- info: 'MinervaOrder.Spine.nested_monotonePrice' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.nested_monotonePrice
/-- info: 'MinervaOrder.Spine.nestedSim_succ_iff' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Spine.nestedSim_succ_iff
/-- info: 'MinervaOrder.Spine.NestedSim.unwrap' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Spine.NestedSim.unwrap
/-- info: 'MinervaOrder.Spine.NestedSim.avoid' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Spine.NestedSim.avoid
/-- info: 'MinervaOrder.Spine.NestedSim.antitone' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Spine.NestedSim.antitone
/-- info: 'MinervaOrder.Spine.NestedSim.antitone_le' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Spine.NestedSim.antitone_le
/-- info: 'MinervaOrder.Spine.Bisimulation.nestedSim' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Spine.Bisimulation.nestedSim
/-- info: 'MinervaOrder.Spine.nested_challengeL_attractor' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.nested_challengeL_attractor
/-- info: 'MinervaOrder.Spine.nested_challengeR_attractor' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.nested_challengeR_attractor
/-- info: 'MinervaOrder.Spine.nested_win_of_obs' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.nested_win_of_obs
/-- info: 'MinervaOrder.Spine.nested_win_of_challengeL' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.nested_win_of_challengeL
/-- info: 'MinervaOrder.Spine.nested_win_of_challengeR' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.nested_win_of_challengeR
/-- info: 'MinervaOrder.Spine.nested_win_of_switchR' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.nested_win_of_switchR
/-- info: 'MinervaOrder.Spine.nested_win_of_switchL' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.nested_win_of_switchL
/-- info: 'MinervaOrder.Spine.nested_attractor_reading' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.nested_attractor_reading
/-- info: 'MinervaOrder.Spine.nested_win_not' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.nested_win_not
/-- info: 'MinervaOrder.Spine.nested_win_not_right' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.nested_win_not_right
/-- info: 'MinervaOrder.Spine.nestedSim_of_not_win' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.nestedSim_of_not_win
/-- info: 'MinervaOrder.Spine.nested_win_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.nested_win_iff
/-- info: 'MinervaOrder.Spine.nested_win_iff_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.nested_win_iff_right
/-- info: 'MinervaOrder.Spine.nestedSim_one_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.nestedSim_one_iff
/-- info: 'MinervaOrder.Spine.similar_iff_nestedSim' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.similar_iff_nestedSim
/-- info: 'MinervaOrder.Spine.sim_win_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.sim_win_iff
/-- info: 'MinervaOrder.Spine.ready_win_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.ready_win_iff
/-- info: 'MinervaOrder.Spine.two_nested_win_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.two_nested_win_iff
/-- info: 'MinervaOrder.Spine.exists_forall_of_antitone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.exists_forall_of_antitone
/-- info: 'MinervaOrder.Spine.nestedSim_forall_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.nestedSim_forall_iff
/-- info: 'MinervaOrder.Spine.bisimilar_iff_forall_nestedSim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.bisimilar_iff_forall_nestedSim
/-- info: 'MinervaOrder.Spine.bisimilar_iff_never_win' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.bisimilar_iff_never_win
/-- info: 'MinervaOrder.Spine.Counter.underflow_escapes' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.Counter.underflow_escapes
/-- info: 'MinervaOrder.Spine.Counter.sumBySeq_simulation' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.Counter.sumBySeq_simulation
/-- info: 'MinervaOrder.Spine.Counter.seqBySum_simulation' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.Counter.seqBySum_simulation
/-- info: 'MinervaOrder.Spine.Counter.nested_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.Counter.nested_strict

end MinervaOrder.Spine
