import Minerva.Transition.WordTesting

set_option autoImplicit false

/-!
# Finite comparison graphs for bounded word tests

A candidate `C` and a reference `R` are `WordTesting.Automaton`s with one label type `A` and
one observation type `O`. `Agree C R p w` is equality of `run` on the word `w` from the pair
`p`. This module gives the rule that promotes agreement on words of bounded length to
agreement on all words.

`kind C R p a` classifies one label at a pair: `stop` (both refuse), `error` (exactly one
refuses), `go` (both step). `prun` is the joint run; it stops at the first label that is not
`go`. An `ExactAbs C R Q` has a domain `dom` of pairs closed under joint steps, a map `alpha`
to `Q`, a Boolean `b` (observations differ), a classification `k` and a successor `t`, which
is read only on `go`. Its conditions: R1 `out_bad` (alpha respects `b`), R2 `kind_eq` (alpha
respects `k`; with `kind_eq_stop_iff`, `kind_eq_error_iff` and `kind_eq_go_iff`), R3
`succ_eq` (alpha respects `t`). `apath` is the abstract run; it is deterministic.

Claims:
* `map_alpha_prun`: on the domain, `alpha` maps the joint run onto the abstract run, word by
  word. So each abstract path has a concrete path from the same pair;
* `agreeAll_iff_pairs`: all words agree iff each jointly reached pair has equal observations
  and no `error` label;
* `agreeAll_iff_safe` (Theorem R): all words agree iff no node reachable from `alpha p` has
  `b = true` or an `error` label; `agreeAll_iff_safe_roots` is the form over an initial
  relation with a root list, its coverage and its realizability (R5);
* `witness_le_reachCard` and `witness_le_card` (Theorem W): a word that separates has a
  separating word of length at most `N = reachCard`, the count of reachable nodes, and so at
  most `Fintype.card Q`; `output_witness_le_pred`: an output difference has a separating word
  of length at most `N - 1`; `agree_of_agree_card`: agreement on words of length at most `N`
  gives agreement on all words;
* `cancel_append`, `agree_iff_reduce`, `agreeAll_iff_reduce` (Theorem C): with an injective
  decomposition of the observation into a key, a current view and a `List` history that each
  step extends by `emit`, equal histories cancel from the comparison. The comparator over
  (key, view) is exact on every word when both sides append equally on each joint step;
* `SafeInv.agreeAll`: an inductive relation inside literal agreement gives agreement on all
  words; `SafeInv.ofAgreeAll`: agreement on all words is such a relation.

Pins (`ComparisonGraphExamples`): the two chain graphs with three nodes (output witness
length 2, enabledness witness length 3), the one-node graph with a label enabled only on the
candidate (witness length 1), a safe invariant over a family with no finite exact graph, and
a merged graph that breaks R2 and has an abstract path with no concrete path.

Non-claims. No orbit reduction, no numeric fragment and no shared clock. Theorem C covers the
free monoid `List` only. Cancellation removes the history from the comparator, not from the
state: `reduce` keeps the state type and the step function, so a later read of the history is
still part of the state. No Rust certificate or validator. No statement about any specific
machine: a later slice must supply the automata, the domain and the five conditions. The
pins report equal observations for every input word of length at most the stated bound, with
the alphabet, the initial pair and the step function named in each pin; a pin makes no claim
about longer words except through `agree_of_agree_card` or a `SafeInv`.
-/

namespace Minerva.Transition

universe u u' v x w y z

namespace ComparisonGraph

open WordTesting

variable {SC : Type u} {SR : Type u'} {A : Type v} {O : Type x}

/-! ## Pairs, kinds and the joint run -/

/-- Equal outcomes of the candidate and the reference on one word. -/
def Agree (C : Automaton SC A O) (R : Automaton SR A O) (p : SC × SR) (w : List A) : Prop :=
  C.run p.1 w = R.run p.2 w

instance [DecidableEq O] (C : Automaton SC A O) (R : Automaton SR A O) (p : SC × SR)
    (w : List A) : Decidable (Agree C R p w) :=
  inferInstanceAs (Decidable (C.run p.1 w = R.run p.2 w))

/-- The three cases of one label at a pair. -/
inductive Kind
  | stop
  | error
  | go
  deriving DecidableEq, Repr

/-- `stop` if both refuse, `go` if both step, `error` otherwise. -/
def kind (C : Automaton SC A O) (R : Automaton SR A O) (p : SC × SR) (a : A) : Kind :=
  match C.next p.1 a, R.next p.2 a with
  | none, none => .stop
  | some _, some _ => .go
  | _, _ => .error

variable (C : Automaton SC A O) (R : Automaton SR A O)

theorem kind_eq_stop_iff (p : SC × SR) (a : A) :
    kind C R p a = .stop ↔ C.next p.1 a = none ∧ R.next p.2 a = none := by
  cases hc : C.next p.1 a <;> cases hr : R.next p.2 a <;> simp [kind, hc, hr]

theorem kind_eq_error_iff (p : SC × SR) (a : A) :
    kind C R p a = .error ↔ (C.next p.1 a).isSome ≠ (R.next p.2 a).isSome := by
  cases hc : C.next p.1 a <;> cases hr : R.next p.2 a <;> simp [kind, hc, hr]

theorem kind_eq_go_iff (p : SC × SR) (a : A) :
    kind C R p a = .go ↔ (C.next p.1 a).isSome ∧ (R.next p.2 a).isSome := by
  cases hc : C.next p.1 a <;> cases hr : R.next p.2 a <;> simp [kind, hc, hr]

/-- The joint run: both sides step on each label; it ends at the first label that is not `go`. -/
def prun : SC × SR → List A → Option (SC × SR)
  | p, [] => some p
  | p, a :: w =>
      match C.next p.1 a, R.next p.2 a with
      | some c', some r' => prun (c', r') w
      | _, _ => none

variable {C R}

theorem prun_cons_go {p : SC × SR} {a : A} {c' : SC} {r' : SR} (w : List A)
    (hc : C.next p.1 a = some c') (hr : R.next p.2 a = some r') :
    prun C R p (a :: w) = prun C R (c', r') w := by
  simp [prun, hc, hr]

theorem prun_cons_of_ne_go {p : SC × SR} {a : A} (w : List A) (h : kind C R p a ≠ .go) :
    prun C R p (a :: w) = none := by
  cases hc : C.next p.1 a <;> cases hr : R.next p.2 a <;> simp_all [prun, kind]

theorem agree_cons_go {p : SC × SR} {a : A} {c' : SC} {r' : SR} (w : List A)
    (hc : C.next p.1 a = some c') (hr : R.next p.2 a = some r') :
    Agree C R p (a :: w) ↔ Agree C R (c', r') w := by
  simp [Agree, Automaton.run, hc, hr]

/-! ## Concrete witnesses -/

/-- An unequal observation at a jointly reached pair separates the word that reaches it. -/
theorem not_agree_of_out : ∀ (u : List A) {p p' : SC × SR}, prun C R p u = some p' →
    C.out p'.1 ≠ R.out p'.2 → ¬ Agree C R p u
  | [], p, p', reach, bad, agree => by
      cases reach
      exact bad (Option.some.inj agree)
  | a :: u, p, p', reach, bad, agree => by
      cases hc : C.next p.1 a with
      | none => simp [prun, hc] at reach
      | some c' =>
        cases hr : R.next p.2 a with
        | none => simp [prun, hc, hr] at reach
        | some r' =>
          rw [prun_cons_go u hc hr] at reach
          exact not_agree_of_out u reach bad ((agree_cons_go u hc hr).1 agree)

/-- An `error` label at a jointly reached pair separates the word that reaches it, extended
by that label. -/
theorem not_agree_of_error : ∀ (u : List A) {p p' : SC × SR} {a : A}, prun C R p u = some p' →
    kind C R p' a = .error → ¬ Agree C R p (u ++ [a])
  | [], p, p', a, reach, err, agree => by
      cases reach
      cases hc : C.next p.1 a <;> cases hr : R.next p.2 a <;>
        simp_all [kind, Agree, Automaton.run]
  | b :: u, p, p', a, reach, err, agree => by
      cases hc : C.next p.1 b with
      | none => simp [prun, hc] at reach
      | some c' =>
        cases hr : R.next p.2 b with
        | none => simp [prun, hc, hr] at reach
        | some r' =>
          rw [prun_cons_go u hc hr] at reach
          exact not_agree_of_error u reach err ((agree_cons_go (u ++ [a]) hc hr).1 agree)

/-- A separating word has a jointly reached pair with unequal observations, or an `error`
label at a pair reached by a proper prefix. -/
theorem exists_bad_of_not_agree : ∀ (w : List A) (p : SC × SR), ¬ Agree C R p w →
    ∃ u p', prun C R p u = some p' ∧ u.length ≤ w.length ∧
      (C.out p'.1 ≠ R.out p'.2 ∨ (u.length < w.length ∧ ∃ a, kind C R p' a = .error))
  | [], p, h => ⟨[], p, rfl, le_rfl, Or.inl fun eq => h (congrArg some eq)⟩
  | a :: w, p, h => by
      cases hc : C.next p.1 a with
      | none =>
        cases hr : R.next p.2 a with
        | none => exact absurd (by simp [Agree, Automaton.run, hc, hr]) h
        | some r' =>
          exact ⟨[], p, rfl, Nat.zero_le _,
            Or.inr ⟨Nat.succ_pos _, a, by simp [kind, hc, hr]⟩⟩
      | some c' =>
        cases hr : R.next p.2 a with
        | none =>
          exact ⟨[], p, rfl, Nat.zero_le _,
            Or.inr ⟨Nat.succ_pos _, a, by simp [kind, hc, hr]⟩⟩
        | some r' =>
          obtain ⟨u, p', reach, len, bad⟩ :=
            exists_bad_of_not_agree w (c', r') fun agree => h ((agree_cons_go w hc hr).2 agree)
          refine ⟨a :: u, p', by rw [prun_cons_go u hc hr]; exact reach,
            Nat.succ_le_succ len, ?_⟩
          rcases bad with bad | ⟨lt, err⟩
          · exact Or.inl bad
          · exact Or.inr ⟨Nat.succ_lt_succ lt, err⟩

/-- All words agree iff each jointly reached pair has equal observations and no `error`. -/
theorem agreeAll_iff_pairs (p : SC × SR) :
    (∀ w, Agree C R p w) ↔ ∀ u p', prun C R p u = some p' →
      C.out p'.1 = R.out p'.2 ∧ ∀ a, kind C R p' a ≠ .error := by
  constructor
  · intro agree u p' reach
    exact ⟨Classical.byContradiction fun ne => not_agree_of_out u reach ne (agree u),
      fun a err => not_agree_of_error u reach err (agree _)⟩
  · intro safe w
    by_contra h
    obtain ⟨u, p', reach, -, bad⟩ := exists_bad_of_not_agree w p h
    rcases bad with bad | ⟨-, a, err⟩
    · exact bad (safe u p' reach).1
    · exact (safe u p' reach).2 a err

/-! ## The abstract graph -/

variable {Q : Type w}

/-- The abstract run: it follows `t` while `k` says `go`. -/
def apath (k : Q → A → Kind) (t : Q → A → Option Q) : Q → List A → Option Q
  | q, [] => some q
  | q, a :: w => if k q a = .go then (t q a).bind fun q' => apath k t q' w else none

theorem apath_append (k : Q → A → Kind) (t : Q → A → Option Q) :
    ∀ (q : Q) (u v : List A), apath k t q (u ++ v) = (apath k t q u).bind (apath k t · v)
  | q, [], v => rfl
  | q, a :: u, v => by
      simp only [List.cons_append, apath]
      split
      · cases t q a with
        | none => rfl
        | some q' => exact apath_append k t q' u v
      · rfl

/-- The nodes reachable from `q₀`. -/
def Reach (k : Q → A → Kind) (t : Q → A → Option Q) (q₀ q : Q) : Prop :=
  ∃ u, apath k t q₀ u = some q

noncomputable instance [Fintype Q] (k : Q → A → Kind) (t : Q → A → Option Q) (q₀ : Q) :
    Fintype {q // Reach k t q₀ q} := by
  classical exact inferInstance

/-- `N`: the count of nodes reachable from `q₀`. -/
noncomputable def reachCard [Fintype Q] (k : Q → A → Kind) (t : Q → A → Option Q)
    (q₀ : Q) : Nat :=
  Fintype.card {q // Reach k t q₀ q}

theorem reachCard_le_card [Fintype Q] (k : Q → A → Kind) (t : Q → A → Option Q) (q₀ : Q) :
    reachCard k t q₀ ≤ Fintype.card Q :=
  Fintype.card_subtype_le _

theorem reachCard_pos [Fintype Q] (k : Q → A → Kind) (t : Q → A → Option Q) (q₀ : Q) :
    0 < reachCard k t q₀ :=
  haveI : Nonempty {q // Reach k t q₀ q} := ⟨⟨q₀, [], rfl⟩⟩
  Fintype.card_pos

/-- A path to a node can be shortened below the reachable count: the run is deterministic,
so a repeated node closes a cycle that can be cut. -/
theorem exists_short_path [Fintype Q] (k : Q → A → Kind) (t : Q → A → Option Q) (q₀ : Q) :
    ∀ (n : Nat) (u : List A) (q : Q), u.length = n → apath k t q₀ u = some q →
      ∃ u', apath k t q₀ u' = some q ∧ u'.length < reachCard k t q₀ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro u q len path
  by_cases short : u.length < reachCard k t q₀
  · exact ⟨u, path, short⟩
  have pre (i : Nat) : ∃ s, apath k t q₀ (u.take i) = some s := by
    have split := apath_append k t q₀ (u.take i) (u.drop i)
    rw [List.take_append_drop, path] at split
    cases h : apath k t q₀ (u.take i) with
    | none => simp [h] at split
    | some s => exact ⟨s, rfl⟩
  let f : Fin (u.length + 1) → {q // Reach k t q₀ q} := fun i =>
    ⟨(apath k t q₀ (u.take i)).getD q₀, by
      obtain ⟨s, hs⟩ := pre i
      exact ⟨u.take i, by rw [hs]; rfl⟩⟩
  have notInj : ¬ Function.Injective f := fun inj => by
    have := Fintype.card_le_of_injective f inj
    rw [Fintype.card_fin] at this
    exact short (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) this)
  simp only [Function.Injective, not_forall] at notInj
  obtain ⟨i, j, same, ne⟩ := notInj
  have key : ∀ i j : Fin (u.length + 1), i < j → f i = f j →
      ∃ u', apath k t q₀ u' = some q ∧ u'.length < reachCard k t q₀ := by
    intro i j lt same
    obtain ⟨s, hs⟩ := pre i
    obtain ⟨s', hs'⟩ := pre j
    have eq : s = s' := by
      have := congrArg Subtype.val same
      simp only [f, hs, hs', Option.getD_some] at this
      exact this
    subst eq
    have shorter : apath k t q₀ (u.take i ++ u.drop j) = some q := by
      have whole := apath_append k t q₀ (u.take j) (u.drop j)
      rw [List.take_append_drop, hs', Option.bind_some] at whole
      rw [apath_append, hs, Option.bind_some, ← whole, path]
    have hj := j.isLt
    exact ih _ (by rw [← len]; simp; omega) _ q rfl shorter
  rcases lt_or_gt_of_ne ne with lt | gt
  · exact key i j lt same
  · exact key j i gt same.symm

/-- A finite exact comparison abstraction. The successor `t` is read only on
`go`. -/
structure ExactAbs (C : Automaton SC A O) (R : Automaton SR A O) (Q : Type w) where
  dom : SC × SR → Prop
  closed : ∀ p, dom p → ∀ a c' r', C.next p.1 a = some c' → R.next p.2 a = some r' →
    dom (c', r')
  alpha : SC × SR → Q
  b : Q → Bool
  k : Q → A → Kind
  t : Q → A → Option Q
  /-- R1: alpha respects `b`. -/
  out_bad : ∀ p, dom p → (b (alpha p) = true ↔ C.out p.1 ≠ R.out p.2)
  /-- R2: alpha respects `k`; `kind` gives STOP, ERROR and GO. -/
  kind_eq : ∀ p, dom p → ∀ a, k (alpha p) a = kind C R p a
  /-- R3: alpha respects `t` on GO. -/
  succ_eq : ∀ p, dom p → ∀ a c' r', C.next p.1 a = some c' → R.next p.2 a = some r' →
    t (alpha p) a = some (alpha (c', r'))

namespace ExactAbs

variable (G : ExactAbs C R Q)

theorem prun_dom : ∀ (w : List A) {p p' : SC × SR}, G.dom p → prun C R p w = some p' →
    G.dom p'
  | [], p, p', hp, reach => by cases reach; exact hp
  | a :: w, p, p', hp, reach => by
      cases hc : C.next p.1 a with
      | none => simp [prun, hc] at reach
      | some c' =>
        cases hr : R.next p.2 a with
        | none => simp [prun, hc, hr] at reach
        | some r' =>
          rw [prun_cons_go w hc hr] at reach
          exact prun_dom w (G.closed p hp a c' r' hc hr) reach

/-- Exact path correspondence: `alpha` maps the joint run onto the abstract run. -/
theorem map_alpha_prun : ∀ (w : List A) (p : SC × SR), G.dom p →
    (prun C R p w).map G.alpha = apath G.k G.t (G.alpha p) w
  | [], p, _ => rfl
  | a :: w, p, hp => by
      cases hc : C.next p.1 a with
      | none =>
        have ne : kind C R p a ≠ .go := by
          cases hr : R.next p.2 a <;> simp [kind, hc, hr]
        rw [prun_cons_of_ne_go w ne]
        simp [apath, G.kind_eq p hp a, ne]
      | some c' =>
        cases hr : R.next p.2 a with
        | none =>
          have ne : kind C R p a ≠ .go := by simp [kind, hc, hr]
          rw [prun_cons_of_ne_go w ne]
          simp [apath, G.kind_eq p hp a, ne]
        | some r' =>
          have go : kind C R p a = .go := by simp [kind, hc, hr]
          rw [prun_cons_go w hc hr, map_alpha_prun w _ (G.closed p hp a c' r' hc hr)]
          simp [apath, G.kind_eq p hp a, go, G.succ_eq p hp a c' r' hc hr]

/-- Each abstract path from `alpha p` has a joint run from `p` with that image. -/
theorem lift {p : SC × SR} (hp : G.dom p) {w : List A} {q : Q}
    (path : apath G.k G.t (G.alpha p) w = some q) :
    ∃ p', prun C R p w = some p' ∧ G.alpha p' = q ∧ G.dom p' := by
  rw [← G.map_alpha_prun w p hp] at path
  obtain ⟨p', reach, img⟩ := Option.map_eq_some_iff.1 path
  exact ⟨p', reach, img, G.prun_dom w hp reach⟩

/-- Safety of an abstract node: no reachable node has `b = true` or an `error` label. -/
def Safe (q₀ : Q) : Prop :=
  ∀ u q, apath G.k G.t q₀ u = some q → G.b q = false ∧ ∀ a, G.k q a ≠ .error

/-- Theorem R: on the domain, all words agree iff the reachable graph is safe. -/
theorem agreeAll_iff_safe {p : SC × SR} (hp : G.dom p) :
    (∀ w, Agree C R p w) ↔ G.Safe (G.alpha p) := by
  rw [agreeAll_iff_pairs]
  constructor
  · intro pairs u q path
    obtain ⟨p', reach, rfl, hp'⟩ := G.lift hp path
    obtain ⟨eq, noErr⟩ := pairs u p' reach
    refine ⟨Bool.eq_false_iff.2 fun bad => (G.out_bad p' hp').1 bad eq, fun a => ?_⟩
    rw [G.kind_eq p' hp' a]
    exact noErr a
  · intro safe u p' reach
    have hp' := G.prun_dom u hp reach
    have path : apath G.k G.t (G.alpha p) u = some (G.alpha p') := by
      rw [← G.map_alpha_prun u p hp, reach]; rfl
    obtain ⟨good, noErr⟩ := safe u _ path
    refine ⟨Classical.byContradiction fun ne => ?_, fun a => ?_⟩
    · rw [(G.out_bad p' hp').2 ne] at good
      exact Bool.noConfusion good
    · rw [← G.kind_eq p' hp' a]
      exact noErr a

/-- Theorem R over an initial relation `I` with a root list `roots` (R5: coverage and
realizability). -/
theorem agreeAll_iff_safe_roots (I : SC × SR → Prop) (sub : ∀ p, I p → G.dom p)
    (roots : List Q) (cover : ∀ p, I p → G.alpha p ∈ roots)
    (realize : ∀ q ∈ roots, ∃ p, I p ∧ G.alpha p = q) :
    (∀ p, I p → ∀ w, Agree C R p w) ↔ ∀ q ∈ roots, G.Safe q := by
  constructor
  · intro agree q mem
    obtain ⟨p, ip, rfl⟩ := realize q mem
    exact (G.agreeAll_iff_safe (sub p ip)).1 (agree p ip)
  · intro safe p ip
    exact (G.agreeAll_iff_safe (sub p ip)).2 (safe _ (cover p ip))

/-! ## Witness length -/

/-- Theorem W: a separating word gives one of length at most `N`, the reachable count. -/
theorem witness_le_reachCard [Fintype Q] {p : SC × SR} (hp : G.dom p) {w : List A}
    (h : ¬ Agree C R p w) :
    ∃ w', ¬ Agree C R p w' ∧ w'.length ≤ reachCard G.k G.t (G.alpha p) := by
  obtain ⟨u, p', reach, -, bad⟩ := exists_bad_of_not_agree w p h
  have path : apath G.k G.t (G.alpha p) u = some (G.alpha p') := by
    rw [← G.map_alpha_prun u p hp, reach]; rfl
  have hp' := G.prun_dom u hp reach
  obtain ⟨u', path', short⟩ := exists_short_path G.k G.t _ _ u _ rfl path
  obtain ⟨p'', reach', img, hp''⟩ := G.lift hp path'
  rcases bad with bad | ⟨-, a, err⟩
  · refine ⟨u', not_agree_of_out u' reach' ?_, short.le⟩
    exact (G.out_bad p'' hp'').1 (by rw [img]; exact (G.out_bad p' hp').2 bad)
  · refine ⟨u' ++ [a], not_agree_of_error u' reach' ?_, by simp; omega⟩
    rw [← G.kind_eq p'' hp'' a, img, G.kind_eq p' hp' a]
    exact err

/-- Theorem W with `N` bounded by the node count of `Q`. -/
theorem witness_le_card [Fintype Q] {p : SC × SR} (hp : G.dom p) {w : List A}
    (h : ¬ Agree C R p w) : ∃ w', ¬ Agree C R p w' ∧ w'.length ≤ Fintype.card Q := by
  obtain ⟨w', h', len⟩ := G.witness_le_reachCard hp h
  exact ⟨w', h', len.trans (reachCard_le_card _ _ _)⟩

/-- An unequal observation at a jointly reached pair gives a separating word of length at
most `N - 1`. -/
theorem output_witness_le_pred [Fintype Q] {p p' : SC × SR} (hp : G.dom p) {u : List A}
    (reach : prun C R p u = some p') (bad : C.out p'.1 ≠ R.out p'.2) :
    ∃ w', ¬ Agree C R p w' ∧ w'.length ≤ reachCard G.k G.t (G.alpha p) - 1 := by
  have path : apath G.k G.t (G.alpha p) u = some (G.alpha p') := by
    rw [← G.map_alpha_prun u p hp, reach]; rfl
  have hp' := G.prun_dom u hp reach
  obtain ⟨u', path', short⟩ := exists_short_path G.k G.t _ _ u _ rfl path
  obtain ⟨p'', reach', img, hp''⟩ := G.lift hp path'
  refine ⟨u', not_agree_of_out u' reach' ?_, by omega⟩
  exact (G.out_bad p'' hp'').1 (by rw [img]; exact (G.out_bad p' hp').2 bad)

/-- Promotion: agreement on every word of length at most `N` gives agreement on all words. -/
theorem agree_of_agree_card [Fintype Q] {p : SC × SR} (hp : G.dom p)
    (bounded : ∀ w : List A, w.length ≤ reachCard G.k G.t (G.alpha p) → Agree C R p w) :
    ∀ w, Agree C R p w := fun _ =>
  Classical.byContradiction fun h =>
    let ⟨w', h', len⟩ := G.witness_le_reachCard hp h
    h' (bounded w' len)

/-- Promotion with `N` bounded by `Fintype.card Q`. -/
theorem agree_of_agree_fintypeCard [Fintype Q] {p : SC × SR} (hp : G.dom p)
    (bounded : ∀ w : List A, w.length ≤ Fintype.card Q → Agree C R p w) :
    ∀ w, Agree C R p w :=
  G.agree_of_agree_card hp fun w len => bounded w (len.trans (reachCard_le_card _ _ _))

end ExactAbs

/-! ## Cancellation of a list history -/

variable {K : Type y} {V : Type z} {E : Type w}

/-- An injective decomposition of the observation into a key, a current view and a list
history, with the reconstruction law of each step. `enc` is shared by both sides. -/
structure Ledger {S : Type u} (M : Automaton S A O) (enc : K × V × List E → O) where
  key : S → K
  view : S → V
  hist : S → List E
  emit : S → A → List E
  out_eq : ∀ s, M.out s = enc (key s, view s, hist s)
  key_step : ∀ {s a s'}, M.next s a = some s' → key s' = key s
  hist_step : ∀ {s a s'}, M.next s a = some s' → hist s' = hist s ++ emit s a

/-- The comparator without the history: same states and steps, observation (key, view). The
history stays in the state; only the comparison drops it. -/
def reduce {S : Type u} {M : Automaton S A O} {enc : K × V × List E → O}
    (L : Ledger M enc) : Automaton S A (K × V) :=
  ⟨M.next, fun s => (L.key s, L.view s)⟩

variable {enc : K × V × List E → O}

@[simp] theorem reduce_next {S : Type u} {M : Automaton S A O} (L : Ledger M enc) :
    (reduce L).next = M.next := rfl

theorem reduce_run_isSome {S : Type u} {M : Automaton S A O} (L : Ledger M enc) :
    ∀ (s : S) (w : List A), ((reduce L).run s w).isSome = (M.run s w).isSome
  | s, [] => rfl
  | s, a :: w => by
      cases h : M.next s a with
      | none => simp [Automaton.run, reduce, h]
      | some s' =>
        simp only [Automaton.run, reduce, h]
        exact reduce_run_isSome L s' w

theorem reduce_run_eq_none {S : Type u} {M : Automaton S A O} (L : Ledger M enc)
    (s : S) (w : List A) : (reduce L).run s w = none ↔ M.run s w = none := by
  rw [← Option.not_isSome_iff_eq_none, ← Option.not_isSome_iff_eq_none,
    reduce_run_isSome]

/-- Theorem C, one step: from equal keys and histories, the successor observations agree iff
the views and the emitted segments agree. The proof cancels the common left prefix. -/
theorem cancel_append (inj : Function.Injective enc) (LC : Ledger C enc) (LR : Ledger R enc)
    {c c' : SC} {r r' : SR} {a : A} (hk : LC.key c = LR.key r) (hh : LC.hist c = LR.hist r)
    (sc : C.next c a = some c') (sr : R.next r a = some r') :
    C.out c' = R.out r' ↔ LC.view c' = LR.view r' ∧ LC.emit c a = LR.emit r a := by
  rw [LC.out_eq, LR.out_eq, inj.eq_iff, LC.key_step sc, LR.key_step sr, LC.hist_step sc,
    LR.hist_step sr, hk, hh]
  simp

/-- Equal emissions on each joint step from each jointly reached pair. -/
def EqualAppend (LC : Ledger C enc) (LR : Ledger R enc) (p : SC × SR) : Prop :=
  ∀ u p', prun C R p u = some p' → ∀ a c' r', C.next p'.1 a = some c' →
    R.next p'.2 a = some r' → LC.emit p'.1 a = LR.emit p'.2 a

/-- Theorem C, comparator form: from equal keys and histories, and equal emissions on joint
steps, the comparator over (key, view) is exact on every word. -/
theorem agree_iff_reduce (inj : Function.Injective enc) (LC : Ledger C enc)
    (LR : Ledger R enc) : ∀ (w : List A) (p : SC × SR), LC.key p.1 = LR.key p.2 →
      LC.hist p.1 = LR.hist p.2 → EqualAppend LC LR p →
      (Agree C R p w ↔ Agree (reduce LC) (reduce LR) p w)
  | [], p, hk, hh, _ => by
      simp only [Agree, Automaton.run, reduce, Option.some.injEq, LC.out_eq,
        LR.out_eq, inj.eq_iff, Prod.mk.injEq, hk, hh, and_true]
  | a :: w, p, hk, hh, eqApp => by
      cases hc : C.next p.1 a with
      | none =>
        cases hr : R.next p.2 a with
        | none => simp [Agree, Automaton.run, reduce, hc, hr]
        | some r' =>
          simp only [Agree, Automaton.run, reduce_next, hc, hr, @eq_comm _ none,
            reduce_run_eq_none]
      | some c' =>
        cases hr : R.next p.2 a with
        | none =>
          simp only [Agree, Automaton.run, reduce_next, hc, hr,
            reduce_run_eq_none]
        | some r' =>
          have emitEq := eqApp [] p rfl a c' r' hc hr
          have shifted : EqualAppend LC LR (c', r') := fun u p' reach =>
            eqApp (a :: u) p' (by rw [prun_cons_go u hc hr]; exact reach)
          rw [agree_cons_go w hc hr]
          have reduced := agree_iff_reduce inj LC LR w (c', r')
            (by rw [LC.key_step hc, LR.key_step hr]; exact hk)
            (by rw [LC.hist_step hc, LR.hist_step hr, hh, emitEq]) shifted
          rw [reduced]
          exact (agree_cons_go (C := reduce LC) (R := reduce LR) w hc hr).symm

/-- Theorem C, all words: from equal keys and histories, all words agree iff all words agree
over (key, view) and both sides append equally on each joint step. -/
theorem agreeAll_iff_reduce (inj : Function.Injective enc) (LC : Ledger C enc)
    (LR : Ledger R enc) {p : SC × SR} (hk : LC.key p.1 = LR.key p.2)
    (hh : LC.hist p.1 = LR.hist p.2) :
    (∀ w, Agree C R p w) ↔
      (∀ w, Agree (reduce LC) (reduce LR) p w) ∧ EqualAppend LC LR p := by
  constructor
  · intro agree
    have along : ∀ (u : List A) (q q' : SC × SR), LC.key q.1 = LR.key q.2 →
        LC.hist q.1 = LR.hist q.2 → (∀ w, Agree C R q w) → prun C R q u = some q' →
        LC.key q'.1 = LR.key q'.2 ∧ LC.hist q'.1 = LR.hist q'.2 ∧ ∀ w, Agree C R q' w := by
      intro u
      induction u with
      | nil => intro q q' hk hh ag reach; cases reach; exact ⟨hk, hh, ag⟩
      | cons a u ih =>
        intro q q' hk hh ag reach
        cases hc : C.next q.1 a with
        | none => simp [prun, hc] at reach
        | some c' =>
          cases hr : R.next q.2 a with
          | none => simp [prun, hc, hr] at reach
          | some r' =>
            rw [prun_cons_go u hc hr] at reach
            have out1 : C.out c' = R.out r' :=
              Option.some.inj ((agree_cons_go [] hc hr).1 (ag [a]))
            have emitEq := ((cancel_append inj LC LR hk hh hc hr).1 out1).2
            exact ih (c', r') q' (by rw [LC.key_step hc, LR.key_step hr]; exact hk)
              (by rw [LC.hist_step hc, LR.hist_step hr, hh, emitEq])
              (fun w => (agree_cons_go w hc hr).1 (ag (a :: w))) reach
    have eqApp : EqualAppend LC LR p := by
      intro u p' reach a c' r' hc hr
      obtain ⟨hk', hh', ag'⟩ := along u p p' hk hh agree reach
      have out1 : C.out c' = R.out r' := Option.some.inj ((agree_cons_go [] hc hr).1 (ag' [a]))
      exact ((cancel_append inj LC LR hk' hh' hc hr).1 out1).2
    exact ⟨fun w => (agree_iff_reduce inj LC LR w p hk hh eqApp).1 (agree w), eqApp⟩
  · rintro ⟨reduced, eqApp⟩ w
    exact (agree_iff_reduce inj LC LR w p hk hh eqApp).2 (reduced w)

/-! ## Safe invariants -/

/-- An inductive agreement invariant: equal observations, equal enabledness, closed under
joint steps. -/
structure SafeInv (C : Automaton SC A O) (R : Automaton SR A O) where
  rel : SC → SR → Prop
  out_eq : ∀ c r, rel c r → C.out c = R.out r
  enabled : ∀ c r a, rel c r → ((C.next c a).isSome ↔ (R.next r a).isSome)
  step : ∀ c r a c' r', rel c r → C.next c a = some c' → R.next r a = some r' → rel c' r'

/-- The safe-invariant tier is sound: an invariant gives agreement on all words. -/
theorem SafeInv.agreeAll (I : SafeInv C R) : ∀ (w : List A) (c : SC) (r : SR), I.rel c r →
    Agree C R (c, r) w
  | [], c, r, h => congrArg some (I.out_eq c r h)
  | a :: w, c, r, h => by
      have en := I.enabled c r a h
      cases hc : C.next c a with
      | none =>
        cases hr : R.next r a with
        | none => simp [Agree, Automaton.run, hc, hr]
        | some r' => simp [hc, hr] at en
      | some c' =>
        cases hr : R.next r a with
        | none => simp [hc, hr] at en
        | some r' =>
          exact (agree_cons_go w hc hr).2 (I.agreeAll w c' r' (I.step c r a c' r' h hc hr))

/-- Agreement on all words is itself an invariant. So the tier is complete as a proof rule,
but an invariant is not a finite object and gives no witness and no node bound. -/
def SafeInv.ofAgreeAll : SafeInv C R where
  rel c r := ∀ w, Agree C R (c, r) w
  out_eq c r h := Option.some.inj (h [])
  enabled c r a h := by
    have ha := h [a]
    cases hc : C.next c a <;> cases hr : R.next r a <;>
      simp_all [Agree, Automaton.run]
  step c r a c' r' h hc hr w := (agree_cons_go w hc hr).1 (h (a :: w))

end ComparisonGraph

end Minerva.Transition

/-! ## Axiom guards -/

/-- info: 'Minerva.Transition.ComparisonGraph.Agree' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.ComparisonGraph.Agree

/-- info: 'Minerva.Transition.ComparisonGraph.kind' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.ComparisonGraph.kind

/-- info: 'Minerva.Transition.ComparisonGraph.kind_eq_stop_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.ComparisonGraph.kind_eq_stop_iff

/-- info: 'Minerva.Transition.ComparisonGraph.kind_eq_error_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.ComparisonGraph.kind_eq_error_iff

/-- info: 'Minerva.Transition.ComparisonGraph.kind_eq_go_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.ComparisonGraph.kind_eq_go_iff

/-- info: 'Minerva.Transition.ComparisonGraph.prun' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.ComparisonGraph.prun

/-- info: 'Minerva.Transition.ComparisonGraph.agreeAll_iff_pairs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.ComparisonGraph.agreeAll_iff_pairs

/-- info: 'Minerva.Transition.ComparisonGraph.apath' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.ComparisonGraph.apath

/-- info: 'Minerva.Transition.ComparisonGraph.apath_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.ComparisonGraph.apath_append

/-- info: 'Minerva.Transition.ComparisonGraph.exists_short_path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.ComparisonGraph.exists_short_path

/-- info: 'Minerva.Transition.ComparisonGraph.reachCard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.ComparisonGraph.reachCard

/-- info: 'Minerva.Transition.ComparisonGraph.ExactAbs' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.ComparisonGraph.ExactAbs

/-- info: 'Minerva.Transition.ComparisonGraph.ExactAbs.map_alpha_prun' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.ComparisonGraph.ExactAbs.map_alpha_prun

/-- info: 'Minerva.Transition.ComparisonGraph.ExactAbs.lift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.ComparisonGraph.ExactAbs.lift

/-- info: 'Minerva.Transition.ComparisonGraph.ExactAbs.agreeAll_iff_safe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.ComparisonGraph.ExactAbs.agreeAll_iff_safe

/-- info: 'Minerva.Transition.ComparisonGraph.ExactAbs.agreeAll_iff_safe_roots' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.ComparisonGraph.ExactAbs.agreeAll_iff_safe_roots

/-- info: 'Minerva.Transition.ComparisonGraph.ExactAbs.witness_le_reachCard' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.ComparisonGraph.ExactAbs.witness_le_reachCard

/-- info: 'Minerva.Transition.ComparisonGraph.ExactAbs.witness_le_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.ComparisonGraph.ExactAbs.witness_le_card

/-- info: 'Minerva.Transition.ComparisonGraph.ExactAbs.output_witness_le_pred' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.ComparisonGraph.ExactAbs.output_witness_le_pred

/-- info: 'Minerva.Transition.ComparisonGraph.ExactAbs.agree_of_agree_card' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.ComparisonGraph.ExactAbs.agree_of_agree_card

/-- info: 'Minerva.Transition.ComparisonGraph.ExactAbs.agree_of_agree_fintypeCard' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.ComparisonGraph.ExactAbs.agree_of_agree_fintypeCard

/-- info: 'Minerva.Transition.ComparisonGraph.Ledger' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.ComparisonGraph.Ledger

/-- info: 'Minerva.Transition.ComparisonGraph.reduce' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.ComparisonGraph.reduce

/-- info: 'Minerva.Transition.ComparisonGraph.cancel_append' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.ComparisonGraph.cancel_append

/-- info: 'Minerva.Transition.ComparisonGraph.agree_iff_reduce' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.ComparisonGraph.agree_iff_reduce

/-- info: 'Minerva.Transition.ComparisonGraph.agreeAll_iff_reduce' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.ComparisonGraph.agreeAll_iff_reduce

/-- info: 'Minerva.Transition.ComparisonGraph.SafeInv' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.ComparisonGraph.SafeInv

/-- info: 'Minerva.Transition.ComparisonGraph.SafeInv.agreeAll' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.ComparisonGraph.SafeInv.agreeAll

/-- info: 'Minerva.Transition.ComparisonGraph.SafeInv.ofAgreeAll' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.ComparisonGraph.SafeInv.ofAgreeAll

/-- info: 'Minerva.Transition.ComparisonGraph.ExactAbs.prun_dom' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.ComparisonGraph.ExactAbs.prun_dom

/-- info: 'Minerva.Transition.ComparisonGraph.agree_cons_go' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.ComparisonGraph.agree_cons_go

/-- info: 'Minerva.Transition.ComparisonGraph.exists_bad_of_not_agree' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.ComparisonGraph.exists_bad_of_not_agree

/-- info: 'Minerva.Transition.ComparisonGraph.not_agree_of_error' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.ComparisonGraph.not_agree_of_error

/-- info: 'Minerva.Transition.ComparisonGraph.not_agree_of_out' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.ComparisonGraph.not_agree_of_out

/-- info: 'Minerva.Transition.ComparisonGraph.prun_cons_go' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.ComparisonGraph.prun_cons_go

/-- info: 'Minerva.Transition.ComparisonGraph.prun_cons_of_ne_go' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.ComparisonGraph.prun_cons_of_ne_go

/-- info: 'Minerva.Transition.ComparisonGraph.reachCard_le_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.ComparisonGraph.reachCard_le_card

/-- info: 'Minerva.Transition.ComparisonGraph.reachCard_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.ComparisonGraph.reachCard_pos

/-- info: 'Minerva.Transition.ComparisonGraph.reduce_next' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.ComparisonGraph.reduce_next

/-- info: 'Minerva.Transition.ComparisonGraph.reduce_run_eq_none' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.ComparisonGraph.reduce_run_eq_none

/-- info: 'Minerva.Transition.ComparisonGraph.reduce_run_isSome' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.ComparisonGraph.reduce_run_isSome
