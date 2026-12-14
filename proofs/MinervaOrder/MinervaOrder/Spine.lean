import Mathlib.Logic.Relation
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Lattice
import Mathlib.Tactic.FinCases

/-!
# The spine: one finite transition system (S830)

The question. Four modules of this lane each carry a transition system in their
own vocabulary, and a fifth carries the refinement frame. The report asked
whether that spine must admit name passing; the report asked what makes a
finite presentation of it a certificate rather than a claim. Both answered the
same way: the spine is one step relation and nothing else, finiteness is a
separate certificate whose completeness is established by a generator, and the
evidence an exact answer needs follows the polarity of the question. This module
is that object.

The model. A labelled transition system is a step relation `S → A → S → Prop`.
Reachability is the reflexive transitive closure of the label-erased step; it is
the refinement preorder of the interior-and-run frame, so persistent properties,
interior, and closure live here with the distribution facts of the box and the
diamond. Simulation and bisimulation are the ordinary relational forms;
Hennessy–Milner formulas observe steps.

What the module owns:

* the certificate boundary: a closed presentation is a finite table with sound
  and complete rows, and the decoding is a bisimulation onto the table
  (`Closed.bisimulation`); path, reachability, terminality, and every formula
  transport along it (`Closed.reach_iff`, `Closed.terminal_iff`, `Closed.sat_iff`);
* polarity: a path is reachability evidence (`Path.reach`), an inductive
  invariant is non-reachability evidence (`not_reach_of_invariant`), a complete
  local table decides terminality alone (`LocalTable.terminal_iff`), a
  bisimulation is the positive certificate, and `Apart` is the negative one:
  one challenge, every reply, ranked (`Apart.not_bisimilar`); the complement of
  `Apart` is a bisimulation, so `Apart` is exactly non-bisimilarity
  (`apart_iff_not_bisimilar`), with a finite rank on finite carriers
  (`apart_iff_exists_rank`);
* Hennessy–Milner: bisimulation is modal invariance (`Bisimulation.sat_iff`),
  and on finite carriers every apart pair has a distinguishing formula built
  from its spoiler tree (`Apart.exists_formula`, `bisimilar_iff_sat`);
* descent: the existential quotient always exists, and its projection is a
  bisimulation exactly when the equivalence is one (`quotient_bisimulation_iff`);
* the owned game kernel: an attractor over a graph whose vertices are owned by
  the existential or the universal player, with the bisimulation arena as the
  instance whose spoiler region is exactly `Apart` (`arena_attractor_iff_apart`);
* countermodels decided at carrier size: a sound but truncated table reports a
  live state terminal, an edge-preserving map reflects nothing, an equivalence
  decreed too early breaks descent, and label-restricted terminality of two
  components does not survive synchronization.

Non-claims. No names, binders, substitution, or freshness enter the spine; the
process facade the reports describe is gated on a consumer and is not built. No
weak relation is defined here beyond the silent-closure adapter; the separate
`SpineBranching` module states explicit-divergence transfer. No decision procedure is
stated: the Rust audit computes the certificates at bounded size, the theorems
say what they prove.
-/

namespace MinervaOrder.Spine

universe u v w

/-- A labelled transition system: states, labels, one step relation. -/
structure LTS (S : Type u) (A : Type v) where
  step : S → A → S → Prop

variable {S : Type u} {S' : Type w} {A : Type v}

namespace LTS

variable (T : LTS S A)

/-! ## Moves, reachability, paths -/

/-- A step under some label. -/
def Move (p q : S) : Prop := ∃ a, T.step p a q

/-- Reachability: the reflexive transitive closure of moves. The refinement preorder. -/
def Reach : S → S → Prop := Relation.ReflTransGen T.Move

/-- No step leaves the state. -/
def Terminal (p : S) : Prop := ∀ a q, ¬T.step p a q

/-- A labelled path: the word read along a run. -/
inductive Path : List A → S → S → Prop
  | nil (p : S) : Path [] p p
  | cons {a : A} {p q r : S} {w : List A} (h : T.step p a q) (t : Path w q r) : Path (a :: w) p r

/-- Persistent along reachability: once true, true at every reachable state. -/
def Persistent (P : S → Prop) : Prop := ∀ ⦃p q⦄, T.Reach p q → P p → P q

/-- The interior of a property: truth at every reachable state. The box. -/
def interior (P : S → Prop) (p : S) : Prop := ∀ ⦃q⦄, T.Reach p q → P q

/-- The closure of a property: truth at some reachable state. The diamond. -/
def closure (P : S → Prop) (p : S) : Prop := ∃ q, T.Reach p q ∧ P q

/-- Silent reachability under a chosen silent label. -/
def TauStar (τ : A) : S → S → Prop :=
  Relation.ReflTransGen fun p q => T.step p τ q

/-- The weak step: silent work, one visible step, silent work; a silent challenge may
stutter. This is an adapter over the spine, not a field of it. -/
def WeakStep (τ : A) (p : S) (a : A) (q : S) : Prop :=
  (a = τ ∧ T.TauStar τ p q) ∨
    (a ≠ τ ∧ ∃ r s, T.TauStar τ p r ∧ T.step r a s ∧ T.TauStar τ s q)

/-- The weak system: the same states, the weak step. -/
def weak (τ : A) : LTS S A := ⟨T.WeakStep τ⟩

variable {T}

theorem Reach.refl (T : LTS S A) (p : S) : T.Reach p p := Relation.ReflTransGen.refl

theorem Reach.trans {p q r : S} (h₁ : T.Reach p q) (h₂ : T.Reach q r) : T.Reach p r :=
  Relation.ReflTransGen.trans h₁ h₂

theorem Reach.single {p q : S} {a : A} (h : T.step p a q) : T.Reach p q :=
  Relation.ReflTransGen.single ⟨a, h⟩

theorem Reach.head {p q r : S} {a : A} (h : T.step p a q) (h₂ : T.Reach q r) : T.Reach p r :=
  Relation.ReflTransGen.head ⟨a, h⟩ h₂

theorem Reach.tail {p q r : S} {a : A} (h₁ : T.Reach p q) (h : T.step q a r) : T.Reach p r :=
  Relation.ReflTransGen.tail h₁ ⟨a, h⟩

theorem Path.reach {w : List A} {p q : S} (h : T.Path w p q) : T.Reach p q := by
  induction h with
  | nil p => exact Reach.refl T p
  | cons h _ ih => exact Reach.head h ih

theorem Path.append {v w : List A} {p q r : S} (h₁ : T.Path v p q) (h₂ : T.Path w q r) :
    T.Path (v ++ w) p r := by
  induction h₁ with
  | nil _ => exact h₂
  | cons h _ ih => exact Path.cons h (ih h₂)

theorem Path.snoc {w : List A} {p q r : S} {a : A} (h₁ : T.Path w p q) (h : T.step q a r) :
    T.Path (w ++ [a]) p r :=
  h₁.append (Path.cons h (Path.nil r))

theorem Path.nil_iff (T : LTS S A) {p q : S} : T.Path [] p q ↔ p = q :=
  ⟨fun h => by cases h; rfl, fun h => h ▸ Path.nil p⟩

theorem Path.cons_iff (T : LTS S A) {a : A} {w : List A} {p r : S} :
    T.Path (a :: w) p r ↔ ∃ q, T.step p a q ∧ T.Path w q r :=
  ⟨fun h => by cases h with | cons h t => exact ⟨_, h, t⟩, fun ⟨_, h, t⟩ => Path.cons h t⟩

/-- Reachability is exactly the existence of a labelled path. -/
theorem reach_iff_path (T : LTS S A) {p q : S} : T.Reach p q ↔ ∃ w, T.Path w p q := by
  constructor
  · intro h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨[], Path.nil _⟩
    | head hstep _ ih =>
      obtain ⟨a, ha⟩ := hstep
      obtain ⟨w, hw⟩ := ih
      exact ⟨a :: w, Path.cons ha hw⟩
  · rintro ⟨w, hw⟩
    exact hw.reach

theorem Terminal.not_move {p q : S} (h : T.Terminal p) : ¬T.Move p q :=
  fun ⟨a, ha⟩ => h a q ha

theorem not_terminal_of_step {p q : S} {a : A} (h : T.step p a q) : ¬T.Terminal p :=
  fun ht => ht a q h

/-! ## Persistence, interior, closure -/

theorem interior_imp {P : S → Prop} {p : S} (h : T.interior P p) : P p := h (Reach.refl T p)

theorem imp_closure {P : S → Prop} {p : S} (h : P p) : T.closure P p := ⟨p, Reach.refl T p, h⟩

theorem interior_mono {P Q : S → Prop} (h : ∀ s, P s → Q s) {p : S} (hp : T.interior P p) :
    T.interior Q p :=
  fun _ hq => h _ (hp hq)

theorem closure_mono {P Q : S → Prop} (h : ∀ s, P s → Q s) {p : S} (hp : T.closure P p) :
    T.closure Q p :=
  let ⟨q, hq, hP⟩ := hp
  ⟨q, hq, h q hP⟩

/-- The box distributes over conjunction. -/
theorem interior_and (T : LTS S A) (P Q : S → Prop) (p : S) :
    T.interior (fun s => P s ∧ Q s) p ↔ T.interior P p ∧ T.interior Q p :=
  ⟨fun h => ⟨fun _ hq => (h hq).1, fun _ hq => (h hq).2⟩, fun h _ hq => ⟨h.1 hq, h.2 hq⟩⟩

/-- The diamond distributes over disjunction. -/
theorem closure_or (T : LTS S A) (P Q : S → Prop) (p : S) :
    T.closure (fun s => P s ∨ Q s) p ↔ T.closure P p ∨ T.closure Q p := by
  constructor
  · rintro ⟨q, hq, hP | hQ⟩
    · exact Or.inl ⟨q, hq, hP⟩
    · exact Or.inr ⟨q, hq, hQ⟩
  · rintro (⟨q, hq, hP⟩ | ⟨q, hq, hQ⟩)
    · exact ⟨q, hq, Or.inl hP⟩
    · exact ⟨q, hq, Or.inr hQ⟩

/-- The diamond does not distribute over conjunction: only the inclusion holds. -/
theorem closure_and_imp (T : LTS S A) (P Q : S → Prop) (p : S) :
    T.closure (fun s => P s ∧ Q s) p → T.closure P p ∧ T.closure Q p :=
  fun ⟨q, hq, hP, hQ⟩ => ⟨⟨q, hq, hP⟩, ⟨q, hq, hQ⟩⟩

/-- Box and diamond are dual. -/
theorem not_closure_iff (T : LTS S A) (P : S → Prop) (p : S) :
    ¬T.closure P p ↔ T.interior (fun s => ¬P s) p := by
  constructor
  · intro h _ hq hP
    exact h ⟨_, hq, hP⟩
  · rintro h ⟨q, hq, hP⟩
    exact h hq hP

theorem persistent_interior (T : LTS S A) (P : S → Prop) : T.Persistent (T.interior P) :=
  fun _ _ hpq hp _ hqr => hp (Reach.trans hpq hqr)

theorem interior_idem (T : LTS S A) (P : S → Prop) (p : S) :
    T.interior (T.interior P) p ↔ T.interior P p :=
  ⟨fun h => interior_imp h, fun h _ hq => persistent_interior T P hq h⟩

/-- Persistence is exactly being one's own interior. -/
theorem persistent_iff_interior (T : LTS S A) (P : S → Prop) :
    T.Persistent P ↔ ∀ p, P p → T.interior P p :=
  ⟨fun h _ hp _ hq => h hq hp, fun h _ _ hpq hp => h _ hp hpq⟩

/-- No persistent property sound for `P` outruns the interior of `P`. -/
theorem interior_greatest {P E : S → Prop} (hE : T.Persistent E) (hle : ∀ p, E p → P p) :
    ∀ p, E p → T.interior P p :=
  fun _ hp _ hq => hle _ (hE hq hp)

/-- Non-reachability from an inductive invariant: the universal certificate. -/
theorem not_reach_of_invariant {I : S → Prop} {p q : S} (hp : I p)
    (hstep : ∀ ⦃x a y⦄, I x → T.step x a y → I y) (hq : ¬I q) : ¬T.Reach p q := by
  intro h
  refine hq (interior_greatest (P := I) (E := I) ?_ (fun _ h => h) p hp h)
  intro x y hxy hx
  induction hxy with
  | refl => exact hx
  | tail _ hmove ih =>
    obtain ⟨a, ha⟩ := hmove
    exact hstep ih ha

/-! ## The silent-closure adapter -/

/-- Every step is a weak step. -/
theorem WeakStep.of_step (τ : A) {p q : S} {a : A} (h : T.step p a q) : T.WeakStep τ p a q := by
  by_cases ha : a = τ
  · subst ha
    exact Or.inl ⟨rfl, Relation.ReflTransGen.single h⟩
  · exact Or.inr ⟨ha, p, q, Relation.ReflTransGen.refl, h, Relation.ReflTransGen.refl⟩

end LTS

/-! ## Simulation and bisimulation -/

/-- Forward simulation: every step of the left is matched by the right. -/
def Simulation (T : LTS S A) (U : LTS S' A) (R : S → S' → Prop) : Prop :=
  ∀ ⦃p q⦄, R p q → ∀ ⦃a p'⦄, T.step p a p' → ∃ q', U.step q a q' ∧ R p' q'

/-- Bisimulation: simulation in both directions through one relation. -/
def Bisimulation (T : LTS S A) (U : LTS S' A) (R : S → S' → Prop) : Prop :=
  Simulation T U R ∧ Simulation U T (flip R)

/-- Bisimilarity: some bisimulation relates the two states. -/
def Bisimilar (T : LTS S A) (U : LTS S' A) (p : S) (q : S') : Prop :=
  ∃ R, Bisimulation T U R ∧ R p q

variable {T : LTS S A} {U : LTS S' A}

theorem Bisimulation.flip {R : S → S' → Prop} (h : Bisimulation T U R) :
    Bisimulation U T (flip R) :=
  ⟨h.2, h.1⟩

theorem Bisimulation.sup {R R' : S → S' → Prop} (h : Bisimulation T U R)
    (h' : Bisimulation T U R') : Bisimulation T U fun p q => R p q ∨ R' p q := by
  constructor
  · rintro p q (hpq | hpq) a p' hstep
    · obtain ⟨q', hq', hR⟩ := h.1 hpq hstep
      exact ⟨q', hq', Or.inl hR⟩
    · obtain ⟨q', hq', hR⟩ := h'.1 hpq hstep
      exact ⟨q', hq', Or.inr hR⟩
  · rintro q p (hpq | hpq) a q' hstep
    · obtain ⟨p', hp', hR⟩ := h.2 hpq hstep
      exact ⟨p', hp', Or.inl hR⟩
    · obtain ⟨p', hp', hR⟩ := h'.2 hpq hstep
      exact ⟨p', hp', Or.inr hR⟩

/-- Bisimilarity is itself a bisimulation: the greatest one. -/
theorem bisimulation_bisimilar (T : LTS S A) (U : LTS S' A) :
    Bisimulation T U (Bisimilar T U) := by
  constructor
  · rintro p q ⟨R, hR, hpq⟩ a p' hstep
    obtain ⟨q', hq', hR'⟩ := hR.1 hpq hstep
    exact ⟨q', hq', R, hR, hR'⟩
  · rintro q p ⟨R, hR, hpq⟩ a q' hstep
    obtain ⟨p', hp', hR'⟩ := hR.2 hpq hstep
    exact ⟨p', hp', R, hR, hR'⟩

theorem bisimulation_eq (T : LTS S A) : Bisimulation T T Eq :=
  ⟨fun _ _ h _ _ hs => ⟨_, h ▸ hs, rfl⟩, fun _ _ h _ _ hs => ⟨_, h ▸ hs, rfl⟩⟩

theorem Bisimilar.refl (T : LTS S A) (p : S) : Bisimilar T T p p :=
  ⟨Eq, bisimulation_eq T, rfl⟩

theorem Bisimilar.symm {p : S} {q : S'} (h : Bisimilar T U p q) : Bisimilar U T q p :=
  let ⟨R, hR, hpq⟩ := h
  ⟨flip R, hR.flip, hpq⟩

theorem Bisimulation.comp {S'' : Type*} {V : LTS S'' A} {R : S → S' → Prop}
    {R' : S' → S'' → Prop} (h : Bisimulation T U R) (h' : Bisimulation U V R') :
    Bisimulation T V (Relation.Comp R R') := by
  constructor
  · rintro p r ⟨q, hpq, hqr⟩ a p' hstep
    obtain ⟨q', hq', hR⟩ := h.1 hpq hstep
    obtain ⟨r', hr', hR'⟩ := h'.1 hqr hq'
    exact ⟨r', hr', q', hR, hR'⟩
  · rintro r p ⟨q, hpq, hqr⟩ a r' hstep
    obtain ⟨q', hq', hR'⟩ := h'.2 hqr hstep
    obtain ⟨p', hp', hR⟩ := h.2 hpq hq'
    exact ⟨p', hp', q', hR, hR'⟩

theorem Bisimilar.trans {S'' : Type*} {V : LTS S'' A} {p : S} {q : S'} {r : S''}
    (h₁ : Bisimilar T U p q) (h₂ : Bisimilar U V q r) : Bisimilar T V p r :=
  let ⟨R, hR, hpq⟩ := h₁
  let ⟨R', hR', hqr⟩ := h₂
  ⟨Relation.Comp R R', hR.comp hR', q, hpq, hqr⟩

/-- A simulation lifts paths, word for word. -/
theorem Simulation.path {R : S → S' → Prop} (h : Simulation T U R) {p : S} {q : S'} (hpq : R p q)
    {w : List A} {p' : S} (hw : T.Path w p p') : ∃ q', U.Path w q q' ∧ R p' q' := by
  induction hw generalizing q with
  | nil p => exact ⟨q, LTS.Path.nil q, hpq⟩
  | cons hs _ ih =>
    obtain ⟨q₁, hq₁, hR₁⟩ := h hpq hs
    obtain ⟨q', hq', hR'⟩ := ih hR₁
    exact ⟨q', LTS.Path.cons hq₁ hq', hR'⟩

/-- A simulation lifts reachability. -/
theorem Simulation.reach {R : S → S' → Prop} (h : Simulation T U R) {p : S} {q : S'} (hpq : R p q)
    {p' : S} (hr : T.Reach p p') : ∃ q', U.Reach q q' ∧ R p' q' := by
  obtain ⟨w, hw⟩ := (LTS.reach_iff_path T).mp hr
  obtain ⟨q', hq', hR⟩ := h.path hpq hw
  exact ⟨q', hq'.reach, hR⟩

/-- Terminality transports along a bisimulation. -/
theorem Bisimulation.terminal_iff {R : S → S' → Prop} (h : Bisimulation T U R) {p : S} {q : S'}
    (hpq : R p q) : T.Terminal p ↔ U.Terminal q := by
  constructor
  · intro ht a q' hq'
    obtain ⟨p', hp', _⟩ := h.2 hpq hq'
    exact ht a p' hp'
  · intro ht a p' hp'
    obtain ⟨q', hq', _⟩ := h.1 hpq hp'
    exact ht a q' hq'

/-- The closure of agreeing observations transports along a bisimulation. -/
theorem Bisimulation.closure_iff {R : S → S' → Prop} (h : Bisimulation T U R) {P : S → Prop}
    {Q : S' → Prop} (hobs : ∀ p q, R p q → (P p ↔ Q q)) {p : S} {q : S'} (hpq : R p q) :
    T.closure P p ↔ U.closure Q q := by
  constructor
  · rintro ⟨p', hp', hP⟩
    obtain ⟨q', hq', hR⟩ := h.1.reach hpq hp'
    exact ⟨q', hq', (hobs _ _ hR).mp hP⟩
  · rintro ⟨q', hq', hQ⟩
    obtain ⟨p', hp', hR⟩ := h.2.reach hpq hq'
    exact ⟨p', hp', (hobs _ _ hR).mpr hQ⟩

/-- The interior of agreeing observations transports along a bisimulation. -/
theorem Bisimulation.interior_iff {R : S → S' → Prop} (h : Bisimulation T U R) {P : S → Prop}
    {Q : S' → Prop} (hobs : ∀ p q, R p q → (P p ↔ Q q)) {p : S} {q : S'} (hpq : R p q) :
    T.interior P p ↔ U.interior Q q := by
  constructor
  · intro hI q' hq'
    obtain ⟨p', hp', hR⟩ := h.2.reach hpq hq'
    exact (hobs _ _ hR).mp (hI hp')
  · intro hI p' hp'
    obtain ⟨q', hq', hR⟩ := h.1.reach hpq hp'
    exact (hobs _ _ hR).mpr (hI hq')

/-! ## Hennessy–Milner formulas -/

/-- Hennessy–Milner formulas over the labels: truth, negation, conjunction, and the
diamond. The box is derived. -/
inductive Formula (A : Type v) : Type v
  | tt : Formula A
  | neg : Formula A → Formula A
  | and : Formula A → Formula A → Formula A
  | dia : A → Formula A → Formula A

namespace Formula

/-- Falsity. -/
def ff : Formula A := neg tt

/-- The box: no `a`-successor refutes the formula. -/
def box (a : A) (φ : Formula A) : Formula A := neg (dia a (neg φ))

/-- A finite conjunction. -/
def conj (l : List (Formula A)) : Formula A := l.foldr and tt

end Formula

/-- Satisfaction. -/
def Sat (T : LTS S A) : S → Formula A → Prop
  | _, .tt => True
  | p, .neg φ => ¬Sat T p φ
  | p, .and φ ψ => Sat T p φ ∧ Sat T p ψ
  | p, .dia a φ => ∃ q, T.step p a q ∧ Sat T q φ

@[simp] theorem sat_tt (T : LTS S A) (p : S) : Sat T p .tt := trivial

@[simp] theorem sat_neg (T : LTS S A) (p : S) (φ : Formula A) :
    Sat T p (.neg φ) ↔ ¬Sat T p φ := Iff.rfl

@[simp] theorem sat_and (T : LTS S A) (p : S) (φ ψ : Formula A) :
    Sat T p (.and φ ψ) ↔ Sat T p φ ∧ Sat T p ψ := Iff.rfl

@[simp] theorem sat_dia (T : LTS S A) (p : S) (a : A) (φ : Formula A) :
    Sat T p (.dia a φ) ↔ ∃ q, T.step p a q ∧ Sat T q φ := Iff.rfl

theorem sat_box (T : LTS S A) (p : S) (a : A) (φ : Formula A) :
    Sat T p (.box a φ) ↔ ∀ q, T.step p a q → Sat T q φ := by
  simp only [Formula.box, sat_neg, sat_dia, not_exists, not_and, not_not]

theorem sat_conj (T : LTS S A) (p : S) (l : List (Formula A)) :
    Sat T p (.conj l) ↔ ∀ φ ∈ l, Sat T p φ := by
  induction l with
  | nil => simp [Formula.conj]
  | cons φ l ih =>
    change Sat T p (.and φ (.conj l)) ↔ _
    rw [sat_and, ih]
    simp

/-- Terminality is a formula. -/
theorem terminal_iff_box_ff (T : LTS S A) (p : S) :
    T.Terminal p ↔ ∀ a, Sat T p (.box a .ff) := by
  simp only [sat_box, Formula.ff, sat_neg, sat_tt, not_true_eq_false, imp_false]
  exact ⟨fun h a q hq => h a q hq, fun h a q hq => h a q hq⟩

/-- Modal invariance: bisimilar states satisfy the same formulas. -/
theorem Bisimulation.sat_iff {R : S → S' → Prop} (h : Bisimulation T U R) {p : S} {q : S'}
    (hpq : R p q) (φ : Formula A) : Sat T p φ ↔ Sat U q φ := by
  induction φ generalizing p q with
  | tt => exact Iff.rfl
  | neg φ ih => exact not_congr (ih hpq)
  | and φ ψ ihφ ihψ => exact and_congr (ihφ hpq) (ihψ hpq)
  | dia a φ ih =>
    constructor
    · rintro ⟨p', hp', hφ⟩
      obtain ⟨q', hq', hR⟩ := h.1 hpq hp'
      exact ⟨q', hq', (ih hR).mp hφ⟩
    · rintro ⟨q', hq', hφ⟩
      obtain ⟨p', hp', hR⟩ := h.2 hpq hq'
      exact ⟨p', hp', (ih hR).mpr hφ⟩

theorem Bisimilar.sat_iff {p : S} {q : S'} (h : Bisimilar T U p q) (φ : Formula A) :
    Sat T p φ ↔ Sat U q φ :=
  let ⟨_, hR, hpq⟩ := h
  hR.sat_iff hpq φ

/-! ## The negative certificate: apartness -/

/-- The spoiler's certificate: one challenge in one direction, then every reply apart. -/
inductive Apart (T : LTS S A) (U : LTS S' A) : S → S' → Prop
  | left {p : S} {q : S'} {a : A} {p' : S} (h : T.step p a p')
      (hq : ∀ q', U.step q a q' → Apart T U p' q') : Apart T U p q
  | right {p : S} {q : S'} {a : A} {q' : S'} (h : U.step q a q')
      (hp : ∀ p', T.step p a p' → Apart T U p' q') : Apart T U p q

/-- Soundness of the negative certificate. -/
theorem Apart.not_bisimilar {p : S} {q : S'} (h : Apart T U p q) : ¬Bisimilar T U p q := by
  induction h with
  | left hstep _ ih =>
    rintro ⟨R, hR, hpq⟩
    obtain ⟨q', hq', hR'⟩ := hR.1 hpq hstep
    exact ih q' hq' ⟨R, hR, hR'⟩
  | right hstep _ ih =>
    rintro ⟨R, hR, hpq⟩
    obtain ⟨p', hp', hR'⟩ := hR.2 hpq hstep
    exact ih p' hp' ⟨R, hR, hR'⟩

/-- The complement of apartness is a bisimulation. -/
theorem bisimulation_not_apart (T : LTS S A) (U : LTS S' A) :
    Bisimulation T U fun p q => ¬Apart T U p q := by
  constructor
  · intro p q hpq a p' hstep
    by_contra hnone
    refine hpq (Apart.left hstep fun q' hq' => ?_)
    by_contra hn
    exact hnone ⟨q', hq', hn⟩
  · intro q p hpq a q' hstep
    by_contra hnone
    refine hpq (Apart.right hstep fun p' hp' => ?_)
    by_contra hn
    exact hnone ⟨p', hp', hn⟩

/-- Apartness is exactly non-bisimilarity: the negative certificate is complete. -/
theorem apart_iff_not_bisimilar (T : LTS S A) (U : LTS S' A) {p : S} {q : S'} :
    Apart T U p q ↔ ¬Bisimilar T U p q :=
  ⟨Apart.not_bisimilar, fun h => by
    by_contra hn
    exact h ⟨_, bisimulation_not_apart T U, hn⟩⟩

/-- Apartness with a rank: the depth of the spoiler tree. -/
inductive ApartAt (T : LTS S A) (U : LTS S' A) : ℕ → S → S' → Prop
  | left {n : ℕ} {p : S} {q : S'} {a : A} {p' : S} (h : T.step p a p')
      (hq : ∀ q', U.step q a q' → ApartAt T U n p' q') : ApartAt T U (n + 1) p q
  | right {n : ℕ} {p : S} {q : S'} {a : A} {q' : S'} (h : U.step q a q')
      (hp : ∀ p', T.step p a p' → ApartAt T U n p' q') : ApartAt T U (n + 1) p q

theorem ApartAt.mono {n m : ℕ} (hnm : n ≤ m) {p : S} {q : S'} (h : ApartAt T U n p q) :
    ApartAt T U m p q := by
  induction h generalizing m with
  | @left n _ _ _ _ hstep _ ih =>
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    exact ApartAt.left hstep fun q' hq' => ih q' hq' (by omega)
  | @right n _ _ _ _ hstep _ ih =>
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    exact ApartAt.right hstep fun p' hp' => ih p' hp' (by omega)

theorem ApartAt.apart {n : ℕ} {p : S} {q : S'} (h : ApartAt T U n p q) : Apart T U p q := by
  induction h with
  | left hstep _ ih => exact Apart.left hstep ih
  | right hstep _ ih => exact Apart.right hstep ih

/-- On finite carriers every apart pair has a finite rank. -/
theorem Apart.exists_rank [Finite S] [Finite S'] {p : S} {q : S'} (h : Apart T U p q) :
    ∃ n, ApartAt T U n p q := by
  classical
  haveI := Fintype.ofFinite S
  haveI := Fintype.ofFinite S'
  induction h with
  | @left p q a p' hstep _ ih =>
    choose f hf using fun q' (hq' : U.step q a q') => ih q' hq'
    refine ⟨(Finset.univ.sup fun q' => if h : U.step q a q' then f q' h else 0) + 1, ?_⟩
    refine ApartAt.left hstep fun q' hq' => (hf q' hq').mono ?_
    have := Finset.le_sup (f := fun q' => if h : U.step q a q' then f q' h else 0)
      (Finset.mem_univ q')
    simpa [hq'] using this
  | @right p q a q' hstep _ ih =>
    choose f hf using fun p' (hp' : T.step p a p') => ih p' hp'
    refine ⟨(Finset.univ.sup fun p' => if h : T.step p a p' then f p' h else 0) + 1, ?_⟩
    refine ApartAt.right hstep fun p' hp' => (hf p' hp').mono ?_
    have := Finset.le_sup (f := fun p' => if h : T.step p a p' then f p' h else 0)
      (Finset.mem_univ p')
    simpa [hp'] using this

theorem apart_iff_exists_rank [Finite S] [Finite S'] {p : S} {q : S'} :
    Apart T U p q ↔ ∃ n, ApartAt T U n p q :=
  ⟨Apart.exists_rank, fun ⟨_, h⟩ => h.apart⟩

/-- The successor rank is the spoiler operator applied to the current rank. -/
theorem apartAt_succ_iff {n : ℕ} {p : S} {q : S'} :
    ApartAt T U (n + 1) p q ↔
      (∃ a p', T.step p a p' ∧ ∀ q', U.step q a q' → ApartAt T U n p' q') ∨
        ∃ a q', U.step q a q' ∧ ∀ p', T.step p a p' → ApartAt T U n p' q' := by
  constructor
  · intro h
    cases h with
    | left hstep hq => exact Or.inl ⟨_, _, hstep, hq⟩
    | right hstep hp => exact Or.inr ⟨_, _, hstep, hp⟩
  · rintro (⟨a, p', hstep, hq⟩ | ⟨a, q', hstep, hp⟩)
    · exact ApartAt.left hstep hq
    · exact ApartAt.right hstep hp

/-- Once two consecutive ranks agree, every later rank agrees with them. -/
theorem apartAt_stable {n : ℕ} (h : ∀ p q, ApartAt T U n p q ↔ ApartAt T U (n + 1) p q) :
    ∀ m, n ≤ m → ∀ (p : S) (q : S'), ApartAt T U m p q ↔ ApartAt T U n p q := by
  intro m hm
  induction m with
  | zero =>
    intro p q
    obtain rfl : n = 0 := by omega
    exact Iff.rfl
  | succ m ih =>
    intro p q
    rcases Nat.lt_or_ge n (m + 1) with hlt | hge
    · have hnm : n ≤ m := by omega
      rw [apartAt_succ_iff]
      constructor
      · rintro (⟨a, p', hs, hq⟩ | ⟨a, q', hs, hp⟩)
        · exact (h p q).mpr (apartAt_succ_iff.mpr
            (Or.inl ⟨a, p', hs, fun q' hq' => (ih hnm p' q').mp (hq q' hq')⟩))
        · exact (h p q).mpr (apartAt_succ_iff.mpr
            (Or.inr ⟨a, q', hs, fun p' hp' => (ih hnm p' q').mp (hp p' hp')⟩))
      · intro hn
        rcases apartAt_succ_iff.mp ((h p q).mp hn) with ⟨a, p', hs, hq⟩ | ⟨a, q', hs, hp⟩
        · exact Or.inl ⟨a, p', hs, fun q' hq' => (ih hnm p' q').mpr (hq q' hq')⟩
        · exact Or.inr ⟨a, q', hs, fun p' hp' => (ih hnm p' q').mpr (hp p' hp')⟩
    · obtain rfl : n = m + 1 := by omega
      exact Iff.rfl

/-- On finite carriers the rank of every apart pair is at most the number of pairs: the
ranked relations form a chain of subsets of the pair set, so two consecutive ranks agree
within that many steps, and from there every rank agrees. -/
theorem apart_rank_le_card [Fintype S] [Fintype S'] {p : S} {q : S'} (h : Apart T U p q) :
    ApartAt T U (Fintype.card S * Fintype.card S') p q := by
  classical
  let A : ℕ → Finset (S × S') := fun n => Finset.univ.filter fun x => ApartAt T U n x.1 x.2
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
  set N := Fintype.card S * Fintype.card S' with hN
  have hbound : (A (N + 1)).card ≤ N := by
    calc (A (N + 1)).card ≤ Fintype.card (S × S') := Finset.card_le_univ _
      _ = N := by rw [Fintype.card_prod]
  obtain ⟨n, hn, heq⟩ : ∃ n, n ≤ N ∧ A n = A (n + 1) := by
    by_contra hnone
    push Not at hnone
    have := hcard (N + 1) fun k hk => hnone k (by omega)
    omega
  have hstable : ∀ p q, ApartAt T U n p q ↔ ApartAt T U (n + 1) p q := by
    intro p q
    have := congrArg (fun s => (p, q) ∈ s) heq
    simpa [A] using this
  obtain ⟨m, hm⟩ := h.exists_rank
  rcases le_or_gt m n with hmn | hnm
  · exact (hm.mono hmn).mono hn
  · exact ((apartAt_stable hstable m hnm.le p q).mp hm).mono hn

/-- The spoiler tree reads out as a distinguishing formula on finite carriers. -/
theorem Apart.exists_formula [Finite S] [Finite S'] {p : S} {q : S'} (h : Apart T U p q) :
    ∃ φ, Sat T p φ ∧ ¬Sat U q φ := by
  classical
  haveI := Fintype.ofFinite S
  haveI := Fintype.ofFinite S'
  induction h with
  | @left p q a p' hstep _ ih =>
    choose f hf using fun q' (hq' : U.step q a q') => ih q' hq'
    let succ : Finset S' := Finset.univ.filter fun q' => U.step q a q'
    let φs : List (Formula A) :=
      succ.attach.toList.map fun x => f x.1 (Finset.mem_filter.mp x.2).2
    refine ⟨.dia a (.conj φs), ⟨p', hstep, (sat_conj T p' φs).mpr ?_⟩, ?_⟩
    · intro ψ hψ
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hψ
      exact (hf _ _).1
    · rintro ⟨q', hq', hsat⟩
      have hmem : (⟨q', Finset.mem_filter.mpr ⟨Finset.mem_univ q', hq'⟩⟩ : {x // x ∈ succ}) ∈
          succ.attach := Finset.mem_attach _ _
      have := (sat_conj U q' φs).mp hsat (f q' hq')
        (List.mem_map.mpr ⟨_, Finset.mem_toList.mpr hmem, rfl⟩)
      exact (hf q' hq').2 this
  | @right p q a q' hstep _ ih =>
    choose f hf using fun p' (hp' : T.step p a p') => ih p' hp'
    let succ : Finset S := Finset.univ.filter fun p' => T.step p a p'
    let φs : List (Formula A) :=
      succ.attach.toList.map fun x => .neg (f x.1 (Finset.mem_filter.mp x.2).2)
    refine ⟨.neg (.dia a (.conj φs)), ?_, ?_⟩
    · rintro ⟨p', hp', hsat⟩
      have hmem : (⟨p', Finset.mem_filter.mpr ⟨Finset.mem_univ p', hp'⟩⟩ : {x // x ∈ succ}) ∈
          succ.attach := Finset.mem_attach _ _
      have := (sat_conj T p' φs).mp hsat (.neg (f p' hp'))
        (List.mem_map.mpr ⟨_, Finset.mem_toList.mpr hmem, rfl⟩)
      exact this (hf p' hp').1
    · intro hneg
      refine hneg ⟨q', hstep, (sat_conj U q' φs).mpr ?_⟩
      intro ψ hψ
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hψ
      exact (hf _ _).2

/-- Hennessy–Milner on finite carriers: bisimilarity is modal equivalence. -/
theorem bisimilar_iff_sat [Finite S] [Finite S'] {p : S} {q : S'} :
    Bisimilar T U p q ↔ ∀ φ, Sat T p φ ↔ Sat U q φ := by
  constructor
  · exact fun h φ => h.sat_iff φ
  · intro h
    by_contra hn
    obtain ⟨φ, hp, hq⟩ := ((apart_iff_not_bisimilar T U).mpr hn).exists_formula
    exact hq ((h φ).mp hp)

/-! ## The closed presentation -/

/-- A closed presentation: a finite table whose rows are sound and outgoing-complete. The
decoding need not be injective; a cardinality claim is a separate theorem. -/
structure Closed (T : LTS S A) where
  size : ℕ
  decode : Fin size → S
  out : Fin size → List (A × Fin size)
  sound : ∀ i a j, (a, j) ∈ out i → T.step (decode i) a (decode j)
  complete : ∀ i a q, T.step (decode i) a q → ∃ j, (a, j) ∈ out i ∧ decode j = q

namespace Closed

variable (C : Closed T)

/-- The finite table as a system. -/
def table : LTS (Fin C.size) A := ⟨fun i a j => (a, j) ∈ C.out i⟩

/-- Every root is represented. -/
def Covers (roots : Set S) : Prop := ∀ p ∈ roots, ∃ i, C.decode i = p

/-- Decoding is a bisimulation from the table to the system. -/
theorem bisimulation : Bisimulation C.table T fun i p => C.decode i = p := by
  constructor
  · rintro i p rfl a j hij
    exact ⟨C.decode j, C.sound i a j hij, rfl⟩
  · rintro p i rfl a q hq
    obtain ⟨j, hij, rfl⟩ := C.complete i a q hq
    exact ⟨j, hij, rfl⟩

/-- Finite paths decode to semantic paths, and semantic paths lift to the table. -/
theorem path_iff (i : Fin C.size) (w : List A) (q : S) :
    T.Path w (C.decode i) q ↔ ∃ j, C.table.Path w i j ∧ C.decode j = q := by
  constructor
  · intro h
    obtain ⟨j, hj, hR⟩ := C.bisimulation.2.path (p := C.decode i) (q := i) rfl h
    exact ⟨j, hj, hR⟩
  · rintro ⟨j, hj, rfl⟩
    obtain ⟨q, hq, rfl⟩ := C.bisimulation.1.path (p := i) (q := C.decode i) rfl hj
    exact hq

/-- Reachability in the system is reachability in the table. -/
theorem reach_iff (i : Fin C.size) (q : S) :
    T.Reach (C.decode i) q ↔ ∃ j, C.table.Reach i j ∧ C.decode j = q := by
  rw [LTS.reach_iff_path]
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨j, hj, rfl⟩ := (C.path_iff i w _).mp hw
    exact ⟨j, hj.reach, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    obtain ⟨w, hw⟩ := (LTS.reach_iff_path C.table).mp hj
    exact ⟨w, (C.path_iff i w _).mpr ⟨j, hw, rfl⟩⟩

/-- An empty row decides terminality. -/
theorem terminal_iff (i : Fin C.size) : C.out i = [] ↔ T.Terminal (C.decode i) := by
  rw [← C.bisimulation.terminal_iff (p := i) (q := C.decode i) rfl]
  simp only [LTS.Terminal, table, List.eq_nil_iff_forall_not_mem, Prod.forall]

/-- Every formula is decided on the table. -/
theorem sat_iff (i : Fin C.size) (φ : Formula A) : Sat C.table i φ ↔ Sat T (C.decode i) φ :=
  C.bisimulation.sat_iff rfl φ

end Closed

/-- A local table at one state: sound and complete rows for that state alone. -/
structure LocalTable (T : LTS S A) (p : S) where
  rows : List (A × S)
  sound : ∀ a q, (a, q) ∈ rows → T.step p a q
  complete : ∀ a q, T.step p a q → (a, q) ∈ rows

/-- Terminality needs only the local table; no successor is explored. -/
theorem LocalTable.terminal_iff {p : S} (L : LocalTable T p) : L.rows = [] ↔ T.Terminal p := by
  constructor
  · intro h a q hq
    have := L.complete a q hq
    simp [h] at this
  · intro h
    refine List.eq_nil_iff_forall_not_mem.mpr ?_
    rintro ⟨a, q⟩ hmem
    exact h a q (L.sound a q hmem)

/-! ## Descent through a quotient -/

/-- The existential quotient: a class steps to a class when some representatives step. It
always exists; whether it descends is the theorem below. -/
def LTS.quotient (T : LTS S A) (s : Setoid S) : LTS (Quotient s) A :=
  ⟨fun c a d => ∃ p q, ⟦p⟧ = c ∧ ⟦q⟧ = d ∧ T.step p a q⟩

/-- The projection is a bisimulation exactly when the equivalence is one. -/
theorem quotient_bisimulation_iff (T : LTS S A) (s : Setoid S) :
    Bisimulation T (T.quotient s) (fun p c => ⟦p⟧ = c) ↔ Bisimulation T T s.r := by
  constructor
  · intro h
    have sim : ∀ ⦃p q : S⦄, s.r p q → ∀ ⦃a p'⦄, T.step p a p' → ∃ q', T.step q a q' ∧ s.r p' q' := by
      intro p q hpq a p' hstep
      obtain ⟨d, hd, rfl⟩ := h.1 (show (⟦p⟧ : Quotient s) = ⟦p⟧ from rfl) hstep
      have hq : (⟦q⟧ : Quotient s) = ⟦p⟧ := Quotient.sound (s.symm hpq)
      obtain ⟨q', hq', hR⟩ := h.2 (show flip (fun p c => (⟦p⟧ : Quotient s) = c) ⟦p⟧ q from hq) hd
      exact ⟨q', hq', s.symm (Quotient.exact hR)⟩
    refine ⟨sim, fun q p hpq a q' hstep => ?_⟩
    obtain ⟨p', hp', hR⟩ := sim (s.symm hpq) hstep
    exact ⟨p', hp', s.symm hR⟩
  · intro h
    constructor
    · rintro p c rfl a p' hstep
      exact ⟨⟦p'⟧, ⟨p, p', rfl, rfl, hstep⟩, rfl⟩
    · rintro c p rfl a d ⟨p₀, q₀, hp₀, rfl, hstep⟩
      obtain ⟨p', hp', hR⟩ := h.1 (Quotient.exact hp₀) hstep
      exact ⟨p', hp', Quotient.sound (s.symm hR)⟩

/-! ## Synchronizing product -/

/-- The product with a communication rule: interleave on either side, or synchronize two
labels into one. -/
def sync (T : LTS S A) (U : LTS S' A) (comm : A → A → Option A) : LTS (S × S') A :=
  ⟨fun x c y =>
    (T.step x.1 c y.1 ∧ x.2 = y.2) ∨ (U.step x.2 c y.2 ∧ x.1 = y.1) ∨
      ∃ a b, comm a b = some c ∧ T.step x.1 a y.1 ∧ U.step x.2 b y.2⟩

/-- Terminality restricted to a class of labels. -/
def LTS.TerminalOn (T : LTS S A) (L : A → Prop) (p : S) : Prop := ∀ a q, L a → ¬T.step p a q

/-! ## The owned game kernel -/

/-- The attractor of the existential player: reach the target, choose a successor at an
owned vertex, or force through every successor at an opponent vertex. A stuck opponent
loses. -/
inductive Attractor {V : Type w} (own : V → Bool) (succ : V → V → Prop) (target : V → Prop) :
    V → Prop
  | base {v : V} (h : target v) : Attractor own succ target v
  | choose {v w : V} (ho : own v = true) (hs : succ v w) (hw : Attractor own succ target w) :
      Attractor own succ target v
  | force {v : V} (ho : own v = false) (hw : ∀ w, succ v w → Attractor own succ target w) :
      Attractor own succ target v

/-- Positions of the bisimulation arena: a pair, or a challenge awaiting its reply. -/
inductive Arena (S : Type u) (S' : Type w) (A : Type v) : Type (max u v w)
  | pair (p : S) (q : S')
  | leftChallenge (a : A) (p' : S) (q : S')
  | rightChallenge (a : A) (p : S) (q' : S')

/-- Moves of the arena: the spoiler challenges, the duplicator replies. -/
inductive ArenaStep (T : LTS S A) (U : LTS S' A) : Arena S S' A → Arena S S' A → Prop
  | challengeL {p : S} {q : S'} {a : A} {p' : S} (h : T.step p a p') :
      ArenaStep T U (.pair p q) (.leftChallenge a p' q)
  | challengeR {p : S} {q : S'} {a : A} {q' : S'} (h : U.step q a q') :
      ArenaStep T U (.pair p q) (.rightChallenge a p q')
  | replyL {a : A} {p' : S} {q q' : S'} (h : U.step q a q') :
      ArenaStep T U (.leftChallenge a p' q) (.pair p' q')
  | replyR {a : A} {p p' : S} {q' : S'} (h : T.step p a p') :
      ArenaStep T U (.rightChallenge a p q') (.pair p' q')

/-- The spoiler owns pairs; the duplicator owns challenges. -/
def spoilerOwns : Arena S S' A → Bool
  | .pair _ _ => true
  | _ => false

/-- The spoiler's attractor region on pairs is exactly apartness. The owned kernel encodes
the quantifier order that unowned reachability cannot. -/
theorem arena_attractor_iff_apart (T : LTS S A) (U : LTS S' A) (p : S) (q : S') :
    Attractor spoilerOwns (ArenaStep T U) (fun _ => False) (.pair p q) ↔ Apart T U p q := by
  constructor
  · intro h
    suffices key : ∀ v, Attractor spoilerOwns (ArenaStep T U) (fun _ => False) v →
        match v with
        | .pair p q => Apart T U p q
        | .leftChallenge a p' q => ∀ q', U.step q a q' → Apart T U p' q'
        | .rightChallenge a p q' => ∀ p', T.step p a p' → Apart T U p' q' from key _ h
    intro v hv
    induction hv with
    | base h => exact h.elim
    | choose ho hs _ ih =>
      cases hs with
      | challengeL h => exact Apart.left h ih
      | challengeR h => exact Apart.right h ih
      | replyL _ => simp [spoilerOwns] at ho
      | replyR _ => simp [spoilerOwns] at ho
    | @force v ho hw ih =>
      cases v with
      | pair _ _ => simp [spoilerOwns] at ho
      | leftChallenge a p' q => exact fun q' hq' => ih _ (ArenaStep.replyL hq')
      | rightChallenge a p q' => exact fun p' hp' => ih _ (ArenaStep.replyR hp')
  · intro h
    induction h with
    | left hstep _ ih =>
      refine Attractor.choose rfl (ArenaStep.challengeL hstep) (Attractor.force rfl ?_)
      intro w hw
      cases hw with
      | replyL hq' => exact ih _ hq'
    | right hstep _ ih =>
      refine Attractor.choose rfl (ArenaStep.challengeR hstep) (Attractor.force rfl ?_)
      intro w hw
      cases hw with
      | replyR hp' => exact ih _ hp'

/-! ## Countermodels -/

namespace Counter

/-- The chain `0 → 1 → 2` under one label. -/
abbrev chain : LTS (Fin 3) Unit := ⟨fun p _ q => q.val = p.val + 1⟩

/-- The two states a budget reached. -/
abbrev tdecode : Fin 2 → Fin 3
  | 0 => 0
  | 1 => 1

/-- A sound table that stops at `1`: budget exhausted. -/
abbrev truncated : Fin 2 → List (Unit × Fin 2)
  | 0 => [((), 1)]
  | 1 => []

/-- The truncated table is sound, is not complete, and calls the live state `1` terminal. -/
theorem truncation_lies :
    (∀ i a j, (a, j) ∈ truncated i → chain.step (tdecode i) a (tdecode j)) ∧
      ¬(∀ i a q, chain.step (tdecode i) a q → ∃ j, (a, j) ∈ truncated i ∧ tdecode j = q) ∧
      truncated 1 = [] ∧ ¬chain.Terminal 1 := by
  refine ⟨by decide, by decide, rfl, fun h => h () 2 (by decide)⟩

/-- A source with no step. -/
abbrev still : LTS (Fin 1) Unit := ⟨fun _ _ _ => False⟩

/-- A target with one step. -/
abbrev live : LTS (Fin 2) Unit := ⟨fun p _ q => p = 0 ∧ q = 1⟩

/-- Mapping the still state onto the live state preserves every edge and reflects nothing:
the target can move, the source cannot, and the map is no bisimulation. -/
theorem preservation_without_reflection :
    Simulation still live (fun _ q => q = 0) ∧
      Sat live 0 (.dia () .tt) ∧ ¬Sat still 0 (.dia () .tt) ∧
      ¬Bisimulation still live (fun _ q => q = 0) := by
  refine ⟨fun _ _ _ _ _ h => h.elim, ⟨1, ⟨rfl, rfl⟩, trivial⟩, ?_, ?_⟩
  · rintro ⟨_, h, _⟩
    exact h
  · intro h
    obtain ⟨_, h, _⟩ := h.2 (show flip (fun (_ : Fin 1) (q : Fin 2) => q = 0) 0 0 from rfl)
      (show live.step 0 () 1 from ⟨rfl, rfl⟩)
    exact h

/-- `0 → 1` and a terminal `2`. -/
abbrev fork : LTS (Fin 3) Unit := ⟨fun p _ q => p = 0 ∧ q = 1⟩

/-- Decree `0 ≈ 2`. -/
def earlyRel (x y : Fin 3) : Prop := x = y ∨ (x = 0 ∧ y = 2) ∨ (x = 2 ∧ y = 0)

instance : DecidableRel earlyRel := fun x y => by unfold earlyRel; infer_instance

theorem earlyRel_refl : ∀ x, earlyRel x x := by decide

theorem earlyRel_symm : ∀ x y, earlyRel x y → earlyRel y x := by decide

theorem earlyRel_trans : ∀ x y z, earlyRel x y → earlyRel y z → earlyRel x z := by decide

/-- The decreed equivalence as a setoid. -/
def early : Setoid (Fin 3) :=
  ⟨earlyRel, ⟨earlyRel_refl, fun h => earlyRel_symm _ _ h, fun h h' => earlyRel_trans _ _ _ h h'⟩⟩

/-- The decreed equivalence is not a bisimulation, so the quotient projection is not one:
a class has an edge under one representative and none under the other. -/
theorem quotient_too_early :
    ¬Bisimulation fork fork early.r ∧
      ¬Bisimulation fork (fork.quotient early) (fun p c => ⟦p⟧ = c) := by
  have h : ¬Bisimulation fork fork early.r := by
    intro h
    obtain ⟨q', hq', _⟩ := h.1 (show early.r 0 2 from Or.inr (Or.inl ⟨rfl, rfl⟩))
      (show fork.step 0 () 1 from ⟨rfl, rfl⟩)
    exact absurd hq'.1 (by decide)
  exact ⟨h, fun h' => h ((quotient_bisimulation_iff fork early).mp h')⟩

/-- Labels: `0` output, `1` input, `2` silent. -/
abbrev sender : LTS (Fin 2) (Fin 3) := ⟨fun p a q => p = 0 ∧ a = 0 ∧ q = 1⟩

abbrev receiver : LTS (Fin 2) (Fin 3) := ⟨fun p a q => p = 0 ∧ a = 1 ∧ q = 1⟩

/-- Output meets input in a silent step. -/
abbrev handshake : Fin 3 → Fin 3 → Option (Fin 3)
  | 0, 1 => some 2
  | _, _ => none

/-- Two silently terminal components synchronize into a silent step: label-restricted
terminality does not compose through a product. -/
theorem closed_components_open_product :
    sender.TerminalOn (· = 2) 0 ∧ receiver.TerminalOn (· = 2) 0 ∧
      ¬(sync sender receiver handshake).TerminalOn (· = 2) (0, 0) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro a q rfl ⟨_, h, _⟩
    exact absurd h (by decide)
  · rintro a q rfl ⟨_, h, _⟩
    exact absurd h (by decide)
  · intro h
    exact h 2 (1, 1) rfl (Or.inr (Or.inr ⟨0, 1, rfl, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩))

/-- The same traces, different branching: `a.(b + c)` against `a.b + a.c`. -/
abbrev branchLate : LTS (Fin 4) (Fin 3) :=
  ⟨fun p a q => (p = 0 ∧ a = 0 ∧ q = 1) ∨ (p = 1 ∧ a = 1 ∧ q = 2) ∨ (p = 1 ∧ a = 2 ∧ q = 3)⟩

abbrev branchEarly : LTS (Fin 5) (Fin 3) :=
  ⟨fun p a q => (p = 0 ∧ a = 0 ∧ q = 1) ∨ (p = 0 ∧ a = 0 ∧ q = 2) ∨
    (p = 1 ∧ a = 1 ∧ q = 3) ∨ (p = 2 ∧ a = 2 ∧ q = 4)⟩

/-- Every word from the late root is one of four. -/
theorem late_words {w : List (Fin 3)} {q : Fin 4} (hw : branchLate.Path w 0 q) :
    w = [] ∨ w = [0] ∨ w = [0, 1] ∨ w = [0, 2] := by
  cases hw with
  | nil => exact Or.inl rfl
  | cons h t =>
    rcases h with ⟨_, rfl, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · cases t with
      | nil => exact Or.inr (Or.inl rfl)
      | cons h' t' =>
        rcases h' with ⟨h, _⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩
        · exact absurd h (by decide)
        · cases t' with
          | nil => exact Or.inr (Or.inr (Or.inl rfl))
          | cons h'' _ =>
            rcases h'' with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> exact absurd h (by decide)
        · cases t' with
          | nil => exact Or.inr (Or.inr (Or.inr rfl))
          | cons h'' _ =>
            rcases h'' with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact absurd h (by decide)

/-- Every word from the early root is one of the same four. -/
theorem early_words {w : List (Fin 3)} {q : Fin 5} (hw : branchEarly.Path w 0 q) :
    w = [] ∨ w = [0] ∨ w = [0, 1] ∨ w = [0, 2] := by
  cases hw with
  | nil => exact Or.inl rfl
  | cons h t =>
    rcases h with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · cases t with
      | nil => exact Or.inr (Or.inl rfl)
      | cons h' t' =>
        rcases h' with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl, rfl⟩ | ⟨h, _⟩
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · cases t' with
          | nil => exact Or.inr (Or.inr (Or.inl rfl))
          | cons h'' _ =>
            rcases h'' with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> exact absurd h (by decide)
        · exact absurd h (by decide)
    · cases t with
      | nil => exact Or.inr (Or.inl rfl)
      | cons h' t' =>
        rcases h' with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl, rfl⟩
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · cases t' with
          | nil => exact Or.inr (Or.inr (Or.inr rfl))
          | cons h'' _ =>
            rcases h'' with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact absurd h (by decide)

/-- The two roots read the same words, and they are apart at rank exactly two: the
spoiler challenges the committed branch, no reply survives `⟨c⟩`, and no rank-one
challenge lacks a reply. -/
theorem traces_not_branching :
    (∀ w, (∃ q, branchLate.Path w 0 q) ↔ ∃ q', branchEarly.Path w 0 q') ∧
      ApartAt branchLate branchEarly 2 0 0 ∧ ¬ApartAt branchLate branchEarly 1 0 0 := by
  refine ⟨fun w => ?_, ?_, ?_⟩
  · have late_has : ∀ w, w = [] ∨ w = [0] ∨ w = [0, 1] ∨ w = [0, 2] →
        ∃ q, branchLate.Path w 0 q := by
      rintro w (rfl | rfl | rfl | rfl)
      · exact ⟨0, LTS.Path.nil 0⟩
      · exact ⟨1, LTS.Path.cons (Or.inl ⟨rfl, rfl, rfl⟩) (LTS.Path.nil 1)⟩
      · exact ⟨2, LTS.Path.cons (Or.inl ⟨rfl, rfl, rfl⟩)
          (LTS.Path.cons (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) (LTS.Path.nil 2))⟩
      · exact ⟨3, LTS.Path.cons (Or.inl ⟨rfl, rfl, rfl⟩)
          (LTS.Path.cons (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)) (LTS.Path.nil 3))⟩
    have early_has : ∀ w, w = [] ∨ w = [0] ∨ w = [0, 1] ∨ w = [0, 2] →
        ∃ q, branchEarly.Path w 0 q := by
      rintro w (rfl | rfl | rfl | rfl)
      · exact ⟨0, LTS.Path.nil 0⟩
      · exact ⟨1, LTS.Path.cons (Or.inl ⟨rfl, rfl, rfl⟩) (LTS.Path.nil 1)⟩
      · exact ⟨3, LTS.Path.cons (Or.inl ⟨rfl, rfl, rfl⟩)
          (LTS.Path.cons (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) (LTS.Path.nil 3))⟩
      · exact ⟨4, LTS.Path.cons (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
          (LTS.Path.cons (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))) (LTS.Path.nil 4))⟩
    exact ⟨fun ⟨_, h⟩ => early_has w (late_words h), fun ⟨_, h⟩ => late_has w (early_words h)⟩
  · refine ApartAt.right (n := 1) (a := 0) (q' := 1) (Or.inl ⟨rfl, rfl, rfl⟩) ?_
    rintro p' (⟨_, _, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩)
    · refine ApartAt.left (n := 0) (a := 2) (p' := 3) (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)) ?_
      rintro q' (⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h, _⟩ | ⟨h, _⟩) <;> exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact absurd h (by decide)
  · intro h
    cases h with
    | left hstep hq =>
      rcases hstep with ⟨_, rfl, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · have := hq 1 (Or.inl ⟨rfl, rfl, rfl⟩)
        cases this
      · exact absurd h (by decide)
      · exact absurd h (by decide)
    | right hstep hp =>
      rcases hstep with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · have := hp 1 (Or.inl ⟨rfl, rfl, rfl⟩)
        cases this
      · have := hp 1 (Or.inl ⟨rfl, rfl, rfl⟩)
        cases this
      · exact absurd h (by decide)
      · exact absurd h (by decide)

end Counter

/-! ## Axiom footprints -/

/-- info: 'MinervaOrder.Spine.LTS.Reach.refl' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Spine.LTS.Reach.refl
/-- info: 'MinervaOrder.Spine.LTS.Reach.trans' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Spine.LTS.Reach.trans
/-- info: 'MinervaOrder.Spine.LTS.Reach.single' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Spine.LTS.Reach.single
/-- info: 'MinervaOrder.Spine.LTS.Reach.head' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Spine.LTS.Reach.head
/-- info: 'MinervaOrder.Spine.LTS.Reach.tail' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Spine.LTS.Reach.tail
/-- info: 'MinervaOrder.Spine.LTS.Path.reach' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Spine.LTS.Path.reach
/-- info: 'MinervaOrder.Spine.LTS.Path.append' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Spine.LTS.Path.append
/-- info: 'MinervaOrder.Spine.LTS.Path.snoc' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Spine.LTS.Path.snoc
/-- info: 'MinervaOrder.Spine.LTS.Path.nil_iff' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Spine.LTS.Path.nil_iff
/-- info: 'MinervaOrder.Spine.LTS.Path.cons_iff' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Spine.LTS.Path.cons_iff
/-- info: 'MinervaOrder.Spine.LTS.reach_iff_path' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Spine.LTS.reach_iff_path
/-- info: 'MinervaOrder.Spine.LTS.Terminal.not_move' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Spine.LTS.Terminal.not_move
/-- info: 'MinervaOrder.Spine.LTS.not_terminal_of_step' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Spine.LTS.not_terminal_of_step
/-- info: 'MinervaOrder.Spine.LTS.interior_imp' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Spine.LTS.interior_imp
/-- info: 'MinervaOrder.Spine.LTS.imp_closure' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Spine.LTS.imp_closure
/-- info: 'MinervaOrder.Spine.LTS.interior_mono' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Spine.LTS.interior_mono
/-- info: 'MinervaOrder.Spine.LTS.closure_mono' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Spine.LTS.closure_mono
/-- info: 'MinervaOrder.Spine.LTS.interior_and' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Spine.LTS.interior_and
/-- info: 'MinervaOrder.Spine.LTS.closure_or' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Spine.LTS.closure_or
/-- info: 'MinervaOrder.Spine.LTS.closure_and_imp' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Spine.LTS.closure_and_imp
/-- info: 'MinervaOrder.Spine.LTS.not_closure_iff' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Spine.LTS.not_closure_iff
/-- info: 'MinervaOrder.Spine.LTS.persistent_interior' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Spine.LTS.persistent_interior
/-- info: 'MinervaOrder.Spine.LTS.interior_idem' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Spine.LTS.interior_idem
/-- info: 'MinervaOrder.Spine.LTS.persistent_iff_interior' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Spine.LTS.persistent_iff_interior
/-- info: 'MinervaOrder.Spine.LTS.interior_greatest' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Spine.LTS.interior_greatest
/-- info: 'MinervaOrder.Spine.LTS.not_reach_of_invariant' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Spine.LTS.not_reach_of_invariant
/-- info: 'MinervaOrder.Spine.LTS.WeakStep.of_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.LTS.WeakStep.of_step
/-- info: 'MinervaOrder.Spine.Bisimulation.flip' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Spine.Bisimulation.flip
/-- info: 'MinervaOrder.Spine.Bisimulation.sup' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Spine.Bisimulation.sup
/-- info: 'MinervaOrder.Spine.bisimulation_bisimilar' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Spine.bisimulation_bisimilar
/-- info: 'MinervaOrder.Spine.bisimulation_eq' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Spine.bisimulation_eq
/-- info: 'MinervaOrder.Spine.Bisimilar.refl' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Spine.Bisimilar.refl
/-- info: 'MinervaOrder.Spine.Bisimilar.symm' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Spine.Bisimilar.symm
/-- info: 'MinervaOrder.Spine.Bisimulation.comp' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Spine.Bisimulation.comp
/-- info: 'MinervaOrder.Spine.Bisimilar.trans' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Spine.Bisimilar.trans
/-- info: 'MinervaOrder.Spine.Simulation.path' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Spine.Simulation.path
/-- info: 'MinervaOrder.Spine.Simulation.reach' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Spine.Simulation.reach
/-- info: 'MinervaOrder.Spine.Bisimulation.terminal_iff' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Spine.Bisimulation.terminal_iff
/-- info: 'MinervaOrder.Spine.Bisimulation.closure_iff' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Spine.Bisimulation.closure_iff
/-- info: 'MinervaOrder.Spine.Bisimulation.interior_iff' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Spine.Bisimulation.interior_iff
/-- info: 'MinervaOrder.Spine.sat_tt' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Spine.sat_tt
/-- info: 'MinervaOrder.Spine.sat_neg' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Spine.sat_neg
/-- info: 'MinervaOrder.Spine.sat_and' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Spine.sat_and
/-- info: 'MinervaOrder.Spine.sat_dia' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Spine.sat_dia
/-- info: 'MinervaOrder.Spine.sat_box' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.sat_box
/-- info: 'MinervaOrder.Spine.sat_conj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.sat_conj
/-- info: 'MinervaOrder.Spine.terminal_iff_box_ff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.terminal_iff_box_ff
/-- info: 'MinervaOrder.Spine.Bisimulation.sat_iff' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Spine.Bisimulation.sat_iff
/-- info: 'MinervaOrder.Spine.Bisimilar.sat_iff' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Spine.Bisimilar.sat_iff
/-- info: 'MinervaOrder.Spine.Apart.not_bisimilar' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Spine.Apart.not_bisimilar
/-- info: 'MinervaOrder.Spine.bisimulation_not_apart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.bisimulation_not_apart
/-- info: 'MinervaOrder.Spine.apart_iff_not_bisimilar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.apart_iff_not_bisimilar
/-- info: 'MinervaOrder.Spine.ApartAt.mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.ApartAt.mono
/-- info: 'MinervaOrder.Spine.ApartAt.apart' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Spine.ApartAt.apart
/-- info: 'MinervaOrder.Spine.Apart.exists_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.Apart.exists_rank
/-- info: 'MinervaOrder.Spine.apart_iff_exists_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.apart_iff_exists_rank
/-- info: 'MinervaOrder.Spine.apartAt_succ_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.apartAt_succ_iff
/-- info: 'MinervaOrder.Spine.apartAt_stable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.apartAt_stable
/-- info: 'MinervaOrder.Spine.apart_rank_le_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.apart_rank_le_card
/-- info: 'MinervaOrder.Spine.Apart.exists_formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.Apart.exists_formula
/-- info: 'MinervaOrder.Spine.bisimilar_iff_sat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.bisimilar_iff_sat
/-- info: 'MinervaOrder.Spine.Closed.bisimulation' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Spine.Closed.bisimulation
/-- info: 'MinervaOrder.Spine.Closed.path_iff' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Spine.Closed.path_iff
/-- info: 'MinervaOrder.Spine.Closed.reach_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.Closed.reach_iff
/-- info: 'MinervaOrder.Spine.Closed.terminal_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.Closed.terminal_iff
/-- info: 'MinervaOrder.Spine.Closed.sat_iff' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Spine.Closed.sat_iff
/-- info: 'MinervaOrder.Spine.LocalTable.terminal_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.LocalTable.terminal_iff
/-- info: 'MinervaOrder.Spine.quotient_bisimulation_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.quotient_bisimulation_iff
/-- info: 'MinervaOrder.Spine.arena_attractor_iff_apart' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.arena_attractor_iff_apart
/-- info: 'MinervaOrder.Spine.Counter.truncation_lies' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.Counter.truncation_lies
/-- info: 'MinervaOrder.Spine.Counter.preservation_without_reflection' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.Counter.preservation_without_reflection
/-- info: 'MinervaOrder.Spine.Counter.earlyRel_refl' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.Counter.earlyRel_refl
/-- info: 'MinervaOrder.Spine.Counter.earlyRel_symm' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.Counter.earlyRel_symm
/-- info: 'MinervaOrder.Spine.Counter.earlyRel_trans' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.Counter.earlyRel_trans
/-- info: 'MinervaOrder.Spine.Counter.quotient_too_early' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.Counter.quotient_too_early
/-- info: 'MinervaOrder.Spine.Counter.closed_components_open_product' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.Counter.closed_components_open_product
/-- info: 'MinervaOrder.Spine.Counter.late_words' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.Counter.late_words
/-- info: 'MinervaOrder.Spine.Counter.early_words' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.Counter.early_words
/-- info: 'MinervaOrder.Spine.Counter.traces_not_branching' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.Counter.traces_not_branching

end MinervaOrder.Spine
