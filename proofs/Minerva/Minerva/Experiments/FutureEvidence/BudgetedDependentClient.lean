import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finite.Sigma

/-!
# Finite dependent clients with reusable query origins

A pure context is a finite type of valuations. It grows by a dependent pair at
both kinds of let. Pure expressions are Lean sections of the indicated finite
family and have no world parameter. Handle variables form a separate context
of origin names. A simultaneous substitution supplies a pure valuation map
and an interface-preserving map on those names. The latter can identify names.
Comparisons between worlds use the same client and initial pure valuation.

The computation syntax has finite branching, with explicit Boolean branch
refinements. Each constructor contains finitely many immediate subclients,
including sequential bind, whose continuation has one open body. Consequently
the checker never has to enumerate or compare arbitrary pure expressions.
-/

namespace Minerva.Experiments.FutureEvidence.BudgetedDependentClient

/-- A finite data type. Execution does not need an enumeration or decidable equality. -/
structure Data where
  carrier : Type
  finite : Finite carrier

instance : CoeSort Data Type := ⟨Data.carrier⟩
attribute [instance] Data.finite

abbrev Data.ofType (α : Type) [Finite α] : Data := ⟨α, inferInstance⟩

/-- A telescope extended with a value in the fibre over its earlier valuation. -/
abbrev extend (Γ : Data) (A : Γ → Data) : Data := Data.ofType ((γ : Γ) × A γ)

/-- The branch body may use the equality witnessing the test at its input. -/
abbrev refineBool (Γ : Data) (test : Γ → Bool) (b : Bool) : Data :=
  Data.ofType {γ : Γ // test γ = b}

/-- Extend a simultaneous substitution by a pure section at the substituted index. -/
def snoc {Γ Δ : Data} {A : Γ → Data} (σ : Δ → Γ) (v : (δ : Δ) → A (σ δ)) :
    Δ → extend Γ A := fun δ => ⟨σ δ, v δ⟩

/-- A value presented at a propositionally equal index is transported before it
can inhabit the later telescope entry at `σ δ`. -/
def snocAlong {Γ Δ : Data} (A : Γ → Data) (σ τ : Δ → Γ) (same : ∀ δ, τ δ = σ δ)
    (v : (δ : Δ) → A (τ δ)) : Δ → extend Γ A :=
  snoc σ (fun δ => Eq.rec (motive := fun i _ => (A i).carrier) (v δ) (same δ))

theorem snocAlong_apply {Γ Δ : Data} (A : Γ → Data) (σ τ : Δ → Γ) (same : ∀ δ, τ δ = σ δ)
    (v : (δ : Δ) → A (τ δ)) (δ : Δ) : snocAlong A σ τ same v δ = ⟨τ δ, v δ⟩ := by
  suffices ∀ {i j : Γ} (h : i = j) (x : A i),
      (⟨j, Eq.rec (motive := fun k _ => (A k).carrier) x h⟩ : extend Γ A) = ⟨i, x⟩ from
    this (same δ) (v δ)
  intro i j h x
  cases h
  rfl

/-- Under a new binder the argument of the old tail family becomes `σ δ`.
The new value is already in that very fibre. -/
def liftSub {Γ Δ : Data} (A : Γ → Data) (σ : Δ → Γ) :
    extend Δ (fun δ => A (σ δ)) → extend Γ A := fun p => ⟨σ p.1, p.2⟩

def liftBranch {Γ Δ : Data} (test : Γ → Bool) (b : Bool) (σ : Δ → Γ) :
    refineBool Δ (fun δ => test (σ δ)) b → refineBool Γ test b := fun p => ⟨σ p.1, p.2⟩

structure Signature (O : Type) where
  arg : O → Data
  reply : (o : O) → arg o → Data

/-- Formal names designate the indicated actual interfaces, including their entire reply families. -/
abbrev Signature.pull {O P : Type} (S : Signature P) (ρ : O → P) : Signature O :=
  ⟨fun i => S.arg (ρ i), fun i => S.reply (ρ i)⟩

abbrev World {O : Type} (S : Signature O) := (o : O) → (i : S.arg o) → S.reply o i

structure Event {O : Type} (S : Signature O) where
  origin : O
  argument : S.arg origin
  answer : S.reply origin argument

def Event.relabel {O P : Type} {S : Signature P} (ρ : O → P) (e : Event (S.pull ρ)) : Event S :=
  ⟨ρ e.origin, e.argument, e.answer⟩

abbrev Observation {O : Type} (S : Signature O) (R : Type) := List (Event S) × R

/-- `bind` returns a family over the outer context. `dlet` below packages
results that also depend on the value produced by its prefix. -/
inductive Client {O : Type} (S : Signature O) : (Γ : Data) → (Γ → Data) → Type 1 where
  | ret {Γ : Data} {A : Γ → Data} (v : (γ : Γ) → A γ) : Client S Γ A
  | ask {Γ : Data} (o : O) (arg : Γ → S.arg o) : Client S Γ (fun γ => S.reply o (arg γ))
  | letVal {Γ : Data} {A : Γ → Data} (v : (γ : Γ) → A γ) {B : extend Γ A → Data}
      (body : Client S (extend Γ A) B) : Client S Γ (fun γ => B ⟨γ, v γ⟩)
  | bind {Γ : Data} {A R : Γ → Data} (first : Client S Γ A)
      (body : Client S (extend Γ A) (fun p => R p.1)) : Client S Γ R
  | branch {Γ : Data} {R : Γ → Data} (test : Γ → Bool)
      (yes : Client S (refineBool Γ test true) (fun p => R p.1))
      (no : Client S (refineBool Γ test false) (fun p => R p.1)) : Client S Γ R

variable {O P : Type} {S : Signature O} {Γ Δ : Data} {A R : Γ → Data}

/-- Left-to-right evaluation samples no sections. Both subruns of `bind`
receive the same world and the second receives the first run's actual value. -/
def eval : {Γ : Data} → {A : Γ → Data} → Client S Γ A → World S → (γ : Γ) → Observation S (A γ)
  | _, _, .ret v, _, γ => ([], v γ)
  | _, _, .ask o a, w, γ => ([⟨o, a γ, w o (a γ)⟩], w o (a γ))
  | _, _, .letVal v body, w, γ => eval body w ⟨γ, v γ⟩
  | _, _, .bind first body, w, γ =>
    let pre := eval first w γ
    let post := eval body w ⟨γ, pre.2⟩
    (pre.1 ++ post.1, post.2)
  | _, _, .branch test yes no, w, γ =>
    if h : test γ = true then eval yes w ⟨γ, h⟩ else eval no w ⟨γ, Bool.eq_false_iff.mpr h⟩

/-- Dependent sequential let evaluates its prefix once and returns the
prefix value together with the continuation value in the instantiated fibre. -/
def dlet {B : extend Γ A → Data} (first : Client S Γ A) (body : Client S (extend Γ A) B) :
    Client S Γ (fun γ => extend (A γ) (fun x => B ⟨γ, x⟩)) :=
  .bind first (.bind body (.ret (fun p => ⟨p.1.2, p.2⟩)))

theorem eval_dlet {B : extend Γ A → Data} (first : Client S Γ A)
    (body : Client S (extend Γ A) B) (w : World S) (γ : Γ) :
    eval (dlet first body) w γ =
      (let pre := eval first w γ
       let post := eval body w ⟨γ, pre.2⟩
       (pre.1 ++ post.1, ⟨pre.2, post.2⟩)) := by
  simp only [dlet, eval, List.append_nil]

abbrev Grade (O : Type) := O → Nat

def single [DecidableEq O] (o : O) : Grade O := fun j => if o = j then 1 else 0

/-- Addition counts both computations, and componentwise maximum allows either branch. -/
def grade [DecidableEq O] : {Γ : Data} → {A : Γ → Data} → Client S Γ A → Grade O
  | _, _, .ret _ => fun _ => 0
  | _, _, .ask o _ => single o
  | _, _, .letVal _ body => grade body
  | _, _, .bind first body => fun o => grade first o + grade body o
  | _, _, .branch _ yes no => fun o => max (grade yes o) (grade no o)

/-- Derivable grades include upward weakening. -/
def Checks [DecidableEq O] (c : Client S Γ A) (q : Grade O) : Prop := ∀ o, grade c o ≤ q o

def count [DecidableEq O] (o : O) : List (Event S) → Nat
  | [] => 0
  | e :: es => single e.origin o + count o es

theorem count_append [DecidableEq O] (o : O) (xs ys : List (Event S)) :
    count o (xs ++ ys) = count o xs + count o ys := by
  induction xs with
  | nil => simp [count]
  | cons e es ih => simp only [List.cons_append, count, ih, Nat.add_assoc]

/-- T1. Every recorded answer comes from its stored argument in the fixed world;
counts at each origin are bounded by the structurally inferred grade. -/
theorem eval_sound [DecidableEq O] (c : Client S Γ A) (w : World S) (γ : Γ) :
    (∀ e ∈ (eval c w γ).1, e.answer = w e.origin e.argument) ∧
    ∀ o, count o (eval c w γ).1 ≤ grade c o := by
  induction c with
  | ret => exact ⟨by simp [eval], fun _ => Nat.le_refl 0⟩
  | ask o a =>
    constructor
    · intro e he
      have h : e = ⟨o, a γ, w o (a γ)⟩ := List.mem_singleton.mp he
      subst e
      rfl
    · intro j
      simp [eval, count, grade]
  | letVal v body ih => exact ih ⟨γ, v γ⟩
  | bind first body ihPre ihPost =>
    obtain ⟨preWorld, preBound⟩ := ihPre γ
    obtain ⟨postWorld, postBound⟩ := ihPost ⟨γ, (eval first w γ).2⟩
    constructor
    · intro e he
      exact (List.mem_append.mp he).elim (preWorld e) (postWorld e)
    · intro o
      simp only [eval, count_append, grade]
      exact Nat.add_le_add (preBound o) (postBound o)
  | branch test yes no hy hn =>
    by_cases h : test γ = true
    · simpa only [eval, dif_pos h, grade] using
        And.intro (hy ⟨γ, h⟩).1 (fun o => (hy ⟨γ, h⟩).2 o |>.trans (Nat.le_max_left _ (grade no o)))
    · simpa only [eval, dif_neg h, grade] using
        And.intro (hn ⟨γ, Bool.eq_false_iff.mpr h⟩).1
          (fun o => (hn ⟨γ, Bool.eq_false_iff.mpr h⟩).2 o |>.trans (Nat.le_max_right (grade yes o) _))

/-- T3. The dependent pair returned by sequential let uses the bound obtained
by adding the prefix grade and the one open body grade. -/
theorem grade_dlet [DecidableEq O] {B : extend Γ A → Data} (first : Client S Γ A)
    (body : Client S (extend Γ A) B) (o : O) :
    grade (dlet first body) o = grade first o + grade body o := by
  simp [dlet, grade]

theorem checks_dlet [DecidableEq O] {B : extend Γ A → Data} (first : Client S Γ A)
    (body : Client S (extend Γ A) B) {p q : Grade O} (prefixBound : Checks first p)
    (bodyBound : Checks body q) : Checks (dlet first body) (fun o => p o + q o) := by
  intro o
  rw [grade_dlet]
  exact Nat.add_le_add (prefixBound o) (bodyBound o)

/-- Formal origin components mapped to the same position all contribute to its bound. -/
def push [Fintype O] [DecidableEq P] (ρ : O → P) (q : Grade O) : Grade P :=
  fun j => ∑ i, if ρ i = j then q i else 0

/-- Reindex pure binders and their dependent tails, and replace each formal
handle name by its actual origin. No result or argument is recoded. -/
def subst {T : Signature P} (ρ : O → P) : {Γ : Data} → {A : Γ → Data} →
    Client (T.pull ρ) Γ A → {Δ : Data} → (σ : Δ → Γ) → Client T Δ (fun δ => A (σ δ))
  | _, _, .ret v, _, σ => .ret (fun δ => v (σ δ))
  | _, _, .ask o a, _, σ => .ask (ρ o) (fun δ => a (σ δ))
  | _, _, .letVal (A := V) v body, _, σ =>
    .letVal (A := fun δ => V (σ δ)) (fun δ => v (σ δ)) (subst ρ body (liftSub V σ))
  | _, _, .bind (A := V) first body, _, σ => .bind (subst ρ first σ) (subst ρ body (liftSub V σ))
  | _, _, .branch test yes no, _, σ =>
    .branch (fun δ => test (σ δ)) (subst ρ yes (liftBranch test true σ))
      (subst ρ no (liftBranch test false σ))

/-- T2, operational part. The whole ordered trace is relabelled, and the
result in the substituted dependent family is exactly the original result. -/
theorem eval_subst {T : Signature P} (ρ : O → P) (c : Client (T.pull ρ) Γ A)
    (σ : Δ → Γ) (w : World T) (δ : Δ) :
    eval (subst ρ c σ) w δ =
      (let original := eval c (fun o => w (ρ o)) (σ δ)
       (original.1.map (Event.relabel ρ), original.2)) := by
  induction c generalizing Δ with
  | ret => rfl
  | ask => rfl
  | @letVal _ V v _ body ih =>
    exact ih (Δ := extend Δ (fun d => V (σ d))) (liftSub V σ) ⟨δ, v (σ δ)⟩
  | @bind _ V _ first body ihPre ihPost =>
    simp only [subst, eval, List.map_append]
    rw [ihPre σ δ]
    dsimp only
    exact congrArg (fun post =>
      ((eval first (fun o => w (ρ o)) (σ δ)).1.map (Event.relabel ρ) ++ post.1, post.2))
      (ihPost (Δ := extend Δ (fun d => V (σ d))) (liftSub V σ)
        ⟨δ, (eval first (fun o => w (ρ o)) (σ δ)).2⟩)
  | branch test yes no hy hn =>
    by_cases h : test (σ δ) = true
    · simpa only [subst, eval, dif_pos h, liftBranch] using hy (liftBranch test true σ) ⟨δ, h⟩
    · simpa only [subst, eval, dif_neg h, liftBranch] using
        hn (liftBranch test false σ) ⟨δ, Bool.eq_false_iff.mpr h⟩

theorem push_mono [Fintype O] [DecidableEq P] (ρ : O → P) {p q : Grade O}
    (h : ∀ i, p i ≤ q i) (j : P) : push ρ p j ≤ push ρ q j := by
  apply Finset.sum_le_sum
  intro i _
  by_cases atJ : ρ i = j <;> simp [atJ, h]

theorem push_add [Fintype O] [DecidableEq P] (ρ : O → P) (p q : Grade O) (j : P) :
    push ρ (fun i => p i + q i) j = push ρ p j + push ρ q j := by
  unfold push
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases atJ : ρ i = j <;> simp [atJ]

theorem push_single [Fintype O] [DecidableEq O] [DecidableEq P] (ρ : O → P) (i : O) (j : P) :
    push ρ (single i) j = single (ρ i) j := by
  calc
    _ = ∑ a : O, if i = a then single (ρ i) j else 0 := by
      apply Finset.sum_congr rfl
      intro a _
      by_cases h : i = a
      · subst a
        by_cases atJ : ρ i = j <;> simp [single, atJ]
      · simp [single, h]
    _ = _ := by
      rw [Finset.sum_eq_single i (fun b _ h => if_neg h.symm)
        (fun absent => (absent (Finset.mem_univ i)).elim), if_pos rfl]

/-- Distinct alternatives can refer to names that the substitution identifies. -/
theorem push_join_le [Fintype O] [DecidableEq P] (ρ : O → P) (p q : Grade O) (j : P) :
    max (push ρ p j) (push ρ q j) ≤ push ρ (fun i => max (p i) (q i)) j :=
  max_le (push_mono ρ (fun i => Nat.le_max_left (p i) (q i)) j)
    (push_mono ρ (fun i => Nat.le_max_right (p i) (q i)) j)

/-- Counting a relabelled trace sums the counts of all formal preimages exactly. -/
theorem count_relabel [Fintype O] [DecidableEq O] [DecidableEq P] {T : Signature P}
    (ρ : O → P) (es : List (Event (T.pull ρ))) (j : P) :
    count j (es.map (Event.relabel ρ)) = push ρ (fun i => count i es) j := by
  induction es with
  | nil => simp [count, push]
  | cons e es ih =>
    simp only [List.map_cons, count, Event.relabel, ih]
    rw [push_add, push_single]

/-- T2, structural part. Rechecking the substituted term may reduce its inferred
grade. The pushed formal grade is always derivable by upward weakening. -/
theorem checks_subst [Fintype O] [DecidableEq O] [DecidableEq P] {T : Signature P}
    (ρ : O → P) (c : Client (T.pull ρ) Γ A) (σ : Δ → Γ) {q : Grade O} (checked : Checks c q) :
    Checks (subst ρ c σ) (push ρ q) := by
  suffices inferred : ∀ j, grade (subst ρ c σ) j ≤ push ρ (grade c) j from
    fun j => (inferred j).trans (push_mono ρ checked j)
  clear checked q
  induction c generalizing Δ with
  | ret => intro j; simp [grade, subst, push]
  | ask o a => intro j; exact (push_single ρ o j).symm.le
  | @letVal _ V v _ body ih => exact ih (Δ := extend Δ (fun d => V (σ d))) (liftSub V σ)
  | @bind _ V _ first body ihPre ihPost =>
    intro j
    simp only [subst, grade, push_add]
    exact Nat.add_le_add (ihPre σ j) (ihPost (Δ := extend Δ (fun d => V (σ d))) (liftSub V σ) j)
  | branch test yes no hy hn =>
    intro j
    exact (max_le_max (hy (liftBranch test true σ) j) (hn (liftBranch test false σ) j)).trans
      (push_join_le ρ (grade yes) (grade no) j)

/-- Any accepted source bound gives an operational bound after simultaneous
value substitution and handle contraction, in every actual world. -/
theorem subst_bound [Fintype O] [DecidableEq O] [DecidableEq P] {T : Signature P}
    (ρ : O → P) (c : Client (T.pull ρ) Γ A) (σ : Δ → Γ) {q : Grade O} (checked : Checks c q)
    (w : World T) (δ : Δ) (j : P) : count j (eval (subst ρ c σ) w δ).1 ≤ push ρ q j :=
  ((eval_sound (subst ρ c σ) w δ).2 j).trans (checks_subst ρ c σ checked j)

end Minerva.Experiments.FutureEvidence.BudgetedDependentClient

/-- info: 'Minerva.Experiments.FutureEvidence.BudgetedDependentClient.Data' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.BudgetedDependentClient.Data

/-- info: 'Minerva.Experiments.FutureEvidence.BudgetedDependentClient.Data.ofType' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.BudgetedDependentClient.Data.ofType

/-- info: 'Minerva.Experiments.FutureEvidence.BudgetedDependentClient.extend' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.BudgetedDependentClient.extend

/-- info: 'Minerva.Experiments.FutureEvidence.BudgetedDependentClient.refineBool' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.BudgetedDependentClient.refineBool

/-- info: 'Minerva.Experiments.FutureEvidence.BudgetedDependentClient.snoc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.BudgetedDependentClient.snoc

/-- info: 'Minerva.Experiments.FutureEvidence.BudgetedDependentClient.snocAlong' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.BudgetedDependentClient.snocAlong

/-- info: 'Minerva.Experiments.FutureEvidence.BudgetedDependentClient.snocAlong_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.BudgetedDependentClient.snocAlong_apply

/-- info: 'Minerva.Experiments.FutureEvidence.BudgetedDependentClient.liftSub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.BudgetedDependentClient.liftSub

/-- info: 'Minerva.Experiments.FutureEvidence.BudgetedDependentClient.liftBranch' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.BudgetedDependentClient.liftBranch

/-- info: 'Minerva.Experiments.FutureEvidence.BudgetedDependentClient.Signature' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.BudgetedDependentClient.Signature

/-- info: 'Minerva.Experiments.FutureEvidence.BudgetedDependentClient.Signature.pull' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.BudgetedDependentClient.Signature.pull

/-- info: 'Minerva.Experiments.FutureEvidence.BudgetedDependentClient.World' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.BudgetedDependentClient.World

/-- info: 'Minerva.Experiments.FutureEvidence.BudgetedDependentClient.Event' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.BudgetedDependentClient.Event

/-- info: 'Minerva.Experiments.FutureEvidence.BudgetedDependentClient.Event.relabel' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.BudgetedDependentClient.Event.relabel

/-- info: 'Minerva.Experiments.FutureEvidence.BudgetedDependentClient.Observation' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.BudgetedDependentClient.Observation

/-- info: 'Minerva.Experiments.FutureEvidence.BudgetedDependentClient.Client' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.BudgetedDependentClient.Client

/-- info: 'Minerva.Experiments.FutureEvidence.BudgetedDependentClient.Client.ret' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.BudgetedDependentClient.Client.ret

/-- info: 'Minerva.Experiments.FutureEvidence.BudgetedDependentClient.Client.ask' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.BudgetedDependentClient.Client.ask

/-- info: 'Minerva.Experiments.FutureEvidence.BudgetedDependentClient.Client.letVal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.BudgetedDependentClient.Client.letVal

/-- info: 'Minerva.Experiments.FutureEvidence.BudgetedDependentClient.Client.bind' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.BudgetedDependentClient.Client.bind

/-- info: 'Minerva.Experiments.FutureEvidence.BudgetedDependentClient.Client.branch' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.BudgetedDependentClient.Client.branch

/-- info: 'Minerva.Experiments.FutureEvidence.BudgetedDependentClient.Client.rec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.BudgetedDependentClient.Client.rec

/-- info: 'Minerva.Experiments.FutureEvidence.BudgetedDependentClient.eval' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.BudgetedDependentClient.eval

/-- info: 'Minerva.Experiments.FutureEvidence.BudgetedDependentClient.dlet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.BudgetedDependentClient.dlet

/-- info: 'Minerva.Experiments.FutureEvidence.BudgetedDependentClient.eval_dlet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.BudgetedDependentClient.eval_dlet

/-- info: 'Minerva.Experiments.FutureEvidence.BudgetedDependentClient.Grade' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.BudgetedDependentClient.Grade

/-- info: 'Minerva.Experiments.FutureEvidence.BudgetedDependentClient.single' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.BudgetedDependentClient.single

/-- info: 'Minerva.Experiments.FutureEvidence.BudgetedDependentClient.grade' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.BudgetedDependentClient.grade

/-- info: 'Minerva.Experiments.FutureEvidence.BudgetedDependentClient.Checks' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.BudgetedDependentClient.Checks

/-- info: 'Minerva.Experiments.FutureEvidence.BudgetedDependentClient.count' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.BudgetedDependentClient.count

/-- info: 'Minerva.Experiments.FutureEvidence.BudgetedDependentClient.count_append' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.BudgetedDependentClient.count_append

/-- info: 'Minerva.Experiments.FutureEvidence.BudgetedDependentClient.eval_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.BudgetedDependentClient.eval_sound

/-- info: 'Minerva.Experiments.FutureEvidence.BudgetedDependentClient.grade_dlet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.BudgetedDependentClient.grade_dlet

/-- info: 'Minerva.Experiments.FutureEvidence.BudgetedDependentClient.checks_dlet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.BudgetedDependentClient.checks_dlet

/-- info: 'Minerva.Experiments.FutureEvidence.BudgetedDependentClient.push' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.BudgetedDependentClient.push

/-- info: 'Minerva.Experiments.FutureEvidence.BudgetedDependentClient.subst' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.BudgetedDependentClient.subst

/-- info: 'Minerva.Experiments.FutureEvidence.BudgetedDependentClient.eval_subst' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.BudgetedDependentClient.eval_subst

/-- info: 'Minerva.Experiments.FutureEvidence.BudgetedDependentClient.push_mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.BudgetedDependentClient.push_mono

/-- info: 'Minerva.Experiments.FutureEvidence.BudgetedDependentClient.push_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.BudgetedDependentClient.push_add

/-- info: 'Minerva.Experiments.FutureEvidence.BudgetedDependentClient.push_single' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.BudgetedDependentClient.push_single

/-- info: 'Minerva.Experiments.FutureEvidence.BudgetedDependentClient.push_join_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.BudgetedDependentClient.push_join_le

/-- info: 'Minerva.Experiments.FutureEvidence.BudgetedDependentClient.count_relabel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.BudgetedDependentClient.count_relabel

/-- info: 'Minerva.Experiments.FutureEvidence.BudgetedDependentClient.checks_subst' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.BudgetedDependentClient.checks_subst

/-- info: 'Minerva.Experiments.FutureEvidence.BudgetedDependentClient.subst_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.BudgetedDependentClient.subst_bound
