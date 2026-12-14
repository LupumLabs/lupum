import Minerva.Process.Deadlock.SumFreeRunBound

/-!
# Name passing separates the sum-free calculus from its static fragment

## The question

For the choice-free synchronous calculus of `Scoped`, up to erased strong bisimulation with final
states marked: does name passing add expressive power over static channels? A state `σ` realizes
a source `T` with final states `final` at `p` (`Realizes`) when an erased strong bisimulation
relates `p` and `σ` and, at related terminal pairs, `final` holds exactly when only pending
outputs with no continuation remain (`TokensOnly`). A term is static (`StaticB`) when no prefix
has a received name as its subject; a received name may still be sent as a payload.

## The answer

Yes. The six-state source `S6` (r → x → f, r → y → g, r → z, only f final) passes the two tests
that every realization forces, the counting law and the run bound (`realizes_tests`, `s6_tests`).
The term (ν c1 c2 d k)(c1⟨d⟩ | c1⟨c2⟩.k⟨k⟩ | c1⟨c2⟩ | c1(w).w⟨d⟩ | c2(v)) sends on a received
name (`sep_not_static`) and realizes `S6` against `Step` (`sep_realizes`): six target states, each
step inverted closure by closure. No static source realizes `S6` (`static_not_realizes`).

## The route of the last claim

The z-step is a communication (o, i): a root step that shares no closure with it stays enabled
in z (`first_comm`, `root_step`). A second input i' for o makes the budget {i, i'} and forces
x = y (`no_second_input`); so x and y fire (ox, i) and (oy, i), and the three frames share one
rest. In each branch the next step is a communication whose output is released by the branch
output (`branch`): a non-output released by ox would leave two units of budget in y, and a
static input releases closures on the same channels for every payload, so any other partner has
a twin in z that meets the twin of the next input there. Hence oy has a continuation, survives
the last step of x, and the final state of x is not `TokensOnly`. Budgets are counted where a
proof by hand follows one non-output prefix through two branches by its identity, so unique
prefix identities and origins are not used.

The module imports `Deadlock.SumFreeRunBound`, and with it `Deadlock.SumFreeNoGo`, for the two
tests, as the sibling `InputChoice` imports `Deadlock.Encoding`.

## Not claimed

* A characterization of either class, static or with name passing.
* That the two tests suffice: they are necessary, not sufficient, for the static fragment.
* Labelled or weak comparison.

## Credit

The termination argument is in print: Demangeon, thesis 2010, §2.2.3 p. 23 (τ-free, replicated
input removed); here with silent steps and identities. The counting law was not found in print
(scoped search); a different invariant: Hirschkoff and Pous, LMCS 4(2:4) 2008, Lemma 1.3. The run
bound was not found in print (scoped search); a weaker bound, on total prefixes, in Demangeon.
The separation by `S6` was not found in print; nearest, on translations: van Glabbeek, ESOP 2022.
-/

namespace Minerva.Process.Scoped.StaticSeparation

open MinervaOrder.Spine

/-! ## Realization and the two tests -/

/-- `σ` realizes `T` at `p`: an erased strong bisimulation relates them, and at related
terminal pairs `final` holds exactly when only pending outputs with no continuation remain. -/
def Realizes {S A : Type*} (T : LTS S A) (final : S → Prop) (p : S) (σ : State) : Prop :=
  ∃ R, Bisimulation (T.relabel fun _ => ()) (system.relabel fun _ => ()) R ∧
    (∀ p q, R p q → T.Terminal p → (final p ↔ Deadlock.Encoding.TokensOnly q)) ∧ R p σ

/-- The counting law at `p`: all final maximal runs from `p` have one length. -/
def CountingLawAt {S A : Type*} (T : LTS S A) (final : S → Prop) (p : S) : Prop :=
  ∀ ⦃p₁ p₂ : S⦄ ⦃w₁ w₂ : List A⦄, T.Path w₁ p p₁ → T.Path w₂ p p₂ → T.Terminal p₁ →
    T.Terminal p₂ → final p₁ → final p₂ → w₁.length = w₂.length

/-- The run bound at `p`: no run from `p` is longer than a final maximal run from `p`. -/
def RunBoundAt {S A : Type*} (T : LTS S A) (final : S → Prop) (p : S) : Prop :=
  ∀ ⦃p₁ p₂ : S⦄ ⦃w₁ w₂ : List A⦄, T.Path w₁ p p₁ → T.Terminal p₁ → final p₁ →
    T.Path w₂ p p₂ → w₂.length ≤ w₁.length

/-! ## The fixed-channel fragment -/

/-- Static: no subject is a received name; `r` marks the binders introduced by inputs. -/
def StaticB : {n : ℕ} → (Fin n → Bool) → Process n → Bool
  | _, _, .zero => true
  | _, r, .parallel p q => StaticB r p && StaticB r q
  | _, r, .restrict _ b => StaticB (Fin.cases false r) b
  | _, r, .silent _ b => StaticB r b
  | _, r, .output _ s _ b => !r s && StaticB r b
  | _, r, .input _ s b => !r s && StaticB (Fin.cases true r) b

/-! ## The source S6: r → x → f, r → y → g, r → z, only f final -/

/-- The six states of S6. -/
inductive S6
  | r | x | y | z | f | g
  deriving DecidableEq

/-- The five steps of S6. -/
inductive S6Step : S6 → Unit → S6 → Prop
  | rx : S6Step .r () .x
  | ry : S6Step .r () .y
  | rz : S6Step .r () .z
  | xf : S6Step .x () .f
  | yg : S6Step .y () .g

/-- S6 as a transition system. -/
def s6 : LTS S6 Unit := ⟨S6Step⟩

/-! ## The separating term
(ν c1 c2 d k)(c1⟨d⟩ | c1⟨c2⟩.k⟨k⟩ | c1⟨c2⟩ | c1(w).w⟨d⟩ | c2(v)), origins 0 to 3 for
c1, c2, d, k; under the four restrictions c1 is index 3, c2 is 2, d is 1, k is 0. -/

/-- The separating term in the syntax of `Scoped`; the input on c1 sends on the name it receives. -/
def sepProcess : Process 0 :=
  .restrict ⟨0⟩ <| .restrict ⟨1⟩ <| .restrict ⟨2⟩ <| .restrict ⟨3⟩ <|
    .parallel (.output ⟨0⟩ 3 1 .zero) <|
    .parallel (.output ⟨1⟩ 3 2 (.output ⟨2⟩ 0 0 .zero)) <|
    .parallel (.output ⟨3⟩ 3 2 .zero) <|
    .parallel (.input ⟨0⟩ 3 (.output ⟨4⟩ 0 2 .zero)) (.input ⟨1⟩ 2 .zero)

/-- The separating term as a source: prefix identities and origins are unique. -/
def sepSource : Source :=
  ⟨sepProcess, by decide, by decide⟩

open Minerva.Process.Deadlock.SumFreeNoGo

/-! ## Closures: kinds, subjects, what a step releases -/

private def isSil : Prefix → Bool
  | .silent _ => true
  | _ => false

private def isOut : Prefix → Bool
  | .output _ => true
  | _ => false

private def isIn : Prefix → Bool
  | .input _ => true
  | _ => false

private def subj : Closure → Option Origin
  | .silent .. => none
  | .output _ s _ _ env => some (env s)
  | .input _ s _ env => some (env s)

private def view (c : Closure) : Prefix × Option Origin := (c.head, subj c)

private def cont : Closure → State
  | .silent _ b env => expose b env
  | .output _ _ _ b env => expose b env
  | .input .. => ⟨0, 0⟩

private def sent : Closure → Origin
  | .output _ _ p _ env => env p
  | _ => ⟨0⟩

private def recv : Closure → Origin → State
  | .input _ _ b env, v => expose b (env.extend v)
  | _, _ => ⟨0, 0⟩

private def react (o i : Closure) : State := (cont o).merge (recv i (sent o))

private def Matches (o i : Closure) : Prop :=
  isOut o.head = true ∧ isIn i.head = true ∧ subj o = subj i

private def after (σ : State) (r : State) (F : Multiset Closure) : State :=
  ⟨r.active + F, r.allocated + σ.allocated⟩

/-- Step inversion: a step consumes a silent closure, or an output and an input on one
channel, and releases their continuations into the rest. -/
private theorem step_inv {σ σ' : State} {a : Action} (h : Step σ a σ') :
    (∃ c F, isSil c.head = true ∧ σ.active = c ::ₘ F ∧ σ' = after σ (cont c) F) ∨
    (∃ o i F, Matches o i ∧ σ.active = o ::ₘ i ::ₘ F ∧ σ' = after σ (react o i) F) := by
  cases h with
  | silent id body env frame =>
      exact Or.inl ⟨.silent id body env, frame.active, rfl,
        by simp [State.merge, State.pending, Multiset.singleton_add],
        by simp [after, State.merge, State.pending, cont]⟩
  | communicate output input subject payload receiver left right sender recipient frame
      compatible =>
      exact Or.inr ⟨.output output subject payload left sender, .input input receiver right
        recipient, frame.active, ⟨rfl, rfl, by simp [subj, compatible]⟩,
        by simp [State.merge, State.pending, Multiset.singleton_add],
        by simp [after, react, State.merge, State.pending, cont, recv,
          sent, add_assoc]⟩

/-- A matching pair in the active multiset fires, with the result in normal form. -/
private theorem comm_step {σ : State} {o i : Closure} {F : Multiset Closure}
    (hσ : σ.active = o ::ₘ i ::ₘ F) (hm : Matches o i) :
    ∃ a, Step σ a (after σ (react o i) F) := by
  obtain ⟨ho, hi, hs⟩ := hm
  cases o with
  | silent => simp [Closure.head, isOut] at ho
  | input => simp [Closure.head, isOut] at ho
  | output output subject payload left sender =>
    cases i with
    | silent => simp [Closure.head, isIn] at hi
    | output => simp [Closure.head, isIn] at hi
    | input input receiver right recipient =>
      refine ⟨.communicate output input, ?_⟩
      have compatible : sender subject = recipient receiver := by
        simpa [subj] using hs
      convert Step.communicate output input subject payload receiver left right sender
        recipient ⟨F, σ.allocated⟩ compatible using 1
      · cases σ
        simp_all [State.merge, State.pending, Multiset.singleton_add]
      · simp [after, react, State.merge, cont, recv, sent]

private theorem enabled_true {σ : State} (h : (∃ c ∈ σ.active, isSil c.head = true) ∨
    ∃ o ∈ σ.active, ∃ i ∈ σ.active, Matches o i) : ¬ system.Terminal σ := by
  intro ht
  rcases h with ⟨c, hc, hs⟩ | ⟨o, ho, i, hi, hm⟩
  · cases c with
    | silent id b env =>
      obtain ⟨F, hF⟩ := Multiset.exists_cons_of_mem hc
      have : Step σ (.silent id) ((expose b env).merge ⟨F, σ.allocated⟩) := by
        convert Step.silent id b env ⟨F, σ.allocated⟩ using 1
        cases σ
        simp_all [State.merge, State.pending, Multiset.singleton_add]
      exact ht _ _ this
    | output => simp [Closure.head, isSil] at hs
    | input => simp [Closure.head, isSil] at hs
  · obtain ⟨F, hF⟩ := Multiset.exists_cons_of_mem ho
    have hne : i ≠ o := by
      rintro rfl
      have h1 := hm.1
      have h2 := hm.2.1
      revert h1 h2
      cases i <;> simp [Closure.head, isOut, isIn]
    have hiF : i ∈ F := by
      rw [hF] at hi
      exact (Multiset.mem_cons.mp hi).resolve_left hne
    obtain ⟨G, hG⟩ := Multiset.exists_cons_of_mem hiF
    obtain ⟨a, hstep⟩ := comm_step (F := G) (by rw [hF, hG]) hm
    exact ht _ _ hstep

/-- Silent or matching closures in the active multiset forbid terminality. -/
private theorem not_terminal_silent {σ : State} {c : Closure} (hc : c ∈ σ.active)
    (hs : isSil c.head = true) : ¬ system.Terminal σ :=
  enabled_true (Or.inl ⟨c, hc, hs⟩)

private theorem not_terminal_match {σ : State} {o i : Closure} (ho : o ∈ σ.active)
    (hi : i ∈ σ.active) (hm : Matches o i) : ¬ system.Terminal σ :=
  enabled_true (Or.inr ⟨o, ho, i, hi, hm⟩)

/-! ## The two tests, and S6 passes them -/

/-- A realization at `p` forces both tests at `p`. -/
theorem realizes_tests {S A : Type*} {T : LTS S A} {final : S → Prop} {p : S}
    {σ : State} (h : Realizes T final p σ) : CountingLawAt T final p ∧ RunBoundAt T final p := by
  obtain ⟨R, hb, agree, hr⟩ := h
  exact ⟨fun _ _ _ _ h₁ h₂ t₁ t₂ f₁ f₂ =>
      final_runs_equal tokensOnly_noResidue hb agree hr h₁ h₂ t₁ t₂ f₁ f₂,
    fun _ _ _ _ h₁ t₁ f₁ h₂ => realized_run_bound tokensOnly_noResidue hb agree hr h₁ t₁ f₁ h₂⟩

/-- Every path of S6, as start, length and end. -/
private def s6Paths : List (S6 × ℕ × S6) :=
  [(.r, 0, .r), (.x, 0, .x), (.y, 0, .y), (.z, 0, .z), (.f, 0, .f), (.g, 0, .g),
   (.r, 1, .x), (.r, 1, .y), (.r, 1, .z), (.x, 1, .f), (.y, 1, .g), (.r, 2, .f), (.r, 2, .g)]

private theorem s6_path {w : List Unit} {p q : S6} (h : s6.Path w p q) :
    (p, w.length, q) ∈ s6Paths := by
  induction h with
  | nil p => cases p <;> decide
  | @cons a p q t w hs _ ih =>
      change S6Step p a q at hs
      cases hs <;> cases t <;> simp only [s6Paths, List.mem_cons, Prod.mk.injEq, List.length_cons,
        List.not_mem_nil, reduceCtorEq, false_and, and_false, or_false, false_or,
        true_and, and_true] at ih ⊢ <;> omega

/-- S6 passes the counting law and the run bound at every state. -/
theorem s6_tests (p : S6) :
    CountingLawAt s6 (· = S6.f) p ∧ RunBoundAt s6 (· = S6.f) p := by
  refine ⟨fun p₁ p₂ w₁ w₂ h₁ h₂ _ _ f₁ f₂ => ?_, fun p₁ p₂ w₁ w₂ h₁ _ f₁ h₂ => ?_⟩
  · subst f₁ f₂
    have e₁ := s6_path h₁
    have e₂ := s6_path h₂
    cases p <;> simp only [s6Paths, List.mem_cons, Prod.mk.injEq, List.not_mem_nil,
      reduceCtorEq, false_and, and_false, or_false, false_or, true_and, and_true] at e₁ e₂ <;>
      omega
  · subst f₁
    have e₁ := s6_path h₁
    have e₂ := s6_path h₂
    cases p <;> cases p₂ <;> simp only [s6Paths, List.mem_cons, Prod.mk.injEq,
      List.not_mem_nil, reduceCtorEq, false_and, and_false, or_false, false_or, true_and,
      and_true] at e₁ e₂ <;> omega

/-! ## The separating term realizes S6 -/

/-- The separating term is not static: `w⟨d⟩` sends on the received name. -/
theorem sep_not_static : StaticB Fin.elim0 sepSource.process = false := by
  decide

/-- The environment under the four restrictions: index 3 is c1, 2 is c2, 1 is d, 0 is k. -/
private def env4 : Environment 4 :=
  Environment.extend (Environment.extend (Environment.extend
    (Environment.extend (Fin.elim0 : Environment 0) ⟨0⟩) ⟨1⟩) ⟨2⟩) ⟨3⟩

private def cA : Closure := .output ⟨0⟩ 3 1 .zero env4
private def cB : Closure := .output ⟨1⟩ 3 2 (.output ⟨2⟩ 0 0 .zero) env4
private def cC : Closure := .output ⟨3⟩ 3 2 .zero env4
private def cI : Closure := .input ⟨0⟩ 3 (.output ⟨4⟩ 0 2 .zero) env4
private def cJ : Closure := .input ⟨1⟩ 2 .zero env4
private def cK : Closure := .output ⟨2⟩ 0 0 .zero env4
private def cW (v : Origin) : Closure := .output ⟨4⟩ 0 2 .zero (env4.extend v)

private abbrev stR : State := sepSource.initial
private def stZ : State := after stR (react cA cI) (cB ::ₘ cC ::ₘ cJ ::ₘ 0)
private def stX : State := after stR (react cB cI) (cA ::ₘ cC ::ₘ cJ ::ₘ 0)
private def stY : State := after stR (react cC cI) (cA ::ₘ cB ::ₘ cJ ::ₘ 0)
private def stF : State := after stX (react (cW ⟨1⟩) cJ) (cK ::ₘ cA ::ₘ cC ::ₘ 0)
private def stG : State := after stY (react (cW ⟨1⟩) cJ) (cA ::ₘ cB ::ₘ 0)

private def st : S6 → State
  | .r => stR | .x => stX | .y => stY | .z => stZ | .f => stF | .g => stG

private theorem r_active : stR.active = cA ::ₘ cB ::ₘ cC ::ₘ cI ::ₘ cJ ::ₘ 0 := rfl
private theorem x_active : stX.active = cK ::ₘ cW ⟨1⟩ ::ₘ cA ::ₘ cC ::ₘ cJ ::ₘ 0 := rfl
private theorem y_active : stY.active = cW ⟨1⟩ ::ₘ cA ::ₘ cB ::ₘ cJ ::ₘ 0 := rfl
private theorem z_active : stZ.active = cW ⟨2⟩ ::ₘ cB ::ₘ cC ::ₘ cJ ::ₘ 0 := rfl
private theorem f_active : stF.active = cK ::ₘ cA ::ₘ cC ::ₘ 0 := rfl
private theorem g_active : stG.active = cA ::ₘ cB ::ₘ 0 := rfl

private theorem r_AI : stR.active = cA ::ₘ cI ::ₘ (cB ::ₘ cC ::ₘ cJ ::ₘ 0) := by
  rw [r_active, Multiset.cons_swap cC cI, Multiset.cons_swap cB cI]
private theorem r_BI : stR.active = cB ::ₘ cI ::ₘ (cA ::ₘ cC ::ₘ cJ ::ₘ 0) := by
  rw [r_active, Multiset.cons_swap cC cI, Multiset.cons_swap cB cI, Multiset.cons_swap cA cI,
    Multiset.cons_swap cA cB, Multiset.cons_swap cI cB]
private theorem r_CI : stR.active = cC ::ₘ cI ::ₘ (cA ::ₘ cB ::ₘ cJ ::ₘ 0) := by
  rw [r_active, Multiset.cons_swap cC cI, Multiset.cons_swap cB cI, Multiset.cons_swap cA cI,
    Multiset.cons_swap cB cC, Multiset.cons_swap cA cC, Multiset.cons_swap cI cC]
private theorem x_WJ : stX.active = cW ⟨1⟩ ::ₘ cJ ::ₘ (cK ::ₘ cA ::ₘ cC ::ₘ 0) := by
  rw [x_active, Multiset.cons_swap cC cJ, Multiset.cons_swap cA cJ, Multiset.cons_swap cK,
    Multiset.cons_swap cK cJ]
private theorem y_WJ : stY.active = cW ⟨1⟩ ::ₘ cJ ::ₘ (cA ::ₘ cB ::ₘ 0) := by
  rw [y_active, Multiset.cons_swap cB cJ, Multiset.cons_swap cA cJ]

/-- A state is terminal when no listed closure is silent and no listed pair matches. -/
private theorem terminal_of {σ : State} {l : List Closure} (hl : σ.active = ↑l)
    (hs : l.all (fun c => !isSil c.head) = true)
    (hm : l.all (fun o => l.all fun i =>
      !(isOut o.head && isIn i.head && decide (subj o = subj i))) = true) :
    system.Terminal σ := by
  intro a τ h
  rcases step_inv h with ⟨c, F, hc, hσ, -⟩ | ⟨o, i, F, ⟨h₁, h₂, h₃⟩, hσ, -⟩
  · have : c ∈ l := by
      rw [← Multiset.mem_coe, ← hl, hσ]
      exact Multiset.mem_cons_self _ _
    have := List.all_eq_true.mp hs c this
    simp [hc] at this
  · have ho : o ∈ l := by
      rw [← Multiset.mem_coe, ← hl, hσ]
      exact Multiset.mem_cons_self _ _
    have hi : i ∈ l := by
      rw [← Multiset.mem_coe, ← hl, hσ]
      exact Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)
    have := List.all_eq_true.mp (List.all_eq_true.mp hm o ho) i hi
    simp [h₁, h₂, h₃] at this

private theorem z_terminal : system.Terminal stZ := terminal_of z_active (by decide) (by decide)
private theorem f_terminal : system.Terminal stF := terminal_of f_active (by decide) (by decide)
private theorem g_terminal : system.Terminal stG := terminal_of g_active (by decide) (by decide)

private theorem mem_of_eq {σ : State} {o i : Closure} {F : Multiset Closure}
    (hσ : σ.active = o ::ₘ i ::ₘ F) : o ∈ σ.active ∧ i ∈ σ.active := by
  rw [hσ]
  exact ⟨Multiset.mem_cons_self _ _, Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)⟩

private theorem frame_eq {σ : State} {o i : Closure} {F F' : Multiset Closure}
    (h : σ.active = o ::ₘ i ::ₘ F) (h' : σ.active = o ::ₘ i ::ₘ F') : F = F' :=
  (Multiset.cons_inj_right _).mp ((Multiset.cons_inj_right _).mp (h.symm.trans h'))

private theorem r_steps {a : Action} {τ : State} (h : Step stR a τ) :
    τ = stX ∨ τ = stY ∨ τ = stZ := by
  rcases step_inv h with ⟨c, F, hc, hσ, -⟩ | ⟨o, i, F, hm, hσ, rfl⟩
  · have hm : c ∈ stR.active := hσ ▸ Multiset.mem_cons_self _ _
    simp only [r_active, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl <;> exact absurd hc (by decide)
  · obtain ⟨h₁, h₂, h₃⟩ := hm
    obtain ⟨ho, hi⟩ := mem_of_eq hσ
    simp only [r_active, Multiset.mem_cons, Multiset.notMem_zero, or_false] at ho hi
    rcases ho with rfl | rfl | rfl | rfl | rfl <;> rcases hi with rfl | rfl | rfl | rfl | rfl <;>
      first
      | exact absurd h₁ (by decide)
      | exact absurd h₂ (by decide)
      | exact absurd h₃ (by decide)
      | skip
    · exact Or.inr (Or.inr (by rw [frame_eq hσ r_AI]; rfl))
    · exact Or.inl (by rw [frame_eq hσ r_BI]; rfl)
    · exact Or.inr (Or.inl (by rw [frame_eq hσ r_CI]; rfl))

private theorem x_steps {a : Action} {τ : State} (h : Step stX a τ) : τ = stF := by
  rcases step_inv h with ⟨c, F, hc, hσ, -⟩ | ⟨o, i, F, hm, hσ, rfl⟩
  · have hm : c ∈ stX.active := hσ ▸ Multiset.mem_cons_self _ _
    simp only [x_active, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl <;> exact absurd hc (by decide)
  · obtain ⟨h₁, h₂, h₃⟩ := hm
    obtain ⟨ho, hi⟩ := mem_of_eq hσ
    simp only [x_active, Multiset.mem_cons, Multiset.notMem_zero, or_false] at ho hi
    rcases ho with rfl | rfl | rfl | rfl | rfl <;> rcases hi with rfl | rfl | rfl | rfl | rfl <;>
      first
      | exact absurd h₁ (by decide)
      | exact absurd h₂ (by decide)
      | exact absurd h₃ (by decide)
      | skip
    rw [frame_eq hσ x_WJ]
    rfl

private theorem y_steps {a : Action} {τ : State} (h : Step stY a τ) : τ = stG := by
  rcases step_inv h with ⟨c, F, hc, hσ, -⟩ | ⟨o, i, F, hm, hσ, rfl⟩
  · have hm : c ∈ stY.active := hσ ▸ Multiset.mem_cons_self _ _
    simp only [y_active, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl <;> exact absurd hc (by decide)
  · obtain ⟨h₁, h₂, h₃⟩ := hm
    obtain ⟨ho, hi⟩ := mem_of_eq hσ
    simp only [y_active, Multiset.mem_cons, Multiset.notMem_zero, or_false] at ho hi
    rcases ho with rfl | rfl | rfl | rfl <;> rcases hi with rfl | rfl | rfl | rfl <;>
      first
      | exact absurd h₁ (by decide)
      | exact absurd h₂ (by decide)
      | exact absurd h₃ (by decide)
      | skip
    rw [frame_eq hσ y_WJ]
    rfl

private theorem matches_of {o i : Closure} (h₁ : isOut o.head = true) (h₂ : isIn i.head = true)
    (h₃ : subj o = subj i) : Matches o i := ⟨h₁, h₂, h₃⟩

private theorem s6_terminal_iff (p : S6) : s6.Terminal p ↔ p = .z ∨ p = .f ∨ p = .g := by
  constructor
  · intro h
    cases p
    · exact absurd S6Step.rx (h () _)
    · exact absurd S6Step.xf (h () _)
    · exact absurd S6Step.yg (h () _)
    all_goals simp
  · rintro (rfl | rfl | rfl) <;> intro a q h <;> cases h

private theorem tokens_f : Deadlock.Encoding.TokensOnly stF := by
  intro c hc
  simp only [f_active, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hc
  rcases hc with rfl | rfl | rfl <;> exact ⟨_, _, _, _, _, rfl⟩

private theorem not_tokens_z : ¬ Deadlock.Encoding.TokensOnly stZ := by
  intro h
  obtain ⟨_, _, _, _, _, he⟩ := h cJ (by simp [z_active])
  cases he

private theorem not_tokens_g : ¬ Deadlock.Encoding.TokensOnly stG := by
  intro h
  obtain ⟨_, _, _, _, _, he⟩ := h cB (by simp [g_active])
  cases he

/-- With name passing S6 is realized: the separating term realizes it at r. -/
theorem sep_realizes : Realizes s6 (· = S6.f) S6.r sepSource.initial := by
  refine ⟨fun p σ => σ = st p, ⟨?_, ?_⟩, ?_, rfl⟩
  · rintro p σ rfl _ p' ⟨_, hs, -⟩
    change S6Step p _ p' at hs
    cases hs
    · obtain ⟨a, h⟩ := comm_step r_BI (matches_of rfl rfl rfl)
      exact ⟨stX, ⟨a, h, rfl⟩, rfl⟩
    · obtain ⟨a, h⟩ := comm_step r_CI (matches_of rfl rfl rfl)
      exact ⟨stY, ⟨a, h, rfl⟩, rfl⟩
    · obtain ⟨a, h⟩ := comm_step r_AI (matches_of rfl rfl rfl)
      exact ⟨stZ, ⟨a, h, rfl⟩, rfl⟩
    · obtain ⟨a, h⟩ := comm_step x_WJ (matches_of rfl rfl rfl)
      exact ⟨stF, ⟨a, h, rfl⟩, rfl⟩
    · obtain ⟨a, h⟩ := comm_step y_WJ (matches_of rfl rfl rfl)
      exact ⟨stG, ⟨a, h, rfl⟩, rfl⟩
  · rintro σ p rfl _ τ ⟨a, h, -⟩
    cases p
    · rcases r_steps h with rfl | rfl | rfl
      · exact ⟨.x, ⟨(), S6Step.rx, rfl⟩, rfl⟩
      · exact ⟨.y, ⟨(), S6Step.ry, rfl⟩, rfl⟩
      · exact ⟨.z, ⟨(), S6Step.rz, rfl⟩, rfl⟩
    · exact ⟨.f, ⟨(), S6Step.xf, rfl⟩, x_steps h⟩
    · exact ⟨.g, ⟨(), S6Step.yg, rfl⟩, y_steps h⟩
    · exact absurd h (z_terminal _ _)
    · exact absurd h (f_terminal _ _)
    · exact absurd h (g_terminal _ _)
  · rintro p σ rfl ht
    rcases (s6_terminal_iff p).mp ht with rfl | rfl | rfl
    · exact ⟨fun h => (by cases h), fun h => absurd h not_tokens_z⟩
    · exact ⟨fun _ => tokens_f, fun _ => rfl⟩
    · exact ⟨fun h => (by cases h), fun h => absurd h not_tokens_g⟩

/-! ## No static source realizes S6

Budgets are counted where a proof by hand follows one non-output prefix through two branches by
its identity, so unique prefix identities are not used. -/

/-! ### Kinds -/

private theorem out_false_of_in {p : Prefix} (h : isIn p = true) : isOut p = false := by
  cases p <;> simp_all [isIn, isOut]

private theorem out_false_of_sil {p : Prefix} (h : isSil p = true) : isOut p = false := by
  cases p <;> simp_all [isSil, isOut]

private theorem in_false_of_out {p : Prefix} (h : isOut p = true) : isIn p = false := by
  cases p <;> simp_all [isOut, isIn]

private theorem in_false_of_sil {p : Prefix} (h : isSil p = true) : isIn p = false := by
  cases p <;> simp_all [isSil, isIn]

private theorem ne_of_out {a b : Closure} (ha : isOut a.head = true) (hb : isOut b.head = false) :
    a ≠ b := by
  rintro rfl
  simp [ha] at hb

private theorem ne_of_in {a b : Closure} (ha : isIn a.head = true) (hb : isIn b.head = false) :
    a ≠ b := by
  rintro rfl
  simp [ha] at hb

private theorem mem_rest {x o i : Closure} {F : Multiset Closure} (h : x ∈ o ::ₘ i ::ₘ F)
    (ho : x ≠ o) (hi : x ≠ i) : x ∈ F :=
  ((Multiset.mem_cons.mp h).resolve_left ho |> Multiset.mem_cons.mp).resolve_left hi

private theorem after_active (σ r : State) (F : Multiset Closure) :
    (after σ r F).active = r.active + F := rfl

private theorem react_active (o i : Closure) :
    (react o i).active = (cont o).active + (recv i (sent o)).active := rfl

/-! ### Budgets per closure -/

private def cb (c : Closure) : ℕ := (c.prefixes.filter fun p => NonOutput p = true).card

private def bm (m : Multiset Closure) : ℕ :=
  ((m.bind Closure.prefixes).filter fun p => NonOutput p = true).card

private theorem bm_cons (c : Closure) (s : Multiset Closure) : bm (c ::ₘ s) = cb c + bm s := by
  simp [bm, cb, Multiset.cons_bind, Multiset.filter_add]

private theorem cb_le_bm {c : Closure} {m : Multiset Closure} (h : c ∈ m) : cb c ≤ bm m := by
  obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem h
  rw [bm_cons]
  omega

private theorem cb_two {a b : Closure} {m : Multiset Closure} (ha : a ∈ m) (hb : b ∈ m)
    (hne : a ≠ b) : cb a + cb b ≤ bm m := by
  obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem ha
  have hbt : b ∈ t := (Multiset.mem_cons.mp hb).resolve_left (Ne.symm hne)
  rw [bm_cons]
  have := cb_le_bm hbt
  omega

private theorem nonOutput_iff (p : Prefix) : NonOutput p = true ↔ isOut p = false := by
  cases p <;> simp [NonOutput, isOut]

private theorem head_mem (c : Closure) : c.head ∈ c.prefixes := by
  cases c <;> simp [Closure.head, Closure.prefixes]

private theorem cb_pos {c : Closure} (h : isOut c.head = false) : 1 ≤ cb c := by
  have : c.head ∈ c.prefixes.filter fun p => NonOutput p = true :=
    Multiset.mem_filter.mpr ⟨head_mem c, (nonOutput_iff _).mpr h⟩
  exact Multiset.card_pos_iff_exists_mem.mpr ⟨_, this⟩

/-- A non-output closure released by an output's continuation is budget of the output. -/
private theorem cb_of_cont {c n : Closure} (hn : n ∈ (cont c).active)
    (hno : isOut n.head = false) : 1 ≤ cb c := by
  cases c with
  | input => simp [cont] at hn
  | silent id b env =>
      have hp : n.head ∈ (expose b env).prefixes := Multiset.mem_bind.mpr ⟨n, hn, head_mem n⟩
      rw [expose_prefixes] at hp
      exact Multiset.card_pos_iff_exists_mem.mpr ⟨n.head, Multiset.mem_filter.mpr
        ⟨by simp [Closure.prefixes, hp], (nonOutput_iff _).mpr hno⟩⟩
  | output id s p b env =>
      have hp : n.head ∈ (expose b env).prefixes := Multiset.mem_bind.mpr ⟨n, hn, head_mem n⟩
      rw [expose_prefixes] at hp
      exact Multiset.card_pos_iff_exists_mem.mpr ⟨n.head, Multiset.mem_filter.mpr
        ⟨by simp [Closure.prefixes, hp], (nonOutput_iff _).mpr hno⟩⟩

private theorem budget_step {σ σ' : State} {a : Action} (h : Step σ a σ') :
    budget σ' + 1 = budget σ := by
  have := budget_path (LTS.Path.cons (T := system) h (LTS.Path.nil σ'))
  simp at this
  omega

/-- Every step consumes a non-output closure of its start. -/
private theorem step_nonOutput {σ σ' : State} {a : Action} (h : Step σ a σ') :
    ∃ n ∈ σ.active, isOut n.head = false := by
  rcases step_inv h with ⟨c, F, hc, hσ, -⟩ | ⟨o, i, F, hm, hσ, -⟩
  · exact ⟨c, hσ ▸ Multiset.mem_cons_self _ _, out_false_of_sil hc⟩
  · exact ⟨i, (mem_of_eq hσ).2, out_false_of_in hm.2.1⟩

/-! ### Static inputs release the same subjects for every payload -/

private def StaticInput : Closure → Prop
  | .input _ _ b _ => ∃ ρ, StaticB (Fin.cases true ρ) b = true
  | _ => True

private theorem expose_staticInput {n : ℕ} (P : Process n) (r : Fin n → Bool)
    (hP : StaticB r P = true) (e : Environment n) : ∀ c ∈ (expose P e).active, StaticInput c := by
  induction P with
  | zero => simp [expose]
  | parallel p q ihp ihq =>
      simp only [StaticB, Bool.and_eq_true] at hP
      intro c hc
      simp only [expose, State.merge, Multiset.mem_add] at hc
      exact hc.elim (ihp r hP.1 e c) (ihq r hP.2 e c)
  | restrict o b ih => exact ih _ hP _
  | silent => simp [expose, State.pending, StaticInput]
  | output => simp [expose, State.pending, StaticInput]
  | input id s b =>
      simp only [StaticB, Bool.and_eq_true] at hP
      simp only [expose, State.pending, Multiset.mem_singleton, forall_eq, StaticInput]
      exact ⟨r, hP.2⟩

private theorem expose_view {n : ℕ} (P : Process n) (r : Fin n → Bool) (hP : StaticB r P = true)
    (e₁ e₂ : Environment n) (he : ∀ k, r k = false → e₁ k = e₂ k) :
    (expose P e₁).active.map view = (expose P e₂).active.map view := by
  induction P with
  | zero => rfl
  | parallel p q ihp ihq =>
      simp only [StaticB, Bool.and_eq_true] at hP
      simp only [expose, State.merge, Multiset.map_add, ihp r hP.1 e₁ e₂ he, ihq r hP.2 e₁ e₂ he]
  | restrict o b ih =>
      refine ih _ hP _ _ fun k hk => ?_
      refine Fin.cases ?_ (fun j hj => ?_) k hk
      · intro _; rfl
      · simp only [Fin.cases_succ] at hj
        simpa [Environment.extend] using he j hj
  | silent => rfl
  | output id s p b =>
      simp only [StaticB, Bool.and_eq_true, Bool.not_eq_true'] at hP
      simp [expose, State.pending, view, subj, Closure.head, he s hP.1]
  | input id s b =>
      simp only [StaticB, Bool.and_eq_true, Bool.not_eq_true'] at hP
      simp [expose, State.pending, view, subj, Closure.head, he s hP.1]

private theorem recv_view {i : Closure} (hi : StaticInput i) (v₁ v₂ : Origin) :
    (recv i v₁).active.map view = (recv i v₂).active.map view := by
  cases i with
  | silent => rfl
  | output => rfl
  | input id s b env =>
      obtain ⟨ρ, hρ⟩ := hi
      refine expose_view b _ hρ _ _ fun k hk => ?_
      refine Fin.cases ?_ (fun j _ => ?_) k hk
      · intro h; simp at h
      · rfl

private theorem exists_view {s t : Multiset Closure} (h : s.map view = t.map view) {c : Closure}
    (hc : c ∈ s) : ∃ c' ∈ t, view c' = view c := by
  have : view c ∈ t.map view := h ▸ Multiset.mem_map_of_mem view hc
  exact Multiset.mem_map.mp this

/-! ### Every root step uses the input of the z-step -/

/-- The z-step is a communication `(o, i)`. -/
private theorem first_comm {σ0 σx σz : State} {ax az : Action} (tx : Step σ0 ax σx)
    (tz : Step σ0 az σz) (hz : system.Terminal σz) (hxz : σx ≠ σz) :
    ∃ o i F, Matches o i ∧ σ0.active = o ::ₘ i ::ₘ F ∧ σz = after σ0 (react o i) F := by
  rcases step_inv tz with ⟨c, F, hc, hσ, rfl⟩ | h
  · exfalso
    have inF : ∀ x ∈ σ0.active, x ≠ c → x ∈ (after σ0 (cont c) F).active := fun x hx hne => by
      rw [after_active]
      rw [hσ] at hx
      exact Multiset.mem_add.mpr (Or.inr ((Multiset.mem_cons.mp hx).resolve_left hne))
    rcases step_inv tx with ⟨c', F', hc', hσ', rfl⟩ | ⟨o', i', F', hm', hσ', rfl⟩
    · by_cases e : c' = c
      · subst e
        exact hxz (by rw [(Multiset.cons_inj_right _).mp (hσ'.symm.trans hσ)])
      · exact not_terminal_silent (inF c' (hσ' ▸ Multiset.mem_cons_self _ _) e) hc' hz
    · obtain ⟨ho, hi⟩ := mem_of_eq hσ'
      exact not_terminal_match
        (inF o' ho (ne_of_out hm'.1 (out_false_of_sil hc)))
        (inF i' hi (ne_of_in hm'.2.1 (in_false_of_sil hc))) hm' hz
  · exact h

/-- Every other root step shares exactly one of the two closures of the z-step. -/
private theorem root_step {σ0 τ : State} {a : Action} {o i : Closure} {Fz : Multiset Closure}
    (hm : Matches o i) (h0 : σ0.active = o ::ₘ i ::ₘ Fz)
    (hz : system.Terminal (after σ0 (react o i) Fz)) (t : Step σ0 a τ)
    (hτ : τ ≠ after σ0 (react o i) Fz) :
    ∃ o' i' F, Matches o' i' ∧ σ0.active = o' ::ₘ i' ::ₘ F ∧ τ = after σ0 (react o' i') F ∧
      ((o' = o ∧ i' ≠ i) ∨ (o' ≠ o ∧ i' = i)) := by
  have inz : ∀ x ∈ σ0.active, x ≠ o → x ≠ i → x ∈ (after σ0 (react o i) Fz).active :=
    fun x hx ho hi => by
      rw [after_active]
      exact Multiset.mem_add.mpr (Or.inr (mem_rest (h0 ▸ hx) ho hi))
  rcases step_inv t with ⟨c, F, hc, hσ, rfl⟩ | ⟨o', i', F, hm', hσ, rfl⟩
  · exact absurd hz (not_terminal_silent (inz c (hσ ▸ Multiset.mem_cons_self _ _)
      (ne_of_out hm.1 (out_false_of_sil hc)).symm
      (ne_of_in hm.2.1 (in_false_of_sil hc)).symm) hc)
  · refine ⟨o', i', F, hm', hσ, rfl, ?_⟩
    obtain ⟨ho', hi'⟩ := mem_of_eq hσ
    by_cases eo : o' = o <;> by_cases ei : i' = i
    · subst eo ei
      exact absurd (by rw [frame_eq hσ h0]) hτ
    · exact Or.inl ⟨eo, ei⟩
    · exact Or.inr ⟨eo, ei⟩
    · exact absurd hz (not_terminal_match
        (inz o' ho' eo (ne_of_out hm'.1 (out_false_of_in hm.2.1)))
        (inz i' hi' (ne_of_in hm'.2.1 (in_false_of_out hm.1)) ei) hm')

/-- No root step pairs the z-output with a second input `i'`. Otherwise the budget
is `{i, i'}`, every root step other than the z-step is `(o, i')`, and x and y coincide. -/
private theorem no_second_input {σ0 σx σy : State} {ay : Action} {o i i' : Closure}
    {Fz F : Multiset Closure} (hm : Matches o i) (h0 : σ0.active = o ::ₘ i ::ₘ Fz)
    (hz : system.Terminal (after σ0 (react o i) Fz)) (hb : budget σ0 = 2)
    (hm' : Matches o i') (hi' : i' ≠ i) (h0' : σ0.active = o ::ₘ i' ::ₘ F)
    (hx : σx = after σ0 (react o i') F) (ty : Step σ0 ay σy)
    (hyz : σy ≠ after σ0 (react o i) Fz) (hxy : σx ≠ σy) : False := by
  have hiFz : i' ∈ Fz :=
    mem_rest (h0 ▸ (mem_of_eq h0').2) (ne_of_in hm'.2.1 (in_false_of_out hm.1)) hi'
  obtain ⟨H, rfl⟩ := Multiset.exists_cons_of_mem hiFz
  have hH : bm H = 0 := by
    have e : budget σ0 = cb o + (cb i + (cb i' + bm H)) := by
      show bm σ0.active = _
      rw [h0, bm_cons, bm_cons, bm_cons]
    have := cb_pos (out_false_of_in hm.2.1)
    have := cb_pos (out_false_of_in hm'.2.1)
    omega
  have zmem : ∀ x ∈ i' ::ₘ H, x ∈ (after σ0 (react o i) (i' ::ₘ H)).active := fun x hx => by
    rw [after_active]
    exact Multiset.mem_add.mpr (Or.inr hx)
  obtain ⟨oy, iy, Fy, hmy, hy0, rfl, hcase⟩ := root_step hm h0 hz ty hyz
  rcases hcase with ⟨rfl, hiy⟩ | ⟨hoy, rfl⟩
  · have : iy ∈ i' ::ₘ H := mem_rest (h0 ▸ (mem_of_eq hy0).2)
      (ne_of_in hmy.2.1 (in_false_of_out hm.1)) hiy
    rcases Multiset.mem_cons.mp this with rfl | hH'
    · exact hxy (by rw [hx, frame_eq h0' hy0])
    · have := cb_le_bm hH'
      have := cb_pos (out_false_of_in hmy.2.1)
      omega
  · have hoyz : oy ∈ i' ::ₘ H := mem_rest (h0 ▸ (mem_of_eq hy0).1) hoy
      (ne_of_out hmy.1 (out_false_of_in hm.2.1))
    exact not_terminal_match (zmem oy hoyz) (zmem i' (Multiset.mem_cons_self _ _))
      ⟨hmy.1, hm'.2.1, hmy.2.2.trans (hm.2.2.symm.trans hm'.2.2)⟩ hz

/-! ### The step after a branch fires a child of the branch output -/

/-- In the branch of output `ob` (the other branch output `oo`), the next step is a
communication whose output is released by `ob`. -/
private theorem branch {σz σb σo τ : State} {a : Action} {o i ob oo : Closure}
    {G : Multiset Closure} (hz : system.Terminal σz)
    (zact : σz.active = (react o i).active + (ob ::ₘ oo ::ₘ G))
    (bact : σb.active = (react ob i).active + (o ::ₘ oo ::ₘ G))
    (hi : StaticInput i) (hmo : Matches o i) (hmb : Matches ob i) (hoo : isOut oo.head = true)
    (obud : budget σo = 1) (omem : ob ∈ σo.active)
    (ostep : ∃ a τ, Step σo a τ) (bstep : Step σb a τ) :
    ∃ o' n F, σb.active = o' ::ₘ n ::ₘ F ∧ o' ∈ (cont ob).active ∧ isIn n.head = true ∧
      τ = after σb (react o' n) F := by
  have zmem : ∀ x ∈ ob ::ₘ oo ::ₘ G, x ∈ σz.active := fun x hx => by
    rw [zact]
    exact Multiset.mem_add.mpr (Or.inr hx)
  have rmem : ∀ x ∈ (recv i (sent o)).active, x ∈ σz.active := fun x hx => by
    rw [zact, react_active]
    exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inr hx)))
  -- A non-output released by `ob` would put two units of budget in the other branch.
  have notK : ∀ n ∈ (cont ob).active, isOut n.head = false → False := fun n hn hno => by
    have h1 := cb_of_cont hn hno
    obtain ⟨a', τ', t'⟩ := ostep
    obtain ⟨m, hm, hmo'⟩ := step_nonOutput t'
    have := cb_two omem hm (ne_of_out hmb.1 hmo')
    have := cb_pos hmo'
    change bm σo.active = 1 at obud
    omega
  -- Outside the closures released by `ob`, every closure of the branch has a twin in z.
  have twin : ∀ c ∈ σb.active, c ∉ (cont ob).active → c ≠ o → c ≠ oo →
      ∃ c' ∈ σz.active, view c' = view c := fun c hc hK ho hoo' => by
    rw [bact, react_active] at hc
    rcases Multiset.mem_add.mp hc with hc | hc
    · rcases Multiset.mem_add.mp hc with hc | hc
      · exact absurd hc hK
      · obtain ⟨c', hc', hv⟩ := exists_view (recv_view hi (sent ob) (sent o)) hc
        exact ⟨c', rmem c' hc', hv⟩
    · exact ⟨c, zmem c (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (mem_rest hc ho hoo'))),
      rfl⟩
  have head_eq : ∀ {c c' : Closure}, view c' = view c → c'.head = c.head :=
    fun h => congrArg Prod.fst h
  have subj_eq : ∀ {c c' : Closure}, view c' = view c → subj c' = subj c :=
    fun h => congrArg Prod.snd h
  rcases step_inv bstep with ⟨n, F, hn, hσ, -⟩ | ⟨o', n, F, hm', hσ, rfl⟩
  · have hnm : n ∈ σb.active := hσ ▸ Multiset.mem_cons_self _ _
    have hno := out_false_of_sil hn
    obtain ⟨n', hn', hv⟩ := twin n hnm (fun h => notK n h hno)
      (ne_of_out hmo.1 hno).symm (ne_of_out hoo hno).symm
    exact absurd hz (not_terminal_silent hn' (by rw [head_eq hv]; exact hn))
  · refine ⟨o', n, F, hσ, ?_, hm'.2.1, rfl⟩
    obtain ⟨ho'm, hnm⟩ := mem_of_eq hσ
    have hno := out_false_of_in hm'.2.1
    obtain ⟨n', hn', hv⟩ := twin n hnm (fun h => notK n h hno)
      (ne_of_out hmo.1 hno).symm (ne_of_out hoo hno).symm
    have hn'in : isIn n'.head = true := by rw [head_eq hv]; exact hm'.2.1
    have hn's : subj n' = subj n := subj_eq hv
    -- an output of z on the channel of `o'` would meet `n'` there
    have meet : ∀ w ∈ σz.active, isOut w.head = true → subj w = subj o' → False :=
      fun w hw hwo hws =>
        not_terminal_match hw hn' ⟨hwo, hn'in, hws.trans (hm'.2.2.trans hn's.symm)⟩ hz
    by_contra hK
    rw [bact, react_active] at ho'm
    rcases Multiset.mem_add.mp ho'm with ho'm | ho'm
    · rcases Multiset.mem_add.mp ho'm with ho'm | ho'm
      · exact hK ho'm
      · obtain ⟨w, hw, hv'⟩ := exists_view (recv_view hi (sent ob) (sent o)) ho'm
        exact meet w (rmem w hw) (by rw [head_eq hv']; exact hm'.1) (subj_eq hv')
    · rcases Multiset.mem_cons.mp ho'm with rfl | ho'm
      · exact meet ob (zmem ob (Multiset.mem_cons_self _ _)) hmb.1 (hmb.2.2.trans hmo.2.2.symm)
      · rcases Multiset.mem_cons.mp ho'm with rfl | ho'm
        · exact meet o' (zmem o' (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))) hoo rfl
        · exact meet o' (zmem o' (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem ho'm)))
            hm'.1 rfl

/-! ### The assembly -/

/-- The calculus half: three root steps to pairwise distinct states, z terminal, x and y
live, every step of x ends with only bare outputs, budget two at the root. -/
private theorem core {σ0 σx σy σz : State} {ax ay az : Action}
    (hstat : ∀ c ∈ σ0.active, StaticInput c) (h0 : budget σ0 = 2)
    (tx : Step σ0 ax σx) (ty : Step σ0 ay σy) (tz : Step σ0 az σz)
    (hz : system.Terminal σz) (hxz : σx ≠ σz) (hyz : σy ≠ σz) (hxy : σx ≠ σy)
    (hxs : ∃ a τ, Step σx a τ) (hys : ∃ a τ, Step σy a τ)
    (hxf : ∀ a τ, Step σx a τ → Deadlock.Encoding.TokensOnly τ) : False := by
  obtain ⟨o, i, Fz, hm, h0z, rfl⟩ := first_comm tx tz hz hxz
  obtain ⟨ox, ix, Fx, hmx, hx0, rfl, hcx⟩ := root_step hm h0z hz tx hxz
  obtain ⟨oy, iy, Fy, hmy, hy0, rfl, hcy⟩ := root_step hm h0z hz ty hyz
  rcases hcx with ⟨rfl, hix⟩ | ⟨hox, hix⟩
  · exact no_second_input hm h0z hz h0 hmx hix hx0 rfl ty hyz hxy
  subst ix
  rcases hcy with ⟨rfl, hiy⟩ | ⟨hoy, hiy⟩
  · exact no_second_input hm h0z hz h0 hmy hiy hy0 rfl tx hxz (Ne.symm hxy)
  subst iy
  have hxy' : ox ≠ oy := by
    rintro rfl
    exact hxy (by rw [frame_eq hx0 hy0])
  -- the three frames share one rest `G`
  have ex : o ::ₘ Fz = ox ::ₘ Fx := (Multiset.cons_inj_right i).mp (by
    rw [Multiset.cons_swap, ← h0z, hx0, Multiset.cons_swap])
  have ey : o ::ₘ Fz = oy ::ₘ Fy := (Multiset.cons_inj_right i).mp (by
    rw [Multiset.cons_swap, ← h0z, hy0, Multiset.cons_swap])
  rcases Multiset.cons_eq_cons.mp ex with ⟨e, -⟩ | ⟨-, C, hzC, hxC⟩
  · exact hox e.symm
  rcases Multiset.cons_eq_cons.mp ey with ⟨e, -⟩ | ⟨-, C', hzC', hyC'⟩
  · exact hoy e.symm
  rcases Multiset.cons_eq_cons.mp (hzC.symm.trans hzC') with ⟨e, -⟩ | ⟨-, G, hCG, hC'G⟩
  · exact hxy' e
  subst hxC hyC' hCG hC'G
  have hzG : Fz = ox ::ₘ oy ::ₘ G := hzC
  have hi : StaticInput i := hstat i (mem_of_eq h0z).2
  have hbx : budget (after σ0 (react ox i) (o ::ₘ oy ::ₘ G)) = 1 := by
    have := budget_step tx; omega
  have hby : budget (after σ0 (react oy i) (o ::ₘ ox ::ₘ G)) = 1 := by
    have := budget_step ty; omega
  -- the x branch: its last step fires a child of `ox` and leaves `oy` in place
  obtain ⟨a, τ, hτ⟩ := hxs
  obtain ⟨o', n, F, hσ, ho'K, hn, rfl⟩ := branch (G := G) hz
    (by rw [after_active, hzG]) (after_active _ _ _) hi hm hmx hmy.1 hby
    (by rw [after_active]; exact Multiset.mem_add.mpr (Or.inr
      (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))))
    hys hτ
  -- the y branch: its next step fires a child of `oy`, so `oy` has a continuation
  obtain ⟨a', τ', hτ'⟩ := hys
  obtain ⟨o'', -, -, -, ho''K, -, -⟩ := branch (G := G) hz
    (by rw [after_active, hzG, Multiset.cons_swap]) (after_active _ _ _) hi hm hmy hmx.1 hbx
    (by rw [after_active]; exact Multiset.mem_add.mpr (Or.inr
      (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))))
    ⟨a, _, hτ⟩ hτ'
  -- `oy` survives the x branch's last step, which must end with bare outputs only
  have hle : o' ::ₘ oy ::ₘ 0 ≤ (after σ0 (react ox i) (o ::ₘ oy ::ₘ G)).active := by
    rw [after_active, react_active, ← Multiset.singleton_add]
    exact add_le_add (Multiset.singleton_le.mpr (Multiset.mem_add.mpr (Or.inl ho'K)))
      (Multiset.singleton_le.mpr (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)))
  rw [hσ, Multiset.cons_le_cons_iff, Multiset.cons_zero, Multiset.singleton_le] at hle
  have hoyF : oy ∈ F := (Multiset.mem_cons.mp hle).resolve_left
    (ne_of_out hmy.1 (out_false_of_in hn))
  obtain ⟨_, _, _, _, _, he⟩ := hxf a _ hτ oy (by
    rw [after_active]; exact Multiset.mem_add.mpr (Or.inr hoyF))
  subst he
  simp [cont, expose] at ho''K

/-! ### The realization half -/

/-- No static source realizes S6 at r. -/
theorem static_not_realizes (src : Source) (static : StaticB Fin.elim0 src.process = true) :
    ¬ Realizes s6 (· = S6.f) S6.r src.initial := by
  rintro ⟨R, hb, agree, hr⟩
  have fwd : ∀ {p p' : S6} {σ : State}, R p σ → S6Step p () p' →
      ∃ a σ', Step σ a σ' ∧ R p' σ' := fun hr hs => by
    obtain ⟨σ', ⟨a, h, -⟩, hr'⟩ := hb.1 hr ⟨(), hs, rfl⟩
    exact ⟨a, σ', h, hr'⟩
  have bwd : ∀ {p : S6} {σ σ' : State} {a : Action}, R p σ → Step σ a σ' →
      ∃ p', S6Step p () p' ∧ R p' σ' := fun hr h => by
    obtain ⟨p', ⟨u, hs, -⟩, hr'⟩ := hb.2 hr ⟨_, h, rfl⟩
    exact ⟨p', hs, hr'⟩
  have tf : s6.Terminal .f := (s6_terminal_iff _).mpr (Or.inr (Or.inl rfl))
  have tg : s6.Terminal .g := (s6_terminal_iff _).mpr (Or.inr (Or.inr rfl))
  have h0 : budget src.initial = 2 := related_budget tokensOnly_noResidue hb agree hr
    (LTS.Path.cons (T := s6) S6Step.rx (LTS.Path.cons (T := s6) S6Step.xf (LTS.Path.nil _)))
    tf rfl
  obtain ⟨ax, σx, tx, rx⟩ := fwd hr S6Step.rx
  obtain ⟨ay, σy, ty, ry⟩ := fwd hr S6Step.ry
  obtain ⟨az, σz, tz, rz⟩ := fwd hr S6Step.rz
  have hz : system.Terminal σz := fun _ _ h => by
    obtain ⟨_, hs, -⟩ := bwd rz h
    cases hs
  have hxs : ∃ a τ, Step σx a τ := by
    obtain ⟨a, τ, h, -⟩ := fwd rx S6Step.xf
    exact ⟨a, τ, h⟩
  have hys : ∃ a τ, Step σy a τ := by
    obtain ⟨a, τ, h, -⟩ := fwd ry S6Step.yg
    exact ⟨a, τ, h⟩
  have hxf : ∀ a τ, Step σx a τ → Deadlock.Encoding.TokensOnly τ := fun _ _ h => by
    obtain ⟨_, hs, hr'⟩ := bwd rx h
    cases hs
    exact (agree _ _ hr' tf).mp rfl
  have hyg : ∀ a τ, Step σy a τ → ¬ Deadlock.Encoding.TokensOnly τ := fun _ _ h ht => by
    obtain ⟨_, hs, hr'⟩ := bwd ry h
    cases hs
    cases (agree _ _ hr' tg).mpr ht
  have hxz : σx ≠ σz := by
    rintro rfl
    obtain ⟨a, τ, h⟩ := hxs
    exact hz a τ h
  have hyz : σy ≠ σz := by
    rintro rfl
    obtain ⟨a, τ, h⟩ := hys
    exact hz a τ h
  have hxy : σx ≠ σy := by
    rintro rfl
    obtain ⟨a, τ, h⟩ := hxs
    exact hyg a τ h (hxf a τ h)
  exact core (expose_staticInput _ _ static _) h0 tx ty tz hz hxz hyz hxy hxs hys hxf

end Minerva.Process.Scoped.StaticSeparation

/-- info: 'Minerva.Process.Scoped.StaticSeparation.realizes_tests' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.StaticSeparation.realizes_tests

/-- info: 'Minerva.Process.Scoped.StaticSeparation.s6_tests' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.StaticSeparation.s6_tests

/-- info: 'Minerva.Process.Scoped.StaticSeparation.sep_not_static' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.StaticSeparation.sep_not_static

/-- info: 'Minerva.Process.Scoped.StaticSeparation.sep_realizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.StaticSeparation.sep_realizes

/-- info: 'Minerva.Process.Scoped.StaticSeparation.static_not_realizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.StaticSeparation.static_not_realizes
