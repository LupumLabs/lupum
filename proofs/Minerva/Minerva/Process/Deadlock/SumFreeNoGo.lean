import Minerva.Process.Deadlock.TryLocks
import Minerva.Process.Deadlock.Encoding

/-!
# The sum-free calculus cannot encode a try under `TokensOnly`

 OG1 (register O56). The question of P81, lower half: is the input-only sum of
`Scoped.InputChoice` necessary for a strong encoding of `TryLocks`?

## The counting law

A `Scoped` step consumes exactly the prefixes of its action (`Scoped.Step.prefixes`),
and each action consumes exactly one non-output prefix: the silent prefix, or the input
of a communication (`consumed_nonOutput`). A `NoResidue` designation accepts only
states with no input and no silent prefix. So all runs from one state to accepted
states have one length (`noResidue_length`); `TokensOnly` is such a designation
(`tokensOnly_length`).

## Claims

* `final_runs_equal`: through a strong bisimulation with labels erased, whose terminal
  pairs agree with a `NoResidue` designation, all final maximal source runs from one
  related state have one length. No uniformity, unique identities or thread labels.
* `W2` (thread 0: `tryLock 0 (release 0 done) done`; thread 1: `acquire 0 (release 0
  done)`) is `WF` and `Balanced`, with final maximal runs `[1, 0, 1]` and
  `[0, 0, 1, 1]` (`w2_final_runs`, decided).
* Forced residue (`w2_forced_residue`): for every designation, such a bisimulation from
  the root of `W2` relates a final terminal source state to an accepted target state
  with a non-output prefix. So no `Scoped` state encodes `W2` this way under
  `TokensOnly` (`w2_no_tokensOnly_encoding`).

So the sum is necessary for erased strong bisimulation with `TokensOnly`. This settles
the lower half of the P81 question for our contract. The sibling escapes: a `choice`
step discards one alternative (`InputChoice.Step.prefixes_discard`; pinned in
`SumFreeNoGoExamples`).

## Excluded shapes

| Shape | Status |
| --- | --- |
| Designation that accepts residue (an input or silent prefix) | not claimed; outside the law |
| Uniform bound over the class U | conjecture, register Q339 (QG1) |
| Weak or coupled transport | not claimed |
| Labelled comparison beyond erasure | implied by erasure; not stated |
| Rust program, `std::sync::Mutex::try_lock` | nothing claimed |

Two models only. `W2` is one program; the law is unbounded and exact.
-/

namespace Minerva.Process.Deadlock.SumFreeNoGo

open MinervaOrder.Spine
open Minerva.Process.Scoped

/-! ## The counting law -/

/-- A prefix that is not an output: an input or a silent prefix. -/
def NonOutput : Prefix → Bool
  | .output _ => false
  | _ => true

/-- Each action consumes exactly one non-output prefix. -/
theorem consumed_nonOutput (word : List Action) :
    ((consumed word).filter (fun p => NonOutput p = true)).card = word.length := by
  induction word with
  | nil => simp [consumed]
  | cons a w ih =>
      rw [consumed, Multiset.filter_add, Multiset.card_add, ih]
      cases a with
      | silent id =>
          simp [Action.consumed, NonOutput, Multiset.filter_singleton]; omega
      | communicate o i =>
          simp [Action.consumed, Multiset.insert_eq_cons, NonOutput,
            Multiset.filter_singleton]; omega

/-- A designation leaves no residue: its states hold no pending input and no silent
prefix. -/
def NoResidue (F : State → Prop) : Prop :=
  ∀ σ, F σ → ∀ p ∈ σ.prefixes, NonOutput p = false

/-- A run to a state with no non-output prefix has the non-output count of its start
as length. -/
theorem path_length_count {σ σ' : State} {w : List Action} (h : system.Path w σ σ')
    (clean : ∀ p ∈ σ'.prefixes, NonOutput p = false) :
    w.length = (σ.prefixes.filter fun p => NonOutput p = true).card := by
  have e := congrArg (fun m => (m.filter (fun p => NonOutput p = true)).card)
    (path_prefixes h)
  have z : σ'.prefixes.filter (fun p => NonOutput p = true) = 0 :=
    Multiset.filter_eq_nil.mpr fun p hp => by simp [clean p hp]
  simp only [Multiset.filter_add, Multiset.card_add, z, Multiset.card_zero,
    consumed_nonOutput] at e
  omega

/-- The general form: runs from one state to states of a `NoResidue` designation have
one length. -/
theorem noResidue_length {F : State → Prop} (hF : NoResidue F) {σ σ₁ σ₂ : State}
    {w₁ w₂ : List Action} (p₁ : system.Path w₁ σ σ₁) (p₂ : system.Path w₂ σ σ₂)
    (h₁ : F σ₁) (h₂ : F σ₂) : w₁.length = w₂.length := by
  rw [path_length_count p₁ (hF _ h₁), path_length_count p₂ (hF _ h₂)]

/-- `TokensOnly` holds only outputs, so it leaves no residue. -/
theorem tokensOnly_noResidue : NoResidue Encoding.TokensOnly := by
  intro σ h p hp
  obtain ⟨c, hc, hpc⟩ := Multiset.mem_bind.mp hp
  obtain ⟨n, id, a, b, env, rfl⟩ := h c hc
  simp [Closure.prefixes, Process.prefixes] at hpc
  subst hpc
  rfl

/-- In the sum-free calculus, two runs from one state to `TokensOnly` states have equal
length. -/
theorem tokensOnly_length {σ σ₁ σ₂ : State} {w₁ w₂ : List Action}
    (p₁ : system.Path w₁ σ σ₁) (p₂ : system.Path w₂ σ σ₂)
    (h₁ : Encoding.TokensOnly σ₁) (h₂ : Encoding.TokensOnly σ₂) : w₁.length = w₂.length :=
  noResidue_length tokensOnly_noResidue p₁ p₂ h₁ h₂

/-! ## The lift through an erased bisimulation -/

section Lift

universe u v w
variable {S : Type u} {A : Type v} {B : Type w}

theorem path_relabel {T : LTS S A} (f : A → B) {word : List A} {p q : S}
    (h : T.Path word p q) : (T.relabel f).Path (word.map f) p q := by
  induction h with
  | nil p => exact LTS.Path.nil p
  | cons hs _ ih => exact LTS.Path.cons ⟨_, hs, rfl⟩ ih

theorem path_of_relabel {T : LTS S A} {f : A → B} {v : List B} {p q : S}
    (h : (T.relabel f).Path v p q) : ∃ word, T.Path word p q ∧ word.length = v.length := by
  induction h with
  | nil p => exact ⟨[], LTS.Path.nil p, rfl⟩
  | cons hs _ ih =>
      obtain ⟨a, ha, -⟩ := hs
      obtain ⟨word, hw, hl⟩ := ih
      exact ⟨a :: word, LTS.Path.cons ha hw, by simp [hl]⟩

/-- A source run lifts to a target run of the same length, to a related state. -/
theorem lift_run {T : LTS S A} {R : S → State → Prop}
    (hb : Bisimulation (T.relabel fun _ => ()) (system.relabel fun _ => ()) R)
    {p p' : S} {σ : State} (hr : R p σ) {word : List A} (h : T.Path word p p') :
    ∃ σ' v, system.Path v σ σ' ∧ v.length = word.length ∧ R p' σ' := by
  obtain ⟨σ', q, r⟩ := hb.1.path hr (path_relabel (fun _ => ()) h)
  obtain ⟨v, k, l⟩ := path_of_relabel q
  exact ⟨σ', v, k, by simpa using l, r⟩

/-- An erased strong bisimulation into the sum-free calculus, whose terminal pairs agree
with a `NoResidue` designation, forces one length on the final maximal source runs from
one related state. -/
theorem final_runs_equal {T : LTS S A} {final : S → Prop} {F : State → Prop}
    (hF : NoResidue F) {R : S → State → Prop}
    (hb : Bisimulation (T.relabel fun _ => ()) (system.relabel fun _ => ()) R)
    (agree : ∀ p q, R p q → T.Terminal p → (final p ↔ F q))
    {p p₁ p₂ : S} {σ : State} (hr : R p σ) {w₁ w₂ : List A}
    (h₁ : T.Path w₁ p p₁) (h₂ : T.Path w₂ p p₂) (t₁ : T.Terminal p₁) (t₂ : T.Terminal p₂)
    (f₁ : final p₁) (f₂ : final p₂) : w₁.length = w₂.length := by
  obtain ⟨σ₁, v₁, k₁, l₁, r₁⟩ := lift_run hb hr h₁
  obtain ⟨σ₂, v₂, k₂, l₂, r₂⟩ := lift_run hb hr h₂
  rw [← l₁, ← l₂]
  exact noResidue_length hF k₁ k₂ ((agree _ _ r₁ t₁).mp f₁) ((agree _ _ r₂ t₂).mp f₂)

end Lift

/-! ## The witness W2 -/

/-- W2: thread 0 tries lock 0 and releases it on success; thread 1 acquires and
releases it. -/
abbrev W2 : Fin 2 → TryLocks.Script (Fin 1)
  | 0 => .tryLock 0 (.release 0 .done) .done
  | 1 => .acquire 0 (.release 0 .done)

theorem w2_wf : TryLocks.WF W2 := (TryLocks.wf_iff W2).mpr (by decide)

theorem w2_balanced : TryLocks.Balanced W2 := (TryLocks.balanced_iff W2).mpr (by decide)

/-- A schedule that the decided check accepts ends in a final terminal state. -/
private theorem final_of_run {s : TryLocks.State (Fin 1) (Fin 2)} (word : List (Fin 2))
    (h : (TryLocks.run s word).any (fun t => decide ((∀ i, t.program i = .done) ∧
      ∀ i, (TryLocks.fire t i).isNone = true)) = true) :
    ∃ t, TryLocks.system.Path word s t ∧ TryLocks.system.Terminal t ∧ TryLocks.Final t := by
  cases hs : TryLocks.run s word with
  | none => simp [hs] at h
  | some t =>
    rw [hs] at h
    have hg := of_decide_eq_true (show decide ((∀ i, t.program i = .done) ∧
      ∀ i, (TryLocks.fire t i).isNone = true) = true from h)
    refine ⟨t, TryLocks.run_path hs, ?_, hg.1⟩
    rw [TryLocks.terminal_iff]
    exact fun i => Option.isNone_iff_eq_none.mp (hg.2 i)

/-- W2 has a final maximal run of length 3 (the try fails) and one of length 4 (the try
succeeds). -/
theorem w2_final_runs :
    (∃ t, TryLocks.system.Path [1, 0, 1] (TryLocks.root W2) t ∧
      TryLocks.system.Terminal t ∧ TryLocks.Final t) ∧
    ∃ t, TryLocks.system.Path [0, 0, 1, 1] (TryLocks.root W2) t ∧
      TryLocks.system.Terminal t ∧ TryLocks.Final t :=
  ⟨final_of_run _ (by decide), final_of_run _ (by decide)⟩

/-- Forced residue. For every designation `F`, every erased strong bisimulation from the
root of W2 into the sum-free calculus with `F` agreeing at terminal pairs relates a final
terminal source state to an `F` state with a pending input or silent prefix. -/
theorem w2_forced_residue {F : State → Prop} {R : TryLocks.State (Fin 1) (Fin 2) → State → Prop}
    {σ : State}
    (hb : Bisimulation (TryLocks.system.relabel fun _ : Fin 2 => ())
      (system.relabel fun _ => ()) R)
    (agree : ∀ p q, R p q → TryLocks.system.Terminal p → (TryLocks.Final p ↔ F q))
    (hr : R (TryLocks.root W2) σ) :
    ∃ p q, R p q ∧ TryLocks.system.Terminal p ∧ TryLocks.Final p ∧ F q ∧
      ∃ x ∈ q.prefixes, NonOutput x = true := by
  obtain ⟨⟨s₃, p₃, t₃, f₃⟩, ⟨s₄, p₄, t₄, f₄⟩⟩ := w2_final_runs
  obtain ⟨σ₃, v₃, k₃, l₃, r₃⟩ := lift_run hb hr p₃
  obtain ⟨σ₄, v₄, k₄, l₄, r₄⟩ := lift_run hb hr p₄
  have F₃ := (agree _ _ r₃ t₃).mp f₃
  have F₄ := (agree _ _ r₄ t₄).mp f₄
  by_contra hno
  have c₃ : ∀ x ∈ σ₃.prefixes, NonOutput x = false := fun x hx => by
    by_contra hne
    exact hno ⟨s₃, σ₃, r₃, t₃, f₃, F₃, x, hx, by simpa using hne⟩
  have c₄ : ∀ x ∈ σ₄.prefixes, NonOutput x = false := fun x hx => by
    by_contra hne
    exact hno ⟨s₄, σ₄, r₄, t₄, f₄, F₄, x, hx, by simpa using hne⟩
  have := (path_length_count k₃ c₃).trans (path_length_count k₄ c₄).symm
  simp [l₃, l₄] at this

/-- No state of the sum-free calculus is strongly bisimilar to the root of W2 after
erasure with `TokensOnly` agreeing at related terminal pairs. -/
theorem w2_no_tokensOnly_encoding (σ : State) :
    ¬∃ R, Bisimulation (TryLocks.system.relabel fun _ : Fin 2 => ())
        (system.relabel fun _ => ()) R ∧
      (∀ p q, R p q → TryLocks.system.Terminal p →
        (TryLocks.Final p ↔ Encoding.TokensOnly q)) ∧ R (TryLocks.root W2) σ := by
  rintro ⟨R, hb, agree, hr⟩
  obtain ⟨-, q, -, -, -, hq, x, hx, hn⟩ := w2_forced_residue hb agree hr
  simp [tokensOnly_noResidue q hq x hx] at hn

end Minerva.Process.Deadlock.SumFreeNoGo

/-- info: 'Minerva.Process.Deadlock.SumFreeNoGo.consumed_nonOutput' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SumFreeNoGo.consumed_nonOutput

/-- info: 'Minerva.Process.Deadlock.SumFreeNoGo.noResidue_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SumFreeNoGo.noResidue_length

/-- info: 'Minerva.Process.Deadlock.SumFreeNoGo.tokensOnly_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SumFreeNoGo.tokensOnly_length

/-- info: 'Minerva.Process.Deadlock.SumFreeNoGo.final_runs_equal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SumFreeNoGo.final_runs_equal

/-- info: 'Minerva.Process.Deadlock.SumFreeNoGo.w2_final_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SumFreeNoGo.w2_final_runs

/-- info: 'Minerva.Process.Deadlock.SumFreeNoGo.w2_forced_residue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SumFreeNoGo.w2_forced_residue

/-- info: 'Minerva.Process.Deadlock.SumFreeNoGo.w2_no_tokensOnly_encoding' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SumFreeNoGo.w2_no_tokensOnly_encoding

/-- info: 'Minerva.Process.Deadlock.SumFreeNoGo.lift_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SumFreeNoGo.lift_run

/-- info: 'Minerva.Process.Deadlock.SumFreeNoGo.path_length_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SumFreeNoGo.path_length_count

/-- info: 'Minerva.Process.Deadlock.SumFreeNoGo.path_of_relabel' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SumFreeNoGo.path_of_relabel

/-- info: 'Minerva.Process.Deadlock.SumFreeNoGo.path_relabel' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SumFreeNoGo.path_relabel

/-- info: 'Minerva.Process.Deadlock.SumFreeNoGo.tokensOnly_noResidue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SumFreeNoGo.tokensOnly_noResidue

/-- info: 'Minerva.Process.Deadlock.SumFreeNoGo.w2_balanced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SumFreeNoGo.w2_balanced

/-- info: 'Minerva.Process.Deadlock.SumFreeNoGo.w2_wf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SumFreeNoGo.w2_wf
