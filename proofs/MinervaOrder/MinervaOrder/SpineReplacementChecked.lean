import MinervaOrder.SpineReplacement
import MinervaOrder.SpineChecked
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Positive strong-replacement certificates

Block identifiers propose a cross-system relation. Exact successor enumerators
and semantic observers determine colors and outgoing block profiles. Rejection
refutes this witness; it does not establish semantic inequivalence.
-/

namespace MinervaOrder.Spine.ReplacementChecked

open Checked

variable {S S' A P O : Type*} [DecidableEq S] [DecidableEq S'] [DecidableEq A]
  [DecidableEq P] [DecidableEq O] {T : LTS S A} {U : LTS S' A}

structure Candidate (S S' : Type*) (blocks : ℕ) where
  left : S → Fin blocks
  right : S' → Fin blocks

def color (E : Enumerator T) (observe : Observation S P O) (s : S) : P × Option O :=
  (observe.state s, if E.successors s = ∅ then some (observe.result s) else none)

def profile {n : ℕ} (E : Enumerator T) (block : S → Fin n) (s : S) : Finset (A × Fin n) :=
  (E.successors s).image fun e => (e.1, block e.2)

omit [DecidableEq S] [DecidableEq A] in
theorem empty_iff_terminal (E : Enumerator T) (s : S) :
    E.successors s = ∅ ↔ T.Terminal s := by
  constructor
  · intro he a t ht
    have hm := (E.exact s a t).mpr ht
    rw [he] at hm
    exact Finset.notMem_empty _ hm
  · intro ht
    apply Finset.eq_empty_iff_forall_notMem.mpr
    rintro ⟨a, t⟩ hm
    exact ht a t ((E.exact s a t).mp hm)

variable {n : ℕ}

def Valid (E : Enumerator T) (F : Enumerator U) (left : Observation S P O)
    (right : Observation S' P O) (raw : Candidate S S' n) : Prop :=
  ∀ s t, raw.left s = raw.right t →
    color E left s = color F right t ∧ profile E raw.left s = profile F raw.right t

instance [Fintype S] [Fintype S'] (E : Enumerator T) (F : Enumerator U)
    (left : Observation S P O) (right : Observation S' P O) (raw : Candidate S S' n) :
    Decidable (Valid E F left right raw) := inferInstanceAs (Decidable (∀ _, ∀ _, _ → _))

omit [DecidableEq S] [DecidableEq S'] in
private theorem profile_simulation (E : Enumerator T) (F : Enumerator U)
    (l : S → Fin n) (r : S' → Fin n)
    (rows : ∀ s t, l s = r t → profile E l s = profile F r t) :
    Simulation T U (fun s t => l s = r t) := by
  intro s t hr a s' hs
  have hm : (a, l s') ∈ profile E l s :=
    Finset.mem_image.mpr ⟨(a, s'), (E.exact s a s').mpr hs, rfl⟩
  rw [rows s t hr] at hm
  obtain ⟨⟨b, t'⟩, ht, he⟩ := Finset.mem_image.mp hm
  have hb : b = a := congrArg Prod.fst he
  have heq : r t' = l s' := congrArg Prod.snd he
  subst b
  exact ⟨t', (F.exact t a t').mp ht, heq.symm⟩

omit [DecidableEq P] [DecidableEq O] in
theorem Valid.replacement {E : Enumerator T} {F : Enumerator U}
    {left : Observation S P O} {right : Observation S' P O} {raw : Candidate S S' n}
    (h : Valid E F left right raw) :
    StrongReplacement T U left right (fun s t => raw.left s = raw.right t) := by
  have hb : Bisimulation T U (fun s t => raw.left s = raw.right t) := by
    constructor
    · exact profile_simulation E F raw.left raw.right (fun s t hr => (h s t hr).2)
    · intro t s hr a t' ht
      obtain ⟨s', hs, heq⟩ := profile_simulation F E raw.right raw.left
        (fun t s hr => (h s t hr.symm).2.symm) hr.symm ht
      exact ⟨s', hs, heq.symm⟩
  refine ⟨hb, ?_, ?_⟩
  · intro s t hr
    exact congrArg Prod.fst (h s t hr).1
  · intro s t hr hs
    have ht := (hb.terminal_iff hr).mp hs
    have heq := congrArg Prod.snd (h s t hr).1
    simpa only [color, (empty_iff_terminal E s).mpr hs,
      (empty_iff_terminal F t).mpr ht, if_true, Option.some.injEq] using heq

variable [Fintype S] [Fintype S']

def nodeCount : ℕ := Fintype.card S + Fintype.card S'

def edgeCount (E : Enumerator T) (F : Enumerator U) : ℕ :=
  (Finset.univ.sum fun s => (E.successors s).card) +
    (Finset.univ.sum fun t => (F.successors t).card)

def Within (E : Enumerator T) (F : Enumerator U) (limits : Limits) : Prop :=
  nodeCount (S := S) (S' := S') ≤ limits.nodes ∧ edgeCount E F ≤ limits.edges

structure Accepted (E : Enumerator T) (F : Enumerator U)
    (left : Observation S P O) (right : Observation S' P O)
    (raw : Candidate S S' n) (s : S) (t : S') : Prop where
  valid : Valid E F left right raw
  roots : raw.left s = raw.right t

inductive Rejection (E : Enumerator T) (F : Enumerator U)
    (left : Observation S P O) (right : Observation S' P O)
    (raw : Candidate S S' n) (s : S) (t : S')
  | roots (different : raw.left s ≠ raw.right t)
  | partition (invalid : ¬Valid E F left right raw)

omit [DecidableEq P] [DecidableEq O] [Fintype S] [Fintype S'] in
theorem Rejection.not_accepted {E : Enumerator T} {F : Enumerator U}
    {left : Observation S P O} {right : Observation S' P O}
    {raw : Candidate S S' n} {s : S} {t : S'}
    (h : Rejection E F left right raw s t) : ¬Accepted E F left right raw s t := by
  intro accepted
  cases h with
  | roots h => exact h accepted.roots
  | partition h => exact h accepted.valid

inductive Result (E : Enumerator T) (F : Enumerator U)
    (left : Observation S P O) (right : Observation S' P O)
    (raw : Candidate S S' n) (s : S) (t : S') (limits : Limits)
  | accepted (checked : Accepted E F left right raw s t) (within : Within E F limits)
  | rejected (witness : Rejection E F left right raw s t)
  | unknown (resource : Resource) (exhausted : match resource with
      | .nodes => limits.nodes < nodeCount (S := S) (S' := S')
      | .edges => limits.edges < edgeCount E F)

def Result.verdict {E : Enumerator T} {F : Enumerator U}
    {left : Observation S P O} {right : Observation S' P O}
    {raw : Candidate S S' n} {s : S} {t : S'} {limits : Limits} :
    Result E F left right raw s t limits → Verdict
  | .accepted _ _ => .accepted
  | .rejected _ => .rejected
  | .unknown resource _ => .unknown resource

/-- The finite carriers bound state-pair checking; observer evaluation is an input cost. -/
def check (E : Enumerator T) (F : Enumerator U)
    (left : Observation S P O) (right : Observation S' P O)
    (raw : Candidate S S' n) (s : S) (t : S') (limits : Limits) :
    Result E F left right raw s t limits :=
  if hn : nodeCount (S := S) (S' := S') ≤ limits.nodes then
    if he : edgeCount E F ≤ limits.edges then
      if hr : raw.left s = raw.right t then
        if hv : Valid E F left right raw then .accepted ⟨hv, hr⟩ ⟨hn, he⟩
        else .rejected (.partition hv)
      else .rejected (.roots hr)
    else .unknown .edges (Nat.lt_of_not_ge he)
  else .unknown .nodes (Nat.lt_of_not_ge hn)

theorem check_accepts_iff (E : Enumerator T) (F : Enumerator U)
    (left : Observation S P O) (right : Observation S' P O)
    (raw : Candidate S S' n) (s : S) (t : S') (limits : Limits)
    (within : Within E F limits) :
    (check E F left right raw s t limits).verdict = .accepted ↔
      Accepted E F left right raw s t := by
  generalize check E F left right raw s t limits = result
  cases result with
  | accepted h _ => exact ⟨fun _ => h, fun _ => rfl⟩
  | rejected h =>
    constructor
    · intro h; cases h
    · intro ha; exact False.elim (h.not_accepted ha)
  | unknown resource exhausted =>
    cases resource with
    | nodes => exact False.elim (Nat.not_lt_of_ge within.1 exhausted)
    | edges => exact False.elim (Nat.not_lt_of_ge within.2 exhausted)

theorem check_sound (E : Enumerator T) (F : Enumerator U)
    (left : Observation S P O) (right : Observation S' P O)
    (raw : Candidate S S' n) (s : S) (t : S') (limits : Limits)
    (success : (check E F left right raw s t limits).verdict = .accepted) :
    StrongReplacement T U left right (fun s t => raw.left s = raw.right t) ∧
      raw.left s = raw.right t := by
  generalize check E F left right raw s t limits = result at success
  cases result with
  | accepted h _ => exact ⟨h.valid.replacement, h.roots⟩
  | rejected => cases success
  | unknown => cases success

end MinervaOrder.Spine.ReplacementChecked

/-- info: 'MinervaOrder.Spine.ReplacementChecked.empty_iff_terminal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.ReplacementChecked.empty_iff_terminal

/-- info: 'MinervaOrder.Spine.ReplacementChecked.Valid.replacement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.ReplacementChecked.Valid.replacement

/-- info: 'MinervaOrder.Spine.ReplacementChecked.Rejection.not_accepted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.ReplacementChecked.Rejection.not_accepted

/-- info: 'MinervaOrder.Spine.ReplacementChecked.check_accepts_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.ReplacementChecked.check_accepts_iff

/-- info: 'MinervaOrder.Spine.ReplacementChecked.check_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.ReplacementChecked.check_sound
