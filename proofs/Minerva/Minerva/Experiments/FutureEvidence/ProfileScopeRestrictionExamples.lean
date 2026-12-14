import Lupum.Order.PrefixObservation
import Minerva.Experiments.FutureEvidence.ProfileBirthSections
import MinervaOrder.FutureEvidenceHistoryLift
import Mathlib.CategoryTheory.CofilteredSystem

/-!
# Necessity pins and the rejected ladder steps

Necessity split. The world has one edge label, the witnesses `a ≠ b` at
every history and the identity transport.

* `persistence_not_exact`: `R(r) = ∅`, `R(q) = {a}`, no birth. `R` persists and A3 holds, but
  the observer is not exact (`R:118`).
* `a1_not_necessary`: the same `R` with an emission of `a`. The observer is exact everywhere, and
  A1 fails for the declared empty births.
* `a3_inherited_omitted`: a birth of the inherited `a` is not emitted. A1 holds and the observer
  is exact, but `emitted ≠ birth` (E21).
* `a4_not_necessary`: a transport that drops `a` is repaired by an emission of `a`.
* `l2_needs_exact_transport`: without exact transport of the current support, L2 is neither
  sufficient nor necessary (audit E1).
* `endpoint_projection`: C2 with equal inputs and different targets.
* `growth_needs_backfill`: a scope enlarged after a birth misses it unless it replays.
* `identity_change_breaks_s1`: a transport that changes identity does not commute with selection.

Ladder (`R:398-542`), one pin per rejected step.

* Level 2 to "never restored": `never_not_finite`.
* Level 2 to 3: `upper_no_section` (`X_n = {m ≥ n}`), `decreasing_every_depth` and
  `decreasing_no_path`. `k1_chain` instantiates Mathlib's
  `nonempty_sections_of_finite_inverse_system`: finite nonempty stages give a section.
* Level 3 to 4: `alternatives_section_no_run` glues births on two alternative branches by
  `birthEquiv`; no history extends both. `waiting_limit_excluded`: every waiting prefix extends
  to a halt, but the waiting limit does not halt.
* Per run to strategy: `per_run_not_strategy`.
* Q1 (`R:610`): `collapsed_compatible_agree`, `collapsed_not_lift` and
  `collapsed_incompatible_differs`. With compatible seeds FL is not necessary.
-/

namespace Minerva.Experiments.FutureEvidence.ProfileScopeRestrictionExamples

open CategoryTheory
open MinervaOrder.FutureEvidence MinervaOrder.FutureEvidence.WorldLift
open Lupum.Order.PrefixObservation ProfileBirthSections

/-! ## The one-edge world -/

/-- Two witnesses at every history and the identity transport. -/
abbrev flat : Witnesses.{0} (Fin 1) where
  obj _ := Fin 2
  map _ x := x

/-- The edge label. -/
def edge : Fin 1 := ⟨0, by decide⟩

/-- The witness `a`. -/
def a : Fin 2 := ⟨0, by decide⟩

/-- The witness `b`. -/
def b : Fin 2 := ⟨1, by decide⟩

theorem a_ne_b : a ≠ b := by decide

@[simp] theorem flat_map {p : List (Fin 1)} (e : Fin 1) (x : flat.obj p) : flat.map e x = x :=
  rfl

/-- `R(r) = ∅` and `{a}` after the first edge. -/
def late : Profile flat
  | [] => (∅ : Set (Fin 2))
  | _ :: _ => ({a} : Set (Fin 2))

/-- `{a}` at every history. -/
def always : Profile flat := fun _ => ({a} : Set (Fin 2))

/-- The empty edge sets. -/
def silent : EdgeSets flat := fun _ _ => (∅ : Set (Fin 2))

/-- `{a}` on every edge. -/
def emitA : EdgeSets flat := fun _ _ => ({a} : Set (Fin 2))

theorem late_persistent : Persistent flat late := by
  rintro p e _ ⟨x, member, rfl⟩
  cases p with
  | nil => exact absurd member (Set.notMem_empty x)
  | cons => exact member

theorem late_generated : Generates flat late emitA := by
  intro p e
  cases p <;> simp [late, emitA, Set.image_id']

/-- Persistence alone does not give exactness: no birth, and `R` grows. -/
theorem persistence_not_exact :
    Persistent flat late ∧ late [] = ∅ ∧ available flat ∅ silent [edge] ≠ late [edge] := by
  refine ⟨late_persistent, rfl, fun same => ?_⟩
  have member : a ∈ late [edge] := rfl
  rw [← same] at member
  change a ∈ flat.map edge '' (∅ : Set (Fin 2)) ∪ ∅ at member
  simp at member

/-- A1 is not necessary: the observer is exact, and A1 fails for the declared empty births. -/
theorem a1_not_necessary :
    (∀ p, available flat ∅ emitA p = late p) ∧ ¬ Generates flat late silent := by
  refine ⟨available_eq flat rfl late_generated, fun generated => ?_⟩
  have step := generated [] edge
  simp [late, silent, Set.image_id'] at step

/-- A3 at set level tolerates an omitted inherited birth. -/
theorem a3_inherited_omitted :
    (∀ p, available flat {a} silent p = always p) ∧ Generates flat always emitA ∧
      silent ≠ emitA := by
  refine ⟨available_eq flat rfl (by intro p e; simp [always, silent, Set.image_id']),
    by intro p e; simp [always, emitA, Set.image_id'], fun same => ?_⟩
  have edgeSet := congrFun (congrFun same []) edge
  exact (Set.singleton_nonempty a).ne_empty edgeSet.symm

/-- A transport that drops every witness. -/
def drop : Transport flat := fun _ _ _ => (∅ : Set (Fin 2))

/-- A transport that adds `b`. -/
def addB : Transport flat := fun _ _ X => X ∪ ({b} : Set (Fin 2))

/-- A4 is not necessary in isolation: an emission repairs the dropped witness. -/
theorem a4_not_necessary :
    (∀ p, availableBy flat drop {a} emitA p = always p) ∧
      drop [] edge (always []) ≠ flat.map edge '' always [] := by
  refine ⟨fun p => ?_, fun same => ?_⟩
  · cases p <;> simp [availableBy, drop, emitA, always]
  · simp [drop, always, Set.image_id'] at same

/-- `{a}` at the root and `{a, b}` after the first edge. -/
def grown : Profile flat
  | [] => ({a} : Set (Fin 2))
  | _ :: _ => ({a, b} : Set (Fin 2))

/-- L2 needs exact transport (audit E1). With a dropping transport the L2 inclusions hold and the
observer is not exact. With a transport that adds `b`, the observer is exact and the covering
inclusion fails. -/
theorem l2_needs_exact_transport :
    (availableBy flat drop {a} silent [] = always [] ∧
      (flat.map edge '' always [] ⊆ always [edge] ∧ silent [] edge ⊆ always [edge] ∧
        always [edge] \ flat.map edge '' always [] ⊆ silent [] edge) ∧
      availableBy flat drop {a} silent [edge] ≠ always [edge]) ∧
    (availableBy flat addB {a} silent [] = grown [] ∧
      availableBy flat addB {a} silent [edge] = grown [edge] ∧
      ¬ grown [edge] \ flat.map edge '' grown [] ⊆ silent [] edge) := by
  refine ⟨⟨rfl, ⟨?_, ?_, ?_⟩, ?_⟩, rfl, ?_, ?_⟩
  · simp [always, Set.image_id']
  · simp [silent]
  · simp [always, silent, Set.image_id']
  · intro same
    have member : a ∈ always [edge] := rfl
    rw [← same] at member
    simp [availableBy, drop, silent] at member
  · simp [availableBy, addB, silent, grown]
    exact Set.pair_comm b a
  · intro cover
    have outside : b ∈ grown [edge] \ flat.map edge '' grown [] :=
      ⟨Or.inr rfl, by simp [grown, Set.image_id', a_ne_b.symm]⟩
    exact cover outside

/-- C2: the endpoint projection forgets which branch restored which witness. -/
theorem endpoint_projection :
    ¬ ∃ obs : Unit → Set (Fin 2), ∀ h : Fin 2, obs ((fun _ => ()) h) = ({h} : Set (Fin 2)) :=
  no_exact_observer (fun _ => ()) (fun h : Fin 2 => ({h} : Set (Fin 2))) (h := a) (h' := b) rfl
    (by simp [a, b])

/-- The identity of a witness is the witness. -/
def self : Identities flat (Fin 2) where
  ident _ x := x
  keep _ _ _ := rfl

/-- `a` is born on the first edge only. -/
def bornFirst : EdgeSets flat
  | [], _ => ({a} : Set (Fin 2))
  | _ :: _, _ => (∅ : Set (Fin 2))

/-- Online growth needs backfill: the empty scope at `[edge]`, enlarged to all identities and
continued over an edge with no birth, misses `a`; replay from the root is exact. -/
theorem growth_needs_backfill :
    flat.map edge '' availableIn self ∅ ∅ bornFirst [edge] ∪
        (bornFirst [edge] edge ∩ scope self Set.univ [edge, edge]) ≠
      late [edge, edge] ∩ scope self Set.univ [edge, edge] ∧
    availableIn self Set.univ ∅ bornFirst [edge, edge] =
      late [edge, edge] ∩ scope self Set.univ [edge, edge] := by
  refine ⟨fun same => ?_, availableIn_eq_profile self (R := late) (I := ∅) rfl ?_ _ _⟩
  · have member : a ∈ late [edge, edge] ∩ scope self Set.univ [edge, edge] := ⟨rfl, trivial⟩
    rw [← same] at member
    simp [available_cons, bornFirst, scope] at member
    exact Set.notMem_empty a member
  · intro p e
    cases p <;> simp [late, bornFirst, Set.image_id']

/-- S1 fails when transport changes identity: `(a, b) ↦ (b, b)` with identity `Prod.fst`. -/
theorem identity_change_breaks_s1 :
    (fun x : Fin 2 × Fin 2 => (b, x.2)) '' (({(a, b)} : Set (Fin 2 × Fin 2)) ∩ Prod.fst ⁻¹' {b}) ≠
      (fun x : Fin 2 × Fin 2 => (b, x.2)) '' {(a, b)} ∩ Prod.fst ⁻¹' {b} := by
  intro same
  have member : (b, b) ∈ (fun x : Fin 2 × Fin 2 => (b, x.2)) '' {(a, b)} ∩ Prod.fst ⁻¹' {b} :=
    ⟨⟨(a, b), rfl, rfl⟩, rfl⟩
  rw [← same] at member
  obtain ⟨x, ⟨single, selected⟩, -⟩ := member
  rw [Set.mem_singleton_iff] at single
  subst single
  exact absurd selected (by simp [a, b])

/-! ## Ladder -/

/-- "Never restored" is decided by no finite prefix of a run. -/
theorem never_not_finite :
    ¬ ∃ N : ℕ, ∀ ρ ρ' : ℕ → Bool, (∀ n ≤ N, ρ n = ρ' n) →
      ((∀ n, ρ n = false) ↔ (∀ n, ρ' n = false)) := by
  rintro ⟨N, decided⟩
  have prefixes : ∀ n ≤ N, (fun _ => false) n = decide (N + 1 ≤ n) := by
    intro n le
    have outside : ¬ N + 1 ≤ n := by omega
    simp [outside]
  have never := (decided _ _ prefixes).mp fun _ => rfl
  simpa using never (N + 1)

/-- The stages `X_n = {m ≥ n}` with inclusion restrictions. -/
abbrev upper : ℕᵒᵖ ⥤ Type where
  obj n := { m : ℕ // n.unop ≤ m }
  map f := ↾fun x => ⟨x.1, (leOfHom f.unop).trans x.2⟩

/-- Finite satisfiability without a section: every stage is nonempty, no section exists. -/
theorem upper_no_section : (∀ n, Nonempty (upper.obj n)) ∧ ¬ upper.sections.Nonempty := by
  refine ⟨fun n => ⟨⟨n.unop, le_rfl⟩⟩, ?_⟩
  rintro ⟨s, coherent⟩
  have restrict := coherent (homOfLE (Nat.zero_le ((s (Opposite.op 0)).1 + 1))).op
  have bound := (s (Opposite.op ((s (Opposite.op 0)).1 + 1))).2
  have values := congrArg Subtype.val restrict
  change (s (Opposite.op ((s (Opposite.op 0)).1 + 1))).1 = (s (Opposite.op 0)).1 at values
  change (s (Opposite.op 0)).1 + 1 ≤ (s (Opposite.op ((s (Opposite.op 0)).1 + 1))).1 at bound
  omega

/-- K1 on a chain (Mathlib): finite nonempty stages with total maps give a section. -/
theorem k1_chain (F : ℕᵒᵖ ⥤ Type) [∀ n, Finite (F.obj n)] [∀ n, Nonempty (F.obj n)] :
    F.sections.Nonempty :=
  nonempty_sections_of_finite_inverse_system F

/-- Strictly decreasing sequences of naturals exist at every finite depth. -/
theorem decreasing_every_depth (m : ℕ) : ∃ f : Fin m → ℕ, StrictAnti f :=
  ⟨fun i => m - i.val, fun i j lt => by
    have bound := j.2
    have order : i.val < j.val := lt
    dsimp only
    omega⟩

/-- No infinite path descends strictly through the naturals. -/
theorem decreasing_no_path : ¬ ∃ f : ℕ → ℕ, StrictAnti f := by
  rintro ⟨f, anti⟩
  have descent : ∀ n, f n + n ≤ f 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n step =>
      have next : f (n + 1) < f n := anti (by omega)
      omega
  have last := descent (f 0 + 1)
  omega

/-- Histories with at most one coordinate: the root `∅` and the two alternatives `{i}`. -/
abbrev Alternatives := { s : Finset (Fin 2) // s.card ≤ 1 }

/-- The root. -/
def root : Alternatives := ⟨∅, by decide⟩

/-- The alternative `{i}`. -/
def branch (i : Fin 2) : Alternatives := ⟨{i}, by simp⟩

/-- The birth arrow into an alternative. -/
def toBranch (i : Fin 2) : root ⟶ branch i := homOfLE (Finset.empty_subset _)

/-- Each alternative records its own label. -/
abbrev labels : Alternatives ⥤ Type := (Functor.const _).obj (Fin 2)

theorem branches_meet {i j : Fin 2} {z : Alternatives} (left : branch i ⟶ z)
    (right : branch j ⟶ z) : i = j :=
  Finset.card_le_one.mp z.2 i ((leOfHom left : ({i} : Finset (Fin 2)) ⊆ z.1)
    (Finset.mem_singleton_self i)) j
    ((leOfHom right : ({j} : Finset (Fin 2)) ⊆ z.1) (Finset.mem_singleton_self j))

/-- Level 3 does not give level 4: births on two alternatives glue to a section by `birthEquiv`,
but no history extends both alternatives. -/
theorem alternatives_section_no_run :
    (∃ s : BirthSection labels toBranch, ∀ i, s.eval i = i) ∧
      ¬ ∃ z : Alternatives, Nonempty (branch a ⟶ z) ∧ Nonempty (branch b ⟶ z) := by
  have compatible : BirthsCompatible (B := labels) toBranch id := by
    intro _ _ _ left right _
    exact branches_meet left right
  refine ⟨⟨birthEquiv toBranch ⟨id, compatible⟩,
    fun i => birthEquiv_eval (B := labels) toBranch ⟨id, compatible⟩ i⟩, ?_⟩
  rintro ⟨z, ⟨left⟩, ⟨right⟩⟩
  exact absurd (branches_meet left right) (by decide)

/-- Runs that halt: some step reports `true`. -/
def Halts (s : ℕ → Bool) : Prop := ∃ n, s n = true

/-- Every waiting prefix extends to a halting run; the waiting limit does not halt. -/
theorem waiting_limit_excluded :
    (∀ N, ∃ s, Halts s ∧ ∀ n < N, s n = false) ∧ ¬ Halts fun _ => false := by
  refine ⟨fun N => ⟨fun n => decide (N ≤ n), ⟨N, by simp⟩, fun n lt => by simpa using lt⟩, ?_⟩
  rintro ⟨n, h⟩
  exact Bool.false_ne_true h

/-- A per-run choice exists for every revealed bit; no choice made before the bit fits both. -/
theorem per_run_not_strategy :
    (∀ bit : Bool, ∃ c : Bool, c = bit) ∧ ¬ ∃ c : Bool, ∀ bit : Bool, c = bit := by
  decide

/-! ## Compatible seeds and FL -/

/-- The quotient sends `r → p → q` onto `r → P`; the edge `p → q` collapses. -/
def collapse : Fin 3 → Fin 2 := fun i => ⟨min i.val 1, by omega⟩

theorem collapse_monotone : Monotone collapse := fun _ _ le =>
  Fin.mk_le_mk.mpr (min_le_min_right 1 (Fin.le_def.mp le))

/-- The quotient functor. -/
abbrev quotient : Fin 3 ⥤ Fin 2 := collapse_monotone.functor

instance epiFin3 {x y : Fin 3} (f : x ⟶ y) : Epi f := ⟨fun _ _ _ => Subsingleton.elim _ _⟩

instance epiFin2 {x y : Fin 2} (f : x ⟶ y) : Epi f := ⟨fun _ _ _ => Subsingleton.elim _ _⟩

/-- The birth targets: `p` and `q`. -/
def target (i : Fin 2) : Fin 3 := ⟨i.val + 1, by omega⟩

/-- The births from `r`. -/
def birthAt (i : Fin 2) : (⟨0, by decide⟩ : Fin 3) ⟶ target i :=
  homOfLE (Fin.mk_le_mk.mpr (Nat.zero_le _))

/-- The births in the quotient. -/
abbrev quotientBirth (i : Fin 2) := quotient.map (birthAt i)

/-- The constant Boolean diagram on the quotient. -/
abbrev bits : Fin 2 ⥤ Type := (Functor.const _).obj Bool

/-- FL fails for the later birth: a quotient factorization at `p` has no lift `q → p`. -/
theorem collapsed_not_lift : ¬ FactorizationLift quotient (birthAt b) := by
  intro lift
  obtain ⟨l, -, -⟩ := lift ⟨1, by decide⟩ (homOfLE (by decide)) (homOfLE (by decide))
    (Subsingleton.elim _ _)
  exact absurd (leOfHom l) (by decide)

/-- With compatible seeds the original and quotient supports agree at every history. -/
theorem collapsed_compatible_agree (v : Fin 2 → Bool)
    (compatible : BirthsCompatible (B := bits) quotientBirth v) :
    (unionDelayed (B := bits) quotientBirth v).precompose quotient =
      unionDelayed (B := quotient ⋙ bits) birthAt v := by
  have same : v a = v b := compatible a b _ (𝟙 _) (homOfLE (by decide)) (Subsingleton.elim _ _)
  have reach : ∀ (z : Fin 3) (i : Fin 2), collapse (target i) ≤ collapse z → target a ≤ z := by
    decide
  apply Behavior.ext_mem
  intro z g x
  refine (mem_unionDelayed (B := bits) quotientBirth v (quotient.map g) x).trans
    (Iff.trans ?_ (mem_unionDelayed (B := quotient ⋙ bits) birthAt v g x).symm)
  constructor
  · rintro ⟨i, k, -, rfl⟩
    refine ⟨a, homOfLE (reach z i (leOfHom k)), Subsingleton.elim _ _, ?_⟩
    change v a = v i
    fin_cases i
    · rfl
    · exact same
  · rintro ⟨i, k, -, rfl⟩
    exact ⟨i, quotient.map k, Subsingleton.elim _ _, rfl⟩

/-- The seed `false` at `p` and `true` at `q`. -/
def seedsApart (i : Fin 2) : Bool := decide (i = b)

/-- With incompatible seeds the supports differ at `r → p`. -/
theorem collapsed_incompatible_differs :
    (unionDelayed (B := bits) quotientBirth seedsApart).precompose quotient ≠
      unionDelayed (B := quotient ⋙ bits) birthAt seedsApart := by
  intro same
  have member : true ∈ ((unionDelayed (B := bits) quotientBirth seedsApart).precompose
      quotient).app (homOfLE (by decide) : (⟨0, by decide⟩ : Fin 3) ⟶ ⟨1, by decide⟩) :=
    (mem_unionDelayed (B := bits) quotientBirth seedsApart _ _).mpr
      ⟨b, (homOfLE (by decide) : quotient.obj (target b) ⟶ quotient.obj ⟨1, by decide⟩),
        Subsingleton.elim _ _, rfl⟩
  rw [same] at member
  obtain ⟨i, k, -, value⟩ := (mem_unionDelayed (B := quotient ⋙ bits) birthAt seedsApart _ _).mp
    member
  have early : ∀ i : Fin 2, target i ≤ ⟨1, by decide⟩ → seedsApart i = true → False := by
    decide
  exact early i (leOfHom k) value

end Minerva.Experiments.FutureEvidence.ProfileScopeRestrictionExamples

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileScopeRestrictionExamples.flat' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileScopeRestrictionExamples.flat

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileScopeRestrictionExamples.edge' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileScopeRestrictionExamples.edge

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileScopeRestrictionExamples.a' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileScopeRestrictionExamples.a

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileScopeRestrictionExamples.b' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileScopeRestrictionExamples.b

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileScopeRestrictionExamples.a_ne_b' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileScopeRestrictionExamples.a_ne_b

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileScopeRestrictionExamples.flat_map' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileScopeRestrictionExamples.flat_map

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileScopeRestrictionExamples.late' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileScopeRestrictionExamples.late

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileScopeRestrictionExamples.always' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileScopeRestrictionExamples.always

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileScopeRestrictionExamples.silent' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileScopeRestrictionExamples.silent

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileScopeRestrictionExamples.emitA' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileScopeRestrictionExamples.emitA

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileScopeRestrictionExamples.late_persistent' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileScopeRestrictionExamples.late_persistent

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileScopeRestrictionExamples.late_generated' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileScopeRestrictionExamples.late_generated

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileScopeRestrictionExamples.persistence_not_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileScopeRestrictionExamples.persistence_not_exact

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileScopeRestrictionExamples.a1_not_necessary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileScopeRestrictionExamples.a1_not_necessary

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileScopeRestrictionExamples.a3_inherited_omitted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileScopeRestrictionExamples.a3_inherited_omitted

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileScopeRestrictionExamples.drop' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileScopeRestrictionExamples.drop

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileScopeRestrictionExamples.addB' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileScopeRestrictionExamples.addB

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileScopeRestrictionExamples.a4_not_necessary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileScopeRestrictionExamples.a4_not_necessary

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileScopeRestrictionExamples.grown' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileScopeRestrictionExamples.grown

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileScopeRestrictionExamples.l2_needs_exact_transport' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileScopeRestrictionExamples.l2_needs_exact_transport

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileScopeRestrictionExamples.endpoint_projection' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileScopeRestrictionExamples.endpoint_projection

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileScopeRestrictionExamples.self' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileScopeRestrictionExamples.self

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileScopeRestrictionExamples.bornFirst' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileScopeRestrictionExamples.bornFirst

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileScopeRestrictionExamples.growth_needs_backfill' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileScopeRestrictionExamples.growth_needs_backfill

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileScopeRestrictionExamples.identity_change_breaks_s1' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileScopeRestrictionExamples.identity_change_breaks_s1

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileScopeRestrictionExamples.never_not_finite' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileScopeRestrictionExamples.never_not_finite

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileScopeRestrictionExamples.upper' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileScopeRestrictionExamples.upper

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileScopeRestrictionExamples.upper_no_section' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileScopeRestrictionExamples.upper_no_section

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileScopeRestrictionExamples.k1_chain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileScopeRestrictionExamples.k1_chain

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileScopeRestrictionExamples.decreasing_every_depth' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileScopeRestrictionExamples.decreasing_every_depth

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileScopeRestrictionExamples.decreasing_no_path' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileScopeRestrictionExamples.decreasing_no_path

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileScopeRestrictionExamples.Alternatives' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileScopeRestrictionExamples.Alternatives

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileScopeRestrictionExamples.root' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileScopeRestrictionExamples.root

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileScopeRestrictionExamples.branch' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileScopeRestrictionExamples.branch

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileScopeRestrictionExamples.toBranch' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileScopeRestrictionExamples.toBranch

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileScopeRestrictionExamples.labels' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileScopeRestrictionExamples.labels

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileScopeRestrictionExamples.branches_meet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileScopeRestrictionExamples.branches_meet

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileScopeRestrictionExamples.alternatives_section_no_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileScopeRestrictionExamples.alternatives_section_no_run

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileScopeRestrictionExamples.Halts' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileScopeRestrictionExamples.Halts

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileScopeRestrictionExamples.waiting_limit_excluded' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileScopeRestrictionExamples.waiting_limit_excluded

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileScopeRestrictionExamples.per_run_not_strategy' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileScopeRestrictionExamples.per_run_not_strategy

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileScopeRestrictionExamples.collapse' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileScopeRestrictionExamples.collapse

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileScopeRestrictionExamples.collapse_monotone' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileScopeRestrictionExamples.collapse_monotone

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileScopeRestrictionExamples.quotient' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileScopeRestrictionExamples.quotient

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileScopeRestrictionExamples.epiFin3' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileScopeRestrictionExamples.epiFin3

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileScopeRestrictionExamples.epiFin2' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileScopeRestrictionExamples.epiFin2

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileScopeRestrictionExamples.target' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileScopeRestrictionExamples.target

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileScopeRestrictionExamples.birthAt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileScopeRestrictionExamples.birthAt

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileScopeRestrictionExamples.quotientBirth' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileScopeRestrictionExamples.quotientBirth

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileScopeRestrictionExamples.bits' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileScopeRestrictionExamples.bits

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileScopeRestrictionExamples.collapsed_not_lift' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileScopeRestrictionExamples.collapsed_not_lift

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileScopeRestrictionExamples.collapsed_compatible_agree' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileScopeRestrictionExamples.collapsed_compatible_agree

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileScopeRestrictionExamples.seedsApart' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileScopeRestrictionExamples.seedsApart

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileScopeRestrictionExamples.collapsed_incompatible_differs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileScopeRestrictionExamples.collapsed_incompatible_differs
