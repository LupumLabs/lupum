import Minerva.Transition.OpenLanguage

set_option autoImplicit false

/-! Bisimulation of the underlying `MinervaOrder.Spine.LTS` gives equal open languages of
`Transition.OpenLanguage`; a bisimulation that also preserves marks gives equal marked
languages. The converse fails (`OpenLanguageSpineExamples`): bisimilarity is a strictly
stronger sufficient condition than language equality. `Apart` refutes bisimilarity only.
A language difference implies `Apart`, but `Apart` does not imply a language difference,
so it is never a certificate of non-exactness.

A bisimulation also carries the premises Receptiveness, inputs at
cuts, silent progress, and marked terminals transport along a bisimulation with one input
predicate that relates marked left states only to marked right states; finite branching
transports when each related right state is a function of the left state. A mark map
relates the marked languages of systems with different mark types. -/

namespace Minerva.Integration.OpenLanguageSpine

open MinervaOrder.Spine Minerva.Transition.OpenLanguage

universe u v w x y

variable {S : Type u} {S' : Type w} {A : Type v} {M : Type x} {M' : Type y}

/-- A simulation of the underlying systems carries each reach to a related reach on the
same retained word. -/
theorem reach_of_simulation {X : System S A M} {Y : System S' A M'} {R : S → S' → Prop}
    (h : Simulation X.lts Y.lts R) {p : S} {q : S'} (hpq : R p q) {w : List A} {p' : S}
    (hr : X.Reach p w p') : ∃ q', Y.Reach q w q' ∧ R p' q' := by
  induction hr with
  | nil => exact ⟨q, .nil, hpq⟩
  | silent _ hs ih =>
    obtain ⟨q1, hq1, hr1⟩ := ih
    obtain ⟨q2, hs2, hr2⟩ := h hr1 hs
    exact ⟨q2, .silent hq1 hs2, hr2⟩
  | letter _ hs ih =>
    obtain ⟨q1, hq1, hr1⟩ := ih
    obtain ⟨q2, hs2, hr2⟩ := h hr1 hs
    exact ⟨q2, .letter hq1 hs2, hr2⟩

/-- Bisimilar states of the underlying systems have equal open languages. -/
theorem openLanguagesEqual_of_bisimilar {X : System S A M} {Y : System S' A M'} {p : S}
    {q : S'} (h : Bisimilar X.lts Y.lts p q) : OpenLanguagesEqual X p Y q := by
  obtain ⟨R, hR, hpq⟩ := h
  intro w
  constructor
  · rintro ⟨p', hp'⟩
    obtain ⟨q', hq', -⟩ := reach_of_simulation hR.1 hpq hp'
    exact ⟨q', hq'⟩
  · rintro ⟨q', hq'⟩
    obtain ⟨p', hp', -⟩ := reach_of_simulation (R := flip R) hR.2 hpq hq'
    exact ⟨p', hp'⟩

/-- A bisimulation that preserves marks gives equal marked languages at related states. -/
theorem markedLanguagesEqual_of_bisimulation {X : System S A M} {Y : System S' A M}
    {R : S → S' → Prop} (hR : Bisimulation X.lts Y.lts R)
    (hmark : ∀ p q, R p q → X.mark p = Y.mark q) {p : S} {q : S'} (hpq : R p q) :
    MarkedLanguagesEqual X p Y q := by
  intro w m
  constructor
  · rintro ⟨p', hp', ht, hm⟩
    obtain ⟨q', hq', hr⟩ := reach_of_simulation hR.1 hpq hp'
    exact ⟨q', hq', (hR.terminal_iff hr).mp ht, (hmark p' q' hr) ▸ hm⟩
  · rintro ⟨q', hq', ht, hm⟩
    obtain ⟨p', hp', hr⟩ := reach_of_simulation (R := flip R) hR.2 hpq hq'
    exact ⟨p', hp', (hR.terminal_iff hr).mpr ht, (hmark p' q' hr).symm ▸ hm⟩

/-- A bisimulation that maps marks along `f` relates the marked languages through `f`: the
right side stops after `w` with a mark exactly when the left side stops after `w` with a
preimage. -/
theorem marked_map_iff_of_bisimulation {X : System S A M} {Y : System S' A M'}
    {R : S → S' → Prop} (hR : Bisimulation X.lts Y.lts R) (f : M → M')
    (hmark : ∀ p q, R p q → (X.mark p).map f = Y.mark q) {p : S} {q : S'} (hpq : R p q)
    (w : List A) (m' : M') : Y.Marked q w m' ↔ ∃ m, f m = m' ∧ X.Marked p w m := by
  constructor
  · rintro ⟨q', hq', ht, hm⟩
    obtain ⟨p', hp', hr⟩ := reach_of_simulation (R := flip R) hR.2 hpq hq'
    have hf := hmark p' q' hr
    rw [hm] at hf
    obtain ⟨m, hm', rfl⟩ := Option.map_eq_some_iff.mp hf
    exact ⟨m, rfl, p', hp', (hR.terminal_iff hr).mpr ht, hm'⟩
  · rintro ⟨m, rfl, p', hp', ht, hm⟩
    obtain ⟨q', hq', hr⟩ := reach_of_simulation hR.1 hpq hp'
    refine ⟨q', hq', (hR.terminal_iff hr).mp ht, ?_⟩
    rw [← hmark p' q' hr, hm, Option.map_some]

/-- Finite branching transports along a bisimulation whose related right states are a
function of the left state. -/
theorem finiteBranching_of_bisimulation {X : System S A M} {Y : System S' A M'}
    {R : S → S' → Prop} (hR : Bisimulation X.lts Y.lts R) (g : S → S')
    (hg : ∀ p q, R p q → q = g p) {st : S} {st' : S'} (hst : R st st')
    (hX : X.FiniteBranching st) : Y.FiniteBranching st' := by
  intro w q hq l
  obtain ⟨p, hp, hpq⟩ := reach_of_simulation (R := flip R) hR.2 hst hq
  refine ((hX w p hp l).image g).subset fun q' hs => ?_
  obtain ⟨p', hs', hr⟩ := hR.2 hpq hs
  exact ⟨p', hs', (hg p' q' hr).symm⟩

/-- Along a bisimulation with one input predicate whose right states have a mark where the
left states have one, the premises transport from the left system to
the right one. Finite branching does not transport along every bisimulation, so it is a
hypothesis here; `finiteBranching_of_bisimulation` gives it in one case. -/
theorem wellFormed_of_bisimulation {X : System S A M} {Y : System S' A M'}
    {R : S → S' → Prop} (hR : Bisimulation X.lts Y.lts R) (hin : ∀ a, X.input a ↔ Y.input a)
    (hmark : ∀ p q, R p q → (X.mark p).isSome → (Y.mark q).isSome)
    {legal : List A → A → Prop} {st : S} {st' : S'} (hst : R st st')
    (hX : X.WellFormed legal st) (hb : Y.FiniteBranching st') : Y.WellFormed legal st' := by
  have back : ∀ {w q}, Y.Reach st' w q → ∃ p, X.Reach st w p ∧ R p q := fun hq =>
    reach_of_simulation (R := flip R) hR.2 hst hq
  have quiet : ∀ {p q}, R p q → Y.Quiescent q → X.Quiescent p := fun hpq hq p' hs => by
    obtain ⟨q', hs', -⟩ := hR.1 hpq hs
    exact hq q' hs'
  have quiet' : ∀ {p q}, R p q → X.Quiescent p → Y.Quiescent q := fun hpq hp q' hs => by
    obtain ⟨p', hs', -⟩ := hR.2 hpq hs
    exact hp p' hs'
  have enables : ∀ {p q} a, R p q → (X.Enables p a ↔ Y.Enables q a) := fun a hpq =>
    ⟨fun ⟨p', hs⟩ => by
      obtain ⟨q', hs', -⟩ := hR.1 hpq hs
      exact ⟨q', hs'⟩,
    fun ⟨q', hs⟩ => by
      obtain ⟨p', hs', -⟩ := hR.2 hpq hs
      exact ⟨p', hs'⟩⟩
  have progress : ∀ p, X.silent.MustComplete p → ∀ q, R p q → Y.silent.MustComplete q := by
    intro p hp
    induction hp with
    | intro p _ ih =>
      intro q hpq
      refine Acc.intro q fun q' ⟨_, hs⟩ => ?_
      obtain ⟨p', hs', hr⟩ := hR.2 hpq hs
      exact ih p' ⟨(), hs'⟩ q' hr
  refine ⟨fun w q hq hquiet a => ?_, fun w q hq a ha hen => ?_, fun w q hq => ?_, hb,
    fun w q hq ht => ?_⟩
  · obtain ⟨p, hp, hpq⟩ := back hq
    rw [hX.receptive w p hp (quiet hpq hquiet) a, hin a, enables a hpq]
  · obtain ⟨p, hp, hpq⟩ := back hq
    exact quiet' hpq (hX.cuts w p hp a ((hin a).mpr ha) ((enables a hpq).mpr hen))
  · obtain ⟨p, hp, hpq⟩ := back hq
    exact progress p (hX.progress w p hp) q hpq
  · obtain ⟨p, hp, hpq⟩ := back hq
    exact hmark p q hpq (hX.marked w p hp ((hR.terminal_iff hpq).mpr ht))

/-- Different open languages give an apartness certificate. The converse fails. -/
theorem apart_of_not_openLanguagesEqual {X : System S A M} {Y : System S' A M'} {p : S}
    {q : S'} (h : ¬ OpenLanguagesEqual X p Y q) : Apart X.lts Y.lts p q :=
  (apart_iff_not_bisimilar X.lts Y.lts).mpr fun hb => h (openLanguagesEqual_of_bisimilar hb)

end Minerva.Integration.OpenLanguageSpine

/-- info: 'Minerva.Integration.OpenLanguageSpine.reach_of_simulation' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Integration.OpenLanguageSpine.reach_of_simulation

/-- info: 'Minerva.Integration.OpenLanguageSpine.openLanguagesEqual_of_bisimilar' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Integration.OpenLanguageSpine.openLanguagesEqual_of_bisimilar

/-- info: 'Minerva.Integration.OpenLanguageSpine.markedLanguagesEqual_of_bisimulation' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Integration.OpenLanguageSpine.markedLanguagesEqual_of_bisimulation

/-- info: 'Minerva.Integration.OpenLanguageSpine.apart_of_not_openLanguagesEqual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.OpenLanguageSpine.apart_of_not_openLanguagesEqual

/-- info: 'Minerva.Integration.OpenLanguageSpine.marked_map_iff_of_bisimulation' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.OpenLanguageSpine.marked_map_iff_of_bisimulation

/-- info: 'Minerva.Integration.OpenLanguageSpine.finiteBranching_of_bisimulation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.OpenLanguageSpine.finiteBranching_of_bisimulation

/-- info: 'Minerva.Integration.OpenLanguageSpine.wellFormed_of_bisimulation' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Integration.OpenLanguageSpine.wellFormed_of_bisimulation
