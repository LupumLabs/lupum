import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

namespace MinervaOrder.FiniteEvidence

/-- Each finite witness retains its outcome index. -/
def pair {A : Type u} {R : A → Type v} (S : Finset A) (f : ∀ a, Finset (R a)) :
    Finset (Sigma R) := S.sigma f

theorem mem_pair {A : Type u} {R : A → Type v} (S : Finset A)
    (f : ∀ a, Finset (R a)) (a : A) (r : R a) :
    Sigma.mk a r ∈ pair S f ↔ a ∈ S ∧ r ∈ f a := by
  simp [pair]

theorem projection {A : Type u} [DecidableEq A] {R : A → Type v}
    (S : Finset A) (f : ∀ a, Finset (R a)) :
    (pair S f).image Sigma.fst = S.filter (fun a => (f a).Nonempty) := by
  ext a
  simp [pair, Finset.Nonempty]

theorem projection_eq_iff {A : Type u} [DecidableEq A] {R : A → Type v}
    (S : Finset A) (f : ∀ a, Finset (R a)) :
    (pair S f).image Sigma.fst = S ↔ ∀ a ∈ S, (f a).Nonempty := by
  rw [projection, Finset.filter_eq_self]

theorem pair_bind {I : Type u} {A : Type v} [DecidableEq A]
    {R : A → Type w} [DecidableEq (Sigma R)]
    (S : Finset I) (g : I → Finset A) (f : ∀ a, Finset (R a)) :
    pair (S.biUnion g) f = S.biUnion (fun i => pair (g i) f) := by
  ext p
  rcases p with ⟨a, r⟩
  simp only [mem_pair, Finset.mem_biUnion]
  constructor
  · rintro ⟨⟨i, hi, ha⟩, hr⟩
    exact ⟨i, hi, ha, hr⟩
  · rintro ⟨i, hi, ha, hr⟩
    exact ⟨⟨i, hi, ha⟩, hr⟩

theorem all_pair_iff {A : Type u} {R : A → Type v} (S : Finset A)
    (f : ∀ a, Finset (R a)) (P : ∀ a, R a → Prop) :
    (∀ p ∈ pair S f, P p.1 p.2) ↔ ∀ a ∈ S, ∀ r ∈ f a, P a r := by
  constructor
  · intro h a ha r hr
    exact h ⟨a, r⟩ ((mem_pair S f a r).mpr ⟨ha, hr⟩)
  · intro h p hp
    obtain ⟨ha, hr⟩ := (mem_pair S f p.1 p.2).mp hp
    exact h p.1 ha p.2 hr

/-- Erased universal specifications require coverage of the source outcomes. -/
theorem all_outcomes_iff {A : Type u} {R : A → Type v} (S : Finset A)
    (f : ∀ a, Finset (R a)) (covered : ∀ a ∈ S, (f a).Nonempty) (P : A → Prop) :
    (∀ p ∈ pair S f, P p.1) ↔ ∀ a ∈ S, P a := by
  rw [all_pair_iff S f (fun a _ => P a)]
  constructor
  · intro h a ha
    obtain ⟨r, hr⟩ := covered a ha
    exact h a ha r hr
  · intro h a ha _ _
    exact h a ha

theorem card_pair {A : Type u} {R : A → Type v} (S : Finset A)
    (f : ∀ a, Finset (R a)) : (pair S f).card = ∑ a ∈ S, (f a).card :=
  Finset.card_sigma S f

theorem empty_fibre_drops_outcome :
    (pair ({false, true} : Finset Bool)
      (fun b => if b then ({()} : Finset Unit) else ∅)).image Sigma.fst = {true} := by
  decide

theorem distinct_witnesses :
    (pair ({()} : Finset Unit) (fun _ => ({false, true} : Finset Bool))).card = 2 := by
  decide

end MinervaOrder.FiniteEvidence


/-- info: 'MinervaOrder.FiniteEvidence.mem_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FiniteEvidence.mem_pair

/-- info: 'MinervaOrder.FiniteEvidence.projection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FiniteEvidence.projection

/-- info: 'MinervaOrder.FiniteEvidence.projection_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FiniteEvidence.projection_eq_iff

/-- info: 'MinervaOrder.FiniteEvidence.pair_bind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FiniteEvidence.pair_bind

/-- info: 'MinervaOrder.FiniteEvidence.all_pair_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FiniteEvidence.all_pair_iff

/-- info: 'MinervaOrder.FiniteEvidence.all_outcomes_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FiniteEvidence.all_outcomes_iff

/-- info: 'MinervaOrder.FiniteEvidence.card_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FiniteEvidence.card_pair

/-- info: 'MinervaOrder.FiniteEvidence.empty_fibre_drops_outcome' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FiniteEvidence.empty_fibre_drops_outcome

/-- info: 'MinervaOrder.FiniteEvidence.distinct_witnesses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FiniteEvidence.distinct_witnesses
