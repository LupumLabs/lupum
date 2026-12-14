import MinervaOrder.NameConstraints
import MinervaOrder.SpineReplacement

/-!
# Strong replacement families over name worlds

Action templates carry fixed name registers. Receive templates are already
instantiated, not binders. Every obligation is a positive cover; acceptance
preserves the existing instantaneous observer and literal-terminal result.
-/

namespace MinervaOrder.OpenReplacement

open NameConstraints Spine

variable {N M S A P O : Type*}

inductive Action (N A : Type*)
  | tau
  | visible (label : A)
  | output (channel payload : N)
  | input (channel expected : N)
  deriving DecidableEq, Repr

namespace Action

def map (f : N → M) : Action N A → Action M A
  | .tau => .tau
  | .visible a => .visible a
  | .output c v => .output (f c) (f v)
  | .input c v => .input (f c) (f v)

def interpret (W : World N) : Action N A → Action (Quotient W.setoid) A :=
  map (Quotient.mk W.setoid)

def equalGuard [DecidableEq A] : Action N A → Action N A → Guard N
  | .tau, .tau => [[]]
  | .visible a, .visible b => if a = b then [[]] else []
  | .output c v, .output d w | .input c v, .input d w => [[.equal c d, .equal v w]]
  | _, _ => []

theorem forces_equalGuard [DecidableEq A] (W : World N) (a b : Action N A) :
    Guard.Forces W (equalGuard a b) ↔ interpret W a = interpret W b := by
  cases a <;> cases b <;>
    simp [equalGuard, Guard.Forces, Clause.Forces, Atom.Forces, interpret, map,
      Quotient.eq, World.setoid]

theorem equalGuard_map [DecidableEq A] (f : N → M) (a b : Action N A) :
    equalGuard (a.map f) (b.map f) = Guard.map f (equalGuard a b) := by
  cases a <;> cases b <;> simp [equalGuard, map, Guard.map, Atom.map, apply_ite]

end Action

structure Edge (N S A : Type*) where
  guard : Guard N
  action : Action N A
  target : S

structure Graph (N S A : Type*) where
  outgoing : S → List (Edge N S A)

def Edge.map (f : N → M) (e : Edge N S A) : Edge M S A :=
  ⟨Guard.map f e.guard, e.action.map f, e.target⟩

def Graph.map (f : N → M) (G : Graph N S A) : Graph M S A :=
  ⟨fun s => List.map (Edge.map f) (G.outgoing s)⟩

def Graph.system (G : Graph N S A) (W : World N) : LTS S (Action (Quotient W.setoid) A) where
  step s a t := ∃ e ∈ G.outgoing s,
    Guard.Forces W e.guard ∧ e.action.interpret W = a ∧ e.target = t

structure Candidate (N S : Type*) where
  relation : S → S → Guard N

def Candidate.map (f : N → M) (C : Candidate N S) : Candidate M S :=
  ⟨fun s t => Guard.map f (C.relation s t)⟩

def Candidate.Related (C : Candidate N S) (W : World N) (s t : S) : Prop :=
  Guard.Forces W (C.relation s t)

def matchGuard [DecidableEq A] (G : Graph N S A) (C : Candidate N S)
    (e : Edge N S A) (t : S) : Guard N :=
  (G.outgoing t).flatMap fun f =>
    Guard.and f.guard (Guard.and (Action.equalGuard e.action f.action)
      (C.relation e.target f.target))

theorem matchGuard_map [DecidableEq A] (f : N → M) (G : Graph N S A) (C : Candidate N S)
    (e : Edge N S A) (t : S) :
    matchGuard (G.map f) (C.map f) (e.map f) t = Guard.map f (matchGuard G C e t) := by
  simp only [matchGuard, Graph.map, Candidate.map, List.flatMap_map,
    Edge.map, Action.equalGuard_map, Guard.map_flatMap, Guard.map_and]

theorem forces_matches [DecidableEq A] (G : Graph N S A) (C : Candidate N S)
    (W : World N) (e : Edge N S A) (t : S) :
    Guard.Forces W (matchGuard G C e t) ↔
      ∃ f ∈ G.outgoing t, Guard.Forces W f.guard ∧
        e.action.interpret W = f.action.interpret W ∧ C.Related W e.target f.target := by
  constructor
  · rintro ⟨c, hc, hw⟩
    obtain ⟨f, hf, hc⟩ := List.mem_flatMap.mp hc
    have h := (Guard.forces_and W _ _).mp ⟨c, hc, hw⟩
    have k := (Guard.forces_and W _ _).mp h.2
    exact ⟨f, hf, h.1, (Action.forces_equalGuard W _ _).mp k.1, k.2⟩
  · rintro ⟨f, hf, hg, ha, hr⟩
    obtain ⟨c, hc, hw⟩ := (Guard.forces_and W _ _).mpr
      ⟨hg, (Guard.forces_and W _ _).mpr ⟨(Action.forces_equalGuard W _ _).mpr ha, hr⟩⟩
    exact ⟨c, List.mem_flatMap.mpr ⟨f, hf, hc⟩, hw⟩

def colorGuard [DecidableEq P] [DecidableEq O] (observe : Observation S P O)
    (s t : S) : Guard N :=
  if observe.state s = observe.state t ∧ observe.result s = observe.result t then [[]] else []

theorem forces_colorGuard [DecidableEq P] [DecidableEq O] (observe : Observation S P O)
    (W : World N) (s t : S) :
    Guard.Forces W (colorGuard observe s t) ↔
      observe.state s = observe.state t ∧ observe.result s = observe.result t := by
  simp only [colorGuard]
  split <;> simp_all [Guard.Forces, Clause.Forces]

/-- Results agree at every related pair, a conservative strengthening of the spine. -/
structure Valid [DecidableEq A] [DecidableEq P] [DecidableEq O]
    (G : Graph N S A) (observe : Observation S P O) (C : Candidate N S) : Prop where
  reflexive : ∀ s, Guard.Covers [[]] (C.relation s s)
  symmetric : ∀ s t, Guard.Covers (C.relation s t) (C.relation t s)
  transitive : ∀ s t u,
    Guard.Covers (Guard.and (C.relation s t) (C.relation t u)) (C.relation s u)
  colors : ∀ s t, Guard.Covers (C.relation s t) (colorGuard observe s t)
  steps : ∀ s t e, e ∈ G.outgoing s →
    Guard.Covers (Guard.and (C.relation s t) e.guard) (matchGuard G C e t)

namespace Valid

variable [DecidableEq A] [DecidableEq P] [DecidableEq O]
  {G : Graph N S A} {observe : Observation S P O} {C : Candidate N S}

theorem equivalence (h : Valid G observe C) (W : World N) : Equivalence (C.Related W) := by
  refine ⟨fun s => h.reflexive s W (Guard.forces_true W),
    fun hr => h.symmetric _ _ W hr, ?_⟩
  intro s t u hst htu
  exact h.transitive s t u W ((Guard.forces_and W _ _).mpr ⟨hst, htu⟩)

theorem simulation (h : Valid G observe C) (W : World N) :
    Simulation (G.system W) (G.system W) (C.Related W) := by
  rintro s t hr a s' ⟨e, he, hg, rfl, rfl⟩
  obtain ⟨f, hf, hfg, ha, ht⟩ := (forces_matches G C W e t).mp
    (h.steps s t e he W ((Guard.forces_and W _ _).mpr ⟨hr, hg⟩))
  exact ⟨f.target, ⟨f, hf, hfg, ha.symm, rfl⟩, ht⟩

theorem replacement (h : Valid G observe C) (W : World N) :
    StrongReplacement (G.system W) (G.system W) observe observe (C.Related W) := by
  refine ⟨⟨h.simulation W, ?_⟩, ?_, ?_⟩
  · intro t s hr a t' ht
    obtain ⟨s', hs, hr'⟩ := h.simulation W ((h.equivalence W).symm hr) ht
    exact ⟨s', hs, (h.equivalence W).symm hr'⟩
  · intro s t hr
    exact ((forces_colorGuard observe W s t).mp (h.colors s t W hr)).1
  · intro s t hr _
    exact ((forces_colorGuard observe W s t).mp (h.colors s t W hr)).2

/-- Observation values remain fixed templates; this is not a mobile archive map. -/
theorem map (h : Valid G observe C) (f : N → M) : Valid (G.map f) observe (C.map f) := by
  constructor
  · intro s
    simpa only [Candidate.map, Guard.map, List.map_cons, List.map_nil] using
      (h.reflexive s).map f
  · intro s t
    exact (h.symmetric s t).map f
  · intro s t u
    simpa only [Candidate.map, Guard.map_and] using (h.transitive s t u).map f
  · intro s t
    have hc := (h.colors s t).map f
    simpa only [Candidate.map, colorGuard, apply_ite, Guard.map, List.map_cons,
      List.map_nil] using hc
  · intro s t e he
    change e ∈ List.map (Edge.map f) (G.outgoing s) at he
    obtain ⟨source, hs, rfl⟩ := List.mem_map.mp he
    rw [matchGuard_map]
    simpa only [Candidate.map, Edge.map, Guard.map_and] using (h.steps s t source hs).map f

end Valid

theorem Candidate.Related.refines {C : Candidate N S} {W V : World N}
    (h : W.Refines V) {s t : S} (hr : C.Related W s t) : C.Related V s t :=
  Guard.forces_mono h hr

/-- The caller fixes both roots and the admitted worlds. -/
structure Accepted [DecidableEq A] [DecidableEq P] [DecidableEq O]
    (G : Graph N S A) (observe : Observation S P O) (C : Candidate N S)
    (assumption : Guard N) (left right : S) : Prop where
  valid : Valid G observe C
  inhabited : ∃ W, Guard.Forces W assumption
  roots : Guard.Covers assumption (C.relation left right)

theorem Accepted.outcomes_eq [DecidableEq A] [DecidableEq P] [DecidableEq O]
    {G : Graph N S A} {observe : Observation S P O} {C : Candidate N S}
    {assumption : Guard N} {left right : S} (h : Accepted G observe C assumption left right)
    (W : World N) (hw : Guard.Forces W assumption) :
    (G.system W).outcomes observe.result left = (G.system W).outcomes observe.result right :=
  (h.valid.replacement W).outcomes_eq (h.roots W hw)

theorem Accepted.map [DecidableEq A] [DecidableEq P] [DecidableEq O]
    {G : Graph N S A} {observe : Observation S P O} {C : Candidate N S}
    {assumption : Guard N} {left right : S} (h : Accepted G observe C assumption left right)
    (f : N → M) (inhabited : ∃ W, Guard.Forces W (Guard.map f assumption)) :
    Accepted (G.map f) observe (C.map f) (Guard.map f assumption) left right :=
  ⟨h.valid.map f, inhabited, h.roots.map f⟩

end MinervaOrder.OpenReplacement

/-- info: 'MinervaOrder.OpenReplacement.Action.forces_equalGuard' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OpenReplacement.Action.forces_equalGuard

/-- info: 'MinervaOrder.OpenReplacement.Action.equalGuard_map' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.OpenReplacement.Action.equalGuard_map

/-- info: 'MinervaOrder.OpenReplacement.matchGuard_map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OpenReplacement.matchGuard_map

/-- info: 'MinervaOrder.OpenReplacement.forces_matches' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OpenReplacement.forces_matches

/-- info: 'MinervaOrder.OpenReplacement.forces_colorGuard' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OpenReplacement.forces_colorGuard

/-- info: 'MinervaOrder.OpenReplacement.Valid.equivalence' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OpenReplacement.Valid.equivalence

/-- info: 'MinervaOrder.OpenReplacement.Valid.simulation' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OpenReplacement.Valid.simulation

/-- info: 'MinervaOrder.OpenReplacement.Valid.replacement' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OpenReplacement.Valid.replacement

/-- info: 'MinervaOrder.OpenReplacement.Valid.map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OpenReplacement.Valid.map

/-- info: 'MinervaOrder.OpenReplacement.Candidate.Related.refines' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.OpenReplacement.Candidate.Related.refines

/-- info: 'MinervaOrder.OpenReplacement.Accepted.outcomes_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OpenReplacement.Accepted.outcomes_eq

/-- info: 'MinervaOrder.OpenReplacement.Accepted.map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OpenReplacement.Accepted.map
