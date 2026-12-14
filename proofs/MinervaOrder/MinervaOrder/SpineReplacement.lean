import MinervaOrder.SpineProgress
import MinervaOrder.SpinePassage

/-!
# Observation-preserving strong replacement

Instantaneous observations and completed values have different obligations.
Sequential replacement retains phase, the actual payload, and joint results.
-/

namespace MinervaOrder.Spine

variable {S S' A B O P : Type*}

structure Observation (S P O : Type*) where
  state : S → P
  result : S → O

structure StrongReplacement (T : LTS S A) (U : LTS S' A)
    (left : Observation S P O) (right : Observation S' P O) (R : S → S' → Prop) : Prop where
  bisimulation : Bisimulation T U R
  state_eq : ∀ s t, R s t → left.state s = right.state t
  result_eq : ∀ s t, R s t → T.Terminal s → left.result s = right.result t

namespace StrongReplacement

variable {T : LTS S A} {U : LTS S' A} {left : Observation S P O}
  {right : Observation S' P O} {R : S → S' → Prop}

theorem refl (T : LTS S A) (observe : Observation S P O) :
    StrongReplacement T T observe observe Eq :=
  ⟨bisimulation_eq T, fun _ _ h => congrArg observe.state h,
    fun _ _ h _ => congrArg observe.result h⟩

theorem flip (h : StrongReplacement T U left right R) :
    StrongReplacement U T right left (fun t s => R s t) :=
  ⟨h.bisimulation.flip, fun _ _ hr => (h.state_eq _ _ hr).symm,
    fun _ _ hr ht => (h.result_eq _ _ hr ((h.bisimulation.terminal_iff hr).mpr ht)).symm⟩

private theorem outcomes_subset (h : StrongReplacement T U left right R) {s : S} {t : S'}
    (hr : R s t) : T.outcomes left.result s ⊆ U.outcomes right.result t := by
  rintro o ⟨z, hz, ht, heq⟩
  obtain ⟨z', hz', hr'⟩ := h.bisimulation.1.reach hr hz
  exact ⟨z', hz', (h.bisimulation.terminal_iff hr').mp ht,
    (h.result_eq _ _ hr' ht).symm.trans heq⟩

theorem outcomes_eq (h : StrongReplacement T U left right R) {s : S} {t : S'}
    (hr : R s t) : T.outcomes left.result s = U.outcomes right.result t :=
  Set.Subset.antisymm (h.outcomes_subset hr) (h.flip.outcomes_subset hr)

theorem relabel (h : StrongReplacement T U left right R) (labels : A → B) :
    StrongReplacement (T.relabel labels) (U.relabel labels) left right R :=
  ⟨h.bisimulation.relabel labels, h.state_eq,
    fun s t hr ht => h.result_eq s t hr ((T.relabel_terminal_iff labels s).mp ht)⟩

end StrongReplacement

namespace Passage

variable {R R' C Q V : Type*}

inductive Related (up : S → S' → Prop) (down : O → R → R' → Prop) :
    State S O R → State S' O R' → Prop
  | upstream {s t} (related : up s t) : Related up down (.upstream s) (.upstream t)
  | downstream {o s t} (related : down o s t) :
      Related up down (.downstream o s) (.downstream o t)

def observation (up : Observation S P O) (down : Observation R Q V) :
    Observation (State S O R) (P ⊕ (O × Q)) (Option (O × V)) where
  state
    | .upstream s => .inl (up.state s)
    | .downstream o s => .inr (o, down.state s)
  result := jointOutput down.result

variable {T : LTS S A} {T' : LTS S' A} {U : LTS R C} {U' : LTS R' C}
  {up : Observation S P O} {up' : Observation S' P O}
  {down : Observation R Q V} {down' : Observation R' Q V}
  {receive : O → R} {receive' : O → R'} {RA : S → S' → Prop} {RB : O → R → R' → Prop}

private theorem replacement_simulation
    (hA : StrongReplacement T T' up up' RA)
    (hB : ∀ o, Simulation U U' (RB o))
    (handoff : ∀ s t, RA s t → T.Terminal s → RB (up.result s)
      (receive (up.result s)) (receive' (up.result s))) :
    Simulation (system T U up.result receive) (system T' U' up'.result receive')
      (Related RA RB) := by
  intro p q hpq a p' hp
  cases hpq with
  | upstream hr =>
    cases hp with
    | upstream hs =>
      obtain ⟨t', ht, hr'⟩ := hA.bisimulation.1 hr hs
      exact ⟨.upstream t', .upstream ht, .upstream hr'⟩
    | handoff ht =>
      have heq := hA.result_eq _ _ hr ht
      refine ⟨_, .handoff ((hA.bisimulation.terminal_iff hr).mp ht), ?_⟩
      rw [← heq]
      exact .downstream (handoff _ _ hr ht)
  | downstream hr =>
    cases hp with
    | downstream hs =>
      obtain ⟨t', ht, hr'⟩ := hB _ hr hs
      exact ⟨.downstream _ t', .downstream ht, .downstream hr'⟩

theorem replacement
    (hA : StrongReplacement T T' up up' RA)
    (hB : ∀ o, StrongReplacement U U' down down' (RB o))
    (handoff : ∀ s t, RA s t → T.Terminal s → RB (up.result s)
      (receive (up.result s)) (receive' (up.result s))) :
    StrongReplacement (system T U up.result receive) (system T' U' up'.result receive')
      (observation up down) (observation up' down') (Related RA RB) := by
  refine ⟨⟨replacement_simulation hA (fun o => (hB o).bisimulation.1) handoff, ?_⟩, ?_, ?_⟩
  · have reverse := replacement_simulation hA.flip (fun o => (hB o).bisimulation.2)
      (receive := receive') (receive' := receive) (fun t s hr ht => by
        have hs := (hA.bisimulation.terminal_iff hr).mpr ht
        rw [← hA.result_eq _ _ hr hs]
        exact handoff s t hr hs)
    intro q p hpq a q' hq
    have hr : Related (fun t s => RA s t) (fun o t s => RB o s t) q p := by
      cases hpq with
      | upstream h => exact .upstream h
      | downstream h => exact .downstream h
    obtain ⟨p', hp, hr'⟩ := reverse hr hq
    refine ⟨p', hp, ?_⟩
    cases hr' with
    | upstream h => exact .upstream h
    | downstream h => exact .downstream h
  · intro p q hr
    cases hr with
    | upstream h => exact congrArg Sum.inl (hA.state_eq _ _ h)
    | downstream h => exact congrArg (fun v => Sum.inr (_, v)) ((hB _).state_eq _ _ h)
  · intro p q hr ht
    cases hr with
    | upstream h => exact False.elim (upstream_not_terminal _ ht)
    | downstream h =>
      exact congrArg (fun v => some (_, v))
        ((hB _).result_eq _ _ h ((downstream_terminal_iff _ _).mp ht))

end Passage

end MinervaOrder.Spine

/-- info: 'MinervaOrder.Spine.StrongReplacement.refl' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Spine.StrongReplacement.refl

/-- info: 'MinervaOrder.Spine.StrongReplacement.flip' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Spine.StrongReplacement.flip

/-- info: 'MinervaOrder.Spine.StrongReplacement.outcomes_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.StrongReplacement.outcomes_eq

/-- info: 'MinervaOrder.Spine.StrongReplacement.relabel' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Spine.StrongReplacement.relabel

/-- info: 'MinervaOrder.Spine.Passage.replacement' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Spine.Passage.replacement
