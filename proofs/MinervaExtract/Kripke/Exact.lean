import Kripke.Proofs

/-! Semantic adequacy is indexed by the callbacks and model instance used by the run.
    It does not assert callback totality, equality laws, or finite exhaustion.
    `Designated` adds a declared final predicate that the actual designation
    decides exactly; it does not assert that the predicate names intended success. -/

open Aeneas Aeneas.Std Result
open minerva MinervaOrder.Spine

namespace Kripke

variable {M I F S A E V R : Type}

/-- Exact roots and labelled steps of a declared system. -/
structure Exact (MI : kripke.Model M S A E) (model : M)
    (system : LTS S A) (initial : S → Prop) : Prop where
  roots : ∀ s, Root MI model s ↔ initial s
  steps : ∀ s a t, (enumerated MI model).step s a t ↔ system.step s a t

namespace Exact

variable {MI : kripke.Model M S A E} {model : M}
variable {system : LTS S A} {initial : S → Prop}

/-- Declaring executable enumeration to be the semantics adds no specification claim. -/
def enumeration (MI : kripke.Model M S A E) (model : M) :
    Exact MI model (enumerated MI model) (Root MI model) :=
  ⟨fun _ => Iff.rfl, fun _ _ _ => Iff.rfl⟩

theorem system_eq (exact : Exact MI model system initial) :
    enumerated MI model = system := by
  have h : (enumerated MI model).step = system.step :=
    funext fun s => funext fun a => funext fun t => propext (exact.steps s a t)
  exact congrArg LTS.mk h

theorem reachable_iff (exact : Exact MI model system initial) (s : S) :
    Reachable MI model s ↔ ∃ r, initial r ∧ system.Reach r s := by
  simp only [Reachable, exact.system_eq, exact.roots]

theorem follows_iff (exact : Exact MI model system initial)
    (s : S) (steps : List (kripke.TraceStep S A)) :
    Follows (enumerated MI model) s steps ↔ Follows system s steps := by
  rw [exact.system_eq]

/-- The declared invariant is interpreted separately from model exactness. -/
theorem complete (exact : Exact MI model system initial)
    (II : kripke.Invariant I S V) (invariant : I) (FI : kripke.Final F S R) (terminal : F)
    (total : Total MI II model invariant) (sound : EqSound MI) (answers : Answers FI terminal)
    (limits : kripke.Limits) (stats : kripke.Statistics)
    (run : kripke.search.check MI II FI model invariant terminal limits = ok (.Complete stats))
    {P : S → Prop} (accepts : ∀ s, Holds II invariant s → P s) :
    ∀ r, initial r → system.interior P r := by
  intro r hr s hs
  apply accepts
  apply complete_sound MI II model invariant FI terminal total sound answers limits stats run
  exact (exact.reachable_iff s).mpr ⟨r, hr, hs⟩

/-- Returned labels, destinations, and diagnostics retain their concrete meaning. -/
theorem violation (exact : Exact MI model system initial)
    (II : kripke.Invariant I S V) (invariant : I) (FI : kripke.Final F S R) (terminal : F)
    (total : Total MI II model invariant) (sound : EqSound MI) (answers : Answers FI terminal)
    (limits : kripke.Limits) (v : V) (trace : kripke.Trace S A) (stats : kripke.Statistics)
    (run : kripke.search.check MI II FI model invariant terminal limits =
      ok (.Violation v trace stats)) :
    initial trace.initial ∧ Follows system trace.initial trace.steps.val ∧
      II.holds invariant (lastState trace.initial trace.steps.val) = ok (.Err v) := by
  have h := violation_sound MI II model invariant FI terminal total sound answers limits v trace
    stats run
  exact ⟨(exact.roots _).mp h.root, (exact.follows_iff _ _).mp h.follows, h.violates⟩

end Exact

/-- Exact roots and steps, and a declared final predicate that the actual
designation decides exactly on every state. -/
structure Designated (MI : kripke.Model M S A E) (FI : kripke.Final F S R) (model : M)
    (terminal : F) (system : LTS S A) (initial : S → Prop) (final : S → Prop) : Prop
    extends Exact MI model system initial where
  designates : ∀ s, Accepts FI terminal s ↔ final s

namespace Designated

variable {MI : kripke.Model M S A E} {FI : kripke.Final F S R} {model : M} {terminal : F}
variable {system : LTS S A} {initial : S → Prop} {final : S → Prop}

/-- A complete run gives "terminal implies final" in the declared interior at every
declared root. -/
theorem complete (designated : Designated MI FI model terminal system initial final)
    (II : kripke.Invariant I S V) (invariant : I)
    (total : Total MI II model invariant) (sound : EqSound MI) (answers : Answers FI terminal)
    (limits : kripke.Limits) (stats : kripke.Statistics)
    (run : kripke.search.check MI II FI model invariant terminal limits = ok (.Complete stats)) :
    ∀ r, initial r → system.interior (fun s => system.Terminal s → final s) r := by
  intro r hr s hs hterminal
  apply (designated.designates s).mp
  apply complete_final MI II model invariant FI terminal total sound answers limits stats run s
  · exact (designated.toExact.reachable_iff s).mpr ⟨r, hr, hs⟩
  · rw [designated.toExact.system_eq]
    exact hterminal

/-- A stuck trace starts at a declared root, follows a declared path, and ends at a
declared terminal state that is not final. -/
theorem stuck (designated : Designated MI FI model terminal system initial final)
    (II : kripke.Invariant I S V) (invariant : I)
    (total : Total MI II model invariant) (sound : EqSound MI) (answers : Answers FI terminal)
    (limits : kripke.Limits) (r : R) (trace : kripke.Trace S A) (stats : kripke.Statistics)
    (run : kripke.search.check MI II FI model invariant terminal limits =
      ok (.Stuck r trace stats)) :
    initial trace.initial ∧
      system.Path (trace.steps.val.map (·.action)) trace.initial
        (lastState trace.initial trace.steps.val) ∧
      system.Terminal (lastState trace.initial trace.steps.val) ∧
      ¬final (lastState trace.initial trace.steps.val) := by
  have h := stuck_sound MI II model invariant FI terminal total sound answers limits r trace
    stats run
  refine ⟨(designated.roots _).mp h.root, ?_, ?_, fun hfinal => ?_⟩
  · rw [← designated.toExact.system_eq]
    exact Follows.path _ _ _ h.follows
  · rw [← designated.toExact.system_eq]
    exact h.exhausted.terminal MI model
  · have accepted := (designated.designates _).mpr hfinal
    unfold Accepts at accepted
    rw [h.refuses] at accepted
    cases accepted

end Designated
end Kripke

/-- info: 'Kripke.Exact.enumeration' does not depend on any axioms -/
#guard_msgs in
#print axioms Kripke.Exact.enumeration

/-- info: 'Kripke.Exact.system_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.Exact.system_eq

/-- info: 'Kripke.Exact.reachable_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.Exact.reachable_iff

/-- info: 'Kripke.Exact.follows_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.Exact.follows_iff

/-- info: 'Kripke.Exact.complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.Exact.complete

/-- info: 'Kripke.Exact.violation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.Exact.violation

/-- info: 'Kripke.Designated.complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.Designated.complete

/-- info: 'Kripke.Designated.stuck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.Designated.stuck
