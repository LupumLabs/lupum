import Minerva.Integration.PetriBoundary
import Minerva.Petri.Alignment

/-!
# Optional local actions preserve shared-resource interfaces

Reusing `align` with the identity place embedding selects the local action or
contributes zero demand and production. None leaves private states unchanged;
it preserves the existing relation between them without requiring reflexivity.
A selected action retains both complete boundary rows and its exact payload.
-/
namespace Minerva.Integration.PetriBoundary

open MinervaOrder.PetriNet MinervaOrder.Spine Minerva.Petri

variable {B L R A E : Type*} [Fintype B] [Fintype L] [Fintype R]
  [DecidableEq B] [DecidableEq L] [DecidableEq R]

/-- Optional selection preserves each matched resource offer and private step. -/
theorem interface_selection_simulation {N : Net (B ⊕ L) A} {M : Net (B ⊕ R) A}
    {rel : (L → ℕ) → (R → ℕ) → Prop}
    (sim : Simulation (interface N) (interface M) rel) (select : E → Option A) :
    Simulation (interface (align N.initial (Function.Embedding.refl _) select N))
      (interface (align M.initial (Function.Embedding.refl _) select M)) rel := by
  intro m n related label m' step
  obtain ⟨rows, enabled, next⟩ := step
  change m' = (fun l => m l - (align N.initial (Function.Embedding.refl _) select N).pre (.inr l) label.1 +
    (align N.initial (Function.Embedding.refl _) select N).post (.inr l) label.1) at next
  cases hs : select label.1 with
  | none =>
    have same : m' = m := by
      simpa [fire, privateNet, align, hs] using next
    clear next
    subst m'
    refine ⟨n, ⟨?_, ?_, ?_⟩, related⟩
    · simpa [offer, align, hs] using rows
    · simp [Enabled, privateNet, align, hs]
    · change n = (fun r => n r - _ + _)
      simp [privateNet, align, hs]
  | some a =>
    have source : (interface N).step m (offer N a) m' := by
      refine ⟨rfl, ?_, ?_⟩
      · simpa [Enabled, privateNet, align, hs, extendRow, offer] using enabled
      · change m' = (fun l => m l - N.pre (.inr l) a + N.post (.inr l) a)
        simpa [align, hs, extendRow] using next
    obtain ⟨n', ⟨offered, admitted, returned⟩, related'⟩ := sim related source
    have pre : ∀ b, N.pre (.inl b) a = M.pre (.inl b) a :=
      fun b => congrFun (congrArg (fun x => x.2.1) offered) b
    have post : ∀ b, N.post (.inl b) a = M.post (.inl b) a :=
      fun b => congrFun (congrArg (fun x => x.2.2) offered) b
    refine ⟨n', ⟨?_, ?_, ?_⟩, related'⟩
    · simpa [offer, align, hs, extendRow, pre, post] using rows
    · simpa [Enabled, privateNet, align, hs, extendRow, offer] using admitted
    · change n' = (fun r => n r - _ + _)
      change n' = (fun r => n r - M.pre (.inr r) a + M.post (.inr r) a) at returned
      simpa [privateNet, align, hs, extendRow] using returned

/-- Interface equivalence can be established before choosing the event alphabet. -/
theorem interface_selection_bisimulation {N : Net (B ⊕ L) A} {M : Net (B ⊕ R) A}
    {rel : (L → ℕ) → (R → ℕ) → Prop}
    (bisim : Bisimulation (interface N) (interface M) rel) (select : E → Option A) :
    Bisimulation (interface (align N.initial (Function.Embedding.refl _) select N))
      (interface (align M.initial (Function.Embedding.refl _) select M)) rel :=
  ⟨interface_selection_simulation bisim.1 select, interface_selection_simulation bisim.2 select⟩
end Minerva.Integration.PetriBoundary
/-- info: 'Minerva.Integration.PetriBoundary.interface_selection_simulation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.PetriBoundary.interface_selection_simulation
/-- info: 'Minerva.Integration.PetriBoundary.interface_selection_bisimulation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.PetriBoundary.interface_selection_bisimulation
