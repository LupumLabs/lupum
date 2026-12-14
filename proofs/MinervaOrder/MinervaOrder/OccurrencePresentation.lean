import MinervaOrder.FinitePresentation
import Mathlib.Data.List.FinRange

namespace MinervaOrder.FinitePresentation

universe u v w z

variable {Code : Type u} {α : Type v}

/-- Equal codes at different positions remain different factory inputs. -/
abbrev Occurrence (p : FinitePresentation Code α) := Fin p.occurrences.length

def witness (p : FinitePresentation Code α) (i : p.Occurrence) : α :=
  p.decode p.occurrences[i.val]

def positioned (p : FinitePresentation Code α) : FinitePresentation p.Occurrence α where
  occurrences := List.finRange p.occurrences.length
  decode := p.witness
  cover a := by
    obtain ⟨c, member, decoded⟩ := p.cover a
    obtain ⟨i, bound, entry⟩ := List.mem_iff_getElem.mp member
    exact ⟨⟨i, bound⟩, List.mem_finRange _, by simpa [witness, entry] using decoded⟩

theorem positioned_length (p : FinitePresentation Code α) :
    p.positioned.occurrences.length = p.occurrences.length := by
  simp [positioned]

theorem positioned_codes (p : FinitePresentation Code α) :
    p.positioned.occurrences.map (fun i => p.occurrences[i.val]) = p.occurrences := by
  rw [positioned, ← List.ofFn_eq_map, List.ofFn_getElem]

theorem positioned_trace (p : FinitePresentation Code α) :
    p.positioned.occurrences.map p.positioned.decode = p.occurrences.map p.decode := by
  rw [← p.positioned_codes, List.map_map]
  rfl

/-- Each continuation is indexed by the actual position and its decoded witness. -/
def sigmaAt (p : FinitePresentation Code α) {β : α → Type w}
    {NextCode : p.Occurrence → Type z}
    (next : ∀ i, FinitePresentation (NextCode i) (β (p.witness i))) :
    FinitePresentation (Σ i, NextCode i) (Σ a, β a) :=
  p.positioned.sigma next

theorem sigmaAt_occurrences (p : FinitePresentation Code α) {β : α → Type w}
    {NextCode : p.Occurrence → Type z}
    (next : ∀ i, FinitePresentation (NextCode i) (β (p.witness i))) :
    (p.sigmaAt next).occurrences =
      (List.finRange p.occurrences.length).flatMap
        (fun i => (next i).occurrences.map (Sigma.mk i)) := rfl

theorem sigmaAt_decode (p : FinitePresentation Code α) {β : α → Type w}
    {NextCode : p.Occurrence → Type z}
    (next : ∀ i, FinitePresentation (NextCode i) (β (p.witness i)))
    (i : p.Occurrence) (j : NextCode i) :
    (p.sigmaAt next).decode ⟨i, j⟩ = ⟨p.witness i, (next i).decode j⟩ := rfl

end MinervaOrder.FinitePresentation

/-- info: 'MinervaOrder.FinitePresentation.Occurrence' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.FinitePresentation.Occurrence

/-- info: 'MinervaOrder.FinitePresentation.witness' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FinitePresentation.witness

/-- info: 'MinervaOrder.FinitePresentation.positioned' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FinitePresentation.positioned

/-- info: 'MinervaOrder.FinitePresentation.positioned_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FinitePresentation.positioned_length

/-- info: 'MinervaOrder.FinitePresentation.positioned_codes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FinitePresentation.positioned_codes

/-- info: 'MinervaOrder.FinitePresentation.positioned_trace' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FinitePresentation.positioned_trace

/-- info: 'MinervaOrder.FinitePresentation.sigmaAt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FinitePresentation.sigmaAt

/-- info: 'MinervaOrder.FinitePresentation.sigmaAt_occurrences' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FinitePresentation.sigmaAt_occurrences

/-- info: 'MinervaOrder.FinitePresentation.sigmaAt_decode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FinitePresentation.sigmaAt_decode
