import MinervaOrder.IntuitionisticTerminal
import MinervaOrder.IntuitionisticFiniteCompletion

namespace MinervaOrder.Intuitionistic

universe u v

namespace Completion

variable {Known : Type u} {Atom : Type v} {P : Exploration Known Atom}

theorem terminal_of_closed_cone (C : Completion P) (known : Known)
    (terminal : Terminal (⟨known⟩ : SpineFrame.World P.system)) (closed : P.ClosedCone known) :
    Terminal (⟨C.embed known⟩ : SpineFrame.World C.system) := by
  intro ⟨future⟩ reachable
  obtain ⟨previous, observed, rfl⟩ := C.lift_future closed reachable
  exact C.reach (terminal ⟨previous⟩ observed)

theorem forces_iff_classical_of_closed_terminal (C : Completion P) (known : Known)
    (terminal : Terminal (⟨known⟩ : SpineFrame.World P.system)) (closed : P.ClosedCone known)
    (values : Atom → Bool)
    (atoms : ∀ atom, P.model.Forces ⟨known⟩ (.atom atom) ↔ values atom = true) (φ : Formula Atom) :
    C.Forces known φ ↔ φ.classicalValue values = true :=
  (C.forces_iff_of_closed_cone closed φ).trans
    (P.model.forces_iff_classical ⟨known⟩ terminal values atoms φ)

end Completion

namespace Completion.Filtration

variable {Known : Type u} {Atom : Type v} [Fintype Known] [Fintype Atom] [DecidableEq Atom]
  {P : Exploration Known Atom}

theorem not_negation_iff_terminal (known : Known) (φ : Formula Atom) :
    ¬P.Forces known φ.neg ↔ ∃ (C : Completion P) (finite : Fintype C.World),
      @Fintype.card C.World finite ≤ bound (Known := Known) φ ∧
      ∃ future : SpineFrame.World C.system,
        (⟨C.embed known⟩ : SpineFrame.World C.system) ≤ future ∧ Terminal future ∧ C.model.Forces future φ := by
  classical
  rw [negation_forced_finite]
  simp only [not_forall, exists_prop]
  constructor
  · rintro ⟨C, finite, bounded, absent⟩
    letI := finite
    letI : Finite (SpineFrame.World C.system) := Finite.of_injective SpineFrame.World.state
      (fun ⟨_⟩ ⟨_⟩ same => by cases same; rfl)
    exact ⟨C, finite, bounded, (C.model.not_forces_neg_iff_terminal ⟨C.embed known⟩ φ).mp absent⟩
  · rintro ⟨C, finite, bounded, future, reachable, _terminal, forced⟩
    exact ⟨C, finite, bounded, fun negation => negation future reachable forced⟩

theorem not_negation_iff_terminal_classical (known : Known) (φ : Formula Atom) :
    ¬P.Forces known φ.neg ↔ ∃ (C : Completion P) (finite : Fintype C.World),
      @Fintype.card C.World finite ≤ bound (Known := Known) φ ∧
      ∃ (future : SpineFrame.World C.system) (values : Atom → Bool),
        (⟨C.embed known⟩ : SpineFrame.World C.system) ≤ future ∧ Terminal future ∧
        (∀ atom, C.model.Forces future (.atom atom) ↔ values atom = true) ∧
        φ.classicalValue values = true := by
  rw [not_negation_iff_terminal]
  constructor
  · rintro ⟨C, finite, bounded, future, reachable, terminal, forced⟩
    obtain ⟨values, atoms, classicalValue⟩ :=
      (C.model.forces_iff_exists_classical future terminal φ).mp forced
    exact ⟨C, finite, bounded, future, values, reachable, terminal, atoms, classicalValue⟩
  · rintro ⟨C, finite, bounded, future, values, reachable, terminal, atoms, classicalValue⟩
    exact ⟨C, finite, bounded, future, reachable, terminal,
      (C.model.forces_iff_classical future terminal values atoms φ).mpr classicalValue⟩

end Completion.Filtration

end MinervaOrder.Intuitionistic

/-- info: 'MinervaOrder.Intuitionistic.Completion.terminal_of_closed_cone' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Completion.terminal_of_closed_cone

/-- info: 'MinervaOrder.Intuitionistic.Completion.forces_iff_classical_of_closed_terminal' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Completion.forces_iff_classical_of_closed_terminal

/-- info: 'MinervaOrder.Intuitionistic.Completion.Filtration.not_negation_iff_terminal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Completion.Filtration.not_negation_iff_terminal

/-- info: 'MinervaOrder.Intuitionistic.Completion.Filtration.not_negation_iff_terminal_classical' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Completion.Filtration.not_negation_iff_terminal_classical
