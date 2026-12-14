import MinervaOrder.SpineReplacement

/-!
# Modal observations of states and completed values

Completed-value predicates apply only at literal terminals. This is the strong
replacement language; its diamonds count internal steps after relabeling.
-/

namespace MinervaOrder.Spine

variable {S S' A P O : Type*}

inductive ObservationFormula (A P O : Type*)
  | tt
  | state (predicate : P → Prop)
  | completed (predicate : O → Prop)
  | neg (body : ObservationFormula A P O)
  | and (left right : ObservationFormula A P O)
  | dia (label : A) (body : ObservationFormula A P O)

namespace ObservationFormula

def ff : ObservationFormula A P O := .neg .tt

def ofFormula : Formula A → ObservationFormula A P O
  | .tt => .tt
  | .neg φ => .neg (ofFormula φ)
  | .and φ ψ => .and (ofFormula φ) (ofFormula ψ)
  | .dia a φ => .dia a (ofFormula φ)

def Sat (T : LTS S A) (observe : Observation S P O) : S → ObservationFormula A P O → Prop
  | _, .tt => True
  | s, .state predicate => predicate (observe.state s)
  | s, .completed predicate => T.Terminal s ∧ predicate (observe.result s)
  | s, .neg φ => ¬Sat T observe s φ
  | s, .and φ ψ => Sat T observe s φ ∧ Sat T observe s ψ
  | s, .dia a φ => ∃ t, T.step s a t ∧ Sat T observe t φ

theorem ofFormula_sat (T : LTS S A) (observe : Observation S P O) (s : S) (φ : Formula A) :
    Sat T observe s (ofFormula φ) ↔ Spine.Sat T s φ := by
  induction φ generalizing s with
  | tt => exact Iff.rfl
  | neg φ ih => exact not_congr (ih s)
  | and φ ψ ihφ ihψ => exact and_congr (ihφ s) (ihψ s)
  | dia a φ ih => exact exists_congr fun t => and_congr Iff.rfl (ih t)

theorem replacement_sat {T : LTS S A} {U : LTS S' A}
    {left : Observation S P O} {right : Observation S' P O} {R : S → S' → Prop}
    (h : StrongReplacement T U left right R) {s : S} {t : S'} (hr : R s t)
    (φ : ObservationFormula A P O) : Sat T left s φ ↔ Sat U right t φ := by
  induction φ generalizing s t with
  | tt => exact Iff.rfl
  | state predicate =>
    change predicate (left.state s) ↔ predicate (right.state t)
    rw [h.state_eq s t hr]
  | completed predicate =>
    constructor
    · rintro ⟨ht, hp⟩
      exact ⟨(h.bisimulation.terminal_iff hr).mp ht, h.result_eq s t hr ht ▸ hp⟩
    · rintro ⟨ht, hp⟩
      have hs := (h.bisimulation.terminal_iff hr).mpr ht
      exact ⟨hs, (h.result_eq s t hr hs).symm ▸ hp⟩
  | neg φ ih => exact not_congr (ih hr)
  | and φ ψ ihφ ihψ => exact and_congr (ihφ hr) (ihψ hr)
  | dia a φ ih =>
    constructor
    · rintro ⟨s', hs, hp⟩
      obtain ⟨t', ht, hr'⟩ := h.bisimulation.1 hr hs
      exact ⟨t', ht, (ih hr').mp hp⟩
    · rintro ⟨t', ht, hp⟩
      obtain ⟨s', hs, hr'⟩ := h.bisimulation.2 hr ht
      exact ⟨s', hs, (ih hr').mpr hp⟩

end ObservationFormula

end MinervaOrder.Spine

/-- info: 'MinervaOrder.Spine.ObservationFormula.ofFormula_sat' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Spine.ObservationFormula.ofFormula_sat

/-- info: 'MinervaOrder.Spine.ObservationFormula.replacement_sat' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Spine.ObservationFormula.replacement_sat
