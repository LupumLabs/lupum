import Intuit.Presentation
import Intuit.Evaluation
import MinervaOrder.IntuitionisticFrontier

/-! Frontier constraints retain the generated presentation, positional vocabulary, and decoded query. -/

namespace Intuit.Frontier

open Aeneas Aeneas.Std Result intuit
open MinervaOrder.Intuitionistic

abbrev exploration {P : presentation.Presentation} (valid : Presentation.Valid P) :=
  (Presentation.semantic valid).exploration (Intuit.Model.semantic (Presentation.rawModel P) valid.model)

def Profile (P : presentation.Presentation) (root : Fin P.reachability.frame.worlds.val)
    (values : Fin P.atoms.val → Bool) : Prop :=
  (∃ source : Fin P.reachability.frame.worlds.val,
    Intuit.Frame.access P.reachability.frame root.val source.val = true ∧
    (Intuit.Rows.header P.reachability.rows source.val).exhausted = false ∧
    ∀ atom, Intuit.Model.value (Presentation.rawModel P) source.val atom.val = true → values atom = true) ∨
  (∃ world : Fin P.reachability.frame.worlds.val,
    Intuit.Frame.access P.reachability.frame root.val world.val = true ∧
    (∀ next : Fin P.reachability.frame.worlds.val,
      Intuit.Frame.access P.reachability.frame world.val next.val = true →
      Intuit.Frame.access P.reachability.frame next.val world.val = true) ∧
    (∀ next : Fin P.reachability.frame.worlds.val,
      Intuit.Frame.access P.reachability.frame world.val next.val = true →
      (Intuit.Rows.header P.reachability.rows next.val).exhausted = true) ∧
    ∀ atom, Intuit.Model.value (Presentation.rawModel P) world.val atom.val = values atom)

theorem profile_iff (P : presentation.Presentation) (valid : Presentation.Valid P)
    (root : Fin P.reachability.frame.worlds.val) (values : Fin P.atoms.val → Bool) :
    Profile P root values ↔ (exploration valid).FrontierProfile root values := by
  have reach (source target : Fin P.reachability.frame.worlds.val) :
      Intuit.Frame.access P.reachability.frame source.val target.val = true ↔
        (exploration valid).system.Reach source target :=
    (Presentation.semantic valid).access_iff_reach source target
  have closed (world : Fin P.reachability.frame.worlds.val) :
      (exploration valid).closed world ↔
        (Intuit.Rows.header P.reachability.rows world.val).exhausted = true := by
    change ((Presentation.semantic valid).rows world).closed = true ↔ _
    rw [Presentation.semantic_closed valid]
  have atoms (world : Fin P.reachability.frame.worlds.val) (atom : Fin P.atoms.val) :
      (exploration valid).model.Forces ⟨world⟩ (.atom atom) ↔
        Intuit.Model.value (Presentation.rawModel P) world.val atom.val = true := Iff.rfl
  have terminal (world : Fin P.reachability.frame.worlds.val) :
      Terminal (⟨world⟩ : SpineFrame.World (exploration valid).system) ↔
        ∀ next : Fin P.reachability.frame.worlds.val,
          Intuit.Frame.access P.reachability.frame world.val next.val = true →
          Intuit.Frame.access P.reachability.frame next.val world.val = true := by
    constructor
    · intro terminal next reachable
      exact (reach next world).mpr (terminal ⟨next⟩ ((reach world next).mp reachable))
    · intro terminal ⟨next⟩ reachable
      exact (reach next world).mp (terminal next ((reach world next).mpr reachable))
  simp only [Profile, Exploration.FrontierProfile, Exploration.ClosedCone,
    Completion.Sink.Compatible, terminal, ← reach, closed, atoms, Bool.not_eq_true]
  apply or_congr Iff.rfl
  apply exists_congr
  intro world
  apply and_congr Iff.rfl
  apply and_congr Iff.rfl
  apply and_congr Iff.rfl
  exact forall_congr' fun _ => Bool.eq_iff_iff

theorem negation_iff (P : presentation.Presentation) (valid : Presentation.Valid P)
    (root : Fin P.reachability.frame.worlds.val) (φ : Formula (Fin P.atoms.val)) :
    (exploration valid).Forces root φ.neg ↔
      ∀ values, Profile P root values → φ.classicalValue values = false := by
  rw [Exploration.negation_iff_frontier_false]
  simp only [profile_iff P valid]

theorem small_countercompletion_iff (P : presentation.Presentation) (valid : Presentation.Valid P)
    (root : Fin P.reachability.frame.worlds.val) (φ : Formula (Fin P.atoms.val)) :
    (∃ values, Profile P root values ∧ φ.classicalValue values = true) ↔
      ∃ (C : Completion (exploration valid)) (finite : Fintype C.World),
        @Fintype.card C.World finite ≤ P.reachability.frame.worlds.val + 1 ∧ ¬C.Forces root φ.neg := by
  simp only [profile_iff P valid]
  change (exploration valid).ClassicalWitness root φ ↔ _
  rw [← Exploration.not_negation_iff_classical_witness,
    Exploration.not_negation_iff_small_countercompletion]
  simp only [Fintype.card_fin]

theorem constructed_query (P : presentation.Presentation) (valid : Presentation.Valid P)
    (F : formula.Formula) (world : Std.Usize)
    (nodes : Intuit.Formula.Valid F.atoms.val F.nodes) (nonempty : F.nodes.val.length ≠ 0)
    (Q : query.Query)
    (constructed : query.Model.query (Presentation.rawModel P) F world = ok (.Ok Q)) :
    ∃ subject : Query.Subject (Presentation.rawModel P) F world,
      Query.Matches (Presentation.rawModel P) F world Q ∧
      ((exploration valid).Forces ⟨world.val, subject.world⟩ (Evaluation.rootFormula subject).neg ↔
        ∀ values, Profile P ⟨world.val, subject.world⟩ values →
          (Evaluation.rootFormula subject).classicalValue values = false) := by
  obtain ⟨matched, vocabulary, point, _capacity⟩ :=
    (Query.new_eq_ok_iff (Presentation.rawModel P) F world Q).mp constructed
  have subject : Query.Subject (Presentation.rawModel P) F world :=
    ⟨vocabulary, by simpa only [vocabulary] using nodes, nonempty, point⟩
  exact ⟨subject, matched, negation_iff P valid _ _⟩

end Intuit.Frontier

/-- info: 'Intuit.Frontier.exploration' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.exploration

/-- info: 'Intuit.Frontier.Profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Profile

/-- info: 'Intuit.Frontier.profile_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.profile_iff

/-- info: 'Intuit.Frontier.negation_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.negation_iff

/-- info: 'Intuit.Frontier.small_countercompletion_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.small_countercompletion_iff

/-- info: 'Intuit.Frontier.constructed_query' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.constructed_query
