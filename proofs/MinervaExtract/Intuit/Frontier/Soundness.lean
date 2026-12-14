import Intuit.Frontier.Check

/-! Generated witness acceptance refutes the retained universal-negation question. -/

namespace Intuit.Frontier.Check

open Aeneas Aeneas.Std Result intuit
open MinervaOrder.Intuitionistic

abbrev subject (Q : frontier.FrontierQuery) (valid : Query.Valid Q) :
    Intuit.Query.Subject (Presentation.rawModel Q.observation) Q.query.formula Q.query.world := by
  have checked := valid.query.subject
  rw [valid.model] at checked
  exact checked

theorem candidate_sound (Q : frontier.FrontierQuery) (valid : Query.Valid Q)
    (source : Std.Usize) (values : Slice Bool) (candidate : Candidate Q source values) :
    ¬(exploration valid.observation).Forces ⟨Q.query.world.val, (subject Q valid).world⟩
      (Evaluation.rootFormula (subject Q valid)).neg := by
  rcases Q with ⟨P, q⟩
  rcases q with ⟨M, F, world, cells⟩
  rcases P with ⟨reach, atoms, known⟩
  have sameModel : M = ⟨reach.frame, atoms, known⟩ := valid.model
  subst M
  rcases F with ⟨vocabulary, nodes⟩
  have sameAtoms : vocabulary = atoms := valid.query.subject.vocabulary
  subst vocabulary
  let Q : frontier.FrontierQuery := ⟨⟨reach, atoms, known⟩, ⟨⟨reach.frame, atoms, known⟩, ⟨atoms, nodes⟩, world, cells⟩⟩
  change Candidate Q source values at candidate
  obtain ⟨input, inside, ⟨reached, compatible, sealed⟩, positive⟩ := candidate
  have validP : Presentation.Valid ⟨reach, atoms, known⟩ := valid.observation
  have root : world.val < reach.frame.worlds.val := valid.query.subject.world
  have profile : Profile ⟨reach, atoms, known⟩ ⟨world.val, root⟩
      (fun atom => values.val.getD atom.val false) := by
    by_cases pending : (Intuit.Rows.header reach.rows source.val).exhausted = false
    · have isPending : CheckedProfile.pending Q source = true := by
        change decide (¬(Intuit.Rows.header reach.rows source.val).exhausted = true) = true
        simp only [pending, Bool.false_eq_true, not_false_eq_true, decide_true]
      apply Or.inl
      refine ⟨⟨source.val, inside⟩, reached, pending, ?_⟩
      intro atom present
      have atAtom := compatible atom.val atom.isLt
      simp only [Scan.AtomAt, isPending, ite_true] at atAtom
      exact atAtom present
    · have exhausted : (Intuit.Rows.header reach.rows source.val).exhausted = true := by
        cases h : (Intuit.Rows.header reach.rows source.val).exhausted with
        | false => exact False.elim (pending h)
        | true => rfl
      have isSealed : CheckedProfile.pending Q source = false := by
        change decide (¬(Intuit.Rows.header reach.rows source.val).exhausted = true) = false
        simp only [exhausted, not_true_eq_false, decide_false]
      have closed : Scan.Sealed ⟨reach, atoms, known⟩ source.val := sealed isSealed
      apply Or.inr
      refine ⟨⟨source.val, inside⟩, reached, ?_, ?_, ?_⟩
      · intro future accessible
        exact (closed future.val future.isLt accessible).1
      · intro future accessible
        exact (closed future.val future.isLt accessible).2
      · intro atom
        have atAtom := compatible atom.val atom.isLt
        simpa only [Scan.AtomAt, isSealed, Bool.false_eq_true, ite_false] using atAtom
  intro stable
  have excluded := (Frontier.negation_iff ⟨reach, atoms, known⟩ validP ⟨world.val, root⟩
    (Evaluation.rootFormula (subject Q valid))).mp stable _ profile
  exact Bool.false_ne_true (excluded.symm.trans positive)

theorem sound (Q : frontier.FrontierQuery) (valid : Query.Valid Q) (source : Std.Usize)
    (values scratch : Slice Bool) (limits : error.Limits) (witness : frontier.FrontierWitness)
    (updated : Slice Bool)
    (success : frontier.FrontierQuery.check Q source values scratch limits = ok (.Ok (some witness), updated)) :
    witness.subject = Q ∧ witness.source = source ∧ witness.values = values ∧
      witness.work.val ≤ limits.work.val ∧
      Preserves scratch updated 0 Q.query.formula.nodes.val.length ∧
      ¬(exploration valid.observation).Forces ⟨Q.query.world.val, (subject Q valid).world⟩
        (Evaluation.rootFormula (subject Q valid)).neg := by
  obtain ⟨kept, ⟨_, input, inside, admissible, positive, _⟩,
    ⟨matched, selected, profile, _, _, bounded⟩⟩ := returned Q valid source values scratch limits witness updated success
  exact ⟨matched, selected, profile, bounded, kept, candidate_sound Q valid source values
    ⟨input, inside, admissible, positive⟩⟩

theorem sound_of_construction (P : presentation.Presentation) (valid : Presentation.Valid P)
    (F : formula.Formula) (nodes : Intuit.Formula.Valid F.atoms.val F.nodes)
    (nonempty : F.nodes.val.length ≠ 0) (world : Std.Usize) (Q : frontier.FrontierQuery)
    (constructed : frontier.Presentation.frontier_query P F world = ok (.Ok Q))
    (source : Std.Usize) (values scratch : Slice Bool) (limits : error.Limits)
    (witness : frontier.FrontierWitness) (updated : Slice Bool)
    (success : frontier.FrontierQuery.check Q source values scratch limits = ok (.Ok (some witness), updated)) :
    ∃ checked : Query.Valid Q,
      Q.observation = P ∧ Intuit.Query.Matches (Presentation.rawModel P) F world Q.query ∧
      witness.subject = Q ∧ Preserves scratch updated 0 F.nodes.val.length ∧
      ¬(exploration checked.observation).Forces ⟨Q.query.world.val, (subject Q checked).world⟩
        (Evaluation.rootFormula (subject Q checked)).neg := by
  obtain ⟨observed, matched, checked⟩ := Query.valid_of_construction P valid F nodes nonempty world Q constructed
  obtain ⟨bound, _, _, _, kept, refutes⟩ := sound Q checked source values scratch limits witness updated success
  exact ⟨checked, observed, matched, bound, by simpa only [matched.2.1] using kept, refutes⟩

theorem small_countercompletion (Q : frontier.FrontierQuery) (valid : Query.Valid Q)
    (source : Std.Usize) (values scratch : Slice Bool) (limits : error.Limits)
    (witness : frontier.FrontierWitness) (updated : Slice Bool)
    (success : frontier.FrontierQuery.check Q source values scratch limits = ok (.Ok (some witness), updated)) :
    ∃ (C : Completion (exploration valid.observation)) (finite : Fintype C.World),
      @Fintype.card C.World finite ≤ Q.observation.reachability.frame.worlds.val + 1 ∧
      ¬C.Forces ⟨Q.query.world.val, (subject Q valid).world⟩
        (Evaluation.rootFormula (subject Q valid)).neg := by
  have refutes := (sound Q valid source values scratch limits witness updated success).2.2.2.2.2
  have bounded := ((exploration valid.observation).not_negation_iff_small_countercompletion
    ⟨Q.query.world.val, (subject Q valid).world⟩ (Evaluation.rootFormula (subject Q valid))).mp refutes
  simpa only [Fintype.card_fin] using bounded

end Intuit.Frontier.Check

/-- info: 'Intuit.Frontier.Check.subject' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Check.subject

/-- info: 'Intuit.Frontier.Check.candidate_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Check.candidate_sound

/-- info: 'Intuit.Frontier.Check.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Check.sound

/-- info: 'Intuit.Frontier.Check.sound_of_construction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Check.sound_of_construction

/-- info: 'Intuit.Frontier.Check.small_countercompletion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Check.small_countercompletion
