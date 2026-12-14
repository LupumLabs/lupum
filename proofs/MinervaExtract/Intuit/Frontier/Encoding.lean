import Intuit.Frontier.Query
import MinervaOrder.IntuitionisticCNF

/-! Shared formula clauses and source-local assumptions characterize universal negation. -/

namespace Intuit.Frontier.Encoding

open Aeneas Aeneas.Std Result intuit
open MinervaOrder.Intuitionistic
open MinervaOrder.Intuitionistic.Finite CNF

abbrev World (P : presentation.Presentation) := Fin P.reachability.frame.worlds.val
abbrev Atom (P : presentation.Presentation) := Fin P.atoms.val

def known (P : presentation.Presentation) (source : World P) : Atom P → Bool :=
  fun atom => Intuit.Model.value (Presentation.rawModel P) source.val atom.val

def Pending (P : presentation.Presentation) (root source : World P) : Prop :=
  Intuit.Frame.access P.reachability.frame root.val source.val = true ∧
    (Intuit.Rows.header P.reachability.rows source.val).exhausted = false

def Sealed (P : presentation.Presentation) (root source : World P) : Prop :=
  Intuit.Frame.access P.reachability.frame root.val source.val = true ∧
    (∀ next : World P, Intuit.Frame.access P.reachability.frame source.val next.val = true →
      Intuit.Frame.access P.reachability.frame next.val source.val = true) ∧
    (∀ next : World P, Intuit.Frame.access P.reachability.frame source.val next.val = true →
      (Intuit.Rows.header P.reachability.rows next.val).exhausted = true)

def Extends (P : presentation.Presentation) (source : World P) (values : Atom P → Bool) : Prop :=
  ∀ atom, known P source atom = true → values atom = true

theorem profile_iff (P : presentation.Presentation) (root : World P) (values : Atom P → Bool) :
    Profile P root values ↔
      (∃ source, Pending P root source ∧ Extends P source values) ∨
      (∃ source, Sealed P root source ∧ values = known P source) := by
  simp only [Profile, Pending, Sealed, Extends, known, funext_iff]
  apply or_congr
  · exact exists_congr fun _ => and_assoc.symm
  · apply exists_congr
    intro source
    simp only [and_assoc, eq_comm]

variable {P : presentation.Presentation} {F : formula.Formula} {world : Std.Usize}

abbrev program (subject : Intuit.Query.Subject (Presentation.rawModel P) F world) :
    Program (Atom P) F.nodes.val.length :=
  Intuit.Formula.program F.nodes subject.nodes F.nodes.val.length le_rfl

abbrev base (subject : Intuit.Query.Subject (Presentation.rawModel P) F world) :=
  (program subject).asserted (Evaluation.root subject)

def assumptions (P : presentation.Presentation) (source : World P) (nodes : ℕ) :
    Clauses (Program.Variable (Atom P) nodes) :=
  ((List.finRange P.atoms.val).filter (known P source)).map (fun atom => [.pos (.inl atom)])

theorem assumptions_iff (P : presentation.Presentation) (source : World P) (nodes : ℕ)
    (values : Atom P → Bool) (outputs : Fin nodes → Bool) :
    Satisfies (assumptions P source nodes) (Sum.elim values outputs) ↔ Extends P source values := by
  simp [assumptions, Satisfies, Literal.value, Extends]

def pendingCNF (subject : Intuit.Query.Subject (Presentation.rawModel P) F world) (source : World P) :=
  base subject ++ assumptions P source F.nodes.val.length

theorem pending_extension_iff (subject : Intuit.Query.Subject (Presentation.rawModel P) F world)
    (source : World P) (values : Atom P → Bool) :
    (∃ outputs, Satisfies (pendingCNF subject source) (Sum.elim values outputs)) ↔
      Extends P source values ∧ (Evaluation.rootFormula subject).classicalValue values = true := by
  simp only [pendingCNF, satisfies_append, assumptions_iff, exists_and_right]
  rw [Program.extension_iff]
  exact and_comm

theorem pending_projection (subject : Intuit.Query.Subject (Presentation.rawModel P) F world)
    (source : World P) (pending : Pending P ⟨world.val, subject.world⟩ source)
    (assignment : Program.Variable (Atom P) F.nodes.val.length → Bool)
    (satisfied : Satisfies (pendingCNF subject source) assignment) :
    Profile P ⟨world.val, subject.world⟩ (assignment ∘ Sum.inl) ∧
      (Evaluation.rootFormula subject).classicalValue (assignment ∘ Sum.inl) = true := by
  have separated : Sum.elim (assignment ∘ Sum.inl) (assignment ∘ Sum.inr) = assignment := by
    apply funext
    intro x
    cases x <;> rfl
  have compatible := (pending_extension_iff subject source (assignment ∘ Sum.inl)).mp
    ⟨assignment ∘ Sum.inr, by rw [separated]; exact satisfied⟩
  exact ⟨(profile_iff P _ _).mpr (Or.inl ⟨source, pending, compatible.1⟩), compatible.2⟩

theorem pending_unsat_iff (subject : Intuit.Query.Subject (Presentation.rawModel P) F world)
    (source : World P) :
    Unsatisfiable (pendingCNF subject source) ↔
      ∀ values, Extends P source values → (Evaluation.rootFormula subject).classicalValue values = false := by
  constructor
  · intro unsat values compatible
    apply Bool.eq_false_iff.mpr
    intro positive
    obtain ⟨outputs, satisfied⟩ := (pending_extension_iff subject source values).mpr ⟨compatible, positive⟩
    exact unsat _ satisfied
  · intro absent assignment satisfied
    have separated : Sum.elim (assignment ∘ Sum.inl) (assignment ∘ Sum.inr) = assignment := by
      apply funext
      intro x
      cases x <;> rfl
    obtain ⟨compatible, positive⟩ := (pending_extension_iff subject source (assignment ∘ Sum.inl)).mp
      ⟨assignment ∘ Sum.inr, by rw [separated]; exact satisfied⟩
    exact Bool.false_ne_true ((absent _ compatible).symm.trans positive)

def Obligations (subject : Intuit.Query.Subject (Presentation.rawModel P) F world) : Prop :=
  (∀ source, Pending P ⟨world.val, subject.world⟩ source → Unsatisfiable (pendingCNF subject source)) ∧
    (∀ source, Sealed P ⟨world.val, subject.world⟩ source →
      (Evaluation.rootFormula subject).classicalValue (known P source) = false)

theorem negation_iff (valid : Presentation.Valid P)
    (subject : Intuit.Query.Subject (Presentation.rawModel P) F world) :
    (exploration valid).Forces ⟨world.val, subject.world⟩ (Evaluation.rootFormula subject).neg ↔
      Obligations subject := by
  rw [Frontier.negation_iff]
  constructor
  · intro absent
    constructor
    · intro source pending
      apply (pending_unsat_iff subject source).mpr
      intro values compatible
      exact absent values ((profile_iff P _ values).mpr (Or.inl ⟨source, pending, compatible⟩))
    · intro source sealed
      exact absent (known P source) ((profile_iff P _ _).mpr (Or.inr ⟨source, sealed, rfl⟩))
  · rintro ⟨pending, sealed⟩ values profile
    rcases (profile_iff P _ values).mp profile with ⟨source, eligible, compatible⟩ | ⟨source, eligible, rfl⟩
    · exact (pending_unsat_iff subject source).mp (pending source eligible) values compatible
    · exact sealed source eligible

theorem assumptions_bounds (P : presentation.Presentation) (source : World P) (nodes : ℕ) :
    (assumptions P source nodes).length ≤ P.atoms.val ∧
      literalCount (assumptions P source nodes) = (assumptions P source nodes).length := by
  constructor
  · simpa only [assumptions, List.length_map, List.length_finRange] using
      List.length_filter_le (known P source) (List.finRange P.atoms.val)
  · simp [assumptions, literalCount, List.map_map, Function.comp_def]

theorem pending_bounds (subject : Intuit.Query.Subject (Presentation.rawModel P) F world) (source : World P) :
    (pendingCNF subject source).length ≤ 3 * F.nodes.val.length + 1 + P.atoms.val ∧
      literalCount (pendingCNF subject source) ≤ 7 * F.nodes.val.length + 1 + P.atoms.val := by
  have formula := (program subject).asserted_bounds (Evaluation.root subject)
  have units := assumptions_bounds P source F.nodes.val.length
  simp only [pendingCNF, base, List.length_append, literalCount_append]
  omega

theorem constructed_query (P : presentation.Presentation) (valid : Presentation.Valid P)
    (F : formula.Formula) (nodes : Intuit.Formula.Valid F.atoms.val F.nodes)
    (nonempty : F.nodes.val.length ≠ 0) (world : Std.Usize) (Q : frontier.FrontierQuery)
    (constructed : frontier.Presentation.frontier_query P F world = ok (.Ok Q)) :
    ∃ subject : Intuit.Query.Subject (Presentation.rawModel P) F world,
      Q.observation = P ∧ Intuit.Query.Matches (Presentation.rawModel P) F world Q.query ∧
      ((exploration valid).Forces ⟨world.val, subject.world⟩ (Evaluation.rootFormula subject).neg ↔
        Obligations subject) := by
  obtain ⟨observation, matched, checked⟩ := Query.valid_of_construction P valid F nodes nonempty world Q constructed
  have subject := checked.query.subject
  rw [matched.1, matched.2.1, matched.2.2.1] at subject
  exact ⟨subject, observation, matched, negation_iff valid subject⟩

end Intuit.Frontier.Encoding

/-- info: 'Intuit.Frontier.Encoding.profile_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Encoding.profile_iff

/-- info: 'Intuit.Frontier.Encoding.assumptions_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Encoding.assumptions_iff

/-- info: 'Intuit.Frontier.Encoding.pending_extension_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Encoding.pending_extension_iff

/-- info: 'Intuit.Frontier.Encoding.pending_projection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Encoding.pending_projection

/-- info: 'Intuit.Frontier.Encoding.pending_unsat_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Encoding.pending_unsat_iff

/-- info: 'Intuit.Frontier.Encoding.negation_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Encoding.negation_iff

/-- info: 'Intuit.Frontier.Encoding.assumptions_bounds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Encoding.assumptions_bounds

/-- info: 'Intuit.Frontier.Encoding.pending_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Encoding.pending_bounds

/-- info: 'Intuit.Frontier.Encoding.constructed_query' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Encoding.constructed_query
