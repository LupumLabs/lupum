import Intuit.Frontier.Encoding

/-! A representative may discharge a source only under weaker positive assumptions. -/

namespace Intuit.Frontier.Cover

open Aeneas Aeneas.Std Result intuit MinervaOrder.Intuitionistic.Finite

def Covers (P : presentation.Presentation) (representative source : Encoding.World P) : Prop :=
  Encoding.Extends P representative (Encoding.known P source)

theorem covers_iff (P : presentation.Presentation) (representative source : Encoding.World P) :
    Covers P representative source ↔ ∀ values,
      Encoding.Extends P source values → Encoding.Extends P representative values := by
  constructor
  · intro subset values compatible atom positive
    exact compatible atom (subset atom positive)
  · intro transport
    exact transport (Encoding.known P source) (fun _ positive => positive)

theorem covers_refl (P : presentation.Presentation) (source : Encoding.World P) :
    Covers P source source := fun _ positive => positive

theorem covers_trans {P : presentation.Presentation} {first second third : Encoding.World P}
    (left : Covers P first second) (right : Covers P second third) : Covers P first third :=
  fun atom positive => right atom (left atom positive)

theorem covers_of_reachable {P : presentation.Presentation} (valid : Presentation.Valid P)
    {representative source : Encoding.World P}
    (reachable : Intuit.Frame.access P.reachability.frame representative.val source.val = true) :
    Covers P representative source := by
  intro atom positive
  exact valid.model.2.2 representative.val representative.isLt source.val source.isLt
    atom.val atom.isLt reachable positive

structure Checked (P : presentation.Presentation) (root : Encoding.World P)
    (representatives : List (Encoding.World P)) : Prop where
  pending : ∀ representative ∈ representatives, Encoding.Pending P root representative
  complete : ∀ source, Encoding.Pending P root source →
    ∃ representative ∈ representatives, Covers P representative source

theorem pending_root {P : presentation.Presentation} (valid : Presentation.Valid P)
    (root : Encoding.World P) (pending : Encoding.Pending P root root) : Checked P root [root] := by
  constructor
  · intro representative member
    cases List.mem_singleton.mp member
    exact pending
  · intro source eligible
    exact ⟨root, by simp, covers_of_reachable valid eligible.1⟩

private def eligible (P : presentation.Presentation) (root source : Encoding.World P) : Bool :=
  Intuit.Frame.access P.reachability.frame root.val source.val &&
    !(Intuit.Rows.header P.reachability.rows source.val).exhausted

private def includes (P : presentation.Presentation) (representative source : Encoding.World P) : Bool :=
  (List.finRange P.atoms.val).all fun atom =>
    if Encoding.known P representative atom then Encoding.known P source atom else true

/-- Finite reference admission; no machine-work or cached-selection claim. -/
def check (P : presentation.Presentation) (root : Encoding.World P)
    (representatives : List (Encoding.World P)) : Bool :=
  representatives.all (eligible P root) &&
    (List.finRange P.reachability.frame.worlds.val).all fun source =>
      if eligible P root source then representatives.any (includes P · source) else true

private theorem guarded (condition result : Bool) :
    (if condition then result else true) = true ↔ (condition = true → result = true) := by
  cases condition <;> simp

private theorem eligible_iff (P : presentation.Presentation) (root source : Encoding.World P) :
    eligible P root source = true ↔ Encoding.Pending P root source := by
  simp [eligible, Encoding.Pending]

private theorem includes_iff (P : presentation.Presentation) (representative source : Encoding.World P) :
    includes P representative source = true ↔ Covers P representative source := by
  simp only [includes, List.all_eq_true, List.mem_finRange, forall_const, guarded]
  rfl

theorem check_iff (P : presentation.Presentation) (root : Encoding.World P)
    (representatives : List (Encoding.World P)) :
    check P root representatives = true ↔ Checked P root representatives := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, guarded, List.any_eq_true,
    eligible_iff, includes_iff, List.mem_finRange, forall_const]
  exact ⟨fun ⟨pending, complete⟩ => ⟨pending, complete⟩,
    fun checked => ⟨checked.pending, checked.complete⟩⟩

theorem identity (P : presentation.Presentation) (root : Encoding.World P) :
    Checked P root ((List.finRange P.reachability.frame.worlds.val).filter (eligible P root)) := by
  constructor
  · intro representative member
    exact (eligible_iff P root representative).mp (List.mem_filter.mp member).2
  · intro source pending
    exact ⟨source, List.mem_filter.mpr ⟨List.mem_finRange source,
      (eligible_iff P root source).mpr pending⟩, covers_refl P source⟩

variable {P : presentation.Presentation} {F : formula.Formula} {world : Std.Usize}

theorem refuted (subject : Intuit.Query.Subject (Presentation.rawModel P) F world)
    {representative source : Encoding.World P} (covers : Covers P representative source)
    (refutation : CNF.Unsatisfiable (Encoding.pendingCNF subject representative)) :
    CNF.Unsatisfiable (Encoding.pendingCNF subject source) := by
  apply (Encoding.pending_unsat_iff subject source).mpr
  intro values compatible
  exact (Encoding.pending_unsat_iff subject representative).mp refutation values
    ((covers_iff P representative source).mp covers values compatible)

def Obligations (subject : Intuit.Query.Subject (Presentation.rawModel P) F world)
    (representatives : List (Encoding.World P)) : Prop :=
  (∀ representative ∈ representatives, CNF.Unsatisfiable (Encoding.pendingCNF subject representative)) ∧
    (∀ source, Encoding.Sealed P ⟨world.val, subject.world⟩ source →
      (Evaluation.rootFormula subject).classicalValue (Encoding.known P source) = false)

theorem obligations_iff (subject : Intuit.Query.Subject (Presentation.rawModel P) F world)
    {representatives : List (Encoding.World P)}
    (cover : Checked P ⟨world.val, subject.world⟩ representatives) :
    Encoding.Obligations subject ↔ Obligations subject representatives := by
  constructor
  · rintro ⟨pending, sealed⟩
    exact ⟨fun representative member => pending representative (cover.pending representative member), sealed⟩
  · rintro ⟨pending, sealed⟩
    refine ⟨?_, sealed⟩
    intro source eligible
    obtain ⟨representative, member, subset⟩ := cover.complete source eligible
    exact refuted subject subset (pending representative member)

theorem negation_iff (valid : Presentation.Valid P)
    (subject : Intuit.Query.Subject (Presentation.rawModel P) F world)
    {representatives : List (Encoding.World P)}
    (cover : Checked P ⟨world.val, subject.world⟩ representatives) :
    (exploration valid).Forces ⟨world.val, subject.world⟩ (Evaluation.rootFormula subject).neg ↔
      Obligations subject representatives :=
  (Encoding.negation_iff valid subject).trans (obligations_iff subject cover)

end Intuit.Frontier.Cover

/-- info: 'Intuit.Frontier.Cover.covers_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Intuit.Frontier.Cover.covers_iff

/-- info: 'Intuit.Frontier.Cover.covers_refl' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Intuit.Frontier.Cover.covers_refl

/-- info: 'Intuit.Frontier.Cover.covers_trans' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Intuit.Frontier.Cover.covers_trans

/-- info: 'Intuit.Frontier.Cover.covers_of_reachable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Cover.covers_of_reachable

/-- info: 'Intuit.Frontier.Cover.pending_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Cover.pending_root

/-- info: 'Intuit.Frontier.Cover.check_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Cover.check_iff

/-- info: 'Intuit.Frontier.Cover.identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Cover.identity

/-- info: 'Intuit.Frontier.Cover.refuted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Cover.refuted

/-- info: 'Intuit.Frontier.Cover.obligations_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Cover.obligations_iff

/-- info: 'Intuit.Frontier.Cover.negation_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Cover.negation_iff
