import Vav.SubstitutionContract
import Vav.AssignmentRealization

/-! Owned quotation retains the actual target bytes and realizes a fresh source. -/

namespace Vav.Quotation

open Aeneas Aeneas.Std Result vav_core MinervaExtract.ResultModel

theorem quote_eq (lowered : core.Term) : core.quote lowered = ok (quoteTarget lowered) := by
  induction lowered with
  | Literal | Parameter => simp only [core.quote, quoteTarget]
  | Choose condition yes no ihc ihy ihn =>
      simp only [core.quote, quoteTarget, ihc, ihy, ihn, bind_tc_ok]

theorem program_quote_eq (lowered : term.Term) :
    program.Program.quote lowered = ok ⟨lowered.arity, quoteTarget lowered.body⟩ := by
  simp only [program.Program.quote, quote_eq, bind_tc_ok]

theorem construct_eq (lowered : term.Term) (bytes : alloc.vec.Vec U8) :
    quote_encoding lowered bytes =
      Dependent.chain (check.validate lowered.body lowered.arity lowered.arity (alloc.vec.Vec.deref bytes))
        (fun _ => ok (.Ok ⟨⟨lowered.arity, quoteTarget lowered.body⟩, lowered, bytes⟩)) := by
  unfold quote_encoding encoding.Quotation.new term.Term.impl.arity
    term.Term.check_bytes encoding.check_bytes
  rw [program_quote_eq]
  simp only [bind_tc_ok]
  cases checked : check.validate lowered.body lowered.arity lowered.arity (alloc.vec.Vec.deref bytes) with
  | ok result => cases result <;> rfl
  | fail | div => rfl

theorem construct_iff (lowered : term.Term) (bytes : alloc.vec.Vec U8) (packet : encoding.Quotation) :
    quote_encoding lowered bytes = ok (.Ok packet) ↔
      check.validate lowered.body lowered.arity lowered.arity (alloc.vec.Vec.deref bytes) = ok (.Ok ()) ∧
        packet = ⟨⟨lowered.arity, quoteTarget lowered.body⟩, lowered, bytes⟩ := by
  rw [construct_eq]
  cases checked : check.validate lowered.body lowered.arity lowered.arity (alloc.vec.Vec.deref bytes) with
  | ok result => cases result <;> simp [Dependent.chain, eq_comm]
  | fail | div => simp [Dependent.chain]

theorem construct_erases (lowered : term.Term) (bytes : alloc.vec.Vec U8) :
    Dependent.chain (quote_encoding lowered bytes) (fun _ => ok (.Ok ())) =
      check.validate lowered.body lowered.arity lowered.arity (alloc.vec.Vec.deref bytes) := by
  rw [construct_eq, Dependent.chain_assoc]
  cases check.validate lowered.body lowered.arity lowered.arity (alloc.vec.Vec.deref bytes) with
  | ok result => cases result <;> rfl
  | fail | div => rfl

theorem construct_total (lowered : term.Term) (bytes : alloc.vec.Vec U8) :
    ∃ result, quote_encoding lowered bytes = ok result := by
  obtain ⟨result, checked⟩ := Checker.validate_total lowered.body lowered.arity lowered.arity
    (alloc.vec.Vec.deref bytes)
  rw [construct_eq, checked]
  cases result <;> exact ⟨_, rfl⟩

theorem construct_refusal_iff (lowered : term.Term) (bytes : alloc.vec.Vec U8)
    (error : check.EncodingError) :
    quote_encoding lowered bytes = ok (.Err error) ↔
      check.validate lowered.body lowered.arity lowered.arity (alloc.vec.Vec.deref bytes) =
        ok (.Err error) := by
  rw [construct_eq]
  cases check.validate lowered.body lowered.arity lowered.arity (alloc.vec.Vec.deref bytes) with
  | ok result => cases result <;> simp [Dependent.chain]
  | fail | div => simp [Dependent.chain]

theorem accessors (packet : encoding.Quotation) :
    source_quotation packet = ok packet.source ∧
      arity_source packet.source = ok packet.source.arity ∧
      bytes_quotation packet = ok ⟨packet.term, alloc.vec.Vec.deref packet.bytes⟩ :=
  ⟨rfl, rfl, rfl⟩

theorem source_lower (lowered : term.Term) (bytes : alloc.vec.Vec U8) (packet : encoding.Quotation)
    (returned : quote_encoding lowered bytes = ok (.Ok packet)) :
    lower_source packet.source = ok packet.term := by
  obtain ⟨_, rfl⟩ := (construct_iff lowered bytes packet).mp returned
  simp only [lower_source, program.Program.lower, term.Term.lower,
    lower_quoteTarget, bind_tc_ok]

theorem source_scope (lowered : term.Term) (bytes : alloc.vec.Vec U8) (packet : encoding.Quotation)
    (returned : quote_encoding lowered bytes = ok (.Ok packet)) :
    sourceScoped packet.source.arity.val packet.source.body ↔ targetScoped lowered.arity.val lowered.body := by
  obtain ⟨_, rfl⟩ := (construct_iff lowered bytes packet).mp returned
  exact quoteTarget_scoped _ _

theorem source_measure (lowered : term.Term) (bytes : alloc.vec.Vec U8) (packet : encoding.Quotation)
    (returned : quote_encoding lowered bytes = ok (.Ok packet)) :
    sourceNodes packet.source.body = targetNodes lowered.body ∧
      sourceDepth packet.source.body = targetDepth lowered.body := by
  obtain ⟨_, rfl⟩ := (construct_iff lowered bytes packet).mp returned
  exact ⟨quoteTarget_nodes _, quoteTarget_depth _⟩

/-- Raw extracted owners still require scope and their actual construction call. -/
def checked (lowered : term.Term) (bytes : alloc.vec.Vec U8) (packet : encoding.Quotation)
    (scope : Fin 9) (sameScope : lowered.arity.val = scope.val)
    (inScope : targetScoped scope.val lowered.body)
    (returned : quote_encoding lowered bytes = ok (.Ok packet)) :
    CheckedLowering packet.source.body scope packet.term.body packet.term.arity
      (alloc.vec.Vec.deref packet.bytes) := by
  obtain ⟨accepted, rfl⟩ := (construct_iff lowered bytes packet).mp returned
  have arity : Usize.ofNatCore scope.val (by have := scope.isLt; scalar_tac) = lowered.arity :=
    UScalar.eq_of_val_eq sameScope.symm
  exact CheckedLowering.ofQuotedTarget scope lowered.body lowered.arity
    (alloc.vec.Vec.deref bytes) inScope (by simpa only [arity] using accepted)

/-- Assignment admission uses the view returned by this same owner. -/
theorem realizes (lowered : term.Term) (bytes : alloc.vec.Vec U8) (packet : encoding.Quotation)
    (scope : Fin 9) (sameScope : lowered.arity.val = scope.val)
    (inScope : targetScoped scope.val lowered.body)
    (returned : quote_encoding lowered bytes = ok (.Ok packet))
    (condition : encoding.CheckedBytes) (view : bytes_quotation packet = ok condition)
    (lengths : assignment.Lengths) (declaration : assignment.Declaration)
    (admitted : admit_assignment condition lengths = ok (.Ok declaration)) :
    AssignmentRealization.Realizes packet.source.body scope declaration := by
  obtain ⟨accepted, rfl⟩ := (construct_iff lowered bytes packet).mp returned
  have sameView : condition = ⟨lowered, alloc.vec.Vec.deref bytes⟩ := by
    simpa only [bytes_quotation, encoding.Quotation.checked_bytes, Result.ok.injEq] using view.symm
  subst condition
  have arity : Usize.ofNatCore scope.val (by have := scope.isLt; scalar_tac) = lowered.arity :=
    UScalar.eq_of_val_eq sameScope.symm
  exact AssignmentRealization.Realizes.ofResults _ _ _ _ _ _ _ _
    ((quoteTarget_scoped scope.val lowered.body).mpr inScope)
    ((AssignmentAdmission.lower_term_iff _ _ _).mpr ⟨lower_quoteTarget _, arity.symm⟩)
    ((AssignmentAdmission.check_encoding_iff _ _ _ _).mpr ⟨accepted, rfl⟩) admitted

end Vav.Quotation

/-- info: 'Vav.Quotation.quote_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Quotation.quote_eq

/-- info: 'Vav.Quotation.program_quote_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Quotation.program_quote_eq

/-- info: 'Vav.Quotation.construct_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Quotation.construct_eq

/-- info: 'Vav.Quotation.construct_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Quotation.construct_iff

/-- info: 'Vav.Quotation.construct_erases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Quotation.construct_erases

/-- info: 'Vav.Quotation.construct_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Quotation.construct_total

/-- info: 'Vav.Quotation.construct_refusal_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Quotation.construct_refusal_iff

/-- info: 'Vav.Quotation.accessors' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Vav.Quotation.accessors

/-- info: 'Vav.Quotation.source_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Quotation.source_lower

/-- info: 'Vav.Quotation.source_scope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Quotation.source_scope

/-- info: 'Vav.Quotation.source_measure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Quotation.source_measure

/-- info: 'Vav.Quotation.checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Quotation.checked

/-- info: 'Vav.Quotation.realizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Quotation.realizes
