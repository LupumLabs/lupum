import Vav.EncodingContract
import Vav.Quotation

/-! Successful Rust expansion preserves the intrinsic witness-lifted substitution. -/

namespace Vav.SubstitutionExecution

open Aeneas Aeneas.Std Result vav_core Indexed

theorem add_bounded (left right : Usize) (bounded : left.val + right.val ≤ Usize.max) :
    ∃ sum, substitution.add left right = ok (.Ok sum) ∧ sum.val = left.val + right.val := by
  have exactAdd := Usize.checked_add_bv_spec left right
  cases computed : Usize.checked_add left right with
  | none => simp only [computed] at exactAdd; omega
  | some sum =>
      simp only [computed] at exactAdd
      exact ⟨sum, by simp only [substitution.add, computed, lift, bind_tc_ok], exactAdd.2.1⟩

theorem add_overflow (left right : Usize) (overflow : Usize.max < left.val + right.val) :
    substitution.add left right = ok (.Err .Overflow) := by
  have exactAdd := Usize.checked_add_bv_spec left right
  cases computed : Usize.checked_add left right with
  | none => simp only [substitution.add, computed, lift, bind_tc_ok]
  | some sum => simp only [computed] at exactAdd; omega

theorem size_bounded_iff (size : substitution.Size) :
    substitution.Size.bounded size = ok (.Ok size) ↔
      size.nodes.val ≤ 193 ∧ size.depth.val ≤ 32 ∧ size.bytes.val ≤ 262144 := by
  simp only [substitution.Size.bounded, substitution.MAX_OUTPUT_NODES,
    substitution.MAX_OUTPUT_DEPTH, Checker.byte_limit, bind_tc_ok]
  split <;> (try split) <;> (try split) <;> simp_all

theorem shift_encodes {arity : Nat} {lowered : core.Term} {indexed : Indexed.Term arity}
    (encoding : Encodes lowered indexed) (room : arity < Usize.max) :
    ∃ output, substitution.shift lowered = ok (.Ok output) ∧
      Encodes output (indexed.substitute (fun slot => .param slot.succ)) := by
  induction encoding with
  | literal value =>
      exact ⟨.Literal value, by simp only [substitution.shift], .literal value⟩
  | parameter index bound =>
      obtain ⟨next, added, value⟩ := add_bounded index 1#usize (by scalar_tac)
      refine ⟨.Parameter next, ?_, ?_⟩
      · simp only [substitution.shift, added, bind_tc_ok,
          core.result.Result.Insts.CoreOpsTry.branch]
      · have one : (1#usize).val = 1 := by scalar_tac
        have encoded := Encodes.parameter (arity := arity + 1) next (by omega)
        convert encoded using 1
        simp only [Term.substitute, Term.param.injEq, Fin.ext_iff, Fin.val_succ]
        simpa only [one] using value.symm
  | conditional _ _ _ ihc ihy ihn =>
      obtain ⟨c, hc, ec⟩ := ihc
      obtain ⟨y, hy, ey⟩ := ihy
      obtain ⟨n, hn, en⟩ := ihn
      refine ⟨.Choose c y n, ?_, .conditional ec ey en⟩
      simp only [substitution.shift, hc, hy, hn, bind_tc_ok,
        core.result.Result.Insts.CoreOpsTry.branch]

/-- Every raw replacement carries the declared target scope and indexed meaning. -/
structure Replacements {source target : Nat} (σ : Substitution source target)
    (replacements : Slice term.Term) : Prop where
  count : replacements.val.length = source
  entry : ∀ slot : Fin source, ∃ replacement,
    replacements.val[slot.val]? = some replacement ∧
      replacement.arity.val = target ∧ Encodes replacement.body (σ slot)

theorem expand_encodes {source target : Nat} {lowered : core.Term}
    {indexed : Indexed.Term (source + 1)} (encoding : Encodes lowered indexed)
    (σ : Substitution source target) (replacements : Slice term.Term)
    (entries : Replacements σ replacements) (room : target < Usize.max) :
    ∃ output, substitution.expand lowered replacements = ok (.Ok output) ∧
      Encodes output (indexed.substitute σ.lift) := by
  induction encoding with
  | literal value => exact ⟨.Literal value, by rw [substitution.expand], .literal value⟩
  | parameter index bound =>
      rcases Nat.eq_zero_or_pos index.val with position | positive
      · refine ⟨.Parameter index, by simp only [substitution.expand, position], ?_⟩
        have zeroSlot : (⟨index.val, bound⟩ : Fin (source + 1)) = 0 := Fin.ext position
        simp only [Term.substitute, zeroSlot, lift_zero]
        convert Encodes.parameter (arity := target + 1) index (by omega) using 1
        exact congrArg Term.param (Fin.ext position.symm)
      · let previous := index.val - 1
        have position : index.val = Nat.succ previous := by omega
        let slot : Fin source := ⟨previous, by omega⟩
        obtain ⟨replacement, fetched, _, encoded⟩ := entries.entry slot
        obtain ⟨offset, subtracted, offsetValue⟩ := Aeneas.Std.WP.spec_imp_exists
          (Usize.sub_spec (x := index) (y := 1#usize) (by scalar_tac))
        have previousValue : offset.val = previous := by scalar_tac
        obtain ⟨output, shifted, outputEncoding⟩ := shift_encodes encoded room
        refine ⟨output, ?_, ?_⟩
        · simp only [substitution.expand, position, subtracted, bind_tc_ok,
            core.slice.Slice.get, core.slice.index.Usize.get]
          change (do let replacement ← ok replacements.val[offset.val]?; match replacement with
            | none => ok (core.result.Result.Err substitution.Error.ReplacementCount)
            | some replacement => substitution.shift replacement.body) = ok (.Ok output)
          simpa only [previousValue, show previous = slot.val from rfl, fetched, bind_tc_ok]
            using shifted
        · have successor : (⟨index.val, bound⟩ : Fin (source + 1)) = slot.succ :=
            Fin.ext position
          simpa only [Term.substitute, successor, lift_succ] using outputEncoding
  | conditional _ _ _ ihc ihy ihn =>
      obtain ⟨c, hc, ec⟩ := ihc
      obtain ⟨y, hy, ey⟩ := ihy
      obtain ⟨n, hn, en⟩ := ihn
      refine ⟨.Choose c y n, ?_, .conditional ec ey en⟩
      simp only [substitution.expand, hc, hy, hn, bind_tc_ok,
        core.result.Result.Insts.CoreOpsTry.branch]

private theorem bind_success {A B : Type} (result : Result A) (next : A → Result B) (output : B) :
    (do let value ← result; next value) = ok output ↔
      ∃ value, result = ok value ∧ next value = ok output := by
  cases result <;> simp

theorem substitute_success (lowered : term.Term) (parameters : Usize)
    (replacements : Slice term.Term) (packet : encoding.Quotation)
    (returned : substitution.substitute lowered parameters replacements = ok (.Ok packet)) :
    ∃ sizes size output bytes arity,
      substitution.check_context lowered parameters replacements = ok (.Ok ()) ∧
      substitution.measure_replacements replacements = ok (.Ok sizes) ∧
      substitution.measure_substituted lowered.body (alloc.vec.Vec.deref sizes) = ok (.Ok size) ∧
      substitution.expand lowered.body replacements = ok (.Ok output) ∧
      substitution.emit output (alloc.vec.Vec.with_capacity U8 size.bytes) = ok bytes ∧
      parameters + 1#usize = ok arity ∧
      quote_encoding ⟨arity, output⟩ bytes = ok (.Ok packet) := by
  rw [substitution.substitute, bind_success] at returned
  obtain ⟨context, checked, returned⟩ := returned
  cases context with
  | Err error => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at returned
  | Ok context =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at returned
    rw [bind_success] at returned
    obtain ⟨sizesResult, measured, returned⟩ := returned
    cases sizesResult with
    | Err error => simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at returned
    | Ok sizes =>
      simp only [bind_tc_ok] at returned
      rw [bind_success] at returned
      obtain ⟨sizeResult, sized, returned⟩ := returned
      cases sizeResult with
      | Err error => simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at returned
      | Ok size =>
        simp only [bind_tc_ok] at returned
        rw [bind_success] at returned
        obtain ⟨outputResult, expanded, returned⟩ := returned
        cases outputResult with
        | Err error => simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at returned
        | Ok output =>
          simp only [bind_tc_ok] at returned
          rw [bind_success] at returned
          obtain ⟨bytes, emitted, returned⟩ := returned
          rw [bind_success] at returned
          obtain ⟨arity, added, returned⟩ := returned
          rw [bind_success] at returned
          obtain ⟨quoted, constructed, returned⟩ := returned
          cases quoted with
          | Err error => cases returned
          | Ok quotation =>
            cases returned
            exact ⟨sizes, size, output, bytes, arity, checked, measured, sized, expanded,
              emitted, added, constructed⟩

theorem context_parameter_bound (lowered : term.Term) (parameters : Usize)
    (replacements : Slice term.Term)
    (accepted : substitution.check_context lowered parameters replacements = ok (.Ok ())) :
    parameters.val ≤ 7 := by
  by_contra outside
  have excessive : parameters > 7#usize := by scalar_tac
  simp only [substitution.check_context, excessive, if_true] at accepted
  cases accepted

theorem substitute_encodes {source : Nat} (lowered : term.Term)
    (indexed : Indexed.Term (source + 1)) (encodes : Encodes lowered.body indexed)
    (parameters : Usize) (σ : Substitution source parameters.val)
    (replacements : Slice term.Term) (entries : Replacements σ replacements)
    (packet : encoding.Quotation)
    (returned : substitution.substitute lowered parameters replacements = ok (.Ok packet)) :
    parameters.val ≤ 7 ∧ packet.term.arity.val = parameters.val + 1 ∧
      Encodes packet.term.body (indexed.substitute σ.lift) ∧
      packet.source = ⟨packet.term.arity, quoteTarget packet.term.body⟩ ∧
      check.validate packet.term.body packet.term.arity packet.term.arity
        (alloc.vec.Vec.deref packet.bytes) = ok (.Ok ()) := by
  obtain ⟨sizes, size, output, bytes, arity, checked, _, _, expanded, _, added, quoted⟩ :=
    substitute_success lowered parameters replacements packet returned
  have bounded := context_parameter_bound lowered parameters replacements checked
  obtain ⟨expected, expansion, encoded⟩ := expand_encodes encodes σ replacements entries
    (by scalar_tac)
  rw [expanded] at expansion
  cases expansion
  obtain ⟨computed, computedRun, computedValue⟩ := Aeneas.Std.WP.spec_imp_exists
    (Usize.add_spec (x := parameters) (y := 1#usize) (by scalar_tac))
  rw [added] at computedRun
  cases computedRun
  obtain ⟨validated, rfl⟩ := (Quotation.construct_iff _ _ _).mp quoted
  exact ⟨bounded, by scalar_tac, encoded, rfl, validated⟩

theorem assignment_success (original : assignment.Declaration) (parameters : Usize)
    (replacements : Slice term.Term) (packet : assignment.Quotation)
    (returned : substitute_assignment original parameters replacements = ok (.Ok packet)) :
    substitution.substitute original.condition.term parameters replacements = ok (.Ok packet.condition) ∧
      packet.«parameters» = parameters ∧ packet.lengths = original.lengths := by
  simp only [substitute_assignment, assignment.Declaration.substitute,
    encoding.CheckedBytes.impl.term, bind_tc_ok] at returned
  rw [bind_success] at returned
  obtain ⟨condition, substituted, returned⟩ := returned
  cases condition with
  | Err error => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at returned
  | Ok condition =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, Result.ok.injEq,
        core.result.Result.Ok.injEq] at returned
      subst packet
      exact ⟨substituted, rfl, rfl⟩

/-- The returned borrow is admitted from this owner's checked bytes and original lengths. -/
theorem assignment_realizes {source : Nat} (original : assignment.Declaration)
    (indexed : Indexed.Term (source + 1)) (encodes : Encodes original.condition.term.body indexed)
    (parameters : Usize) (σ : Substitution source parameters.val)
    (replacements : Slice term.Term) (entries : Replacements σ replacements)
    (packet : assignment.Quotation)
    (returned : substitute_assignment original parameters replacements = ok (.Ok packet)) :
    ∃ scope : Fin 9, ∃ declaration,
      declaration_quoted_assignment packet = ok declaration ∧
      AssignmentRealization.Realizes packet.condition.source.body scope declaration ∧
      declaration.«parameters» = parameters ∧ declaration.lengths = original.lengths ∧
      Encodes declaration.condition.term.body (indexed.substitute σ.lift) := by
  obtain ⟨substituted, retained, lengths⟩ := assignment_success _ _ _ _ returned
  obtain ⟨bounded, arity, encoded, _, _⟩ :=
    substitute_encodes _ _ encodes parameters σ replacements entries _ substituted
  obtain ⟨_, _, output, bytes, count, _, _, _, _, _, _, quoted⟩ :=
    substitute_success _ _ _ _ substituted
  let scope : Fin 9 := ⟨parameters.val + 1, by omega⟩
  let condition : encoding.CheckedBytes := ⟨packet.condition.term, alloc.vec.Vec.deref packet.condition.bytes⟩
  let declaration : assignment.Declaration := ⟨condition, packet.«parameters», packet.lengths⟩
  have view : bytes_quotation packet.condition = ok condition := rfl
  have admitted : admit_assignment condition packet.lengths = ok (.Ok declaration) := by
    apply (AssignmentAdmission.admit_iff _ _ _).mpr
    exact ⟨rfl, rfl, by simpa only [declaration, condition, retained] using arity.symm,
      by simpa only [declaration, retained] using (by omega : parameters.val < 8)⟩
  have sameTerm := ((Quotation.construct_iff _ _ _).mp quoted).2
  have sameArity : count.val = scope.val := by simpa only [sameTerm] using arity
  have inScope : targetScoped scope.val output := by
    have sameBody : packet.condition.term.body = output := by rw [sameTerm]
    simpa only [sameBody] using encoded.inScope
  exact ⟨scope, declaration, rfl,
    Quotation.realizes _ _ _ scope sameArity inScope quoted condition view _ _ admitted,
    retained, lengths, encoded⟩

private theorem cast_encodes {left right : Nat} (same : left = right)
    {lowered : core.Term} {indexed : Indexed.Term left} (encodes : Encodes lowered indexed) :
    Encodes lowered (cast (congrArg Indexed.Term same) indexed) := by
  subst right
  exact encodes

theorem checked_code_encodes {parameters : Nat} {expression : core.Expression} {scope : Fin 9}
    {lowered : core.Term} {arity : Usize} {bytes : Slice U8}
    (checked : SupportedAssignment.Checked parameters expression scope lowered arity bytes) :
    Encodes lowered checked.code.condition :=
  cast_encodes checked.witness_arity checked.lowering.encodes

theorem realized_code {expression : core.Expression} {scope : Fin 9}
    {declaration : assignment.Declaration}
    (realized : AssignmentRealization.Realizes expression scope declaration)
    (indexed : Indexed.Term (declaration.«parameters».val + 1))
    (encodes : Encodes declaration.condition.term.body indexed) :
    realized.checked.code = ⟨indexed, declaration.lengths.when_false.val,
      declaration.lengths.when_true.val⟩ := by
  have condition := (checked_code_encodes realized.checked).unique encodes
  change SupportedAssignment.Code.mk _ _ _ = _
  congr 1

theorem assignment_code {source : Nat} (original declaration : assignment.Declaration)
    (indexed : Indexed.Term (source + 1)) (encodes : Encodes original.condition.term.body indexed)
    (σ : Substitution source declaration.«parameters».val)
    (replacements : Slice term.Term) (entries : Replacements σ replacements)
    (packet : assignment.Quotation)
    (returned : substitute_assignment original declaration.«parameters» replacements = ok (.Ok packet))
    (view : declaration_quoted_assignment packet = ok declaration)
    {expression : core.Expression} {scope : Fin 9}
    (realized : AssignmentRealization.Realizes expression scope declaration) :
    realized.checked.code =
      (SupportedAssignment.Code.mk indexed original.lengths.when_false.val
        original.lengths.when_true.val).reindex σ := by
  obtain ⟨substituted, _, lengths⟩ := assignment_success _ _ _ _ returned
  obtain ⟨_, _, outputEncoding, _, _⟩ :=
    substitute_encodes _ _ encodes declaration.«parameters» σ replacements entries _ substituted
  have sameView : declaration = ⟨⟨packet.condition.term, alloc.vec.Vec.deref packet.condition.bytes⟩,
      packet.«parameters», packet.lengths⟩ := by
    simpa only [declaration_quoted_assignment, assignment.Quotation.declaration,
      encoding.Quotation.checked_bytes, bind_tc_ok, Result.ok.injEq] using view.symm
  have body : declaration.condition.term.body = packet.condition.term.body := by rw [sameView]
  have sameLengths : declaration.lengths = original.lengths := by rw [sameView]; exact lengths
  simpa only [SupportedAssignment.Code.reindex, sameLengths] using
    realized_code realized (indexed.substitute σ.lift) (body ▸ outputEncoding)

open CategoryTheory MinervaOrder MinervaOrder.FutureEvidence
open FunctorToTypesSlice RestrictedEvidence SupportedAssignment

universe u

/-- Whole records retain the witness and every entry through actual Rust substitution. -/
theorem assignment_filled {C : Type u} [Category.{u} C] {A : C ⥤ Type u}
    {source : Nat} (original declaration : assignment.Declaration)
    (indexed : Indexed.Term (source + 1)) (encodes : Encodes original.condition.term.body indexed)
    (σ : Substitution source declaration.«parameters».val)
    (replacements : Slice term.Term) (entries : Replacements σ replacements)
    (packet : assignment.Quotation)
    (returned : substitute_assignment original declaration.«parameters» replacements = ok (.Ok packet))
    (view : declaration_quoted_assignment packet = ok declaration)
    {expression : core.Expression} {scope : Fin 9}
    (realized : AssignmentRealization.Realizes expression scope declaration)
    (readout : A ⟶ (Functor.const C).obj (ULift.{u} Bool))
    (values : Indexed.Env declaration.«parameters».val) (V : C ⥤ Type u) (entry : Section V)
    {c : C} (R : Behavior A c) (w : (Assignment.support A).obj ⟨c, R⟩) :
    HEq (realized.checked.code.filled readout values V entry R w)
      ((Code.mk indexed original.lengths.when_false.val original.lengths.when_true.val).filled
        readout (σ.inputs values) V entry R w) := by
  rw [assignment_code original declaration indexed encodes σ replacements entries packet returned view realized]
  have transported := (Code.mk indexed original.lengths.when_false.val original.lengths.when_true.val).filled_reindex
    σ readout values V entry R w
  exact (cast_heq _ _).symm.trans (heq_of_eq transported)

end Vav.SubstitutionExecution

/-- info: 'Vav.SubstitutionExecution.add_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.SubstitutionExecution.add_bounded

/-- info: 'Vav.SubstitutionExecution.add_overflow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.SubstitutionExecution.add_overflow

/-- info: 'Vav.SubstitutionExecution.size_bounded_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.SubstitutionExecution.size_bounded_iff

/-- info: 'Vav.SubstitutionExecution.shift_encodes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.SubstitutionExecution.shift_encodes

/-- info: 'Vav.SubstitutionExecution.Replacements' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Vav.SubstitutionExecution.Replacements

/-- info: 'Vav.SubstitutionExecution.expand_encodes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.SubstitutionExecution.expand_encodes

/-- info: 'Vav.SubstitutionExecution.substitute_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.SubstitutionExecution.substitute_success

/-- info: 'Vav.SubstitutionExecution.context_parameter_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.SubstitutionExecution.context_parameter_bound

/-- info: 'Vav.SubstitutionExecution.substitute_encodes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.SubstitutionExecution.substitute_encodes

/-- info: 'Vav.SubstitutionExecution.assignment_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.SubstitutionExecution.assignment_success

/-- info: 'Vav.SubstitutionExecution.assignment_realizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.SubstitutionExecution.assignment_realizes

/-- info: 'Vav.SubstitutionExecution.checked_code_encodes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.SubstitutionExecution.checked_code_encodes

/-- info: 'Vav.SubstitutionExecution.realized_code' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.SubstitutionExecution.realized_code

/-- info: 'Vav.SubstitutionExecution.assignment_code' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.SubstitutionExecution.assignment_code

/-- info: 'Vav.SubstitutionExecution.assignment_filled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.SubstitutionExecution.assignment_filled
