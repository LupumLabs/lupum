import Minerva.Experiments.FutureEvidence.FutureEvidenceGateSourceOriginEndpoint
import Minerva.Verification.Vave.SequenceCut

/-! Which field observations can a closed native endpoint consumer express? -/

namespace Minerva.Verification.EndpointFactorization

open Vav.RecordContinuation

abbrev Row := Σ length : Nat, Fin length → Bool

/-- The empty case has no endpoint parameters. A singleton supplies the same bit twice. -/
def endpoints (row : Row) : Option (Bool × Bool) :=
  if h : row.1 = 0 then none
  else some (row.2 ⟨0, by omega⟩, row.2 ⟨row.1 - 1, by omega⟩)

private def observe (c : Cases) : Option (Bool × Bool) → Bool
  | none => c.empty
  | some (a, b) => Vav.Indexed.eval c.nonempty (a, (b, ()))

private theorem eval_endpoints (c : Cases) (row : Row) :
    c.eval row = observe c (endpoints row) := by
  unfold Cases.eval endpoints
  split <;> rfl

/-- Quote a Boolean function on the five possible endpoint observations. -/
def quoteTable (table : Option (Bool × Bool) → Bool) : Cases :=
  let last (first : Bool) : Vav.Indexed.Term 2 :=
    .branch (.param 1) (.lit (table (some (first, true)))) (.lit (table (some (first, false))))
  ⟨table none, .branch (.param 0) (last true) (last false)⟩

theorem eval_quoteTable (table : Option (Bool × Bool) → Bool) (row : Row) :
    (quoteTable table).eval row = table (endpoints row) := by
  rw [eval_endpoints]
  cases endpoints row with
  | none => rfl
  | some pair =>
    rcases pair with ⟨a, b⟩
    cases a <;> cases b <;> rfl

/-- Synthesize a selector from the admitted finite family. Unseen observations default to false. -/
def synthesize {ι : Type} (domain : List ι) (rows : ι → Row) (field : ι → Bool) : Cases :=
  quoteTable fun sig => domain.any fun i => decide (endpoints (rows i) = sig) && field i

def Consistent {ι : Type} (domain : List ι) (rows : ι → Row) (field : ι → Bool) : Prop :=
  ∀ i ∈ domain, ∀ j ∈ domain, endpoints (rows i) = endpoints (rows j) → field i = field j

theorem synthesize_correct {ι : Type} {domain : List ι} {rows : ι → Row} {field : ι → Bool}
    (consistent : Consistent domain rows field) {i : ι} (member : i ∈ domain) :
    (synthesize domain rows field).eval (rows i) = field i := by
  rw [synthesize, eval_quoteTable]
  cases value : field i with
  | true =>
    exact List.any_eq_true.mpr ⟨i, member, by simp [value]⟩
  | false =>
    apply Bool.eq_false_iff.mpr
    intro found
    obtain ⟨j, inside, hit⟩ := List.any_eq_true.mp found
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hit
    exact Bool.noConfusion (hit.2.symm.trans ((consistent j inside i member hit.1).trans value))

/-- A per-case field is expressible exactly when it is constant on endpoint fibers. -/
theorem expressible_iff {ι : Type} (domain : List ι) (rows : ι → Row) (field : ι → Bool) :
    (∃ c : Cases, ∀ i ∈ domain, c.eval (rows i) = field i) ↔ Consistent domain rows field := by
  constructor
  · rintro ⟨c, correct⟩ i hi j hj same
    rw [← correct i hi, ← correct j hj, eval_endpoints, eval_endpoints, same]
  · intro consistent
    exact ⟨synthesize domain rows field, fun _ member => synthesize_correct consistent member⟩

/-- Check the single synthesized consumer on every admissible input. -/
def admits {ι : Type} (domain : List ι) (rows : ι → Row) (field : ι → Bool) : Bool :=
  let c := synthesize domain rows field
  domain.all fun i => c.eval (rows i) == field i

theorem admits_iff {ι : Type} (domain : List ι) (rows : ι → Row) (field : ι → Bool) :
    admits domain rows field = true ↔ ∃ c : Cases, ∀ i ∈ domain, c.eval (rows i) = field i := by
  simp only [admits, List.all_eq_true, beq_iff_eq]
  constructor
  · exact fun correct => ⟨_, correct⟩
  · intro witness i member
    exact synthesize_correct ((expressible_iff domain rows field).mp witness) member

private def ofFields (fields : List Bool) : Row := ⟨fields.length, fields.get⟩

open Minerva.Experiments.FutureEvidence.GateSource in
/-- In the signed Long family index one is the last bit. -/
theorem signed_long_middle (b : Bool) :
    let fields := Kind.long.receiptEntries b
    fields[1]? = some ((⟨false, .param 1⟩ : Cases).eval (ofFields fields)) := by
  cases b <;> rfl

/-- Equal endpoints and different interiors exclude every single closed selector. -/
theorem arbitrary_middle_separates :
    ¬ ∃ c : Cases, ∀ middle : Bool, c.eval (ofFields [false, middle, true]) = middle := by
  rintro ⟨c, correct⟩
  have same : c.eval (ofFields [false, false, true]) = c.eval (ofFields [false, true, true]) := rfl
  rw [correct false, correct true] at same
  contradiction

theorem signed_long_table_admits :
    admits [false, true] (fun b => ofFields [!b, b, b]) id = true := rfl

theorem arbitrary_middle_table_refuses :
    admits [false, true] (fun b => ofFields [false, b, true]) id = false := rfl

theorem empty_row_table_refuses :
    admits [false, true] (fun _ => ofFields []) id = false := rfl

open Aeneas Aeneas.Std Result vav_core vave.continuation.sequence

/-- An admitted table supplies the operand of the generated selector once the
actual plan carries its quotation and the actual return has the claimed endpoints. -/
theorem native_synthesized_field {ι W : Type} (domain : List ι) (rows : ι → Row) (field : ι → Bool)
    (admitted : admits domain rows field = true) {i : ι} (member : i ∈ domain)
    (operation : owned.Operation) (program : record.Program) (consumer : record.continuation.Continuation)
    (checked : Desc.Vave.Record.Checked program consumer)
    (plan : checked.cases = synthesize domain rows field)
    {values : Vav.Indexed.Env checked.declaration.«parameters».val} {captures : Slice Bool}
    (agree : Vav.Evaluation.Captures values captures) (witness : W) (readout : Bool)
    (same : endpoints ((checked.realized.checked.code.recordCode checked.entry).eval values readout) =
      endpoints (rows i)) :
    owned.continuation.TailView.select ⟨operation, program, consumer, captures⟩ witness readout =
      ok (field i) := by
  have consistent := (expressible_iff domain rows field).mp ((admits_iff domain rows field).mp admitted)
  rw [Vave.Sequence.view_selection_eq _ _ _ checked values _ agree, plan, eval_endpoints, same,
    ← eval_endpoints, synthesize_correct consistent member]

/-- Two runs of a single checked Rust selector cannot separate equal endpoint observations. -/
theorem native_selection_congr {W₁ W₂ : Type} (operation : owned.Operation)
    (program : record.Program) (consumer : record.continuation.Continuation)
    (checked : Desc.Vave.Record.Checked program consumer)
    {left right : Vav.Indexed.Env checked.declaration.«parameters».val}
    {xs ys : Slice Bool} (hx : Vav.Evaluation.Captures left xs) (hy : Vav.Evaluation.Captures right ys)
    (w₁ : W₁) (w₂ : W₂) (b₁ b₂ : Bool)
    (same : endpoints ((checked.realized.checked.code.recordCode checked.entry).eval left b₁) =
      endpoints ((checked.realized.checked.code.recordCode checked.entry).eval right b₂)) :
    owned.continuation.TailView.select ⟨operation, program, consumer, xs⟩ w₁ b₁ =
      owned.continuation.TailView.select ⟨operation, program, consumer, ys⟩ w₂ b₂ := by
  rw [Vave.Sequence.view_selection_eq _ _ _ checked left _ hx,
    Vave.Sequence.view_selection_eq _ _ _ checked right _ hy, eval_endpoints, eval_endpoints, same]

end Minerva.Verification.EndpointFactorization

/-- info: 'Minerva.Verification.EndpointFactorization.endpoints' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.EndpointFactorization.endpoints

/-- info: 'Minerva.Verification.EndpointFactorization.quoteTable' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.EndpointFactorization.quoteTable

/-- info: 'Minerva.Verification.EndpointFactorization.eval_quoteTable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.EndpointFactorization.eval_quoteTable

/-- info: 'Minerva.Verification.EndpointFactorization.synthesize' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.EndpointFactorization.synthesize

/-- info: 'Minerva.Verification.EndpointFactorization.Consistent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.EndpointFactorization.Consistent

/-- info: 'Minerva.Verification.EndpointFactorization.synthesize_correct' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.EndpointFactorization.synthesize_correct

/-- info: 'Minerva.Verification.EndpointFactorization.expressible_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.EndpointFactorization.expressible_iff

/-- info: 'Minerva.Verification.EndpointFactorization.admits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.EndpointFactorization.admits

/-- info: 'Minerva.Verification.EndpointFactorization.admits_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.EndpointFactorization.admits_iff

/-- info: 'Minerva.Verification.EndpointFactorization.signed_long_middle' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.EndpointFactorization.signed_long_middle

/-- info: 'Minerva.Verification.EndpointFactorization.arbitrary_middle_separates' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.EndpointFactorization.arbitrary_middle_separates

/-- info: 'Minerva.Verification.EndpointFactorization.native_synthesized_field' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.EndpointFactorization.native_synthesized_field

/-- info: 'Minerva.Verification.EndpointFactorization.native_selection_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.EndpointFactorization.native_selection_congr

/-- info: 'Minerva.Verification.EndpointFactorization.signed_long_table_admits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.EndpointFactorization.signed_long_table_admits

/-- info: 'Minerva.Verification.EndpointFactorization.arbitrary_middle_table_refuses' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.EndpointFactorization.arbitrary_middle_table_refuses

/-- info: 'Minerva.Verification.EndpointFactorization.empty_row_table_refuses' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.EndpointFactorization.empty_row_table_refuses
