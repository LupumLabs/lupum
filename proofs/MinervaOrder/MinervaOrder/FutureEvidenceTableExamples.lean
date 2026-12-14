import MinervaOrder.FutureEvidenceTableTransport
import MinervaOrder.RestrictedEvidenceStableArguments
import MinervaOrder.RestrictedEvidenceExamples

namespace MinervaOrder.FutureEvidence.TableExamples

open CategoryTheory RestrictedEvidence FunctorToTypesSlice

private abbrev World := Fin 2 × Fin 2

private def gauge (w : World) (b : Bool) : Bool :=
  if w = (0, 1) then !b else b

private theorem gauge_involutive (w : World) (b : Bool) : gauge w (gauge w b) = b := by
  by_cases h : w = (0, 1) <;> simp [gauge, h]

private abbrev arguments : World ⥤ Type where
  obj _ := Bool
  map {s t} _ := ↾fun b => gauge t (gauge s b)
  map_id s := by ext b; exact gauge_involutive s b
  map_comp {s t v} _ _ := by ext b; exact (congrArg (gauge v) (gauge_involutive t _)).symm

private theorem stable : Cartesian (forget arguments) := by
  constructor
  · apply (forget_lifts_iff arguments).2
    intro s t f b
    refine ⟨gauge s (gauge t b), ?_⟩
    change gauge t (gauge s (gauge s (gauge t b))) = b
    rw [gauge_involutive, gauge_involutive]
  · intro s t f x y same _
    have twice := congrArg (fun b => gauge s (gauge t b)) same
    change gauge s (gauge t (gauge t (gauge s x))) =
      gauge s (gauge t (gauge t (gauge s y))) at twice
    change (x : Bool) = (y : Bool)
    simpa only [gauge_involutive] using twice

private abbrev phase : World ⥤ RestrictedEvidence.Examples.World where
  obj w := w.1
  map f := f.1

private abbrev context : World ⥤ Type := (Functor.const _).obj PUnit
private abbrev values := CategoryOfElements.π arguments ⋙ phase ⋙ RestrictedEvidence.Examples.infiniteMerging
private noncomputable abbrev functions := (Algebra.valueDependentProduct (forget arguments)).obj values
private abbrev root : context.Elements := ⟨(0, 0), PUnit.unit⟩
private abbrev permuted : context.Elements := ⟨(0, 1), PUnit.unit⟩
private abbrev finalWorld : context.Elements := ⟨(1, 1), PUnit.unit⟩

private def permute : root ⟶ permuted :=
  CategoryOfElements.homMk _ _ (𝟙 (0 : Fin 2), RestrictedEvidence.Examples.step) rfl

private def finish : root ⟶ finalWorld :=
  CategoryOfElements.homMk _ _ (RestrictedEvidence.Examples.step, RestrictedEvidence.Examples.step) rfl

private def table (offset : Nat) : CurrentTable (forget arguments) values root := by
  intro x
  change Nat
  exact if x.val = true then offset + 1 else offset

private noncomputable def function (offset : Nat) : functions.obj root :=
  (Algebra.dependentTableEquiv stable values root).symm (table offset)

theorem permuted_argument_reads_its_predecessor :
    (table 0).transport stable permute ⟨true, rfl⟩ = (0 : Nat) :=
  CurrentTable.transport_entry stable permute (table 0) ⟨false, rfl⟩ ⟨true, rfl⟩ rfl

theorem infinite_results_distinguish_functions : function 0 ≠ function 2 := by
  intro same
  have entry := congrArg
    (fun f => Algebra.dependentTableEquiv stable values root f ⟨false, rfl⟩) same
  simp [function, table] at entry

theorem distinct_functions_merge : functions.map finish (function 0) = functions.map finish (function 2) := by
  apply (Algebra.dependentTableEquiv stable values finalWorld).injective
  funext x
  exact Unit.ext _ _

/-- Exact endpoint equality cannot be a natural constant-Boolean operation. -/
theorem no_natural_exact_equality :
    ¬∃ equal : RestrictedEvidence.product functions functions ⟶ (Functor.const _).obj Bool,
      ∀ c (f g : functions.obj c), equal.app c (f, g) = true ↔ f = g := by
  rintro ⟨equal, reflects⟩
  have later := (reflects finalWorld _ _).2 distinct_functions_merge
  let pair : (RestrictedEvidence.product functions functions).obj root := (function 0, function 2)
  have natural := equal.naturality_apply finish pair
  change equal.app finalWorld (functions.map finish (function 0), functions.map finish (function 2)) =
    equal.app root (function 0, function 2) at natural
  exact infinite_results_distinguish_functions ((reflects root _ _).1 (natural.symm.trans later))

theorem future_argument_birth_excludes_stability :
    ¬Cartesian (forget RestrictedEvidence.Examples.growing) :=
  fun stable => RestrictedEvidence.Examples.growing_rejects_weakening stable.1

private abbrev emptyArguments : World ⥤ Type := (Functor.const _).obj PEmpty

private theorem emptyStable : Cartesian (forget emptyArguments) := by
  constructor
  · intro s t f d
    exact d.elim
  · intro s t f x
    exact x.elim

theorem empty_arguments_determine_one_function (B : emptyArguments.Elements ⥤ Type)
    (f g : ((Algebra.valueDependentProduct (forget emptyArguments)).obj B).obj root) : f = g := by
  apply (Algebra.dependentTableEquiv emptyStable B root).injective
  funext x
  exact x.val.elim

private def indices (c : context.Elements) : Fin 2 ≃ CurrentArgument (forget arguments) c :=
  finTwoEquiv.trans
    { toFun := fun b => ⟨b, Subsingleton.elim (α := PUnit) _ _⟩
      invFun := Subtype.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

theorem different_codes_denote_the_same_future_function :
    Algebra.decodeTable (B := values) stable (indices root) (fun _ (code : Nat × Bool) => code.1)
        (fun i => (i.val, false)) =
      Algebra.decodeTable (B := values) stable (indices root) (fun _ (code : Nat × Bool) => code.1)
        (fun i => (i.val, true)) := by
  apply (Algebra.compareTable_eq_true (B := values) (Code := fun _ : Fin 2 => Nat × Bool) stable (indices root)
    (fun _ (code : Nat × Bool) => code.1)
    (fun _ a b => decide (a.1 = b.1)) (by intros; simp; rfl) _ _).1
  rfl

private def swap (i : Fin 2) : Fin 2 := finTwoEquiv.symm (!finTwoEquiv i)

private theorem swap_aligned (i : Fin 2) :
    arguments.map permute.val (indices root (swap i)).val = (indices permuted i).val := by
  fin_cases i <;> rfl

private abbrev natCode (i : Fin 2) (code : Nat) : values.obj ⟨root.1, (indices root i).val⟩ := code
private abbrev permutedCode (i : Fin 2) (code : Nat) :
    values.obj ⟨permuted.1, (indices permuted i).val⟩ := code

theorem permuted_codes_realize_future_transport (table : Fin 2 → Nat) :
    Algebra.decodeTable stable (indices permuted) permutedCode
        (FiniteTable.transport swap (fun _ n => n) table) =
      functions.map permute (Algebra.decodeTable stable (indices root) natCode table) :=
  Algebra.decodeTable_transport stable permute (indices root) (indices permuted)
    natCode permutedCode swap swap_aligned (fun _ n => n) (fun _ _ => rfl) table

theorem aligned_comparison_accepts_permutation :
    FiniteTable.compare (fun _ (a b : Nat) => decide (a = b))
      (FiniteTable.transport swap (fun _ n => n) (fun i => i.val)) (fun i => 1 - i.val) = true ∧
    Algebra.decodeTable stable (indices permuted) permutedCode (fun i => 1 - i.val) =
      functions.map permute (Algebra.decodeTable stable (indices root) natCode (fun i => i.val)) := by
  constructor
  · rfl
  · rw [← permuted_codes_realize_future_transport]
    apply (Algebra.compareTable_eq_true stable (indices permuted) permutedCode
      (fun _ (a b : Nat) => decide (a = b)) (by intros; simp; rfl) _ _).1
    rfl

theorem unaligned_comparison_rejects_permutation :
    FiniteTable.compare (fun _ (a b : Nat) => decide (a = b))
      (fun i : Fin 2 => i.val) (fun i => 1 - i.val) = false := rfl

private abbrev finalCode (i : Fin 2) (code : Unit) :
    values.obj ⟨finalWorld.1, (indices finalWorld i).val⟩ := code

theorem merging_codes_realize_future_transport (table : Fin 2 → Nat) :
    Algebra.decodeTable stable (indices finalWorld) finalCode
        (FiniteTable.transport id (fun _ (_ : Nat) => ()) table) =
      functions.map finish (Algebra.decodeTable stable (indices root) natCode table) := by
  apply Algebra.decodeTable_transport stable finish (indices root) (indices finalWorld)
    natCode finalCode id _ (fun _ _ => ()) (fun _ _ => rfl) table
  intro i
  fin_cases i <;> rfl

theorem merging_code_comparison_changes_verdict :
    FiniteTable.compare (fun _ (a b : Nat) => decide (a = b))
        (fun i : Fin 2 => i.val) (fun i => i.val + 2) = false ∧
      FiniteTable.compare (fun _ (a b : Unit) => decide (a = b))
        (FiniteTable.transport id (fun _ (_ : Nat) => ()) (fun i : Fin 2 => i.val))
        (FiniteTable.transport id (fun _ (_ : Nat) => ()) (fun i : Fin 2 => i.val + 2)) = true :=
  ⟨rfl, rfl⟩

private def emptyIndices : Fin 0 ≃ CurrentArgument (forget emptyArguments) root where
  toFun i := i.elim0
  invFun x := x.val.elim
  left_inv i := i.elim0
  right_inv x := x.val.elim

theorem empty_codes_compare_as_future_functions
    (B : emptyArguments.Elements ⥤ Type) {Code : Fin 0 → Type}
    (decode : ∀ i, Code i → B.obj ⟨root.1, (emptyIndices i).val⟩)
    (equal : ∀ i, Code i → Code i → Bool) (left right : ∀ i, Code i) :
    FiniteTable.compare equal left right = true ∧
      Algebra.decodeTable emptyStable emptyIndices decode left =
        Algebra.decodeTable emptyStable emptyIndices decode right :=
  ⟨FiniteTable.compare_empty equal left right,
    (Algebra.compareTable_eq_true emptyStable emptyIndices decode equal
      (fun i => i.elim0) left right).1 (FiniteTable.compare_empty equal left right)⟩

private def Entry (i : Fin 2) := if i = 0 then Nat else Bool
private def EntryCode (i : Fin 2) := Entry i × Bool
private instance (i : Fin 2) : DecidableEq (Entry i) := by
  unfold Entry
  split <;> infer_instance
private def decode (i : Fin 2) (code : EntryCode i) : Entry i := code.1
private def equal (i : Fin 2) (a b : EntryCode i) : Bool :=
  decide (a.1 = b.1)

private theorem equal_reflects (i : Fin 2) (a b : EntryCode i) :
    equal i a b = true ↔ decode i a = decode i b := by
  simp [equal, decode]

theorem different_codes_compare_by_dependent_values (entry : ∀ i, Entry i) :
    FiniteTable.compare equal (fun i => (entry i, false)) (fun i => (entry i, true)) = true :=
  (FiniteTable.compare_eq_true decode equal equal_reflects _ _).2 (fun _ => rfl)

end MinervaOrder.FutureEvidence.TableExamples

/-- info: 'MinervaOrder.FutureEvidence.TableExamples.permuted_argument_reads_its_predecessor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.TableExamples.permuted_argument_reads_its_predecessor

/-- info: 'MinervaOrder.FutureEvidence.TableExamples.infinite_results_distinguish_functions' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.TableExamples.infinite_results_distinguish_functions

/-- info: 'MinervaOrder.FutureEvidence.TableExamples.distinct_functions_merge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.TableExamples.distinct_functions_merge

/-- info: 'MinervaOrder.FutureEvidence.TableExamples.no_natural_exact_equality' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.TableExamples.no_natural_exact_equality

/-- info: 'MinervaOrder.FutureEvidence.TableExamples.future_argument_birth_excludes_stability' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.TableExamples.future_argument_birth_excludes_stability

/-- info: 'MinervaOrder.FutureEvidence.TableExamples.empty_arguments_determine_one_function' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.TableExamples.empty_arguments_determine_one_function

/-- info: 'MinervaOrder.FutureEvidence.TableExamples.different_codes_denote_the_same_future_function' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.TableExamples.different_codes_denote_the_same_future_function

/-- info: 'MinervaOrder.FutureEvidence.TableExamples.different_codes_compare_by_dependent_values' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.TableExamples.different_codes_compare_by_dependent_values

/-- info: 'MinervaOrder.FutureEvidence.TableExamples.permuted_codes_realize_future_transport' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.TableExamples.permuted_codes_realize_future_transport

/-- info: 'MinervaOrder.FutureEvidence.TableExamples.aligned_comparison_accepts_permutation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.TableExamples.aligned_comparison_accepts_permutation

/-- info: 'MinervaOrder.FutureEvidence.TableExamples.unaligned_comparison_rejects_permutation' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.TableExamples.unaligned_comparison_rejects_permutation

/-- info: 'MinervaOrder.FutureEvidence.TableExamples.merging_codes_realize_future_transport' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.TableExamples.merging_codes_realize_future_transport

/-- info: 'MinervaOrder.FutureEvidence.TableExamples.merging_code_comparison_changes_verdict' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.TableExamples.merging_code_comparison_changes_verdict

/-- info: 'MinervaOrder.FutureEvidence.TableExamples.empty_codes_compare_as_future_functions' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.TableExamples.empty_codes_compare_as_future_functions
