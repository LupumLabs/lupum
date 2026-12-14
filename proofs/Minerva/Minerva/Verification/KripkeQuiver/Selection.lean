import Minerva.Verification.KripkeQuiver.RootedWord
import ResultModel.Dependent

/-! Specification sequencing of actual generated root and word calls.
    A normal word refusal retains its root; outer failure and divergence do not.
    Native custody, mutable effects and a Rust wrapper remain separate obligations. -/

namespace Minerva.Verification.KripkeQuiver

open Aeneas Aeneas.Std Result
open MinervaExtract.ResultModel
open minerva

variable {M S Action E : Type} {V A CAP : Std.Usize}

/-- One selected root with the exact normal result of attempting its supplied word. -/
structure WordAttempt (M S Action E : Type) (V A CAP : Std.Usize) where
  root : potentia.quiver.Vertex S V A
  result : core.result.Result (Execution M S Action E V A CAP) (kripke_quiver.WordError E)

/-- Root refusal stops sequencing; either normal word result returns a root packet. -/
def select_word (MI : kripke.Model M S Action E) (AE : core.cmp.Eq Action)
    (view : View M S Action E V A) (source requested initialInspections : Std.Usize)
    (word : Slice Std.Usize) :
    Dependent.Computation (WordAttempt M S Action E V A CAP) (kripke_quiver.RootError E) :=
  Dependent.chain (kripke_quiver.ClosedView.root MI AE view source requested initialInspections)
    (fun root => do
      let result ← kripke_quiver.ClosedView.interpret_word CAP MI AE view root.index word
      ok (.Ok { root, result }))

/-- A returned packet records both actual calls, including a normal word refusal. -/
theorem select_word_returned_iff (MI : kripke.Model M S Action E) (AE : core.cmp.Eq Action)
    (view : View M S Action E V A) (source requested initialInspections : Std.Usize)
    (word : Slice Std.Usize) (attempt : WordAttempt M S Action E V A CAP) :
    select_word MI AE view source requested initialInspections word = ok (.Ok attempt) ↔
      kripke_quiver.ClosedView.root MI AE view source requested initialInspections =
        ok (.Ok attempt.root) ∧
      kripke_quiver.ClosedView.interpret_word CAP MI AE view attempt.root.index word =
        ok attempt.result := by
  unfold select_word
  rw [Dependent.chain_success]
  constructor
  · rintro ⟨root, rootReturned, wordReturned⟩
    cases wordRun : kripke_quiver.ClosedView.interpret_word CAP MI AE view root.index word with
    | fail error => simp [wordRun] at wordReturned
    | div => simp [wordRun] at wordReturned
    | ok result =>
      simp only [wordRun, bind_tc_ok, Result.ok.injEq, core.result.Result.Ok.injEq] at wordReturned
      cases wordReturned
      exact ⟨rootReturned, wordRun⟩
  · rintro ⟨rootReturned, wordReturned⟩
    refine ⟨attempt.root, rootReturned, ?_⟩
    rw [wordReturned]
    cases attempt
    rfl

/-- An outer normal refusal is exactly root refusal, before the word continuation. -/
theorem select_word_refusal_iff (MI : kripke.Model M S Action E) (AE : core.cmp.Eq Action)
    (view : View M S Action E V A) (source requested initialInspections : Std.Usize)
    (word : Slice Std.Usize) (error : kripke_quiver.RootError E) :
    select_word (CAP := CAP) MI AE view source requested initialInspections word =
      ok (.Err error) ↔
      kripke_quiver.ClosedView.root MI AE view source requested initialInspections =
        ok (.Err error) := by
  cases rootRun : kripke_quiver.ClosedView.root MI AE view source requested initialInspections with
  | fail failure => simp [select_word, Dependent.chain, rootRun]
  | div => simp [select_word, Dependent.chain, rootRun]
  | ok result =>
    cases result with
    | Err foundError => simp [select_word, Dependent.chain, rootRun]
    | Ok root =>
      cases wordRun : kripke_quiver.ClosedView.interpret_word CAP MI AE view root.index word <;>
        simp [select_word, Dependent.chain, rootRun, wordRun]

/-- Both normal word results retain the producer's literal initial semantics.
Only a returned execution receives successful-word and reachability evidence. -/
structure WordAttemptWitness (MI : kripke.Model M S Action E) (AE : core.cmp.Eq Action)
    (view : View M S Action E V A) (source requested initialInspections : Std.Usize)
    (word : Slice Std.Usize) (attempt : WordAttempt M S Action E V A CAP) : Prop where
  root_returned : kripke_quiver.ClosedView.root MI AE view source requested initialInspections =
    ok (.Ok attempt.root)
  word_returned : kripke_quiver.ClosedView.interpret_word CAP MI AE view attempt.root.index word =
    ok attempt.result
  root_admission : RootAdmissionResult MI view source requested initialInspections (.Ok attempt.root)
  initial : ∃ start, view.quiver.vertices.val[source.val]? = some start ∧
    requested.val < initialInspections.val ∧
    MI.initial view.model requested = ok (.Ok (some start)) ∧
    InitialPrefix MI view.model requested.val ∧ Kripke.Root MI view.model start
  word : match attempt.result with
    | .Err _ => True
    | .Ok execution =>
      RootedWordWitness MI view source requested initialInspections word attempt.root execution

/-- Admission and true-answer soundness certify the exact selected packet. -/
theorem select_word_witness (MI : kripke.Model M S Action E) (AE : core.cmp.Eq Action)
    (view : View M S Action E V A) (rowInspections : Std.Usize)
    (admitted : AdmissionWitness MI view rowInspections)
    (source requested initialInspections : Std.Usize) (word : Slice Std.Usize)
    (stateSound : Kripke.EqSound MI)
    (actionSound : ∀ x y, AE.partialEqInst.eq x y = ok true → x = y)
    (attempt : WordAttempt M S Action E V A CAP)
    (returned : select_word MI AE view source requested initialInspections word =
      ok (.Ok attempt)) :
    WordAttemptWitness MI AE view source requested initialInspections word attempt := by
  obtain ⟨rootReturned, wordReturned⟩ :=
    (select_word_returned_iff MI AE view source requested initialInspections word attempt).mp returned
  obtain ⟨_, rootIndex, _, start, sourceRead, bound, initial, successfulPrefix, rooted⟩ :=
    root_success MI AE view source requested initialInspections stateSound attempt.root rootReturned
  refine ⟨rootReturned, wordReturned,
    root_classified MI AE view source requested initialInspections (.Ok attempt.root) rootReturned,
    ⟨start, sourceRead, bound, initial, successfulPrefix, rooted⟩, ?_⟩
  cases found : attempt.result with
  | Err error => trivial
  | Ok execution =>
    apply rooted_word_success MI AE view rowInspections admitted source requested initialInspections
      word stateSound actionSound attempt.root execution rootReturned
    simpa only [rootIndex, found] using wordReturned

/-- Attach evidence to either normal word result without changing its retained root. -/
noncomputable def certify_selected_word (MI : kripke.Model M S Action E) (AE : core.cmp.Eq Action)
    (view : View M S Action E V A) (rowInspections : Std.Usize)
    (admitted : AdmissionWitness MI view rowInspections)
    (source requested initialInspections : Std.Usize) (word : Slice Std.Usize)
    (stateSound : Kripke.EqSound MI)
    (actionSound : ∀ x y, AE.partialEqInst.eq x y = ok true → x = y) :
    Dependent.Computation
      {attempt : WordAttempt M S Action E V A CAP //
        WordAttemptWitness MI AE view source requested initialInspections word attempt}
      (kripke_quiver.RootError E) :=
  Dependent.certify (WordAttemptWitness MI AE view source requested initialInspections word)
    (select_word MI AE view source requested initialInspections word)
    (select_word_witness MI AE view rowInspections admitted source requested initialInspections word
      stateSound actionSound)

/-- Erasure preserves packets, root refusals, outer failures and divergence. -/
theorem certify_selected_word_erases (MI : kripke.Model M S Action E) (AE : core.cmp.Eq Action)
    (view : View M S Action E V A) (rowInspections : Std.Usize)
    (admitted : AdmissionWitness MI view rowInspections)
    (source requested initialInspections : Std.Usize) (word : Slice Std.Usize)
    (stateSound : Kripke.EqSound MI)
    (actionSound : ∀ x y, AE.partialEqInst.eq x y = ok true → x = y) :
    Dependent.chain
      (certify_selected_word (CAP := CAP) MI AE view rowInspections admitted source requested
        initialInspections word stateSound actionSound)
      (fun attempt => ok (.Ok attempt.val)) =
      select_word (CAP := CAP) MI AE view source requested initialInspections word :=
  Dependent.certify_erases _ _ _

end Minerva.Verification.KripkeQuiver

/-- info: 'Minerva.Verification.KripkeQuiver.select_word_returned_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.select_word_returned_iff

/-- info: 'Minerva.Verification.KripkeQuiver.select_word_refusal_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.select_word_refusal_iff

/-- info: 'Minerva.Verification.KripkeQuiver.select_word_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.select_word_witness

/--
info: 'Minerva.Verification.KripkeQuiver.certify_selected_word_erases' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.certify_selected_word_erases
