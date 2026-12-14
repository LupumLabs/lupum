import Minerva.Verification.KripkeQuiver.Selection

/-! Actual constructor and selection returns retain the produced view.
    Normal root refusal stays nested; outer failure and divergence return no packet.
    This specification composition grants no Rust wrapper or native custody. -/

namespace Minerva.Verification.KripkeQuiver

open Aeneas Aeneas.Std Result
open MinervaExtract.ResultModel
open minerva

variable {M S Action E : Type} {V A CAP : Std.Usize}

/-- The actual produced view with either normal result of selecting its word. -/
structure AdmittedWordAttempt (M S Action E : Type) (V A CAP : Std.Usize) where
  view : View M S Action E V A
  result : core.result.Result (WordAttempt M S Action E V A CAP) (kripke_quiver.RootError E)

/-- Constructor refusal stops selection; both normal selection results retain the view. -/
def admit_and_select_word (MI : kripke.Model M S Action E) (AE : core.cmp.Eq Action)
    (model : M) (states : Array S V) (arrows : Array potentia.quiver.Incidence A)
    (slots : Array Std.Usize A) (rowInspections source requested initialInspections : Std.Usize)
    (word : Slice Std.Usize) :
    Dependent.Computation (AdmittedWordAttempt M S Action E V A CAP)
      (kripke_quiver.AdmissionError E) :=
  Dependent.chain (kripke_quiver.ClosedView.new MI AE model states arrows slots rowInspections)
    (fun view => do
      let result ← select_word (CAP := CAP) MI AE view source requested initialInspections word
      ok (.Ok { view, result }))

/-- Every normal packet identifies its actual producer and exact later selection result. -/
theorem admit_and_select_word_returned_iff (MI : kripke.Model M S Action E) (AE : core.cmp.Eq Action)
    (model : M) (states : Array S V) (arrows : Array potentia.quiver.Incidence A)
    (slots : Array Std.Usize A) (rowInspections source requested initialInspections : Std.Usize)
    (word : Slice Std.Usize) (attempt : AdmittedWordAttempt M S Action E V A CAP) :
    admit_and_select_word MI AE model states arrows slots rowInspections source requested
      initialInspections word = ok (.Ok attempt) ↔
      kripke_quiver.ClosedView.new MI AE model states arrows slots rowInspections =
        ok (.Ok attempt.view) ∧
      select_word MI AE attempt.view source requested initialInspections word = ok attempt.result := by
  unfold admit_and_select_word
  rw [Dependent.chain_success]
  constructor
  · rintro ⟨view, viewReturned, selectionReturned⟩
    cases selectionRun : select_word (CAP := CAP) MI AE view source requested initialInspections word with
    | fail error => simp [selectionRun] at selectionReturned
    | div => simp [selectionRun] at selectionReturned
    | ok result =>
      simp only [selectionRun, bind_tc_ok, Result.ok.injEq, core.result.Result.Ok.injEq]
        at selectionReturned
      cases selectionReturned
      exact ⟨viewReturned, selectionRun⟩
  · rintro ⟨viewReturned, selectionReturned⟩
    refine ⟨attempt.view, viewReturned, ?_⟩
    rw [selectionReturned]
    cases attempt
    rfl

/-- Only constructor refusal occupies the enclosing normal error channel. -/
theorem admit_and_select_word_refusal_iff (MI : kripke.Model M S Action E) (AE : core.cmp.Eq Action)
    (model : M) (states : Array S V) (arrows : Array potentia.quiver.Incidence A)
    (slots : Array Std.Usize A) (rowInspections source requested initialInspections : Std.Usize)
    (word : Slice Std.Usize) (error : kripke_quiver.AdmissionError E) :
    admit_and_select_word (CAP := CAP) MI AE model states arrows slots rowInspections source requested
      initialInspections word = ok (.Err error) ↔
      kripke_quiver.ClosedView.new MI AE model states arrows slots rowInspections = ok (.Err error) := by
  cases viewRun : kripke_quiver.ClosedView.new MI AE model states arrows slots rowInspections with
  | fail failure => simp [admit_and_select_word, Dependent.chain, viewRun]
  | div => simp [admit_and_select_word, Dependent.chain, viewRun]
  | ok result =>
    cases result with
    | Err foundError => simp [admit_and_select_word, Dependent.chain, viewRun]
    | Ok view =>
      cases selectionRun : select_word (CAP := CAP) MI AE view source requested initialInspections word <;>
        simp [admit_and_select_word, Dependent.chain, viewRun, selectionRun]

/-- Outer failure comes from construction or selection on its actual successful view. -/
theorem admit_and_select_word_failed_iff (MI : kripke.Model M S Action E) (AE : core.cmp.Eq Action)
    (model : M) (states : Array S V) (arrows : Array potentia.quiver.Incidence A)
    (slots : Array Std.Usize A) (rowInspections source requested initialInspections : Std.Usize)
    (word : Slice Std.Usize) (failure : Error) :
    admit_and_select_word (CAP := CAP) MI AE model states arrows slots rowInspections source requested
      initialInspections word = fail failure ↔
      kripke_quiver.ClosedView.new MI AE model states arrows slots rowInspections = fail failure ∨
      ∃ view, kripke_quiver.ClosedView.new MI AE model states arrows slots rowInspections =
        ok (.Ok view) ∧
        select_word (CAP := CAP) MI AE view source requested initialInspections word = fail failure := by
  cases viewRun : kripke_quiver.ClosedView.new MI AE model states arrows slots rowInspections with
  | fail error => simp [admit_and_select_word, Dependent.chain, viewRun]
  | div => simp [admit_and_select_word, Dependent.chain, viewRun]
  | ok result =>
    cases result with
    | Err error => simp [admit_and_select_word, Dependent.chain, viewRun]
    | Ok view =>
      simp only [admit_and_select_word, Dependent.chain, viewRun]
      constructor
      · intro failed
        right
        refine ⟨view, rfl, ?_⟩
        cases selectionRun : select_word (CAP := CAP) MI AE view source requested initialInspections word <;>
          simp_all
      · rintro (impossible | ⟨foundView, returned, failed⟩)
        · cases impossible
        · simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at returned
          subst foundView
          simp [failed]

/-- Divergence retains its stage equation but supplies no normal view packet. -/
theorem admit_and_select_word_diverged_iff (MI : kripke.Model M S Action E) (AE : core.cmp.Eq Action)
    (model : M) (states : Array S V) (arrows : Array potentia.quiver.Incidence A)
    (slots : Array Std.Usize A) (rowInspections source requested initialInspections : Std.Usize)
    (word : Slice Std.Usize) :
    admit_and_select_word (CAP := CAP) MI AE model states arrows slots rowInspections source requested
      initialInspections word = div ↔
      kripke_quiver.ClosedView.new MI AE model states arrows slots rowInspections = div ∨
      ∃ view, kripke_quiver.ClosedView.new MI AE model states arrows slots rowInspections =
        ok (.Ok view) ∧
        select_word (CAP := CAP) MI AE view source requested initialInspections word = div := by
  cases viewRun : kripke_quiver.ClosedView.new MI AE model states arrows slots rowInspections with
  | fail error => simp [admit_and_select_word, Dependent.chain, viewRun]
  | div => simp [admit_and_select_word, Dependent.chain, viewRun]
  | ok result =>
    cases result with
    | Err error => simp [admit_and_select_word, Dependent.chain, viewRun]
    | Ok view =>
      simp only [admit_and_select_word, Dependent.chain, viewRun]
      constructor
      · intro divergent
        right
        refine ⟨view, rfl, ?_⟩
        cases selectionRun : select_word (CAP := CAP) MI AE view source requested initialInspections word <;>
          simp_all
      · rintro (impossible | ⟨foundView, returned, divergent⟩)
        · cases impossible
        · simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at returned
          subst foundView
          simp [divergent]

/-- Constructor formation and its exact inputs survive either normal selection result. -/
structure AdmittedWordAttemptWitness (MI : kripke.Model M S Action E) (AE : core.cmp.Eq Action)
    (model : M) (states : Array S V) (arrows : Array potentia.quiver.Incidence A)
    (slots : Array Std.Usize A) (rowInspections source requested initialInspections : Std.Usize)
    (word : Slice Std.Usize) (attempt : AdmittedWordAttempt M S Action E V A CAP) : Prop where
  view_returned : kripke_quiver.ClosedView.new MI AE model states arrows slots rowInspections =
    ok (.Ok attempt.view)
  model_retained : attempt.view.model = model
  states_retained : attempt.view.quiver.vertices = states
  arrows_retained : attempt.view.quiver.arrows = arrows
  slots_retained : attempt.view.slots = slots
  admitted : AdmissionWitness MI attempt.view rowInspections
  select_returned : select_word MI AE attempt.view source requested initialInspections word =
    ok attempt.result
  selection : match attempt.result with
    | .Err error =>
      RootAdmissionResult MI attempt.view source requested initialInspections (.Err error)
    | .Ok selected =>
      WordAttemptWitness MI AE attempt.view source requested initialInspections word selected

/-- Separate constructor and true-answer laws certify only actual normal packets. -/
theorem admit_and_select_word_witness (MI : kripke.Model M S Action E) (AE : core.cmp.Eq Action)
    (model : M) (states : Array S V) (arrows : Array potentia.quiver.Incidence A)
    (slots : Array Std.Usize A) (rowInspections : Std.Usize) (neSound : NeAcceptSound MI)
    (source requested initialInspections : Std.Usize) (word : Slice Std.Usize)
    (stateSound : Kripke.EqSound MI)
    (actionSound : ∀ x y, AE.partialEqInst.eq x y = ok true → x = y)
    (attempt : AdmittedWordAttempt M S Action E V A CAP)
    (returned : admit_and_select_word MI AE model states arrows slots rowInspections source requested
      initialInspections word = ok (.Ok attempt)) :
    AdmittedWordAttemptWitness MI AE model states arrows slots rowInspections source requested
      initialInspections word attempt := by
  obtain ⟨viewReturned, selectionReturned⟩ :=
    (admit_and_select_word_returned_iff MI AE model states arrows slots rowInspections source requested
      initialInspections word attempt).mp returned
  obtain ⟨modelRetained, statesRetained, arrowsRetained, slotsRetained, admitted⟩ :=
    view_new_success MI AE model states arrows slots rowInspections neSound attempt.view viewReturned
  refine ⟨viewReturned, modelRetained, statesRetained, arrowsRetained, slotsRetained, admitted,
    selectionReturned, ?_⟩
  cases found : attempt.result with
  | Err error =>
    apply root_classified MI AE attempt.view source requested initialInspections (.Err error)
    apply (select_word_refusal_iff MI AE attempt.view source requested initialInspections word error).mp
    simpa only [found] using selectionReturned
  | Ok selected =>
    apply select_word_witness MI AE attempt.view rowInspections admitted source requested
      initialInspections word stateSound actionSound selected
    simpa only [found] using selectionReturned

/-- Attach formation and selection evidence without discarding the produced receiver. -/
noncomputable def certify_admitted_word (MI : kripke.Model M S Action E) (AE : core.cmp.Eq Action)
    (model : M) (states : Array S V) (arrows : Array potentia.quiver.Incidence A)
    (slots : Array Std.Usize A) (rowInspections : Std.Usize) (neSound : NeAcceptSound MI)
    (source requested initialInspections : Std.Usize) (word : Slice Std.Usize)
    (stateSound : Kripke.EqSound MI)
    (actionSound : ∀ x y, AE.partialEqInst.eq x y = ok true → x = y) :
    Dependent.Computation
      {attempt : AdmittedWordAttempt M S Action E V A CAP //
        AdmittedWordAttemptWitness MI AE model states arrows slots rowInspections source requested
          initialInspections word attempt}
      (kripke_quiver.AdmissionError E) :=
  Dependent.certify
    (AdmittedWordAttemptWitness MI AE model states arrows slots rowInspections source requested
      initialInspections word)
    (admit_and_select_word MI AE model states arrows slots rowInspections source requested
      initialInspections word)
    (admit_and_select_word_witness MI AE model states arrows slots rowInspections neSound source requested
      initialInspections word stateSound actionSound)

/-- Proof erasure preserves all packets, constructor refusals, outer failures and divergence. -/
theorem certify_admitted_word_erases (MI : kripke.Model M S Action E) (AE : core.cmp.Eq Action)
    (model : M) (states : Array S V) (arrows : Array potentia.quiver.Incidence A)
    (slots : Array Std.Usize A) (rowInspections : Std.Usize) (neSound : NeAcceptSound MI)
    (source requested initialInspections : Std.Usize) (word : Slice Std.Usize)
    (stateSound : Kripke.EqSound MI)
    (actionSound : ∀ x y, AE.partialEqInst.eq x y = ok true → x = y) :
    Dependent.chain
      (certify_admitted_word (CAP := CAP) MI AE model states arrows slots rowInspections neSound source
        requested initialInspections word stateSound actionSound)
      (fun attempt => ok (.Ok attempt.val)) =
      admit_and_select_word (CAP := CAP) MI AE model states arrows slots rowInspections source requested
        initialInspections word :=
  Dependent.certify_erases _ _ _

end Minerva.Verification.KripkeQuiver

/--
info: 'Minerva.Verification.KripkeQuiver.admit_and_select_word_returned_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.admit_and_select_word_returned_iff

/--
info: 'Minerva.Verification.KripkeQuiver.admit_and_select_word_refusal_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.admit_and_select_word_refusal_iff

/--
info: 'Minerva.Verification.KripkeQuiver.admit_and_select_word_failed_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.admit_and_select_word_failed_iff

/--
info: 'Minerva.Verification.KripkeQuiver.admit_and_select_word_diverged_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.admit_and_select_word_diverged_iff

/--
info: 'Minerva.Verification.KripkeQuiver.admit_and_select_word_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.admit_and_select_word_witness

/--
info: 'Minerva.Verification.KripkeQuiver.certify_admitted_word_erases' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.certify_admitted_word_erases
