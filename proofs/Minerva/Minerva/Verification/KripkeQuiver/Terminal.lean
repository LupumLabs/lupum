import Minerva.Verification.KripkeQuiver.Admission

/-! Exact finite terminal classification of the actual generated receiver-indexed
    entry. Native carrier guarding and finality adequacy remain separate. -/

namespace Minerva.Verification.KripkeQuiver

open Aeneas Aeneas.Std Result ControlFlow WP
open minerva
open scoped Classical

variable {M F S Action E R : Type} {V A : Std.Usize}

/-- Numeric outgoing occurrences, retaining their exact incidence reads. -/
def HasOutgoing (incidences : Array potentia.quiver.Incidence A) (vertex : Std.Usize) : Prop :=
  ∃ (arrow : Std.Usize) (incidence : potentia.quiver.Incidence),
    incidences.val[arrow.val]? = some incidence ∧ incidence.source = vertex

/-- The policy answer is interpreted only after enumerated terminality. -/
def TerminalMeaning (MI : kripke.Model M S Action E) (FI : kripke.Final F S R)
    (model : M) (finality : F) (state : S) (verdict : kripke_quiver.Terminal R) : Prop :=
  match verdict with
  | .Live => ¬ (Kripke.enumerated MI model).Terminal state
  | .Final => (Kripke.enumerated MI model).Terminal state ∧ Kripke.Accepts FI finality state
  | .NonFinal refusal => (Kripke.enumerated MI model).Terminal state ∧
      FI.accepts finality state = ok (.Err refusal)

private def SuffixOutgoing (incidences : Array potentia.quiver.Incidence A)
    (vertex : Std.Usize) (start : Nat) : Prop :=
  ∃ (arrow : Std.Usize) (incidence : potentia.quiver.Incidence),
    start ≤ arrow.val ∧ incidences.val[arrow.val]? = some incidence ∧ incidence.source = vertex

private theorem suffix_next (incidences : Array potentia.quiver.Incidence A)
    (vertex current next : Std.Usize) (incidence : potentia.quiver.Incidence)
    (read : incidences.val[current.val]? = some incidence)
    (different : incidence.source ≠ vertex) (advanced : next.val = current.val + 1) :
    SuffixOutgoing incidences vertex current.val ↔ SuffixOutgoing incidences vertex next.val := by
  constructor
  · rintro ⟨arrow, found, afterCurrent, foundRead, matched⟩
    have notCurrent : arrow ≠ current := by
      intro same
      subst arrow
      have sameIncidence : found = incidence := Option.some.inj (foundRead.symm.trans read)
      exact different (sameIncidence ▸ matched)
    have afterNext : next.val ≤ arrow.val := by
      have : arrow.val ≠ current.val := fun same => notCurrent (UScalar.eq_of_val_eq same)
      omega
    exact ⟨arrow, found, afterNext, foundRead, matched⟩
  · rintro ⟨arrow, found, afterNext, foundRead, matched⟩
    exact ⟨arrow, found, by omega, foundRead, matched⟩

private theorem outgoing_loop_eq (incidences : Array potentia.quiver.Incidence A)
    (vertex : Std.Usize) (iter : core.ops.range.Range Std.Usize)
    (ending : iter.end = A) (within : iter.start.val ≤ A.val) :
    kripke_quiver.ClosedView.has_outgoing_loop iter incidences vertex =
      ok (decide (SuffixOutgoing incidences vertex iter.start.val)) := by
  unfold kripke_quiver.ClosedView.has_outgoing_loop
  rw [loop.eq_1]
  unfold kripke_quiver.ClosedView.has_outgoing_loop.body
  by_cases before : iter.start.val < iter.end.val
  · obtain ⟨⟨selected, next⟩, advanced, chosen, nextValue, nextEnd⟩ := spec_imp_exists
      (core.iter.range.IteratorRange.next_Usize_some_spec iter before)
    subst selected
    rw [advanced]
    simp only [bind_tc_ok]
    dsimp! only
    have currentBound : iter.start.val < incidences.val.length := by
      simpa only [incidences.property, ending] using before
    let incidence := incidences.val[iter.start.val]
    have read : incidences.val[iter.start.val]? = some incidence :=
      List.getElem?_eq_getElem currentBound
    have indexed : Array.index_usize incidences iter.start = ok incidence := by
      simp [Array.index_usize, read]
    rw [indexed]
    simp only [bind_tc_ok, potentia.quiver.Incidence.impl.source]
    by_cases matched : incidence.source = vertex
    · have found : SuffixOutgoing incidences vertex iter.start.val :=
        ⟨iter.start, incidence, le_rfl, read, matched⟩
      simp [matched, found]
    · have nextEnding : next.end = A := nextEnd.trans ending
      have nextWithin : next.start.val ≤ A.val := by rw [ending] at before; omega
      have continued := outgoing_loop_eq incidences vertex next nextEnding nextWithin
      have suffix := suffix_next incidences vertex iter.start next.start incidence read matched
        nextValue
      simp only [if_neg matched]
      change kripke_quiver.ClosedView.has_outgoing_loop next incidences vertex = _
      rw [continued]
      exact congrArg (fun proposition => ok (decide proposition)) (propext suffix.symm)
  · obtain ⟨⟨selected, next⟩, exhausted, noneSelected, sameRange⟩ := spec_imp_exists
      (core.iter.range.IteratorRange.next_Usize_none_spec iter (by omega))
    subst selected
    rw [exhausted]
    have absent : ¬ SuffixOutgoing incidences vertex iter.start.val := by
      rintro ⟨arrow, incidence, afterStart, read, _⟩
      have bound := (List.getElem?_eq_some_iff.mp read).choose
      rw [incidences.property] at bound
      rw [ending] at before
      omega
    simp [absent]
termination_by A.val - iter.start.val
decreasing_by
  rw [ending] at before
  omega

/-- The actual bounded scan terminates, returning exactly its numeric predicate. -/
theorem has_outgoing_eq (V : Std.Usize) (MI : kripke.Model M S Action E)
    (AE : core.cmp.Eq Action) (incidences : Array potentia.quiver.Incidence A)
    (vertex : Std.Usize) :
    kripke_quiver.ClosedView.has_outgoing V MI AE incidences vertex =
      ok (decide (HasOutgoing incidences vertex)) := by
  unfold kripke_quiver.ClosedView.has_outgoing
  rw [outgoing_loop_eq incidences vertex ⟨0#usize, A⟩ rfl (by simp)]
  congr 2
  exact propext (by simp [SuffixOutgoing, HasOutgoing])

private theorem terminal_at_read (MI : kripke.Model M S Action E)
    (AE : core.cmp.Eq Action) (FI : kripke.Final F S R)
    (view : View M S Action E V A) (index : Std.Usize) (finality : F) (state : S)
    (read : view.quiver.vertices.val[index.val]? = some state) :
    kripke_quiver.ClosedView.terminal_at MI AE FI view index finality =
      if HasOutgoing view.quiver.arrows index then
        ok (some (kripke_quiver.Terminal.Live : kripke_quiver.Terminal R)) else (do
        let answer ← FI.accepts finality state
        ok (some (match answer with
          | .Ok _ => kripke_quiver.Terminal.Final
          | .Err refusal => kripke_quiver.Terminal.NonFinal refusal))) := by
  have bound : index.val < V.val := by
    have within := (List.getElem?_eq_some_iff.mp read).choose
    simpa only [view.quiver.vertices.property] using within
  have indexed : Array.index_usize view.quiver.vertices index = ok state := by
    simp [Array.index_usize, read]
  unfold kripke_quiver.ClosedView.terminal_at
  simp only [potentia.quiver.Quiv.vertex, core.bool.Bool.then_some, UScalar.lt_equiv,
    bound, decide_true, ↓reduceIte, bind_tc_ok,
    core.option.Option.Insts.CoreOpsTry_traitTry.branch]
  unfold kripke_quiver.ClosedView.classify_vertex
  simp only [potentia.quiver.Quiv.incidences, potentia.quiver.Vertex.impl.index, bind_tc_ok]
  rw [has_outgoing_eq V MI AE view.quiver.arrows index]
  by_cases outgoing : HasOutgoing view.quiver.arrows index
  · simp [outgoing]
  · simp only [outgoing, decide_false, Bool.false_eq_true, ↓reduceIte,
      potentia.quiver.Vertex.label, bind_tc_ok]
    rw [indexed]
    simp only [bind_tc_ok]
    cases FI.accepts finality state with
    | fail error => rfl
    | div => rfl
    | ok reply => cases reply <;> rfl

/-- Exact receiver lookup, outgoing short circuit, and finality result channels. -/
theorem terminal_at_eq (MI : kripke.Model M S Action E) (AE : core.cmp.Eq Action)
    (FI : kripke.Final F S R) (view : View M S Action E V A) (index : Std.Usize)
    (finality : F) :
    kripke_quiver.ClosedView.terminal_at MI AE FI view index finality =
      match view.quiver.vertices.val[index.val]? with
      | none => ok none
      | some state =>
        if HasOutgoing view.quiver.arrows index then ok (some .Live) else (do
          let answer ← FI.accepts finality state
          ok (some (match answer with | .Ok _ => .Final | .Err refusal => .NonFinal refusal))) := by
  cases read : view.quiver.vertices.val[index.val]? with
  | some state => exact terminal_at_read MI AE FI view index finality state read
  | none =>
    have outside : ¬ index.val < V.val := by
      intro within
      have bound : index.val < view.quiver.vertices.val.length := by
        simpa only [view.quiver.vertices.property] using within
      have found := List.getElem?_eq_getElem bound
      rw [read] at found
      cases found
    simp [kripke_quiver.ClosedView.terminal_at, potentia.quiver.Quiv.vertex,
      core.bool.Bool.then_some, UScalar.lt_equiv, outside,
      core.option.Option.Insts.CoreOpsTry_traitTry.branch,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual]

/-- An absent represented index produces no verdict or policy call. -/
theorem terminal_at_none_iff (MI : kripke.Model M S Action E) (AE : core.cmp.Eq Action)
    (FI : kripke.Final F S R) (view : View M S Action E V A) (index : Std.Usize)
    (finality : F) :
    kripke_quiver.ClosedView.terminal_at MI AE FI view index finality = ok none ↔
      ¬ index.val < V.val := by
  rw [terminal_at_eq MI AE FI view index finality]
  cases read : view.quiver.vertices.val[index.val]? with
  | none =>
    simp only [true_iff]
    have outside := List.getElem?_eq_none_iff.mp read
    rw [view.quiver.vertices.property] at outside
    omega
  | some state =>
    have bound := (List.getElem?_eq_some_iff.mp read).choose
    have inside : index.val < V.val := by simpa only [view.quiver.vertices.property] using bound
    by_cases outgoing : HasOutgoing view.quiver.arrows index
    · simp [outgoing, inside]
    · cases answer : FI.accepts finality state with
      | fail error => simp [outgoing, inside, answer]
      | div => simp [outgoing, inside, answer]
      | ok reply => cases reply <;> simp [outgoing, inside, answer]

/-- Live is exactly an outgoing numeric occurrence at a represented index. -/
theorem terminal_at_live_iff (MI : kripke.Model M S Action E) (AE : core.cmp.Eq Action)
    (FI : kripke.Final F S R) (view : View M S Action E V A) (index : Std.Usize)
    (finality : F) :
    kripke_quiver.ClosedView.terminal_at MI AE FI view index finality = ok (some .Live) ↔
      index.val < V.val ∧ HasOutgoing view.quiver.arrows index := by
  rw [terminal_at_eq MI AE FI view index finality]
  cases read : view.quiver.vertices.val[index.val]? with
  | none =>
    have outside : ¬ index.val < V.val := by
      have beyond := List.getElem?_eq_none_iff.mp read
      rw [view.quiver.vertices.property] at beyond
      omega
    simp [outside]
  | some state =>
    have bound := (List.getElem?_eq_some_iff.mp read).choose
    have inside : index.val < V.val := by simpa only [view.quiver.vertices.property] using bound
    by_cases outgoing : HasOutgoing view.quiver.arrows index
    · simp [outgoing, inside]
    · cases answer : FI.accepts finality state with
      | fail error => simp [outgoing, inside, answer]
      | div => simp [outgoing, inside, answer]
      | ok reply => cases reply <;> simp [outgoing, inside, answer]

/-- Final preserves the exact terminal row label and successful policy answer. -/
theorem terminal_at_final_iff (MI : kripke.Model M S Action E) (AE : core.cmp.Eq Action)
    (FI : kripke.Final F S R) (view : View M S Action E V A) (index : Std.Usize)
    (finality : F) :
    kripke_quiver.ClosedView.terminal_at MI AE FI view index finality = ok (some .Final) ↔
      ∃ state, view.quiver.vertices.val[index.val]? = some state ∧
        ¬ HasOutgoing view.quiver.arrows index ∧ FI.accepts finality state = ok (.Ok ()) := by
  rw [terminal_at_eq MI AE FI view index finality]
  cases read : view.quiver.vertices.val[index.val]? with
  | none => simp
  | some state =>
    by_cases outgoing : HasOutgoing view.quiver.arrows index
    · simp [outgoing]
    · cases answer : FI.accepts finality state with
      | fail error => simp [outgoing, answer]
      | div => simp [outgoing, answer]
      | ok reply => cases reply with
        | Ok accepted => cases accepted; simp [outgoing, answer]
        | Err refusal => simp [outgoing, answer]

/-- NonFinal preserves the exact terminal row label and actual refusal. -/
theorem terminal_at_nonfinal_iff (MI : kripke.Model M S Action E) (AE : core.cmp.Eq Action)
    (FI : kripke.Final F S R) (view : View M S Action E V A) (index : Std.Usize)
    (finality : F) (refusal : R) :
    kripke_quiver.ClosedView.terminal_at MI AE FI view index finality =
        ok (some (.NonFinal refusal)) ↔
      ∃ state, view.quiver.vertices.val[index.val]? = some state ∧
        ¬ HasOutgoing view.quiver.arrows index ∧ FI.accepts finality state = ok (.Err refusal) := by
  rw [terminal_at_eq MI AE FI view index finality]
  cases read : view.quiver.vertices.val[index.val]? with
  | none => simp
  | some state =>
    by_cases outgoing : HasOutgoing view.quiver.arrows index
    · simp [outgoing]
    · cases answer : FI.accepts finality state with
      | fail error => simp [outgoing, answer]
      | div => simp [outgoing, answer]
      | ok reply => cases reply <;> simp [outgoing, answer]

/-- Outer failure comes only from finality at the exact represented terminal row. -/
theorem terminal_at_fail_iff (MI : kripke.Model M S Action E) (AE : core.cmp.Eq Action)
    (FI : kripke.Final F S R) (view : View M S Action E V A) (index : Std.Usize)
    (finality : F) (failure : Error) :
    kripke_quiver.ClosedView.terminal_at MI AE FI view index finality = fail failure ↔
      ∃ state, view.quiver.vertices.val[index.val]? = some state ∧
        ¬ HasOutgoing view.quiver.arrows index ∧ FI.accepts finality state = fail failure := by
  rw [terminal_at_eq MI AE FI view index finality]
  cases read : view.quiver.vertices.val[index.val]? with
  | none => simp
  | some state =>
    by_cases outgoing : HasOutgoing view.quiver.arrows index
    · simp [outgoing]
    · cases answer : FI.accepts finality state with
      | fail error => simp [outgoing, answer]
      | div => simp [outgoing, answer]
      | ok reply => cases reply <;> simp [outgoing, answer]

/-- Outer divergence comes only from finality at the exact represented terminal row. -/
theorem terminal_at_div_iff (MI : kripke.Model M S Action E) (AE : core.cmp.Eq Action)
    (FI : kripke.Final F S R) (view : View M S Action E V A) (index : Std.Usize)
    (finality : F) :
    kripke_quiver.ClosedView.terminal_at MI AE FI view index finality = div ↔
      ∃ state, view.quiver.vertices.val[index.val]? = some state ∧
        ¬ HasOutgoing view.quiver.arrows index ∧ FI.accepts finality state = div := by
  rw [terminal_at_eq MI AE FI view index finality]
  cases read : view.quiver.vertices.val[index.val]? with
  | none => simp
  | some state =>
    by_cases outgoing : HasOutgoing view.quiver.arrows index
    · simp [outgoing]
    · cases answer : FI.accepts finality state with
      | fail error => simp [outgoing, answer]
      | div => simp [outgoing, answer]
      | ok reply => cases reply <;> simp [outgoing, answer]

/-- Admission relates numeric outgoing occurrences to enumerated nonterminality. -/
theorem AdmissionWitness.outgoing_iff_nonterminal (MI : kripke.Model M S Action E)
    (view : View M S Action E V A) (inspections : Std.Usize)
    (admitted : AdmissionWitness MI view inspections) (index : Std.Usize) (state : S)
    (read : view.quiver.vertices.val[index.val]? = some state) :
    HasOutgoing view.quiver.arrows index ↔ ¬ (Kripke.enumerated MI view.model).Terminal state := by
  have bound : index.val < V.val := by
    have within := (List.getElem?_eq_some_iff.mp read).choose
    simpa only [view.quiver.vertices.property] using within
  have terminal := admitted.terminal_iff_no_outgoing MI view inspections index state bound read
  constructor
  · rintro ⟨arrow, incidence, incidenceRead, sameIndex⟩ terminalState
    exact terminal.mp terminalState arrow incidence incidenceRead sameIndex
  · intro notTerminal
    by_contra noOutgoing
    apply notTerminal
    apply terminal.mpr
    intro arrow incidence incidenceRead sameIndex
    exact noOutgoing ⟨arrow, incidence, incidenceRead, sameIndex⟩

/-- A normal verdict has its policy meaning at the exact admitted indexed label. -/
theorem terminal_at_semantic (MI : kripke.Model M S Action E) (AE : core.cmp.Eq Action)
    (FI : kripke.Final F S R) (view : View M S Action E V A) (finality : F)
    (rowInspections : Std.Usize) (admitted : AdmissionWitness MI view rowInspections)
    (index : Std.Usize) (state : S) (verdict : kripke_quiver.Terminal R)
    (read : view.quiver.vertices.val[index.val]? = some state)
    (returned : kripke_quiver.ClosedView.terminal_at MI AE FI view index finality =
      ok (some verdict)) :
    TerminalMeaning MI FI view.model finality state verdict := by
  have outgoing := admitted.outgoing_iff_nonterminal MI view rowInspections index state read
  cases verdict with
  | Live => exact outgoing.mp ((terminal_at_live_iff MI AE FI view index finality).mp returned).2
  | Final =>
    obtain ⟨found, foundRead, noOutgoing, accepted⟩ :=
      (terminal_at_final_iff MI AE FI view index finality).mp returned
    have same : found = state := Option.some.inj (foundRead.symm.trans read)
    subst found
    exact ⟨not_not.mp (fun notTerminal => noOutgoing (outgoing.mpr notTerminal)), accepted⟩
  | NonFinal refusal =>
    obtain ⟨found, foundRead, noOutgoing, refused⟩ :=
      (terminal_at_nonfinal_iff MI AE FI view index finality refusal).mp returned
    have same : found = state := Option.some.inj (foundRead.symm.trans read)
    subst found
    exact ⟨not_not.mp (fun notTerminal => noOutgoing (outgoing.mpr notTerminal)), refused⟩

end Minerva.Verification.KripkeQuiver

/-- info: 'Minerva.Verification.KripkeQuiver.has_outgoing_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.has_outgoing_eq

/-- info: 'Minerva.Verification.KripkeQuiver.terminal_at_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.terminal_at_eq

/-- info: 'Minerva.Verification.KripkeQuiver.terminal_at_none_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.terminal_at_none_iff

/-- info: 'Minerva.Verification.KripkeQuiver.terminal_at_live_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.terminal_at_live_iff

/-- info: 'Minerva.Verification.KripkeQuiver.terminal_at_final_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.terminal_at_final_iff

/-- info: 'Minerva.Verification.KripkeQuiver.terminal_at_nonfinal_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.terminal_at_nonfinal_iff

/-- info: 'Minerva.Verification.KripkeQuiver.terminal_at_fail_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.terminal_at_fail_iff

/-- info: 'Minerva.Verification.KripkeQuiver.terminal_at_div_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.terminal_at_div_iff

/-- info: 'Minerva.Verification.KripkeQuiver.AdmissionWitness.outgoing_iff_nonterminal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.AdmissionWitness.outgoing_iff_nonterminal

/-- info: 'Minerva.Verification.KripkeQuiver.terminal_at_semantic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.terminal_at_semantic
