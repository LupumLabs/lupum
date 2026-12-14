import Desc.Admission
import Desc.Provenance

open Aeneas Aeneas.Std Result ControlFlow Error WP
open affectio

namespace Desc

theorem read_total (term : desc.Term) (env : Slice Bool) (prior : desc.Packet)
    (state : desc.State) (hs : ScopedTerm env.val.length term) :
    ∃ bit, desc.read term env prior state = ok bit := by
  cases term with
  | Constant bit => exact ⟨bit, rfl⟩
  | Axis axis =>
    obtain ⟨bit, hb, _⟩ := spec_imp_exists (Slice.index_usize_spec env axis hs)
    exact ⟨bit, hb⟩
  | Last => exact ⟨prior.value, rfl⟩
  | Witness =>
    obtain ⟨v, hv, _⟩ := spec_imp_exists
      (Usize.rem_spec (x := alloc.vec.Vec.len state.prefix) (y := 2#usize) (by decide))
    exact ⟨_, by simp only [desc.read, desc.read_dependent, hv, bind_tc_ok]; rfl⟩
  | Allowance =>
    obtain ⟨v, hv, _⟩ := spec_imp_exists
      (U64.rem_spec (x := state.allowance) (y := 2#u64) (by decide))
    exact ⟨_, by simp only [desc.read, desc.read_dependent, hv, bind_tc_ok]; rfl⟩

theorem single_spec {α : Type} (x : α) :
    ∃ v, desc.single x = ok v ∧ v.val = [x] := by
  obtain ⟨v, hv, hp⟩ := vec_push (alloc.vec.Vec.new α) x (by scalar_tac)
  exact ⟨v, hv, by simpa using hp⟩

theorem pair_spec {α : Type} (x y : α) :
    ∃ v, desc.pair x y = ok v ∧ v.val = [x, y] := by
  obtain ⟨v, hv, hp⟩ := single_spec x
  obtain ⟨v', hv', hp'⟩ := vec_push v y (by rw [hp]; scalar_tac)
  exact ⟨v', by simp [desc.pair, hv, hv'], by simp [hp', hp]⟩

/-- The fault disposition carries no returned resource. -/
def OutcomeShape (outcome : desc.Outcome) : Prop :=
  match outcome.tag with
  | .Ok | .Refusal => outcome.resource.isSome = true
  | .Fault => outcome.resource = none

/-- Evaluation changes protocol data without changing resource identity or liveness. -/
def StateFrame (before after : desc.State) : Prop :=
  after.key = before.key ∧ after.live = before.live

def OutcomeFrame (before : desc.State) (outcome : desc.Outcome) : Prop :=
  ∀ after, outcome.resource = some after → StateFrame before after

def StoppedFrame (before : desc.State) : Option desc.Outcome → Prop
  | none => True
  | some outcome => OutcomeFrame before outcome

def PrimitiveBound (state : desc.State) : desc.StepResult → Prop
  | .Returned packet next =>
    next.prefix.val.length ≤ state.prefix.val.length + 1 ∧ packet.view = next ∧ StateFrame state next
  | .Stopped outcome =>
    outcome.history.val.length ≤ 1 ∧ outcome.trace.val.length ≤ 2 ∧
      (writeBits outcome.trace.val).length ≤ 1 ∧ OutcomeShape outcome ∧ OutcomeFrame state outcome

theorem primitive_total (step : desc.Step) (env : Slice Bool) (prior : desc.Packet)
    (state : desc.State) (hs : ScopedTerm env.val.length step.term)
    (hroom : state.prefix.val.length < Usize.max) :
    ∃ result, desc.primitive step env prior state = ok result ∧ PrimitiveBound state result ∧
      PrimitiveTrace step env prior state result := by
  obtain ⟨bit, hbit⟩ := read_total step.term env prior state hs
  simp only [desc.primitive, hbit, bind_tc_ok]
  by_cases ha : state.allowance = 0#u64
  · simp only [ha, ↓reduceIte, bind_tc_ok, state_clone]
    obtain ⟨history, hh, hhv⟩ := single_spec
      ({ value := bit, view := state,
         witness := { before := state.epoch, after := state.epoch, bit, tag := step.tag } } : desc.Packet)
    obtain ⟨trace, ht, htv⟩ := single_spec desc.Event.RefuseAllowance
    refine ⟨_, by simp only [hh, ht, bind_tc_ok]; rfl, ?_, ?_⟩
    · simp [PrimitiveBound, StateFrame, OutcomeFrame, OutcomeShape, hhv, htv, writeBits]
    · exact ⟨bit, hbit, by simp [ha, RefusalTrace, receipt, hhv, htv]⟩
  · simp only [ha, ↓reduceIte]
    by_cases he : state.epoch = core.num.U64.MAX
    · simp only [if_pos he, bind_tc_ok, state_clone]
      obtain ⟨history, hh, hhv⟩ := single_spec
        ({ value := bit, view := state,
           witness := { before := state.epoch, after := state.epoch, bit, tag := step.tag } } : desc.Packet)
      obtain ⟨trace, ht, htv⟩ := single_spec desc.Event.RefuseEpoch
      refine ⟨_, by simp only [hh, ht, bind_tc_ok]; rfl, ?_, ?_⟩
      · simp [PrimitiveBound, StateFrame, OutcomeFrame, OutcomeShape, hhv, htv, writeBits]
      · exact ⟨bit, hbit, by simp [ha, he, RefusalTrace, receipt, hhv, htv]⟩
    · simp only [if_neg he, bind_tc_ok]
      have hne : state.epoch.val ≠ U64.max := by
        intro heq
        apply he
        apply UScalar.eq_of_val_eq
        exact heq.trans (by simp [U64.max_eq, core.num.U64.MAX, U64.rMax])
      have heval : state.epoch.val < U64.max := by
        have hmax : state.epoch.val ≤ U64.max := by scalar_tac
        omega
      obtain ⟨epoch, hep, hepv⟩ := spec_imp_exists
        (U64.add_spec (x := state.epoch) (y := 1#u64) (by scalar_tac))
      obtain ⟨bits, hp, hpv⟩ := vec_push state.prefix bit hroom
      obtain ⟨allowance, hal, halv⟩ := spec_imp_exists
        (U64.sub_spec (x := state.allowance) (y := 1#u64) (by scalar_tac))
      have htransition : AppendTransition state bit { state with epoch, «prefix» := bits, allowance } := by
        refine ⟨rfl, rfl, hpv, ?_, ?_⟩
        · simpa using hepv
        · dsimp only
          scalar_tac
      simp only [hep, hp, hal, bind_tc_ok, state_clone]
      cases hk : step.kind with
      | Append =>
        refine ⟨_, rfl, by simp [PrimitiveBound, StateFrame, hpv], bit, hbit, ?_⟩
        simp only [ha, he, hk, ↓reduceIte]
        exact ⟨_, htransition, rfl⟩
      | RefuseAfterAppend =>
        obtain ⟨history, hh, hhv⟩ := single_spec
          ({ value := bit, view := { state with epoch, «prefix» := bits, allowance },
             witness := { before := state.epoch, after := epoch, bit, tag := step.tag } } : desc.Packet)
        obtain ⟨trace, ht, htv⟩ := pair_spec (.Write state.key bit) desc.Event.RefuseDomain
        refine ⟨_, by simp only [hh, ht, bind_tc_ok]; rfl, ?_, bit, hbit, ?_⟩
        · simp [PrimitiveBound, StateFrame, OutcomeFrame, OutcomeShape, hhv, htv, writeBits]
        · simp only [ha, he, hk, ↓reduceIte]
          exact ⟨_, htransition, _, rfl, by simp [RefusalTrace, receipt, hhv, htv]⟩
      | FaultAfterAppend =>
        obtain ⟨trace, ht, htv⟩ := pair_spec (.Write state.key bit) desc.Event.Fault
        refine ⟨_, by simp only [ht, bind_tc_ok]; rfl, ?_, bit, hbit, ?_⟩
        · simp [PrimitiveBound, StateFrame, OutcomeFrame, OutcomeShape, htv, writeBits]
        · simp only [ha, he, hk, ↓reduceIte]
          exact ⟨_, htransition, _, rfl, rfl, rfl, rfl, htv⟩

def StoppedShape : Option desc.Outcome → Prop
  | none => True
  | some outcome => OutcomeShape outcome

theorem run_loop_total (program : desc.Program) (env : Slice Bool)
    (initial state : desc.State) (prior : desc.Packet) (history : alloc.vec.Vec desc.Packet)
    (trace : alloc.vec.Vec desc.Event) (index : Std.Usize) (stopped : Option desc.Outcome)
    (hs : ∀ step ∈ program.steps.val, ScopedTerm env.val.length step.term)
    (hi : index.val ≤ program.steps.val.length)
    (hp : state.prefix.val.length + (program.steps.val.length - index.val) ≤ Usize.max)
    (hh : history.val.length + (program.steps.val.length - index.val) ≤ Usize.max)
    (ht : trace.val.length + 2 * (program.steps.val.length - index.val) ≤ Usize.max)
    (ho : StoppedShape stopped) (hf : StoppedFrame state stopped)
    (hprovenance : ExecutionPrefix program env initial index.val state prior history.val trace.val stopped) :
    ∃ result, desc.run_admitted_loop program env state.key state.epoch state.prefix
      state.allowance state.live prior.value prior.view prior.witness history trace index stopped =
        ok result ∧ StoppedShape result.2.2.2.2.2.2.2 ∧
      result.2.2.2.2.2.2.1.val.length ≤ trace.val.length + 2 * (program.steps.val.length - index.val) ∧
      (writeBits result.2.2.2.2.2.2.1.val).length ≤
        (writeBits trace.val).length + (program.steps.val.length - index.val) ∧
      result.1 = state.key ∧ result.2.2.2.2.1 = state.live ∧
      StoppedFrame state result.2.2.2.2.2.2.2 ∧
      CompletePrefix program env initial
        { key := result.1, epoch := result.2.1, «prefix» := result.2.2.1,
          allowance := result.2.2.2.1, live := result.2.2.2.2.1 }
        result.2.2.2.2.2.1.val result.2.2.2.2.2.2.1.val result.2.2.2.2.2.2.2 := by
  unfold desc.run_admitted_loop
  apply spec_imp_exists
  apply loop.spec_decr_nat
    (inv := fun (key, epoch, bits, allowance, live, value, view, witness, hist, events, pos, stop) =>
      pos.val ≤ program.steps.val.length ∧
      bits.val.length + (program.steps.val.length - pos.val) ≤ Usize.max ∧
      hist.val.length + (program.steps.val.length - pos.val) ≤ Usize.max ∧
      events.val.length + 2 * (program.steps.val.length - pos.val) ≤ Usize.max ∧
      events.val.length + 2 * (program.steps.val.length - pos.val) ≤
        trace.val.length + 2 * (program.steps.val.length - index.val) ∧
      (writeBits events.val).length + (program.steps.val.length - pos.val) ≤
        (writeBits trace.val).length + (program.steps.val.length - index.val) ∧
      StoppedShape stop ∧ key = state.key ∧ live = state.live ∧ StoppedFrame state stop ∧
      ExecutionPrefix program env initial pos.val
        { key, epoch, «prefix» := bits, allowance, live } { value, view, witness } hist.val events.val stop)
    (measure := fun (_, _, _, _, _, _, _, _, _, _, pos, _) =>
      program.steps.val.length - pos.val)
  · rintro ⟨key, epoch, bits, allowance, live, value, view, witness, hist, events, pos, stop⟩
      ⟨hpos, hbits, hhist, hevents, htrace, hwrites, hstop, hkey, hlive, hframe, hpath⟩
    dsimp only at hpos hbits hhist hevents htrace hwrites hstop hkey hlive hframe hpath ⊢
    rw [desc.run_admitted_loop.body]
    by_cases hlt : pos.val < program.steps.val.length
    · have hn : pos < alloc.vec.Vec.len program.steps := by simpa using hlt
      simp only [if_pos hn]
      cases stop with
      | some outcome =>
        simp only [core.option.Option.is_none]
        change StoppedShape (some outcome) ∧
          events.val.length ≤ trace.val.length + 2 * (program.steps.val.length - index.val) ∧
          (writeBits events.val).length ≤
            (writeBits trace.val).length + (program.steps.val.length - index.val) ∧
          key = state.key ∧ live = state.live ∧ StoppedFrame state (some outcome) ∧
          CompletePrefix program env initial { key, epoch, «prefix» := bits, allowance, live }
            hist.val events.val (some outcome)
        exact ⟨hstop, by omega, by omega, hkey, hlive, hframe, pos.val,
          { value, view, witness }, hpath, Or.inr rfl⟩
      | none =>
        simp only [show core.option.Option.is_none (none : Option desc.Outcome) = true from rfl,
          ↓reduceIte]
        rw [vec_index _ _ hlt, bind_tc_ok, state_clone, bind_tc_ok]
        obtain ⟨result, hr, hb, hstep⟩ := primitive_total program.steps.val[pos.val] env
          { value, view, witness } { key, epoch, «prefix» := bits, allowance, live }
          (hs _ (List.getElem_mem hlt)) (by dsimp only; omega)
        erw [hr, bind_tc_ok]
        obtain ⟨next, hnxt, hnval⟩ := spec_imp_exists
          (Usize.add_spec (x := pos) (y := 1#usize)
            (by have := program.steps.property; scalar_tac))
        have hnv : next.val = pos.val + 1 := by simpa using hnval
        cases result with
        | Returned packet current =>
          obtain ⟨events', hev, hevv⟩ := vec_push events (.Write current.key packet.value) (by omega)
          obtain ⟨hist', hh', hhv⟩ := vec_push hist packet (by omega)
          simp only [hev, hh', packet_clone, hnxt, bind_tc_ok]
          change (next.val ≤ program.steps.val.length ∧
            current.prefix.val.length + (program.steps.val.length - next.val) ≤ Usize.max ∧
            hist'.val.length + (program.steps.val.length - next.val) ≤ Usize.max ∧
            events'.val.length + 2 * (program.steps.val.length - next.val) ≤ Usize.max ∧
            events'.val.length + 2 * (program.steps.val.length - next.val) ≤
              trace.val.length + 2 * (program.steps.val.length - index.val) ∧
            (writeBits events'.val).length + (program.steps.val.length - next.val) ≤
              (writeBits trace.val).length + (program.steps.val.length - index.val) ∧
            True ∧ current.key = state.key ∧ current.live = state.live ∧ True ∧
              ExecutionPrefix program env initial next.val current packet hist'.val events'.val none) ∧
            program.steps.val.length - next.val < program.steps.val.length - pos.val
          dsimp only [PrimitiveBound] at hb
          refine ⟨⟨by omega, ?_, ?_, ?_, ?_, ?_, trivial,
            hb.2.2.1.trans hkey, hb.2.2.2.trans hlive, trivial, ?_⟩, by omega⟩
          · omega
          · simp only [hhv, List.length_append, List.length_singleton]; omega
          · simp only [hevv, List.length_append, List.length_singleton]; omega
          · simp only [hevv, List.length_append, List.length_singleton]; omega
          · simp only [hevv, writeBits_append, writeBits, List.length_append, List.length_cons,
              List.length_nil]; omega
          · rw [hnv, hhv, hevv]
            exact hpath.returned hlt hstep
        | Stopped outcome =>
          obtain ⟨hhl, htl, hwl, hshape, houtframe⟩ := hb
          obtain ⟨events', hev, hevv⟩ := append_all_spec events (alloc.vec.Vec.deref outcome.trace)
            (by simp only [deref_val]; omega)
          obtain ⟨hist', hh', hhv⟩ := append_packets_spec hist (alloc.vec.Vec.deref outcome.history)
            (by simp only [deref_val]; omega)
          simp only [hev, hh', hnxt, bind_tc_ok]
          change (next.val ≤ program.steps.val.length ∧
            bits.val.length + (program.steps.val.length - next.val) ≤ Usize.max ∧
            hist'.val.length + (program.steps.val.length - next.val) ≤ Usize.max ∧
            events'.val.length + 2 * (program.steps.val.length - next.val) ≤ Usize.max ∧
            events'.val.length + 2 * (program.steps.val.length - next.val) ≤
              trace.val.length + 2 * (program.steps.val.length - index.val) ∧
            (writeBits events'.val).length + (program.steps.val.length - next.val) ≤
              (writeBits trace.val).length + (program.steps.val.length - index.val) ∧
            OutcomeShape outcome ∧ key = state.key ∧ live = state.live ∧
            OutcomeFrame state outcome ∧
              ExecutionPrefix program env initial next.val
                { key, epoch, «prefix» := bits, allowance, live } { value, view, witness }
                hist'.val events'.val (some outcome)) ∧
            program.steps.val.length - next.val < program.steps.val.length - pos.val
          have hf' : OutcomeFrame state outcome := by
            intro after ha
            obtain ⟨hk, hl⟩ := houtframe after ha
            exact ⟨hk.trans hkey, hl.trans hlive⟩
          refine ⟨⟨by omega, by omega, ?_, ?_, ?_, ?_, hshape, hkey, hlive, hf', ?_⟩, by omega⟩
          · simp only [hhv, List.length_append, deref_val]; omega
          · simp only [hevv, List.length_append, deref_val]; omega
          · simp only [hevv, List.length_append, deref_val]; omega
          · simp only [hevv, writeBits_append, List.length_append, deref_val]; omega
          · rw [hnv, hhv, hevv]
            exact hpath.stopped hlt hstep
    · have hn : ¬ pos < alloc.vec.Vec.len program.steps := by simpa using hlt
      simp only [if_neg hn, spec_ok]
      exact ⟨hstop, by omega, by omega, hkey, hlive, hframe, pos.val,
        { value, view, witness }, hpath, Or.inl (by omega)⟩
  · exact ⟨hi, hp, hh, ht, le_refl _, le_refl _, ho, rfl, rfl, hf, hprovenance⟩

/-- Capacity bounds concern modeled vectors, not physical allocation. -/
structure EvaluationRoom (program : desc.Program) (state : desc.State) : Prop where
  prefix_room : state.prefix.val.length + program.steps.val.length ≤ Usize.max
  trace_room : 2 * program.steps.val.length ≤ Usize.max

theorem run_admitted_bounded (program : desc.Program) (env : Slice Bool) (state : desc.State)
    (hs : ∀ step ∈ program.steps.val, ScopedTerm env.val.length step.term)
    (hroom : EvaluationRoom program state) :
    ∃ outcome, desc.run_admitted program env state = ok outcome ∧ OutcomeShape outcome ∧
      outcome.trace.val.length ≤ 2 * program.steps.val.length ∧
      (writeBits outcome.trace.val).length ≤ program.steps.val.length ∧ OutcomeFrame state outcome ∧
      RunProvenance program env state outcome := by
  obtain ⟨result, hr, hshape, htrace, hwrites, hkey, hlive, hframe, hpath⟩ := run_loop_total program env state state
    { value := false, view := state,
      witness := { before := state.epoch, after := state.epoch, bit := false, tag := false } }
    (alloc.vec.Vec.new desc.Packet) (alloc.vec.Vec.new desc.Event) 0#usize none hs
    (by simp) (by simpa using hroom.prefix_room)
    (by have := hroom.trace_room; simp; omega)
    (by simpa using hroom.trace_room) trivial trivial ExecutionPrefix.start
  rcases result with ⟨key, epoch, bits, allowance, live, history, trace, stop⟩
  simp only [desc.run_admitted, state_clone, bind_tc_ok, hr]
  cases stop with
  | none =>
    refine ⟨_, rfl, rfl, by simpa using htrace, by simpa [writeBits] using hwrites, ?_, ?_⟩
    · intro after ha
      cases ha
      exact ⟨hkey, hlive⟩
    · obtain ⟨index, prior, hp, hc⟩ := hpath
      exact ⟨index, _, prior, none, hp, hc.resolve_right (by simp), rfl, rfl⟩
  | some outcome =>
    exact ⟨_, rfl, by simpa only [StoppedShape, OutcomeShape] using hshape,
      by simpa using htrace, by simpa [writeBits] using hwrites, hframe, by
        obtain ⟨index, prior, hp, _⟩ := hpath
        exact ⟨index, _, prior, some outcome, hp, rfl, rfl⟩⟩

theorem run_admitted_total (program : desc.Program) (env : Slice Bool) (state : desc.State)
    (hs : ∀ step ∈ program.steps.val, ScopedTerm env.val.length step.term)
    (hroom : EvaluationRoom program state) :
    ∃ outcome, desc.run_admitted program env state = ok outcome ∧ OutcomeShape outcome := by
  obtain ⟨outcome, ho, hshape, _, _⟩ := run_admitted_bounded program env state hs hroom
  exact ⟨outcome, ho, hshape⟩

theorem evaluate_total (program : desc.Program) (env : Slice Bool) (state : desc.State)
    (hs : Scoped program) (hroom : EvaluationRoom program state) :
    ∃ result, desc.evaluate program env state = ok result ∧
      ∀ outcome, result = .Ok outcome → OutcomeShape outcome := by
  unfold desc.evaluate
  by_cases hlen : Slice.len env = program.arity
  · simp only [hlen, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    cases hl : state.live with
    | false => exact ⟨_, rfl, by intro _ h; cases h⟩
    | true =>
      have hval : env.val.length = program.arity.val := by
        have := UScalar.val_eq_of_eq hlen
        simpa using this
      obtain ⟨outcome, ho, hshape⟩ := run_admitted_total program env state
        (by simpa [Scoped, hval] using hs) hroom
      exact ⟨.Ok outcome, by simp only [ho, bind_tc_ok, if_true], by intro _ h; cases h; exact hshape⟩
  · refine ⟨.Err (.Scope .Environment), ?_, by intro _ h; cases h⟩
    simp [hlen]

theorem admitted_evaluate_total {arity : Std.Usize} {steps : alloc.vec.Vec desc.Step}
    {program : desc.Program} (h : desc.Program.new arity steps = ok (.Ok program))
    (env : Slice Bool) (state : desc.State) (hroom : EvaluationRoom program state) :
    ∃ result, desc.evaluate program env state = ok result ∧
      ∀ outcome, result = .Ok outcome → OutcomeShape outcome :=
  evaluate_total program env state (admitted_scoped h) hroom

end Desc

/-- info: 'Desc.read_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.read_total

/-- info: 'Desc.single_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.single_spec

/-- info: 'Desc.pair_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.pair_spec

/-- info: 'Desc.OutcomeShape' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.OutcomeShape

/-- info: 'Desc.StateFrame' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.StateFrame

/-- info: 'Desc.OutcomeFrame' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.OutcomeFrame

/-- info: 'Desc.StoppedFrame' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.StoppedFrame

/-- info: 'Desc.PrimitiveBound' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.PrimitiveBound

/-- info: 'Desc.primitive_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.primitive_total

/-- info: 'Desc.StoppedShape' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.StoppedShape

/-- info: 'Desc.run_loop_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.run_loop_total

/-- info: 'Desc.EvaluationRoom' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.EvaluationRoom

/-- info: 'Desc.run_admitted_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.run_admitted_bounded

/-- info: 'Desc.run_admitted_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.run_admitted_total

/-- info: 'Desc.evaluate_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.evaluate_total

/-- info: 'Desc.admitted_evaluate_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.admitted_evaluate_total
