import Minerva.Verification.CubeSubstitution
import Minerva.Verification.CubeOwnedSubstitution

/-! Generated admission, cube application and source-execution contacts.
The controls preserve target order, duplicate coordinates and the actual width bounds. -/

namespace Minerva.Verification.CubeSubstitutionExamples

open Aeneas Aeneas.Std Result affectus affectio vav_core AffectusProof

private def endpoints (source : Usize) : AdmittedCube source 2#usize :=
  ⟨⟨⟨[.Endpoint false, .Endpoint true], by simp⟩⟩, by
    intro term member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl <;> trivial⟩

private def emptyMap (source : Usize) : AdmittedCube source 0#usize :=
  ⟨⟨⟨[], by simp⟩⟩, by intro term member; cases member⟩

private def repeated : AdmittedCube 1#usize 2#usize :=
  ⟨⟨⟨[.Axis 0#usize, .Axis 0#usize], by simp⟩⟩, by
    intro term member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl <;> simp [CoordinateValid]⟩

private def exchange : AdmittedCube 2#usize 2#usize :=
  ⟨⟨⟨[.Axis 1#usize, .Axis 0#usize], by simp⟩⟩, by
    intro term member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl <;> simp [CoordinateValid]⟩

private def boundary : AdmittedCube 2#usize 2#usize :=
  ⟨⟨⟨[.Endpoint false, .Axis 0#usize], by simp⟩⟩, by
    intro term member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl <;> simp [CoordinateValid]⟩

private def wide : AdmittedCube 256#usize 1#usize :=
  ⟨⟨⟨[.Axis 255#usize], by simp⟩⟩, by
    intro term member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    subst term
    simp [CoordinateValid]⟩

private def pair : Array Bool 2#usize := ⟨[true, false], by simp⟩

theorem zero_source_endpoints :
    cube.CubeMap.new 0#usize (endpoints 0#usize).val.coordinates =
        ok (.Ok (endpoints 0#usize).val) ∧
      ((CubeSubstitution.table_substitution (endpoints 0#usize)).environment
        ⟨[], by simp⟩ rfl).val = [false, true] ∧
      cube.CubeMap.apply (endpoints 0#usize).val ⟨[], by simp⟩ =
        ok ⟨[false, true], by simp⟩ := by
  refine ⟨(new_success_iff _ _ _ _).mpr ⟨rfl, (endpoints 0#usize).property⟩, rfl, ?_⟩
  exact CubeSubstitution.apply_exact (endpoints 0#usize) ⟨[], by simp⟩

theorem zero_target (source : Usize) (values : Array Bool source) :
    (CubeSubstitution.table (emptyMap source).val).val = [] ∧
      cube.CubeMap.apply (emptyMap source).val values = ok ⟨[], by simp⟩ := by
  refine ⟨rfl, ?_⟩
  simpa [CubeSubstitution.applied, tabulate] using
    CubeSubstitution.apply_exact (emptyMap source) values

theorem repeated_axis_noninjective :
    (CubeSubstitution.table repeated.val).val = [.Axis 0#usize, .Axis 0#usize] ∧
      ¬ (CubeSubstitution.table repeated.val).val.Nodup ∧
      cube.CubeMap.apply repeated.val ⟨[true], by simp⟩ = ok ⟨[true, true], by simp⟩ := by
  refine ⟨rfl, by simp [CubeSubstitution.table, repeated], ?_⟩
  exact CubeSubstitution.apply_exact repeated ⟨[true], by simp⟩

theorem target_order :
    ((CubeSubstitution.table_substitution exchange).environment pair.to_slice rfl).val =
        [false, true] ∧
      ((CubeSubstitution.table_substitution exchange).environment pair.to_slice rfl).val ≠
        [true, false] := by
  refine ⟨rfl, ?_⟩
  change ([false, true] : List Bool) ≠ [true, false]
  simp

theorem composition_direction :
    ∃ composed : AdmittedCube 2#usize 2#usize,
      cube.CubeMap.then exchange.val boundary.val = ok composed.val ∧
      (CubeSubstitution.table composed.val).val = [.Constant false, .Axis 1#usize] ∧
      (CubeSubstitution.table exchange.val).val.map
        (Desc.reindexTerm (CubeSubstitution.table boundary.val)) = [.Axis 0#usize, .Constant false] ∧
      ([.Constant false, .Axis 1#usize] : List desc.Term) ≠ [.Axis 0#usize, .Constant false] := by
  obtain ⟨composed, returned, represented⟩ := CubeSubstitution.then_table exchange boundary
  refine ⟨composed, returned, ?_, rfl, by simp⟩
  simpa [CubeSubstitution.table, CubeSubstitution.coordinate, exchange, boundary,
    Desc.reindexTerm] using represented

theorem usize_width :
    cube.CubeMap.new 256#usize wide.val.coordinates = ok (.Ok wide.val) ∧
      (CubeSubstitution.table wide.val).val = [.Axis 255#usize] ∧
      Desc.Substitution 256#usize 1#usize (CubeSubstitution.table wide.val) ∧
      (CubeOwnedSubstitution.widen 255#u8).val = 255 := by
  exact ⟨(new_success_iff _ _ _ _).mpr ⟨rfl, wide.property⟩, rfl,
    CubeSubstitution.table_substitution wide, rfl⟩

theorem owned_width_eight_nine :
    owned.check_substitution 8#u8 2#u8
        (CubeOwnedSubstitution.table (source := 8#u8) (target := 2#u8)
          (endpoints (CubeOwnedSubstitution.widen 8#u8))) = ok (.Ok ()) ∧
      owned.check_substitution 9#u8 2#u8
        (CubeOwnedSubstitution.table (source := 9#u8) (target := 2#u8)
          (endpoints (CubeOwnedSubstitution.widen 9#u8))) = ok (.Err .SourceArity) := by
  constructor
  · simpa using CubeOwnedSubstitution.check_table (source := 8#u8) (target := 2#u8)
      (endpoints (CubeOwnedSubstitution.widen 8#u8))
  · simpa using CubeOwnedSubstitution.check_table (source := 9#u8) (target := 2#u8)
      (endpoints (CubeOwnedSubstitution.widen 9#u8))

theorem malformed_axis_refused :
    cube.CubeMap.new 1#usize (⟨[.Axis 1#usize], by simp⟩ : Array cube.Coordinate 1#usize) =
      ok (.Err ()) := by
  rw [new_exact]
  simp [invalid]

/-- The existing generated pure-substitution entry rejects every dependent coordinate form. -/
theorem unsupported_dependent_terms (steps : alloc.vec.Vec desc.Step) :
    desc.Program.reindex { arity := 1#usize, steps } 1#usize
        ⟨[.Last], by scalar_tac⟩ = ok (.Err .Substitution) ∧
      desc.Program.reindex { arity := 1#usize, steps } 1#usize
        ⟨[.Witness], by scalar_tac⟩ = ok (.Err .Substitution) ∧
      desc.Program.reindex { arity := 1#usize, steps } 1#usize
        ⟨[.Allowance], by scalar_tac⟩ = ok (.Err .Substitution) := by
  have refused (term : desc.Term) (dependent : Desc.coordinateFits 1 term = false) :
      desc.Program.reindex { arity := 1#usize, steps } 1#usize
        ⟨[term], by scalar_tac⟩ = ok (.Err .Substitution) := by
    apply Desc.reindex_refused
    intro substitution
    have valid := substitution.coordinates term (by simp)
    simp [dependent] at valid
  exact ⟨refused .Last rfl, refused .Witness rfl, refused .Allowance rfl⟩

private def program (body : owned.Body) : owned.Program :=
  { arity := 2#u8, first := .Append, argument := .Parameter 0#u8,
    «then» := .Append, body }

private def checked (body : owned.Body) (scope : Vav.Owned.BodyScoped 2 body) :
    Desc.Source.Checked (Vav.Owned.quote (program body)) :=
  ⟨program body, Vav.Owned.admit_quote _ (by
    simpa [program, Vav.Owned.Scoped, Vav.Owned.PureScoped] using scope)⟩

private def cursorChecked := checked .CursorParity (by trivial)

private def pureChecked := checked (.Pure (.Parameter 1#u8)) (by
  simp [Vav.Owned.BodyScoped, Vav.Owned.PureScoped])

private def stopProgram (refuse : Bool) : owned.Program :=
  { arity := 2#u8,
    first := if refuse then .RefuseAfterAppend else .Append,
    argument := .Parameter 0#u8, «then» := .FaultAfterAppend, body := .CursorParity }

private def stopChecked (refuse : Bool) : Desc.Source.Checked (Vav.Owned.quote (stopProgram refuse)) :=
  ⟨stopProgram refuse, Vav.Owned.admit_quote _ (by
    simp [stopProgram, Vav.Owned.Scoped, Vav.Owned.PureScoped, Vav.Owned.BodyScoped])⟩

private def initialState : desc.State := Desc.freshState 0#usize 2#u64

private def middleState : desc.State :=
  { initialState with epoch := 1#u64, «prefix» := ⟨[false], by scalar_tac⟩, allowance := 1#u64 }

private def finalState : desc.State :=
  { initialState with epoch := 2#u64, «prefix» := ⟨[false, true], by scalar_tac⟩, allowance := 0#u64 }

private def initialStore : desc.Store :=
  { identity := 0#u32, resources := ⟨[initialState], by scalar_tac⟩,
    leases := ⟨[0#u64], by scalar_tac⟩, trace := alloc.vec.Vec.new desc.Event }

private def handle (generation : U64) : desc.Handle :=
  { store := 0#u32, key := 0#usize, lease := generation }

private def firstOutcome (refuse : Bool) : desc.Outcome :=
  { tag := if refuse then .Refusal else .Ok,
    history := ⟨[
      { value := false, view := middleState,
        witness := { before := 0#u64, after := 1#u64, bit := false, tag := false } }], by scalar_tac⟩,
    resource := some middleState,
    trace := ⟨if refuse then [.Write 0#usize false, .RefuseDomain] else [.Write 0#usize false],
      by cases refuse <;> scalar_tac⟩ }

private def firstStore (refuse : Bool) : desc.Store :=
  { initialStore with
    resources := ⟨[middleState], by scalar_tac⟩,
    leases := ⟨[1#u64], by scalar_tac⟩, trace := (firstOutcome refuse).trace }

private def faultOutcome : desc.Outcome :=
  { tag := .Fault, history := alloc.vec.Vec.new desc.Packet, resource := none,
    trace := ⟨[.Write 0#usize true, .Fault], by scalar_tac⟩ }

private def finalStore : desc.Store :=
  { initialStore with
    resources := ⟨[finalState], by scalar_tac⟩,
    leases := ⟨[2#u64], by scalar_tac⟩,
    trace := ⟨[.Write 0#usize false, .Write 0#usize true, .Fault], by scalar_tac⟩ }

private theorem initial_evaluation (refuse : Bool) :
    desc.run_admitted (Desc.Source.primitive (if refuse then .RefuseAfterAppend else .Append) false)
      (Slice.new Bool) initialState = ok (firstOutcome refuse) := by
  have he : 0#u64 ≠ core.num.U64.MAX := by decide
  have ha : 0#u64 + 1#u64 = ok 1#u64 := by
    obtain ⟨next, hn, hv⟩ := WP.spec_imp_exists
      (U64.add_spec (x := 0#u64) (y := 1#u64) (by scalar_tac))
    have same : next = 1#u64 := UScalar.eq_of_val_eq (by simpa using hv)
    simpa [same] using hn
  have hs : 2#u64 - 1#u64 = ok 1#u64 := by
    obtain ⟨next, hn, hv⟩ := WP.spec_imp_exists
      (U64.sub_spec (x := 2#u64) (y := 1#u64) (by scalar_tac))
    have same : next = 1#u64 := UScalar.eq_of_val_eq (by simpa using hv)
    simpa [same] using hn
  have hi : 0#usize + 1#usize = ok 1#usize := by
    obtain ⟨next, hn, hv⟩ := WP.spec_imp_exists
      (Usize.add_spec (x := 0#usize) (y := 1#usize) (by scalar_tac))
    have same : next = 1#usize := UScalar.eq_of_val_eq (by simpa using hv)
    simpa [same] using hn
  obtain ⟨trace, ht, htv⟩ := Desc.append_all_spec (alloc.vec.Vec.new desc.Event)
    (firstOutcome refuse).trace.deref (by cases refuse <;> simp [firstOutcome] <;> scalar_tac)
  have ht' : trace = (firstOutcome refuse).trace :=
    Subtype.ext (by simpa [Desc.deref_val] using htv)
  subst trace
  obtain ⟨history, hh, hhv⟩ := Desc.append_packets_spec (alloc.vec.Vec.new desc.Packet)
    (firstOutcome refuse).history.deref (by simp [firstOutcome]; scalar_tac)
  have hh' : history = (firstOutcome refuse).history :=
    Subtype.ext (by simpa [Desc.deref_val] using hhv)
  subst history
  simp only [desc.run_admitted, Desc.state_clone, bind_tc_ok]
  unfold desc.run_admitted_loop
  rw [loop.eq_1]
  cases refuse with
  | false =>
    simp [desc.run_admitted_loop.body, Desc.Source.primitive, Desc.Source.kind, initialState,
      Desc.freshState, firstOutcome, middleState, core.option.Option.is_none, Desc.state_clone,
      Desc.packet_clone, desc.primitive, desc.read, desc.pair, desc.single, alloc.vec.Vec.push,
      alloc.vec.Vec.index_usize, Slice.index_usize, U32.max, U32.numBits, he, ha, hs, hi]
    rw [loop.eq_1]
    simp
  | true =>
    simp only [firstOutcome, if_true] at ht hh
    simp only [middleState, initialState, Desc.freshState] at hh
    simp [desc.run_admitted_loop.body, Desc.Source.primitive, Desc.Source.kind, initialState,
      Desc.freshState, firstOutcome, middleState, core.option.Option.is_none, Desc.state_clone,
      Desc.packet_clone, desc.primitive, desc.read, desc.pair, desc.single, alloc.vec.Vec.push,
      alloc.vec.Vec.index_usize, Slice.index_usize, U32.max, U32.numBits, he, ha, hs, hi, ht, hh]
    rw [loop.eq_1]
    simp

private theorem fault_evaluation :
    desc.run_admitted (Desc.Source.primitive .FaultAfterAppend true) (Slice.new Bool) middleState =
      ok faultOutcome := by
  have he : 1#u64 ≠ core.num.U64.MAX := by decide
  have ha : 1#u64 + 1#u64 = ok 2#u64 := by
    obtain ⟨next, hn, hv⟩ := WP.spec_imp_exists
      (U64.add_spec (x := 1#u64) (y := 1#u64) (by scalar_tac))
    have same : next = 2#u64 := UScalar.eq_of_val_eq (by simpa using hv)
    simpa [same] using hn
  have hs : 1#u64 - 1#u64 = ok 0#u64 := by
    obtain ⟨next, hn, hv⟩ := WP.spec_imp_exists
      (U64.sub_spec (x := 1#u64) (y := 1#u64) (by scalar_tac))
    have same : next = 0#u64 := UScalar.eq_of_val_eq (by simpa using hv)
    simpa [same] using hn
  have hi : 0#usize + 1#usize = ok 1#usize := by
    obtain ⟨next, hn, hv⟩ := WP.spec_imp_exists
      (Usize.add_spec (x := 0#usize) (y := 1#usize) (by scalar_tac))
    have same : next = 1#usize := UScalar.eq_of_val_eq (by simpa using hv)
    simpa [same] using hn
  obtain ⟨trace, ht, htv⟩ := Desc.append_all_spec (alloc.vec.Vec.new desc.Event)
    faultOutcome.trace.deref (by simp [faultOutcome]; scalar_tac)
  have ht' : trace = faultOutcome.trace := Subtype.ext (by simpa [Desc.deref_val] using htv)
  subst trace
  obtain ⟨history, hh, hhv⟩ := Desc.append_packets_spec (alloc.vec.Vec.new desc.Packet)
    (alloc.vec.Vec.new desc.Packet).deref (by scalar_tac)
  have hh' : history = alloc.vec.Vec.new desc.Packet := Subtype.ext (by simpa [Desc.deref_val] using hhv)
  subst history
  simp only [faultOutcome] at ht
  simp only [desc.run_admitted, Desc.state_clone, bind_tc_ok]
  unfold desc.run_admitted_loop
  rw [loop.eq_1]
  simp [desc.run_admitted_loop.body, Desc.Source.primitive, Desc.Source.kind, middleState,
    initialState, Desc.freshState, faultOutcome, core.option.Option.is_none, Desc.state_clone,
    desc.primitive, desc.read, desc.pair, desc.single, alloc.vec.Vec.push,
    alloc.vec.Vec.index_usize, Slice.index_usize, U32.max, U32.numBits, he, ha, hs, hi, ht, hh]
  rw [loop.eq_1]
  simp

private theorem first_store (refuse : Bool) :
    desc.Store.run initialStore
        (Desc.Source.primitive (if refuse then .RefuseAfterAppend else .Append) false)
        (handle 0#u64) (Slice.new Bool) =
      ok (.Ok (firstOutcome refuse, some (handle 1#u64)), firstStore refuse) := by
  obtain ⟨next, nextValue, trace, traceValue, returned, _⟩ :=
    Desc.run_ok (show Desc.Wf initialStore from rfl)
      (show Desc.Current initialStore (handle 0#u64) from ⟨rfl, rfl⟩) rfl rfl
      (by change (0 : Nat) < U64.max; scalar_tac) (initial_evaluation refuse)
      (by cases refuse <;> simp [initialStore, firstOutcome] <;> scalar_tac)
  have nextEq : next = 1#u64 := UScalar.eq_of_val_eq (by simpa [handle] using nextValue)
  subst next
  have traceEq : trace = (firstOutcome refuse).trace :=
    Subtype.ext (by simpa [initialStore] using traceValue)
  subst trace
  simpa [initialStore, firstStore, handle, alloc.vec.Vec.set, Slice.set] using returned middleState rfl

private theorem final_store :
    desc.Store.run (firstStore false) (Desc.Source.primitive .FaultAfterAppend true)
        (handle 1#u64) (Slice.new Bool) = ok (.Ok (faultOutcome, none), finalStore) := by
  obtain ⟨stored, replayed, replay⟩ := Desc.private_fault_total faultOutcome middleState
    (by simp [middleState, faultOutcome, Desc.writeBits]; scalar_tac)
  have appended : Desc.AppendTransition middleState true finalState := ⟨rfl, rfl, rfl, rfl, rfl⟩
  have same := replay.unique (appended.replay rfl)
  subst stored
  obtain ⟨next, nextValue, trace, traceValue, _, faulted⟩ :=
    Desc.run_ok (show Desc.Wf (firstStore false) from rfl)
      (show Desc.Current (firstStore false) (handle 1#u64) from ⟨rfl, rfl⟩) rfl rfl
      (by change (1 : Nat) < U64.max; scalar_tac) fault_evaluation
      (by simp [firstStore, firstOutcome, initialStore, faultOutcome]; scalar_tac)
  have nextEq : next = 2#u64 := UScalar.eq_of_val_eq (by simpa [handle] using nextValue)
  subst next
  have traceEq : trace = finalStore.trace :=
    Subtype.ext (by simpa [firstStore, firstOutcome, faultOutcome, finalStore] using traceValue)
  subst trace
  simpa [firstStore, finalStore, initialStore, handle, alloc.vec.Vec.set, Slice.set] using
    faulted rfl finalState replayed

theorem owned_stages_share_inputs (outcome : desc.Outcome) (state : desc.State) :
    (Desc.Source.first
        (Desc.Source.pullback pureChecked
          (CubeOwnedSubstitution.table_substitution (source := 2#u8) (target := 2#u8)
            exchange (by decide))) (read pair)).program = Desc.Source.primitive .Append false ∧
      (Desc.Source.next
        (Desc.Source.pullback pureChecked
          (CubeOwnedSubstitution.table_substitution (source := 2#u8) (target := 2#u8)
            exchange (by decide))) (read pair) outcome state).program =
        Desc.Source.primitive .Append true := by
  constructor <;> rfl

theorem owned_requests_actual_cursor (outcome : desc.Outcome) (state : desc.State)
    (one : state.prefix.val.length = 1) :
    (Desc.Source.first
        (Desc.Source.pullback cursorChecked
          (CubeOwnedSubstitution.table_substitution (source := 2#u8) (target := 2#u8)
            exchange (by decide))) (read pair)).program = Desc.Source.primitive .Append false ∧
      (Desc.Source.next
        (Desc.Source.pullback cursorChecked
          (CubeOwnedSubstitution.table_substitution (source := 2#u8) (target := 2#u8)
            exchange (by decide))) (read pair) outcome state).program =
        Desc.Source.primitive .Append true := by
  refine ⟨rfl, ?_⟩
  simp [Desc.Source.next, Desc.Source.pullback, Vav.Owned.mapProgram, cursorChecked,
    checked, program, Vav.Owned.mapBody, Desc.Source.bodyValue, Desc.Source.request, one]

theorem owned_full_result (before : desc.Store) (owner : desc.Handle) :
    Desc.Source.run
        (Desc.Source.pullback cursorChecked
          (CubeOwnedSubstitution.table_substitution (source := 2#u8) (target := 2#u8)
            exchange (by decide))) (read pair) before owner =
      (do let target ← cube.CubeMap.apply exchange.val pair
          Desc.Source.run cursorChecked (read target) before owner) :=
  CubeOwnedSubstitution.run_pullback (source := 2#u8) cursorChecked exchange (by decide) pair before owner

theorem owned_dependent_result {before : desc.Store} {origin : Desc.Claim} {frame : List Desc.Claim}
    (ready : Desc.Source.Ready cursorChecked (read (CubeSubstitution.applied exchange pair))
      before origin frame) :
    Desc.SourceDependent.execute
        (CubeOwnedSubstitution.ready_pullback (source := 2#u8) cursorChecked exchange (by decide) pair ready) =
      Desc.SourceDependent.execute ready :=
  CubeOwnedSubstitution.execute_pullback (source := 2#u8) cursorChecked exchange (by decide) pair ready

/-- A reachable first refusal commits its write and prevents the faulting second stage. -/
theorem first_stage_refusal :
    Desc.Source.run
        (Desc.Source.pullback (stopChecked true)
          (CubeOwnedSubstitution.table_substitution (source := 2#u8) (target := 2#u8)
            exchange (by decide))) (read pair) initialStore (handle 0#u64) =
        ok (.Ok (firstOutcome true, some (handle 1#u64)), firstStore true) ∧
      Desc.Source.run (stopChecked true) (read (CubeSubstitution.applied exchange pair))
          initialStore (handle 0#u64) =
        ok (.Ok (firstOutcome true, some (handle 1#u64)), firstStore true) ∧
      (firstStore true).trace.val = [.Write 0#usize false, .RefuseDomain] ∧
      (firstStore true).resources.val = [middleState] ∧
      (firstOutcome true).tag = .Refusal := by
  have original : Desc.Source.run (stopChecked true) (read (CubeSubstitution.applied exchange pair))
      initialStore (handle 0#u64) =
      ok (.Ok (firstOutcome true, some (handle 1#u64)), firstStore true) := by
    unfold Desc.Source.run
    change Desc.thenRun
      (desc.Store.run initialStore (Desc.Source.primitive .RefuseAfterAppend false)
        (handle 0#u64) (Slice.new Bool)) _ = _
    have firstCall := first_store true
    change desc.Store.run initialStore (Desc.Source.primitive .RefuseAfterAppend false)
      (handle 0#u64) (Slice.new Bool) = _ at firstCall
    erw [firstCall, Desc.thenRun_stopped _ _ _ (Or.inl rfl)]
  have bridge := CubeOwnedSubstitution.run_pullback (source := 2#u8) (stopChecked true) exchange (by decide)
    pair initialStore (handle 0#u64)
  rw [CubeSubstitution.apply_exact, bind_tc_ok] at bridge
  exact ⟨bridge.trans original, original, rfl, rfl, rfl⟩

/-- The later fault retains both ordered writes in the exact stored private state, with no owner. -/
theorem later_fault_private_state :
    Desc.Source.run
        (Desc.Source.pullback (stopChecked false)
          (CubeOwnedSubstitution.table_substitution (source := 2#u8) (target := 2#u8)
            exchange (by decide))) (read pair) initialStore (handle 0#u64) =
        ok (.Ok (faultOutcome, none), finalStore) ∧
      Desc.Source.run (stopChecked false) (read (CubeSubstitution.applied exchange pair))
          initialStore (handle 0#u64) = ok (.Ok (faultOutcome, none), finalStore) ∧
      finalStore.trace.val = [.Write 0#usize false, .Write 0#usize true, .Fault] ∧
      finalStore.resources.val = [finalState] ∧ finalState.prefix.val = [false, true] ∧
      finalState.epoch = 2#u64 ∧ finalState.allowance = 0#u64 ∧
      finalStore.leases.val = [2#u64] ∧ faultOutcome.resource = none := by
  have original : Desc.Source.run (stopChecked false) (read (CubeSubstitution.applied exchange pair))
      initialStore (handle 0#u64) = ok (.Ok (faultOutcome, none), finalStore) := by
    unfold Desc.Source.run
    change Desc.thenRun
      (desc.Store.run initialStore (Desc.Source.primitive .Append false)
        (handle 0#u64) (Slice.new Bool)) _ = _
    have firstCall := first_store false
    change desc.Store.run initialStore (Desc.Source.primitive .Append false)
      (handle 0#u64) (Slice.new Bool) = _ at firstCall
    erw [firstCall, Desc.thenRun_success _ _ _ rfl]
    exact final_store
  have bridge := CubeOwnedSubstitution.run_pullback (source := 2#u8) (stopChecked false) exchange (by decide)
    pair initialStore (handle 0#u64)
  rw [CubeSubstitution.apply_exact, bind_tc_ok] at bridge
  exact ⟨bridge.trans original, original, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Minerva.Verification.CubeSubstitutionExamples

/-- info: 'Minerva.Verification.CubeSubstitutionExamples.zero_source_endpoints' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.CubeSubstitutionExamples.zero_source_endpoints

/-- info: 'Minerva.Verification.CubeSubstitutionExamples.zero_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.CubeSubstitutionExamples.zero_target

/-- info: 'Minerva.Verification.CubeSubstitutionExamples.repeated_axis_noninjective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.CubeSubstitutionExamples.repeated_axis_noninjective

/-- info: 'Minerva.Verification.CubeSubstitutionExamples.target_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.CubeSubstitutionExamples.target_order

/-- info: 'Minerva.Verification.CubeSubstitutionExamples.composition_direction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.CubeSubstitutionExamples.composition_direction

/-- info: 'Minerva.Verification.CubeSubstitutionExamples.usize_width' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.CubeSubstitutionExamples.usize_width

/-- info: 'Minerva.Verification.CubeSubstitutionExamples.owned_width_eight_nine' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.CubeSubstitutionExamples.owned_width_eight_nine

/-- info: 'Minerva.Verification.CubeSubstitutionExamples.malformed_axis_refused' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.CubeSubstitutionExamples.malformed_axis_refused

/-- info: 'Minerva.Verification.CubeSubstitutionExamples.unsupported_dependent_terms' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.CubeSubstitutionExamples.unsupported_dependent_terms

/-- info: 'Minerva.Verification.CubeSubstitutionExamples.owned_stages_share_inputs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.CubeSubstitutionExamples.owned_stages_share_inputs

/-- info: 'Minerva.Verification.CubeSubstitutionExamples.owned_requests_actual_cursor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.CubeSubstitutionExamples.owned_requests_actual_cursor

/-- info: 'Minerva.Verification.CubeSubstitutionExamples.owned_full_result' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.CubeSubstitutionExamples.owned_full_result

/-- info: 'Minerva.Verification.CubeSubstitutionExamples.owned_dependent_result' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.CubeSubstitutionExamples.owned_dependent_result

/-- info: 'Minerva.Verification.CubeSubstitutionExamples.first_stage_refusal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.CubeSubstitutionExamples.first_stage_refusal

/-- info: 'Minerva.Verification.CubeSubstitutionExamples.later_fault_private_state' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.CubeSubstitutionExamples.later_fault_private_state
