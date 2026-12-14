import Minerva.Verification.PetriAffinePassage.Scoped
import Minerva.Verification.PetriAffinePassage.Fixtures

/-! Concrete acceptance controls for source-derived scoped passage.
The controls compare complete indexed meanings; emitted names do not identify an owner.
-/

namespace Minerva.Verification.PetriAffinePassage.ScopedExamples

open Minerva.Verification.PetriAffinePassage.Scoped

open Aeneas Aeneas.Std Result
open minerva.metis.petri
open MinervaOrder.Spine
open Minerva.Process.Scoped.CoordinationGraph
open Minerva.Verification.PetriAffinePassage.Fixtures

abbrev entry : ProtocolState := Minerva.Verification.PetriAffinePassage.initial

def cancelledCall : Call := callOf admittedA quarterRequest false true
def foreignCancelledCall : Call := callOf admittedB quarterRequest false true
def selectedCall (nextCommit : Bool) : Call := callOf admittedA halfRequest true nextCommit
def zeroCall : Call := callOf admittedZero threeQuarterRequest true true

def cancelledRecord : hybrid.contact.Record := ⟨quarterRequest.val, false, true, .Cancelled⟩
def zeroRecord : hybrid.contact.Record :=
  ⟨threeQuarterRequest.val, true, true, .SelectionRefused quarter contact .Zero⟩
abbrev zeroOwner : Owner := owner contact scratchZero 0#u64
abbrev contactOwner : Owner := owner contact scratchZero 1#u64

private theorem cancelled_actual :
    Petri.AffineResult.normalize
      (hybrid.execute cancelledCall.owner cancelledCall.request cancelledCall.commit) =
      ok (.Err .cancelled, admittedA.owner) :=
  (Petri.AffineResult.normalize_stop _ _ _).mpr (first_quarter_cancelled scratchZero 1#u64)

private theorem foreign_cancelled_actual :
    Petri.AffineResult.normalize
      (hybrid.execute foreignCancelledCall.owner foreignCancelledCall.request foreignCancelledCall.commit) =
      ok (.Err .cancelled, admittedB.owner) :=
  (Petri.AffineResult.normalize_stop _ _ _).mpr (first_quarter_cancelled scratchOne 1#u64)

private theorem selected_first_actual (nextCommit : Bool) :
    Petri.AffineResult.normalize
      (hybrid.execute (selectedCall nextCommit).owner (selectedCall nextCommit).request
        (selectedCall nextCommit).commit) = ok (.Ok quarter, middleA.owner) :=
  (Petri.AffineResult.normalize_commit _ _ _).mpr (first_half_returned scratchZero 1#u64)

private theorem selected_actual :
    selectActual middleA.owner = ok ⟨middle, 1#u64, .Ok quarterDuration⟩ :=
  selection_actual selectionA

private theorem zero_first_actual :
    Petri.AffineResult.normalize (hybrid.execute zeroCall.owner zeroCall.request zeroCall.commit) =
      ok (.Ok quarter, zeroOwner) :=
  (Petri.AffineResult.normalize_commit _ _ _).mpr (first_contact_returned scratchZero 0#u64)

private theorem zero_actual : selectActual zeroOwner = ok ⟨contact, 0#u64, .Err .Zero⟩ := by
  have localRead : execution.PetriExecution.local zeroOwner = ok contact := rfl
  have subtracted : (1#u64) - (1#u64) = ok 0#u64 := rfl
  have constructed : affine.AffineDuration.new 0#u64 1#u64 = ok (.Err .Zero) := rfl
  simp only [selectActual, localRead, affine.AffineContent.denominator,
    affine.AffineContent.numerator, affine.rational.Positive.get, subtracted, constructed, bind_tc_ok]

private def coordinates {call : Call} (emission : Emission call) : ℕ × ℕ :=
  (emission.vertices, emission.edges)

private theorem emit_selection_coordinates (call : Call) (retired source : affine.AffineContent)
    (owner : Owner) (numerator : Std.U64) (error : affine.AffineDurationError)
    (actual : Petri.AffineResult.normalize (hybrid.execute call.owner call.request call.commit) =
      ok (.Ok retired, owner))
    (selected : selectActual owner = ok ⟨source, numerator, .Err error⟩) :
    coordinates (emit call) = (4, 3) := by
  unfold emit
  split
  · rename_i failure first
    simp [actual] at first
  · rename_i first
    simp [actual] at first
  · rename_i reason otherOwner first
    have same := Result.ok.inj (actual.symm.trans first)
    cases same
  · rename_i otherRetired otherOwner first
    have same := Result.ok.inj (actual.symm.trans first)
    cases same
    split
    · rename_i failure chosen
      simp [selected] at chosen
    · rename_i chosen
      simp [selected] at chosen
    · rename_i otherSource otherNumerator otherError chosen
      have same := Result.ok.inj (selected.symm.trans chosen)
      cases same
      rfl
    · rename_i otherSource otherNumerator duration chosen
      have same := Result.ok.inj (selected.symm.trans chosen)
      cases same

private theorem emit_second_coordinates (call : Call) (retired source : affine.AffineContent)
    (owner : Owner) (numerator : Std.U64) (duration : affine.AffineDuration) (reply : Reply)
    (actual : Petri.AffineResult.normalize (hybrid.execute call.owner call.request call.commit) =
      ok (.Ok retired, owner))
    (selected : selectActual owner = ok ⟨source, numerator, .Ok duration⟩)
    (attempted : Petri.AffineResult.normalize (hybrid.execute owner (.Delay duration) call.nextCommit) =
      ok reply) : coordinates (emit call) = (5, 4) := by
  unfold emit
  split
  · rename_i failure first
    simp [actual] at first
  · rename_i first
    simp [actual] at first
  · rename_i reason otherOwner first
    have same := Result.ok.inj (actual.symm.trans first)
    cases same
  · rename_i otherRetired otherOwner first
    have same := Result.ok.inj (actual.symm.trans first)
    cases same
    split
    · rename_i failure chosen
      simp [selected] at chosen
    · rename_i chosen
      simp [selected] at chosen
    · rename_i otherSource otherNumerator error chosen
      have same := Result.ok.inj (selected.symm.trans chosen)
      cases same
    · rename_i otherSource otherNumerator otherDuration chosen
      have same := Result.ok.inj (selected.symm.trans chosen)
      cases same
      split
      · rename_i failure second
        simp [attempted] at second
      · rename_i second
        simp [attempted] at second
      · rename_i otherReply second
        have same := Result.ok.inj (attempted.symm.trans second)
        cases same
        rfl

/-- Local test graph; its shape is compared to the public emitted source below. -/
def controlGraph : Graph 2 1 where
  initial := 0
  source edge := ⟨edge.val, by omega⟩
  target edge := ⟨edge.val + 1, by omega⟩
  rank vertex := 1 - vertex.val
  decreases edge := by
    have bound := edge.isLt
    change 1 - (edge.val + 1) < 1 - edge.val
    omega

/-- A sound actual first-return edge deliberately omits its live handoff successor. -/
def omittedGraph : Graph 2 1 := controlGraph

def omittedMeaning : Interpretation omittedGraph (protocol (selectedCall false)) where
  endpoint := ![entry, .upstream (.returned (.Ok quarter, middleA.owner))]
  event := ![.upstream (.Ok quarter, middleA.owner)]
  steps edge := by
    fin_cases edge
    exact .upstream (.returned _ (selected_first_actual false))

theorem omitted_handoff_control :
    omittedMeaning.endpoint omittedGraph.initial = entry ∧
      omittedGraph.system.Path [(0 : Fin 1)] omittedGraph.initial (1 : Fin 2) ∧
      omittedGraph.system.Terminal (1 : Fin 2) ∧
      ¬ (protocol (selectedCall false)).Terminal (omittedMeaning.endpoint (1 : Fin 2)) ∧
      returnedPacket (selectedCall false) (omittedMeaning.endpoint (1 : Fin 2)) = none ∧
      ¬ omittedMeaning.OutgoingComplete := by
  have terminal : omittedGraph.system.Terminal (1 : Fin 2) := by
    intro edge next step
    fin_cases edge
    norm_num [Graph.system, omittedGraph, controlGraph] at step
  have handoff : (protocol (selectedCall false)).step (omittedMeaning.endpoint (1 : Fin 2))
      .handoff (.downstream (.returned (.Ok quarter, middleA.owner)) (quarter, middleA.owner)
        (.selecting (quarter, middleA.owner))) := .handoff (first_returned_terminal _ _) rfl
  refine ⟨rfl, .cons ⟨rfl, rfl⟩ (.nil _), terminal, ?_, rfl, ?_⟩
  · intro stopped
    exact stopped _ _ handoff
  · intro complete
    obtain ⟨edge, source, _, _⟩ := complete (1 : Fin 2) _ _ handoff
    fin_cases edge
    norm_num [omittedGraph, controlGraph] at source

def cancellationEmission : Emission cancelledCall where
  vertices := 2
  edges := 1
  graph := controlGraph
  meaning :=
    { endpoint := ![entry, .upstream (.returned (.Err .cancelled, admittedA.owner))]
      event := ![.upstream (.Err .cancelled, admittedA.owner)]
      steps edge := by
        fin_cases edge
        exact .upstream (.returned _ cancelled_actual) }
  initialMeaning := rfl
  bounds := by omega
  prefixes vertex := by
    fin_cases vertex
    · exact ⟨[], .empty⟩
    · exact ⟨_, .first _ cancelled_actual⟩

theorem cancellation_emission : emit cancelledCall = cancellationEmission := by
  unfold emit
  split
  · rename_i error first
    simp [cancelled_actual] at first
  · rename_i first
    simp [cancelled_actual] at first
  · rename_i reason owner first
    have same := Result.ok.inj (cancelled_actual.symm.trans first)
    cases same
    rfl
  · rename_i retired owner first
    have same := Result.ok.inj (cancelled_actual.symm.trans first)
    cases same

theorem cancellation_sizes : (emit cancelledCall).vertices = 2 ∧ (emit cancelledCall).edges = 1 := by
  rw [cancellation_emission]
  exact ⟨rfl, rfl⟩

def cancellationGraph : Graph 2 1 := cancellationEmission.graph

private theorem cancellation_program : Minerva.Verification.PetriAffinePassage.Scoped.program cancelledCall = source cancellationGraph := by
  unfold Minerva.Verification.PetriAffinePassage.Scoped.program
  rw [cancellation_emission]
  rfl

def cancellationEnter : Configuration 2 1 :=
  ⟨.enter (.edge (0 : Fin 1)), {.entry (1 : Fin 2)}⟩

def cancellationDone : Configuration 2 1 := ⟨.done (1 : Fin 2), 0⟩

def cancellationPrefix : List Minerva.Process.Scoped.Action :=
  [entryAction cancellationGraph .initial, raceAction (0 : Fin 2) (0 : Fin 1),
    markerAction (0 : Fin 1)]

private theorem cancellation_machine_prefix :
    (machine cancellationGraph).Path cancellationPrefix
      (Minerva.Process.Scoped.CoordinationGraph.initial cancellationGraph) cancellationEnter := by
  have entered : Advance cancellationGraph (Minerva.Process.Scoped.CoordinationGraph.initial cancellationGraph)
      (entryAction cancellationGraph .initial)
      ⟨.race (0 : Fin 2), {.race (0 : Fin 1), .entry (1 : Fin 2)}⟩ := by
    simpa [Minerva.Process.Scoped.CoordinationGraph.initial,
      cancellationGraph, cancellationEmission, controlGraph, Ticket.vertex,
      opened, receivers, Graph.outgoing, List.finRange, ← Multiset.cons_coe] using
      (Advance.enter (graph := cancellationGraph) .initial ({.entry (1 : Fin 2)}))
  have raced : Advance cancellationGraph
      ⟨.race (0 : Fin 2), {.race (0 : Fin 1), .entry (1 : Fin 2)}⟩
      (raceAction (0 : Fin 2) (0 : Fin 1)) ⟨.mark (0 : Fin 1), {.entry (1 : Fin 2)}⟩ :=
    .race _ _ _ rfl
  exact .cons entered (.cons raced (.cons (.mark _ _) (.nil _)))

private theorem cancellation_last_step :
    Advance cancellationGraph cancellationEnter (entryAction cancellationGraph (.edge (0 : Fin 1)))
      cancellationDone := by
  simpa [cancellationEnter, cancellationDone, cancellationGraph, cancellationEmission,
    controlGraph, Ticket.vertex, opened, receivers, Graph.outgoing, List.finRange] using
    (Advance.enter (graph := cancellationGraph) (.edge (0 : Fin 1)) (0 : Multiset (Listener 2 1)))

theorem cancellation_packet_at_enter_control :
    Minerva.Process.Scoped.system.Path cancellationPrefix (Minerva.Verification.PetriAffinePassage.Scoped.program cancelledCall).initial
      (state cancellationGraph cancellationEnter) ∧
      cancellationPrefix.length = 3 ∧ cancellationEnter.phase = .enter (.edge (0 : Fin 1)) ∧
      returnedPacket cancelledCall (cancellationEmission.meaning.endpoint
        (cancellationEnter.phase.vertex cancellationGraph)) = some (admittedA.owner, cancelledRecord) ∧
      ¬ Minerva.Process.Scoped.system.Terminal (state cancellationGraph cancellationEnter) ∧
      Minerva.Process.Scoped.system.Path
        (cancellationPrefix ++ [entryAction cancellationGraph (.edge (0 : Fin 1))])
        (Minerva.Verification.PetriAffinePassage.Scoped.program cancelledCall).initial (state cancellationGraph cancellationDone) ∧
      Minerva.Process.Scoped.system.Terminal (state cancellationGraph cancellationDone) ∧
      (cancellationPrefix ++ [entryAction cancellationGraph (.edge (0 : Fin 1))]).length = 4 := by
  have rawPrefix : Minerva.Process.Scoped.system.Path cancellationPrefix
      (source cancellationGraph).initial (state cancellationGraph cancellationEnter) :=
    (run_iff cancellationGraph _ _).mpr ⟨_, cancellation_machine_prefix, rfl⟩
  have last : Minerva.Process.Scoped.system.step (state cancellationGraph cancellationEnter)
      (entryAction cancellationGraph (.edge (0 : Fin 1))) (state cancellationGraph cancellationDone) :=
    (step_iff cancellationGraph cancellationEnter _ _).mpr ⟨_, cancellation_last_step, rfl⟩
  have machineFull := cancellation_machine_prefix.append (.cons cancellation_last_step (.nil _))
  have full : Minerva.Process.Scoped.system.Path
      (cancellationPrefix ++ [entryAction cancellationGraph (.edge (0 : Fin 1))])
      (source cancellationGraph).initial (state cancellationGraph cancellationDone) :=
    (run_iff cancellationGraph _ _).mpr ⟨_, machineFull, rfl⟩
  have terminal : Minerva.Process.Scoped.system.Terminal (state cancellationGraph cancellationDone) :=
    (terminal_iff cancellationGraph cancellationDone (path_available cancellationGraph machineFull)).mpr
      ⟨(1 : Fin 2), rfl⟩
  rw [← cancellation_program] at rawPrefix full
  refine ⟨rawPrefix, rfl, rfl, rfl, ?_, full, terminal, rfl⟩
  intro stopped
  exact stopped _ _ last

private theorem terminal_realization_exact (call : Call) {word : List ProtocolLabel}
    {endpoint : ProtocolState} (path : (protocol call).Path word entry endpoint)
    (owner : Owner) (result : hybrid.contact.Record)
    (packet : returnedPacket call endpoint = some (owner, result)) :
    ∃ (raw : List Minerva.Process.Scoped.Action)
      (after : Configuration (emit call).vertices (emit call).edges),
      Minerva.Process.Scoped.system.Path raw (Minerva.Verification.PetriAffinePassage.Scoped.program call).initial (state (emit call).graph after) ∧
      Minerva.Process.Scoped.system.Terminal (state (emit call).graph after) ∧
      Available (emit call).graph after ∧
      returnedPacket call ((emit call).meaning.endpoint (after.phase.vertex (emit call).graph)) =
        some (owner, result) ∧ raw.length = 1 + 3 * word.length := by
  obtain ⟨finish, arrows, after, _, mapped, represented, run, phase, available⟩ :=
    realize_protocol_path call path
  have vertex : after.phase.vertex (emit call).graph = finish := by
    rw [phase]
    exact opened_vertex (emit call).graph finish
  have terminalGraph : (emit call).graph.system.Terminal finish :=
    ((emit call).meaning.terminal_iff (emit_outgoing_complete call) finish).mpr
      (represented.symm ▸ packet_terminal call packet)
  have done : after.phase = .done finish := by
    simpa [opened, (emit call).graph.terminal_iff_outgoing_nil finish |>.mp terminalGraph] using phase
  have terminal := (terminal_iff (emit call).graph after available).mpr ⟨finish, done⟩
  refine ⟨_, after, run, terminal, available, ?_, ?_⟩
  · rw [vertex, represented]
    exact packet
  · rw [realization_length]
    have length := congrArg List.length mapped
    simp only [List.length_map] at length
    rw [length]

private theorem selected_cancelled_attempted :
    Petri.AffineResult.normalize (hybrid.execute middleA.owner (.Delay quarterDuration) false) =
      ok (.Err .cancelled, middleA.owner) :=
  (Petri.AffineResult.normalize_stop _ _ _).mpr (second_quarter_cancelled scratchZero 1#u64)

private theorem selected_committed_attempted :
    Petri.AffineResult.normalize (hybrid.execute middleA.owner (.Delay quarterDuration) true) =
      ok (.Ok middle, contactOwner) :=
  (Petri.AffineResult.normalize_commit _ _ _).mpr (second_quarter_committed scratchZero 1#u64)

theorem selected_cancelled_sizes :
    (emit (selectedCall false)).vertices = 5 ∧ (emit (selectedCall false)).edges = 4 := by
  have same := emit_second_coordinates (selectedCall false) quarter middle middleA.owner 1#u64 quarterDuration
    (.Err .cancelled, middleA.owner) (selected_first_actual false) selected_actual selected_cancelled_attempted
  exact ⟨congrArg Prod.fst same, congrArg Prod.snd same⟩

theorem selected_committed_sizes :
    (emit (selectedCall true)).vertices = 5 ∧ (emit (selectedCall true)).edges = 4 := by
  have same := emit_second_coordinates (selectedCall true) quarter middle middleA.owner 1#u64 quarterDuration
    (.Ok middle, contactOwner) (selected_first_actual true) selected_actual selected_committed_attempted
  exact ⟨congrArg Prod.fst same, congrArg Prod.snd same⟩

theorem zero_selection_sizes : (emit zeroCall).vertices = 4 ∧ (emit zeroCall).edges = 3 := by
  have same := emit_selection_coordinates zeroCall quarter contact zeroOwner 0#u64 .Zero zero_first_actual zero_actual
  exact ⟨congrArg Prod.fst same, congrArg Prod.snd same⟩

theorem selected_second_cancelled_terminal_control :
    hybrid.contact.execute (selectedCall false).owner (selectedCall false).request
      (selectedCall false).commit (selectedCall false).nextCommit =
      ok (middleA.owner, selectedRecord false .Cancelled) ∧
    (emit (selectedCall false)).vertices = 5 ∧ (emit (selectedCall false)).edges = 4 ∧
    ∃ (raw : List Minerva.Process.Scoped.Action)
      (after : Configuration (emit (selectedCall false)).vertices (emit (selectedCall false)).edges),
      Minerva.Process.Scoped.system.Path raw (Minerva.Verification.PetriAffinePassage.Scoped.program (selectedCall false)).initial
        (state (emit (selectedCall false)).graph after) ∧
      Minerva.Process.Scoped.system.Terminal (state (emit (selectedCall false)).graph after) ∧
      Available (emit (selectedCall false)).graph after ∧
      returnedPacket (selectedCall false) ((emit (selectedCall false)).meaning.endpoint
        (after.phase.vertex (emit (selectedCall false)).graph)) =
        some (middleA.owner, selectedRecord false .Cancelled) ∧ raw.length = 13 := by
  have classification : Prefix (selectedCall false)
      [.upstream (.Ok quarter, middleA.owner), .handoff,
        .downstream (.selection ⟨middle, 1#u64, .Ok quarterDuration⟩),
        .downstream (.attempt (.Err .cancelled, middleA.owner))]
      (.downstream (.returned (.Ok quarter, middleA.owner)) (quarter, middleA.owner)
        (.returned (quarter, middleA.owner) middleA.owner
          (.Selected quarter middle 1#u64 quarterDuration .Cancelled))) :=
    .second quarter middleA.owner middle 1#u64 quarterDuration (.Err .cancelled, middleA.owner)
      (selected_first_actual false) selected_actual selected_cancelled_attempted
  refine ⟨selected_second_cancelled scratchZero 1#u64, selected_cancelled_sizes.1,
    selected_cancelled_sizes.2, ?_⟩
  exact terminal_realization_exact (selectedCall false) (classification.path _) _ _ rfl

theorem selected_second_committed_terminal_control :
    hybrid.contact.execute (selectedCall true).owner (selectedCall true).request
      (selectedCall true).commit (selectedCall true).nextCommit =
      ok (contactOwner, selectedRecord true (.Committed middle)) ∧
    (emit (selectedCall true)).vertices = 5 ∧ (emit (selectedCall true)).edges = 4 ∧
    ∃ (raw : List Minerva.Process.Scoped.Action)
      (after : Configuration (emit (selectedCall true)).vertices (emit (selectedCall true)).edges),
      Minerva.Process.Scoped.system.Path raw (Minerva.Verification.PetriAffinePassage.Scoped.program (selectedCall true)).initial
        (state (emit (selectedCall true)).graph after) ∧
      Minerva.Process.Scoped.system.Terminal (state (emit (selectedCall true)).graph after) ∧
      Available (emit (selectedCall true)).graph after ∧
      returnedPacket (selectedCall true) ((emit (selectedCall true)).meaning.endpoint
        (after.phase.vertex (emit (selectedCall true)).graph)) =
        some (contactOwner, selectedRecord true (.Committed middle)) ∧ raw.length = 13 := by
  have classification : Prefix (selectedCall true)
      [.upstream (.Ok quarter, middleA.owner), .handoff,
        .downstream (.selection ⟨middle, 1#u64, .Ok quarterDuration⟩),
        .downstream (.attempt (.Ok middle, contactOwner))]
      (.downstream (.returned (.Ok quarter, middleA.owner)) (quarter, middleA.owner)
        (.returned (quarter, middleA.owner) contactOwner
          (.Selected quarter middle 1#u64 quarterDuration (.Committed middle)))) :=
    .second quarter middleA.owner middle 1#u64 quarterDuration (.Ok middle, contactOwner)
      (selected_first_actual true) selected_actual selected_committed_attempted
  refine ⟨selected_second_committed scratchZero 1#u64, selected_committed_sizes.1,
    selected_committed_sizes.2, ?_⟩
  exact terminal_realization_exact (selectedCall true) (classification.path _) _ _ rfl

theorem zero_selection_terminal_control :
    hybrid.contact.execute zeroCall.owner zeroCall.request zeroCall.commit zeroCall.nextCommit =
      ok (zeroOwner, zeroRecord) ∧ (emit zeroCall).vertices = 4 ∧ (emit zeroCall).edges = 3 ∧
    ∃ (raw : List Minerva.Process.Scoped.Action)
      (after : Configuration (emit zeroCall).vertices (emit zeroCall).edges),
      Minerva.Process.Scoped.system.Path raw (Minerva.Verification.PetriAffinePassage.Scoped.program zeroCall).initial (state (emit zeroCall).graph after) ∧
      Minerva.Process.Scoped.system.Terminal (state (emit zeroCall).graph after) ∧
      Available (emit zeroCall).graph after ∧
      returnedPacket zeroCall ((emit zeroCall).meaning.endpoint (after.phase.vertex (emit zeroCall).graph)) =
        some (zeroOwner, zeroRecord) ∧ raw.length = 10 := by
  have classification : Prefix zeroCall
      [.upstream (.Ok quarter, zeroOwner), .handoff,
        .downstream (.selection ⟨contact, 0#u64, .Err .Zero⟩)]
      (.downstream (.returned (.Ok quarter, zeroOwner)) (quarter, zeroOwner)
        (.returned (quarter, zeroOwner) zeroOwner (.SelectionRefused quarter contact .Zero))) :=
    .refused quarter zeroOwner contact 0#u64 .Zero zero_first_actual zero_actual
  refine ⟨first_contact_selection_refused scratchZero 0#u64 true, zero_selection_sizes.1,
    zero_selection_sizes.2, ?_⟩
  exact terminal_realization_exact zeroCall (classification.path _) _ _ rfl

abbrev malformedContent : affine.AffineContent := ⟨⟨2#u64, 1#u64⟩⟩
def malformedOwner : Owner := owner malformedContent scratchZero 1#u64
def malformedCall : Call := ⟨malformedOwner, quarterRequest.val, true, true⟩

theorem malformed_first_integerOverflow :
    hybrid.execute malformedCall.owner malformedCall.request malformedCall.commit = fail .integerOverflow := rfl

theorem malformed_caller_integerOverflow :
    hybrid.contact.execute malformedCall.owner malformedCall.request malformedCall.commit
      malformedCall.nextCommit = fail .integerOverflow := by
  simp only [hybrid.contact.execute, malformed_first_integerOverflow, bind_tc_fail]

theorem malformed_coordinates : coordinates (emit malformedCall) = (1, 0) := by
  have actual : Petri.AffineResult.normalize
      (hybrid.execute malformedCall.owner malformedCall.request malformedCall.commit) = fail .integerOverflow := by
    rw [malformed_first_integerOverflow]
    rfl
  unfold emit
  split
  · rfl
  · rename_i first
    simp [actual] at first
  · rename_i reason owner first
    simp [actual] at first
  · rename_i retired owner first
    simp [actual] at first

theorem malformed_sizes : (emit malformedCall).vertices = 1 ∧ (emit malformedCall).edges = 0 := by
  exact ⟨congrArg Prod.fst malformed_coordinates, congrArg Prod.snd malformed_coordinates⟩

/-- Arbitrary malformed calls may have a terminal emitted process without a normal packet. -/
theorem malformed_integerOverflow_terminal_control :
    ¬Petri.AffineExecution.ContentValid malformedOwner.state.«local» ∧
    hybrid.contact.execute malformedCall.owner malformedCall.request malformedCall.commit
      malformedCall.nextCommit = fail .integerOverflow ∧
    (emit malformedCall).vertices = 1 ∧ (emit malformedCall).edges = 0 ∧
    ∃ after : Configuration (emit malformedCall).vertices (emit malformedCall).edges,
      Minerva.Process.Scoped.system.Path [entryAction (emit malformedCall).graph .initial]
        (Minerva.Verification.PetriAffinePassage.Scoped.program malformedCall).initial (state (emit malformedCall).graph after) ∧
      Minerva.Process.Scoped.system.Terminal (state (emit malformedCall).graph after) ∧
      Available (emit malformedCall).graph after ∧
      returnedPacket malformedCall ((emit malformedCall).meaning.endpoint
        (after.phase.vertex (emit malformedCall).graph)) = none := by
  have invalid : ¬Petri.AffineExecution.ContentValid malformedOwner.state.«local» := by
    intro valid
    have bound : (2 : ℕ) ≤ 1 := valid.bound
    omega
  have graphTerminal : (emit malformedCall).graph.system.Terminal (emit malformedCall).graph.initial := by
    intro edge _ _
    have impossible := edge.isLt
    have noEdges := malformed_sizes.2
    omega
  obtain ⟨after, run, phase, available⟩ := Minerva.Process.Scoped.CoordinationGraph.realize
    (emit malformedCall).graph (LTS.Path.nil (emit malformedCall).graph.initial)
  have done : after.phase = .done (emit malformedCall).graph.initial := by
    simpa [opened, (emit malformedCall).graph.terminal_iff_outgoing_nil _ |>.mp graphTerminal] using phase
  have terminal := (terminal_iff (emit malformedCall).graph after available).mpr ⟨_, done⟩
  exact ⟨invalid, malformed_caller_integerOverflow, malformed_sizes.1, malformed_sizes.2,
    after, run, terminal, available,
    emit_no_packet_of_failure malformedCall .integerOverflow malformed_caller_integerOverflow _⟩

def foreignCancellationEmission : Emission foreignCancelledCall where
  vertices := 2
  edges := 1
  graph := controlGraph
  meaning :=
    { endpoint := ![entry, .upstream (.returned (.Err .cancelled, admittedB.owner))]
      event := ![.upstream (.Err .cancelled, admittedB.owner)]
      steps edge := by
        fin_cases edge
        exact .upstream (.returned _ foreign_cancelled_actual) }
  initialMeaning := rfl
  bounds := by omega
  prefixes vertex := by
    fin_cases vertex
    · exact ⟨[], .empty⟩
    · exact ⟨_, .first _ foreign_cancelled_actual⟩

theorem foreign_cancellation_emission : emit foreignCancelledCall = foreignCancellationEmission := by
  unfold emit
  split
  · rename_i error first
    simp [foreign_cancelled_actual] at first
  · rename_i first
    simp [foreign_cancelled_actual] at first
  · rename_i reason owner first
    have same := Result.ok.inj (foreign_cancelled_actual.symm.trans first)
    cases same
    rfl
  · rename_i retired owner first
    have same := Result.ok.inj (foreign_cancelled_actual.symm.trans first)
    cases same

/-- Equal raw coordination syntax retains different full call-indexed packet meanings. -/
theorem foreign_scratch_owner_control :
    admittedA.physical = admittedB.physical ∧ admittedA.owner ≠ admittedB.owner ∧
      Minerva.Verification.PetriAffinePassage.Scoped.program cancelledCall = Minerva.Verification.PetriAffinePassage.Scoped.program foreignCancelledCall ∧
      cancellationEmission.graph = foreignCancellationEmission.graph ∧
      returnedPacket cancelledCall (cancellationEmission.meaning.endpoint (1 : Fin 2)) =
        some (admittedA.owner, cancelledRecord) ∧
      returnedPacket foreignCancelledCall (foreignCancellationEmission.meaning.endpoint (1 : Fin 2)) =
        some (admittedB.owner, cancelledRecord) ∧
      ∀ vertex : Fin (emit cancelledCall).vertices,
        returnedPacket cancelledCall ((emit cancelledCall).meaning.endpoint vertex) ≠
          some (admittedB.owner, cancelledRecord) := by
  have sameSource : Minerva.Verification.PetriAffinePassage.Scoped.program cancelledCall = Minerva.Verification.PetriAffinePassage.Scoped.program foreignCancelledCall := by
    unfold Minerva.Verification.PetriAffinePassage.Scoped.program
    rw [cancellation_emission, foreign_cancellation_emission]
    rfl
  refine ⟨equal_physical_distinct_owners.1, equal_physical_distinct_owners.2,
    sameSource, rfl, rfl, rfl, ?_⟩
  intro vertex packet
  have actual := actual_return cancelledCall (emit_actual cancelledCall vertex) packet
  rw [evaluate_eq_generated] at actual
  have expected : hybrid.contact.execute cancelledCall.owner cancelledCall.request cancelledCall.commit
      cancelledCall.nextCommit = ok (admittedA.owner, cancelledRecord) :=
    first_cancelled scratchZero 1#u64 true
  have owners := congrArg Prod.fst (Result.ok.inj (expected.symm.trans actual))
  exact equal_physical_distinct_owners.2 owners

end Minerva.Verification.PetriAffinePassage.ScopedExamples

/-- info: 'Minerva.Verification.PetriAffinePassage.ScopedExamples.entry' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.ScopedExamples.entry

/-- info: 'Minerva.Verification.PetriAffinePassage.ScopedExamples.cancelledCall' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.ScopedExamples.cancelledCall

/-- info: 'Minerva.Verification.PetriAffinePassage.ScopedExamples.foreignCancelledCall' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.ScopedExamples.foreignCancelledCall

/-- info: 'Minerva.Verification.PetriAffinePassage.ScopedExamples.selectedCall' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.ScopedExamples.selectedCall

/-- info: 'Minerva.Verification.PetriAffinePassage.ScopedExamples.zeroCall' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.ScopedExamples.zeroCall

/-- info: 'Minerva.Verification.PetriAffinePassage.ScopedExamples.cancelledRecord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.ScopedExamples.cancelledRecord

/-- info: 'Minerva.Verification.PetriAffinePassage.ScopedExamples.zeroRecord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.ScopedExamples.zeroRecord

/-- info: 'Minerva.Verification.PetriAffinePassage.ScopedExamples.zeroOwner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.ScopedExamples.zeroOwner

/-- info: 'Minerva.Verification.PetriAffinePassage.ScopedExamples.contactOwner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.ScopedExamples.contactOwner

/-- info: 'Minerva.Verification.PetriAffinePassage.ScopedExamples.controlGraph' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.ScopedExamples.controlGraph

/-- info: 'Minerva.Verification.PetriAffinePassage.ScopedExamples.omittedGraph' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.ScopedExamples.omittedGraph

/-- info: 'Minerva.Verification.PetriAffinePassage.ScopedExamples.omittedMeaning' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.ScopedExamples.omittedMeaning

/-- info: 'Minerva.Verification.PetriAffinePassage.ScopedExamples.omitted_handoff_control' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.ScopedExamples.omitted_handoff_control

/-- info: 'Minerva.Verification.PetriAffinePassage.ScopedExamples.cancellationEmission' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.ScopedExamples.cancellationEmission

/-- info: 'Minerva.Verification.PetriAffinePassage.ScopedExamples.cancellation_emission' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.ScopedExamples.cancellation_emission

/-- info: 'Minerva.Verification.PetriAffinePassage.ScopedExamples.cancellation_sizes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.ScopedExamples.cancellation_sizes

/-- info: 'Minerva.Verification.PetriAffinePassage.ScopedExamples.cancellationGraph' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.ScopedExamples.cancellationGraph

/-- info: 'Minerva.Verification.PetriAffinePassage.ScopedExamples.cancellationEnter' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.ScopedExamples.cancellationEnter

/-- info: 'Minerva.Verification.PetriAffinePassage.ScopedExamples.cancellationDone' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.ScopedExamples.cancellationDone

/-- info: 'Minerva.Verification.PetriAffinePassage.ScopedExamples.cancellationPrefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.ScopedExamples.cancellationPrefix

/-- info: 'Minerva.Verification.PetriAffinePassage.ScopedExamples.cancellation_packet_at_enter_control' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.ScopedExamples.cancellation_packet_at_enter_control

/-- info: 'Minerva.Verification.PetriAffinePassage.ScopedExamples.selected_cancelled_sizes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.ScopedExamples.selected_cancelled_sizes

/-- info: 'Minerva.Verification.PetriAffinePassage.ScopedExamples.selected_committed_sizes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.ScopedExamples.selected_committed_sizes

/-- info: 'Minerva.Verification.PetriAffinePassage.ScopedExamples.zero_selection_sizes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.ScopedExamples.zero_selection_sizes

/-- info: 'Minerva.Verification.PetriAffinePassage.ScopedExamples.selected_second_cancelled_terminal_control' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.ScopedExamples.selected_second_cancelled_terminal_control

/-- info: 'Minerva.Verification.PetriAffinePassage.ScopedExamples.selected_second_committed_terminal_control' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.ScopedExamples.selected_second_committed_terminal_control

/-- info: 'Minerva.Verification.PetriAffinePassage.ScopedExamples.zero_selection_terminal_control' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.ScopedExamples.zero_selection_terminal_control

/-- info: 'Minerva.Verification.PetriAffinePassage.ScopedExamples.malformedContent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.ScopedExamples.malformedContent

/-- info: 'Minerva.Verification.PetriAffinePassage.ScopedExamples.malformedOwner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.ScopedExamples.malformedOwner

/-- info: 'Minerva.Verification.PetriAffinePassage.ScopedExamples.malformedCall' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.ScopedExamples.malformedCall

/-- info: 'Minerva.Verification.PetriAffinePassage.ScopedExamples.malformed_first_integerOverflow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.ScopedExamples.malformed_first_integerOverflow

/-- info: 'Minerva.Verification.PetriAffinePassage.ScopedExamples.malformed_caller_integerOverflow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.ScopedExamples.malformed_caller_integerOverflow

/-- info: 'Minerva.Verification.PetriAffinePassage.ScopedExamples.malformed_coordinates' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.ScopedExamples.malformed_coordinates

/-- info: 'Minerva.Verification.PetriAffinePassage.ScopedExamples.malformed_sizes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.ScopedExamples.malformed_sizes

/-- info: 'Minerva.Verification.PetriAffinePassage.ScopedExamples.malformed_integerOverflow_terminal_control' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.ScopedExamples.malformed_integerOverflow_terminal_control

/-- info: 'Minerva.Verification.PetriAffinePassage.ScopedExamples.foreignCancellationEmission' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.ScopedExamples.foreignCancellationEmission

/-- info: 'Minerva.Verification.PetriAffinePassage.ScopedExamples.foreign_cancellation_emission' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.ScopedExamples.foreign_cancellation_emission

/-- info: 'Minerva.Verification.PetriAffinePassage.ScopedExamples.foreign_scratch_owner_control' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.ScopedExamples.foreign_scratch_owner_control
