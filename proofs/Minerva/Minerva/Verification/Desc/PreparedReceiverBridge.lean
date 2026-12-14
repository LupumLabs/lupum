import Desc.PreparedReceiverProgram

/-! Correspondence for the retained production receiver prefix; primitive native
Index/push effects and exceptional cleanup remain outside this finite interpreter. -/

namespace Minerva.Verification.Desc.PreparedReceiver

open Aeneas Aeneas.Std
open affectio
open Minerva.Verification.Issy

abbrev Descriptor := _root_.Desc.Prepared.Observed.Descriptor
abbrev Source := _root_.Desc.Prepared.Places.Loan

def controlled : List Nat := [1, 2, 3, 4, 8, 9, 10, 11, 12, 13, 14]

/-- Pre-entry facts only. The bounded freshness scan includes every compartment.
Occupied-slot rejection is separate from the native program's behavior. -/
structure FrameOK (n : Nat) (frame : Context) : Prop where
  vacant : ∀ slot ∈ controlled, BorrowLoans.getLocal slot frame.locals = none
  fresh : (BorrowLoans.values frame).any (BorrowLoans.hasId ⟨n⟩) = false

/-- Entry is the selected loop-body cut: guard operand4 has moved and temporary12
is still initialized storage without a value. Native projection to this cut is
not supplied by this constructor or the finite interpreter. -/
def entry (n : Nat) (header : Descriptor) (source : Source) (index : Usize)
    (frame : Context) : Context :=
  { frame with
    locals := [(1, .atom (.header header)), (2, .atom (.source source)),
      (3, .atom (.cursor index)), (4, .bottom), (12, .bottom)] ++ frame.locals
    next := n }

def indexContext (n : Nat) (header : Descriptor) (source : Source) (index : Usize)
    (frame : Context) : Context :=
  { frame with
    locals := [(14, .bottom), (13, .bottom), (11, .atom (.cursor index)), (10, .bottom),
      (9, .reserved ⟨n⟩), (8, .bottom), (1, .shared ⟨n⟩ (.atom (.header header))),
      (2, .atom (.source source)), (3, .atom (.cursor index)), (4, .bottom),
      (12, .bottom)] ++ frame.locals
    dummies := [.bottom, .bottom, .bottom] ++ frame.dummies
    next := n + 1 }

def atIndex (n : Nat) (header : Descriptor) (source : Source) (index : Usize)
    (frame : Context) : IndexRequest :=
  ⟨source, index, 14, .abort .undefinedBehavior,
    indexContext n header source index frame, _root_.Desc.Prepared.ReceiverProgram.program.drop 10⟩

def pendingContext (n : Nat) (header : Descriptor) (source : Source) (index : Usize)
    (value : desc.Event) (frame : Context) : Context :=
  { frame with
    locals := [(14, .atom (.element value)), (13, .bottom), (11, .atom (.cursor index)),
      (10, .bottom), (9, .bottom), (8, .bottom),
      (1, .shared ⟨n⟩ (.atom (.header header))), (2, .atom (.source source)),
      (3, .atom (.cursor index)), (4, .bottom), (12, .bottom)] ++ frame.locals
    dummies := [.bottom, .bottom, .bottom, .bottom, .bottom] ++ frame.dummies
    next := n + 1 }

def pending (n : Nat) (header : Descriptor) (source : Source) (index : Usize)
    (value : desc.Event) (frame : Context) : _root_.Desc.Prepared.PushLocals.Pending LoanId Context :=
  ⟨⟨n⟩, value,
    { index, condition := .uninit, returned := .uninit, receiver := .uninit,
      argument := .uninit, offset := .live index, temporary := .uninit,
      frame := pendingContext n header source index value frame }, rfl, rfl, rfl⟩

def pushUnwind : Unwind :=
  match _root_.Desc.Prepared.ReceiverProgram.program.drop 11 with
  | .push _ _ _ _ _ unwind :: _ => unwind
  | _ => .abort .undefinedBehavior

def atPush (n : Nat) (header : Descriptor) (source : Source) (index : Usize)
    (value : desc.Event) (frame : Context) : PushRequest :=
  ⟨pending n header source index value frame, 53, pushUnwind⟩

private theorem compartment_absent (n : Nat) (frame : Context) (allowed : FrameOK n frame) :
    (frame.locals.map Prod.snd).any (BorrowLoans.hasId ⟨n⟩) = false ∧
    (frame.callers.flatten.map Prod.snd).any (BorrowLoans.hasId ⟨n⟩) = false ∧
    frame.dummies.any (BorrowLoans.hasId ⟨n⟩) = false ∧
    frame.roots.any (BorrowLoans.hasId ⟨n⟩) = false := by
  simpa only [BorrowLoans.values, List.any_append, Bool.or_eq_false_iff, and_assoc] using allowed.fresh

private theorem hasId_bottom (id : LoanId) : BorrowLoans.hasId id (.bottom : Value) = false := rfl

private theorem hasId_atom (id : LoanId) (value : Atom) :
    BorrowLoans.hasId id (.atom value) = false := rfl

private theorem id_beq_self (id : LoanId) : (id == id) = true := by
  cases id with
  | mk n => change decide (n = n) = true; exact _root_.decide_eq_true rfl

private theorem hasId_reserved (id : LoanId) :
    BorrowLoans.hasId id (.reserved id : Value) = true := by
  change ((id == id) || false) = true
  rw [id_beq_self]
  rfl

private theorem hasId_shared_atom (id : LoanId) (value : Atom) :
    BorrowLoans.hasId id (.shared id (.atom value)) = true := by
  change ((id == id) || false) = true
  rw [id_beq_self]
  rfl

private theorem safe_atom (value : Atom) :
    BorrowLoans.hasBottomOrReservation (.atom value) = false := rfl

theorem allocated_id_fresh (n : Nat) (header : Descriptor) (source : Source) (index : Usize)
    (frame : Context) (allowed : FrameOK n frame) :
    BorrowLoans.fresh (entry n header source index frame) = some ⟨n⟩ := by
  have absent := compartment_absent n frame allowed
  simp only [entry, BorrowLoans.fresh, BorrowLoans.values, List.map_append, List.map_cons,
    List.map_nil, List.any_append, List.any_cons, List.any_nil, hasId_atom, hasId_bottom,
    Bool.or_false, absent.1, absent.2.1, absent.2.2.1, absent.2.2.2,
    Bool.false_eq_true, ↓reduceIte]

private theorem filter_empty_of_any_false {A : Type} (test : A → Bool) (values : List A)
    (absent : values.any test = false) : values.filter test = [] := by
  induction values with
  | nil => rfl
  | cons first rest ih =>
      cases tested : test first
      · simp only [List.any_cons, tested, Bool.false_or] at absent
        simpa only [List.filter_cons, tested, Bool.false_eq_true, ↓reduceIte] using ih absent
      · simp only [List.any_cons, tested, Bool.true_or, Bool.true_eq_false] at absent

theorem unrelated_has_no_selected_id (n : Nat) (frame : Context) (allowed : FrameOK n frame) :
    (BorrowLoans.values frame).filter (BorrowLoans.hasId ⟨n⟩) = [] :=
  filter_empty_of_any_false _ _ allowed.fresh

/-- The only selected-ID carriers are the newly derived reservation and header.
Equal-valued foreign loans are excluded by identity scan, not scalar inequality. -/
theorem index_selected_occurrences (n : Nat) (header : Descriptor) (source : Source) (index : Usize)
    (frame : Context) (allowed : FrameOK n frame) :
    (BorrowLoans.values (indexContext n header source index frame)).filter
      (BorrowLoans.hasId ⟨n⟩) = [.reserved ⟨n⟩, .shared ⟨n⟩ (.atom (.header header))] := by
  have absent := compartment_absent n frame allowed
  have locals := filter_empty_of_any_false _ _ absent.1
  have callers := filter_empty_of_any_false _ _ absent.2.1
  have dummies := filter_empty_of_any_false _ _ absent.2.2.1
  have roots := filter_empty_of_any_false _ _ absent.2.2.2
  simp only [indexContext, BorrowLoans.values, List.map_append, List.map_cons, List.map_nil,
    List.filter_append, List.filter_cons, List.filter_nil, hasId_bottom, hasId_atom,
    hasId_reserved, hasId_shared_atom, locals, callers, dummies, roots,
    Bool.false_eq_true, ↓reduceIte, List.append_nil]

theorem pending_selected_occurrences (n : Nat) (header : Descriptor) (source : Source) (index : Usize)
    (value : desc.Event) (frame : Context) (allowed : FrameOK n frame) :
    (BorrowLoans.values (pendingContext n header source index value frame)).filter
      (BorrowLoans.hasId ⟨n⟩) = [.shared ⟨n⟩ (.atom (.header header))] := by
  have absent := compartment_absent n frame allowed
  have locals := filter_empty_of_any_false _ _ absent.1
  have callers := filter_empty_of_any_false _ _ absent.2.1
  have dummies := filter_empty_of_any_false _ _ absent.2.2.1
  have roots := filter_empty_of_any_false _ _ absent.2.2.2
  simp only [pendingContext, BorrowLoans.values, List.map_append, List.map_cons, List.map_nil,
    List.filter_append, List.filter_cons, List.filter_nil, hasId_bottom, hasId_atom,
    hasId_shared_atom, locals, callers, dummies, roots,
    Bool.false_eq_true, ↓reduceIte, List.append_nil]

theorem exact_source_places :
    _root_.Desc.Prepared.ReceiverProgram.program[2]? =
      some (.resource (.borrow 14 9 .reserved (.local 1))) ∧
    _root_.Desc.Prepared.ReceiverProgram.program[7]? =
      some (.sourceView 19 13 (.deref (.local 2)) 2) ∧
    _root_.Desc.Prepared.ReceiverProgram.program[10]? =
      some (.copyElement 22 10 (.deref (.local 14))) := by
  exact ⟨rfl, rfl, rfl⟩

theorem entry_to_index (n : Nat) (header : Descriptor) (source : Source) (index : Usize)
    (frame : Context) (allowed : FrameOK n frame) (distinct : header.identity ≠ source.identity) :
    runToIndex _root_.Desc.Prepared.ReceiverProgram.program (entry n header source index frame) =
      some (atIndex n header source index frame) := by
  have vacant8 := allowed.vacant 8 (by decide)
  have vacant9 := allowed.vacant 9 (by decide)
  have vacant10 := allowed.vacant 10 (by decide)
  have vacant11 := allowed.vacant 11 (by decide)
  have vacant13 := allowed.vacant 13 (by decide)
  have vacant14 := allowed.vacant 14 (by decide)
  have absent := compartment_absent n frame allowed
  simp only [runToIndex, _root_.Desc.Prepared.ReceiverProgram.program, entry, atIndex,
    indexContext, ordinary, stageSource, readHeader, moveLocal, BorrowLoans.step,
    BorrowLoans.borrow, BorrowLoans.access, BorrowLoans.path, BorrowLoans.focus,
    BorrowLoans.assign, BorrowLoans.getLocal, BorrowLoans.putLocal,
    BorrowLoans.fresh, BorrowLoans.values, hasId_atom, hasId_bottom, safe_atom,
    List.map_cons, List.any_append, List.any_cons,
    Bool.or_false, Bool.false_eq_true,
    Option.bind_eq_bind, Option.bind_some, Option.map_eq_map, Option.map_some,
    Option.pure_def, Option.isSome_none, id_eq,
    List.cons_append, List.nil_append, Nat.reduceEqDiff, ne_eq, eq_self, not_true_eq_false,
    ↓reduceIte, List.drop_succ_cons, List.drop_zero,
    vacant8, vacant9, vacant10, vacant11, vacant13, vacant14,
    absent.1, absent.2.1, absent.2.2.1, absent.2.2.2, distinct]

theorem normal_index_to_pending (n : Nat) (header : Descriptor) (source : Source) (index : Usize)
    (frame : Context) (reply : IndexReply (atIndex n header source index frame)) :
    resumeIndex (atIndex n header source index frame) reply =
      some (atPush n header source index reply.value frame) := by
  rfl

/-- Exact source-selected local provenance, not a root-memory provenance claim. -/
theorem suspended_pair (n : Nat) (header : Descriptor) (source : Source) (index : Usize)
    (frame : Context) :
    BorrowLoans.getLocal 1 (indexContext n header source index frame).locals =
      some (.shared ⟨n⟩ (.atom (.header header))) ∧
    BorrowLoans.getLocal 9 (indexContext n header source index frame).locals =
      some (.reserved ⟨n⟩) ∧
    BorrowLoans.getLocal 2 (indexContext n header source index frame).locals =
      some (.atom (.source source)) := by
  exact ⟨rfl, rfl, rfl⟩

theorem pending_retains_resources (n : Nat) (header : Descriptor) (source : Source) (index : Usize)
    (value : desc.Event) (frame : Context) :
    (pending n header source index value frame).receiver = ⟨n⟩ ∧
    (pending n header source index value frame).argument = value ∧
    BorrowLoans.getLocal 1 (pendingContext n header source index value frame).locals =
      some (.shared ⟨n⟩ (.atom (.header header))) ∧
    BorrowLoans.getLocal 2 (pendingContext n header source index value frame).locals =
      some (.atom (.source source)) ∧
    BorrowLoans.getLocal 9 (pendingContext n header source index value frame).locals = some .bottom ∧
    BorrowLoans.getLocal 10 (pendingContext n header source index value frame).locals = some .bottom := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem pending_cannot_redispatch (n : Nat) (header : Descriptor) (source : Source) (index : Usize)
    (value : desc.Event) (frame : Context) :
    dispatch 9 10 8 (pendingContext n header source index value frame) = none := by
  rfl

theorem unrelated_compartments (n : Nat) (header : Descriptor) (source : Source) (index : Usize)
    (value : desc.Event) (frame : Context) :
    (pendingContext n header source index value frame).callers = frame.callers ∧
    (pendingContext n header source index value frame).roots = frame.roots ∧
    (pendingContext n header source index value frame).locals.drop 11 = frame.locals ∧
    (pendingContext n header source index value frame).dummies.drop 5 = frame.dummies := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem pending_preserves_source_loan (n : Nat) (header : Descriptor) (source : Source) (index : Usize)
    (value : desc.Event) (frame : Context) (heap : _root_.Desc.Prepared.Places.Heap)
    (grounded : source.Grounded heap) :
    ∃ retained, BorrowLoans.getLocal 2 (pendingContext n header source index value frame).locals =
      some (.atom (.source retained)) ∧ retained.Grounded heap :=
  ⟨source, rfl, grounded⟩

/-- Complete finite prefix, conditional only at entry and the opaque normal read.
No native normal-return world, activation, cleanup, or push effect follows. -/
theorem entry_index_copy_pending (n : Nat) (header : Descriptor) (source : Source) (index : Usize)
    (frame : Context) (allowed : FrameOK n frame) (distinct : header.identity ≠ source.identity)
    (reply : IndexReply (atIndex n header source index frame)) :
    runToIndex _root_.Desc.Prepared.ReceiverProgram.program (entry n header source index frame) =
      some (atIndex n header source index frame) ∧
    resumeIndex (atIndex n header source index frame) reply =
      some (atPush n header source index reply.value frame) ∧
    Slice.index_usize source.values index = .ok reply.value ∧
    BorrowLoans.getLocal 1 (atPush n header source index reply.value frame).call.caller.frame.locals =
      some (.shared ⟨n⟩ (.atom (.header header))) ∧
    (atPush n header source index reply.value frame).call.receiver = ⟨n⟩ ∧
    (atPush n header source index reply.value frame).call.argument = reply.value := by
  exact ⟨entry_to_index n header source index frame allowed distinct,
    normal_index_to_pending n header source index frame reply, reply.read, rfl, rfl, rfl⟩

end Minerva.Verification.Desc.PreparedReceiver

/-- info: 'Desc.Prepared.ReceiverProgram.program' does not depend on any axioms -/
#guard_msgs in
#print axioms Desc.Prepared.ReceiverProgram.program

/-- info: 'Minerva.Verification.Desc.PreparedReceiver.allocated_id_fresh' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedReceiver.allocated_id_fresh

/-- info: 'Minerva.Verification.Desc.PreparedReceiver.unrelated_has_no_selected_id' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedReceiver.unrelated_has_no_selected_id

/-- info: 'Minerva.Verification.Desc.PreparedReceiver.index_selected_occurrences' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedReceiver.index_selected_occurrences

/-- info: 'Minerva.Verification.Desc.PreparedReceiver.pending_selected_occurrences' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedReceiver.pending_selected_occurrences

/-- info: 'Minerva.Verification.Desc.PreparedReceiver.exact_source_places' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedReceiver.exact_source_places

/-- info: 'Minerva.Verification.Desc.PreparedReceiver.entry_to_index' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedReceiver.entry_to_index

/-- info: 'Minerva.Verification.Desc.PreparedReceiver.normal_index_to_pending' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedReceiver.normal_index_to_pending

/-- info: 'Minerva.Verification.Desc.PreparedReceiver.suspended_pair' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedReceiver.suspended_pair

/-- info: 'Minerva.Verification.Desc.PreparedReceiver.pending_retains_resources' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedReceiver.pending_retains_resources

/-- info: 'Minerva.Verification.Desc.PreparedReceiver.pending_cannot_redispatch' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedReceiver.pending_cannot_redispatch

/-- info: 'Minerva.Verification.Desc.PreparedReceiver.unrelated_compartments' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedReceiver.unrelated_compartments

/-- info: 'Minerva.Verification.Desc.PreparedReceiver.pending_preserves_source_loan' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedReceiver.pending_preserves_source_loan

/-- info: 'Minerva.Verification.Desc.PreparedReceiver.entry_index_copy_pending' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedReceiver.entry_index_copy_pending
