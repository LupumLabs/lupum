import Minerva.Verification.DependentPayload.WriterHandoff
import Minerva.Verification.Issy.LifecycleLoans

/-! Agreement between generated writer calls and the existing current loan context.
The context is supplied independently: a packet or a backward function does not
create it. These are boundary transitions in the restricted loan interpreter,
not native custody or a simulation of producer-internal execution. -/

namespace Minerva.Verification.DependentPayload.WriterBorrowRestoration

open Aeneas Aeneas.Std Result
open dependent_writer (Produced Written Packet)
open Minerva.Verification.Issy
open BorrowLoans

/-- The tracked cell is lent once; every other context compartment is retained. -/
def active (id : LoanId) (value : U32) (frame : Context U32) : Context U32 :=
  { frame with locals := (0, .mutable id (.atom value)) :: frame.locals
               roots := .loan id :: frame.roots }

/-- Explicitly ending the tracked borrow returns this cell to its matching root. -/
def restored (value : U32) (frame : Context U32) : Context U32 :=
  { frame with locals := (0, .bottom) :: frame.locals
               roots := .atom value :: frame.roots }

/-- Negative bounded scans exclude the tracked identity from the entire frame.
The existing scan also rejects structural fuel exhaustion. -/
def Compatible (id : LoanId) (frame : Context U32) : Prop :=
  getLocal 0 frame.locals = none ∧ id.index < frame.next ∧
    ∀ value ∈ values frame, hasId id value = false

/-- A fixed logical name/loan pair retains the actual packet and current loan data.
The supplied binding is independent logical evidence; the scalar context does
not authenticate that binding or a native runtime token. -/
def Realizes (binding : WriterHandoff.Binding)
    (tracked : Minerva.Process.Scoped.Origin × LoanId) (frame : Context U32)
    (state : WriterModel.State) (current : Context U32) : Prop :=
  binding.packetAt tracked.1 = some state.packet ∧ match state with
    | .pending _ before => current = active tracked.2 before frame
    | .written packet => current = active tracked.2 (WriterModel.numeral packet.completion) frame
    | .released packet => current = restored (WriterModel.numeral packet.completion) frame

private def idTest {A : Type} (id : LoanId) : Value A → Bool := fun value => match value with
  | .mutable found _ | .reserved found | .loan found | .shared found _ => found == id
  | _ => false

private def takeActive {A : Type} (id : LoanId) : Edit A := fun value => match value with
  | .mutable found child => if found = id then some (.bottom, child) else none
  | _ => none

private def giveLoan {A : Type} (id : LoanId) (value : Value A) : Edit A := fun old => match old with
  | .loan found => if found = id then some (value, old) else none
  | _ => none

private theorem mapM_pairs {A B : Type} (xs : List A)
    (f : A → Option (A × List B))
    (same : ∀ x ∈ xs, f x = some (x, [])) :
    xs.mapM f = some (xs.map fun x => (x, ([] : List B))) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.mapM_cons, same x (by simp),
        ih (fun y member => same y (by simp [member])), List.map_cons]
      rfl

private theorem fst_pairs {A B : Type} (xs : List A) :
    ((xs.map fun x => (x, ([] : List B))).map Prod.fst) = xs := by
  induction xs <;> simp_all

private theorem snd_pairs {A B : Type} (xs : List A) :
    ((xs.map fun x => (x, ([] : List B))).map Prod.snd).flatten = [] := by
  induction xs <;> simp_all

private theorem scan_locals {A : Type} (id : LoanId) (edit : Edit A)
    (miss : ∀ value, idTest id value = false → edit value = none)
    (enter : Bool) (locals : Locals A)
    (clean : ∀ pair ∈ locals, hasId id pair.2 = false) :
    rewriteLocals enter edit locals = some (locals, []) := by
  have mapped := mapM_pairs locals
    (fun (key, value) => do
      let (next, found) ← rewrite enter edit 64 value
      pure ((key, next), found)) (by
        intro pair member
        have absent : contains (idTest id) 64 pair.2 = false := by
          unfold idTest
          exact clean pair member
        have same := rewrite_of_contains_false (idTest id) edit miss enter 64 pair.2 absent
        simp [same])
  unfold rewriteLocals
  rw [mapped]
  change some (((locals.map fun x => (x, ([] : List (Value A)))).map Prod.fst),
    ((locals.map fun x => (x, ([] : List (Value A)))).map Prod.snd).flatten) = _
  rw [fst_pairs, snd_pairs]

private theorem scan_frame {A : Type} (id : LoanId) (frame : Context A)
    (clean : ∀ value ∈ values frame, hasId id value = false)
    (edit : Edit A) (miss : ∀ value, idTest id value = false → edit value = none)
    (enter : Bool) :
    rewriteLocals enter edit frame.locals = some (frame.locals, []) ∧
    frame.callers.mapM (rewriteLocals enter edit) =
      some (frame.callers.map fun locals => (locals, ([] : List (Value A)))) ∧
    frame.dummies.mapM (rewrite enter edit 64) =
      some (frame.dummies.map fun value => (value, ([] : List (Value A)))) ∧
    frame.roots.mapM (rewrite enter edit 64) =
      some (frame.roots.map fun value => (value, ([] : List (Value A)))) := by
  have localClean : ∀ pair ∈ frame.locals, hasId id pair.2 = false := by
    intro pair member
    apply clean pair.2
    simp only [values, List.mem_append, List.mem_map]
    aesop
  refine ⟨scan_locals id edit miss enter frame.locals localClean, ?_, ?_, ?_⟩
  · apply mapM_pairs
    intro locals member
    apply scan_locals id edit miss enter locals
    intro pair inside
    apply clean pair.2
    simp only [values, List.mem_append, List.mem_map, List.mem_flatten]
    aesop
  · apply mapM_pairs
    intro value member
    apply rewrite_of_contains_false (idTest id) edit miss enter 64 value
    have absent := clean value (by simp [values, member])
    unfold idTest
    exact absent
  · apply mapM_pairs
    intro value member
    apply rewrite_of_contains_false (idTest id) edit miss enter 64 value
    have absent := clean value (by simp [values, member])
    unfold idTest
    exact absent

private theorem take_miss {A : Type} (id : LoanId) (value : Value A)
    (absent : idTest id value = false) : takeActive id value = none := by
  cases value with
  | mutable found child =>
      cases instDecidableEqLoanId found id with
      | isTrue same =>
        subst found
        have self : idTest id (.mutable id child) = true := by
          change decide (id.index = id.index) = true
          exact decide_eq_true rfl
        rw [self] at absent
        cases absent
      | isFalse different => exact if_neg different
  | bottom | atom _ | record _ _ | reserved _ | loan _ | shared _ _ => rfl

private theorem give_miss {A : Type} (id : LoanId) (replacement value : Value A)
    (absent : idTest id value = false) : giveLoan id replacement value = none := by
  cases value with
  | loan found =>
      cases instDecidableEqLoanId found id with
      | isTrue same =>
        subst found
        have self : idTest (A := A) id (.loan id) = true := by
          change decide (id.index = id.index) = true
          exact decide_eq_true rfl
        rw [self] at absent
        cases absent
      | isFalse different => exact if_neg different
  | bottom | atom _ | record _ _ | mutable _ _ | reserved _ | shared _ _ => rfl

private theorem scan_local_cons {A : Type} (enter : Bool) (edit : Edit A)
    (key : Nat) (value : Value A) (locals : Locals A) :
    rewriteLocals enter edit ((key, value) :: locals) = (do
      let (next, found) ← rewrite enter edit 64 value
      let (rest, remaining) ← rewriteLocals enter edit locals
      pure ((key, next) :: rest, found ++ remaining)) := by
  unfold rewriteLocals
  simp only [List.mapM_cons]
  cases rewrite enter edit 64 value with
  | none => rfl
  | some pair =>
      rcases pair with ⟨next, found⟩
      cases locals.mapM (fun pair => do
        let changed ← rewrite enter edit 64 pair.2
        some ((pair.1, changed.1), changed.2)) with
      | none => rfl
      | some rows => simp

private theorem take_active (id : LoanId) (value : U32) (frame : Context U32)
    (compatible : Compatible id frame) :
    rewriteUnique false (takeActive id) (active id value frame) =
      some (.atom value, { frame with
        locals := (0, .bottom) :: frame.locals
        roots := .loan id :: frame.roots }) := by
  obtain ⟨locals, callers, dummies, roots⟩ :=
    scan_frame id frame compatible.2.2 (takeActive id) (take_miss id) false
  have head : rewrite false (takeActive id) 64 (.mutable id (.atom value)) =
      some (.bottom, [.atom value]) := by simp [rewrite, takeActive]
  have root : rewrite false (takeActive (A := U32) id) 64 (.loan id) =
      some (.loan id, []) := by rfl
  simp [rewriteUnique, active, scan_local_cons, List.mapM_cons, head, root,
    locals, callers, dummies, roots, Function.comp_def]

private theorem give_active (id : LoanId) (value : U32) (frame : Context U32)
    (compatible : Compatible id frame) :
    rewriteUnique true (giveLoan id (.atom value))
      { frame with locals := (0, .bottom) :: frame.locals,
                   roots := .loan id :: frame.roots } =
      some (.loan id, restored value frame) := by
  obtain ⟨locals, callers, dummies, roots⟩ :=
    scan_frame id frame compatible.2.2 (giveLoan id (.atom value))
      (give_miss id (.atom value)) true
  have head : rewrite true (giveLoan id (.atom value)) 64 .bottom = some (.bottom, []) := by rfl
  have root : rewrite true (giveLoan id (.atom value)) 64 (.loan id) =
      some (.atom value, [.loan id]) := by simp [rewrite, giveLoan]
  simp [rewriteUnique, restored, scan_local_cons, List.mapM_cons, head, root,
    locals, callers, dummies, roots, Function.comp_def]

/-- Writing changes the tracked payload and preserves every frame compartment. -/
theorem write_active (id : LoanId) (before value : U32) (frame : Context U32) :
    LifecycleLoans.writeThrough 0 (.atom value) (active id before frame) =
      some (active id value frame) := by rfl

/-- The matching root is restored with the latest value, with the full frame intact. -/
theorem end_active (id : LoanId) (value : U32) (frame : Context U32)
    (compatible : Compatible id frame) :
    endBorrow id (active id value frame) = some (restored value frame) := by
  unfold endBorrow
  have taken := take_active id value frame compatible
  unfold takeActive at taken
  erw [taken]
  change (do
    let (_, next) ← rewriteUnique true (giveLoan id (.atom value))
      { frame with locals := (0, .bottom) :: frame.locals, roots := .loan id :: frame.roots }
    pure next) = _
  have given := give_active id value frame compatible
  unfold giveLoan at given
  erw [given]
  rfl

/-- Single use is a property of the consumed context, not of a copyable callback. -/
theorem end_restored (id : LoanId) (value : U32) (frame : Context U32)
    (compatible : Compatible id frame) : endBorrow id (restored value frame) = none := by
  obtain ⟨locals, callers, dummies, roots⟩ :=
    scan_frame id frame compatible.2.2 (takeActive id) (take_miss id) false
  have head : rewrite false (takeActive (A := U32) id) 64 .bottom = some (.bottom, []) := by rfl
  have root : rewrite false (takeActive id) 64 (.atom value) = some (.atom value, []) := by rfl
  have taken : rewriteUnique false (takeActive id) (restored value frame) = none := by
    simp [rewriteUnique, restored, scan_local_cons, List.mapM_cons, head, root,
      locals, callers, dummies, roots, Function.comp_def]
  unfold endBorrow
  unfold takeActive at taken
  erw [taken]
  rfl

/-- Reconstructing an old written record cannot make its ended borrow current. -/
theorem released_not_written (packet : Packet) (binding : WriterHandoff.Binding)
    (tracked : Minerva.Process.Scoped.Origin × LoanId) (frame : Context U32) :
    ¬ Realizes binding tracked frame (.written packet)
      (restored (WriterModel.numeral packet.completion) frame) := by
  rintro ⟨_, realized⟩
  change restored (WriterModel.numeral packet.completion) frame =
    active tracked.2 (WriterModel.numeral packet.completion) frame at realized
  have roots := congrArg Context.roots realized
  cases roots

/-- The actual generated write and the current-context write agree at the same packet. -/
theorem write_agrees (owner : Produced) (valid : WriterCorrespondence.ProducedValid owner)
    (binding : WriterHandoff.Binding) (tracked : Minerva.Process.Scoped.Origin × LoanId)
    (frame current : Context U32) (_compatible : Compatible tracked.2 frame)
    (realized : Realizes binding tracked frame (.pending owner.packet owner.writer.resource) current) :
    ∃ next back after,
      dependent_writer.Produced.write owner = ok (.Written next, back) ∧
      WriterCorrespondence.WrittenValid next ∧ next.packet = owner.packet ∧
      WriterModel.Step (.pending owner.packet owner.writer.resource) (.write owner.packet)
        (.written next.packet) ∧
      LifecycleLoans.writeThrough 0 (.atom next.writer.resource) current = some after ∧
      Realizes binding tracked frame (.written next.packet) after ∧
      after.roots = .loan tracked.2 :: frame.roots ∧
      (back (.Written next)).writer.resource = next.writer.resource := by
  obtain ⟨next, back, equation, nextValid, packet, step, _, restoredValue⟩ :=
    WriterCorrespondence.write_refines owner valid
  obtain ⟨associated, realized⟩ := realized
  change current = active tracked.2 owner.writer.resource frame at realized
  subst current
  refine ⟨next, back, active tracked.2 next.writer.resource frame,
    equation, nextValid, packet, step, write_active _ _ _ _, ?_, rfl, restoredValue⟩
  exact ⟨by simpa only [WriterModel.State.packet, packet] using associated, by rw [nextValid.2]⟩

/-- Release agrees with explicit matching-loan restoration and rejects its reuse. -/
theorem release_agrees (owner : Written) (valid : WriterCorrespondence.WrittenValid owner)
    (binding : WriterHandoff.Binding) (tracked : Minerva.Process.Scoped.Origin × LoanId)
    (frame current : Context U32) (compatible : Compatible tracked.2 frame)
    (realized : Realizes binding tracked frame (.written owner.packet) current) :
    ∃ packet back after,
      dependent_writer.Written.release owner = ok (.Released packet, back) ∧
      packet = owner.packet ∧
      WriterModel.Step (.written owner.packet) (.release owner.packet) (.released packet) ∧
      endBorrow tracked.2 current = some after ∧
      Realizes binding tracked frame (.released packet) after ∧
      after.roots = .atom owner.writer.resource :: frame.roots ∧
      (back (.Released packet)).writer.resource = owner.writer.resource ∧
      endBorrow tracked.2 after = none := by
  obtain ⟨packet, back, equation, same, step, restoredValue⟩ :=
    WriterCorrespondence.release_refines owner valid
  obtain ⟨associated, realized⟩ := realized
  change current = active tracked.2 (WriterModel.numeral owner.packet.completion) frame at realized
  rw [← valid.2] at realized
  subst current
  refine ⟨packet, back, restored owner.writer.resource frame,
    equation, same, step, end_active _ _ _ compatible, ?_, rfl,
    restoredValue, end_restored _ _ _ compatible⟩
  exact ⟨by simpa only [WriterModel.State.packet, same] using associated, by rw [same, valid.2]⟩

end Minerva.Verification.DependentPayload.WriterBorrowRestoration

/-- info: 'Minerva.Verification.DependentPayload.WriterBorrowRestoration.active' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterBorrowRestoration.active

/-- info: 'Minerva.Verification.DependentPayload.WriterBorrowRestoration.restored' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterBorrowRestoration.restored

/-- info: 'Minerva.Verification.DependentPayload.WriterBorrowRestoration.Compatible' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterBorrowRestoration.Compatible

/-- info: 'Minerva.Verification.DependentPayload.WriterBorrowRestoration.Realizes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterBorrowRestoration.Realizes

/-- info: 'Minerva.Verification.DependentPayload.WriterBorrowRestoration.write_active' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterBorrowRestoration.write_active

/-- info: 'Minerva.Verification.DependentPayload.WriterBorrowRestoration.end_active' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterBorrowRestoration.end_active

/-- info: 'Minerva.Verification.DependentPayload.WriterBorrowRestoration.end_restored' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterBorrowRestoration.end_restored

/-- info: 'Minerva.Verification.DependentPayload.WriterBorrowRestoration.released_not_written' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterBorrowRestoration.released_not_written

/-- info: 'Minerva.Verification.DependentPayload.WriterBorrowRestoration.write_agrees' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterBorrowRestoration.write_agrees

/-- info: 'Minerva.Verification.DependentPayload.WriterBorrowRestoration.release_agrees' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterBorrowRestoration.release_agrees
