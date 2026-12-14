import Minerva.Verification.PetriAlignment
import Minerva.Petri.FiniteComposition

/-!
# Finite events from admitted generated row calls

These witnesses record actual successful `add_rows` equations, their raw slice
operands and validated place maps. They do not execute an alternate assembly
algorithm. A trace denotes the sum of all its contributing rows. Connecting the
production descriptor loop to such a trace remains a separate obligation.
-/

namespace Minerva.Verification.PetriEvent

open Aeneas Aeneas.Std Result
open minerva.metis.petri.assembly
open Minerva.Petri MinervaOrder.PetriNet
open Minerva.Verification.PetriAssembly Minerva.Verification.PetriAlignment

abbrev Rows := Slice Std.U64 × Slice Std.U64

def contribution {width : ℕ} (map : Slice Std.Usize) (localPre localPost : Slice Std.U64)
    (place : Fin map.val.length ↪ Fin width) : Net (Fin width) Unit :=
  align (fun _ => 0) place (fun _ => some ())
    ⟨fun q _ => (cell localPre 0#u64 q.val).val,
     fun q _ => (cell localPost 0#u64 q.val).val, fun _ => 0⟩

/-- A source call with its admission evidence, not merely an assumed row equation. -/
inductive RowCall (width : ℕ) (event : Std.Usize) : Net (Fin width) Unit → Rows → Rows → Prop
  | admitted (map : Slice Std.Usize) (localPre localPost pre post nextPre nextPost : Slice Std.U64)
      (component : Std.Usize) (place : Fin map.val.length ↪ Fin width)
      (coordinates : ∀ q, (place q).val = (placeAt map q.val).val)
      (preWidth : pre.val.length = width)
      (postWidth : post.val.length = pre.val.length)
      (localWidth : localPost.val.length = localPre.val.length)
      (accepted : check_place_map component (Slice.len localPre) map (Slice.len pre) = ok (.Ok ()))
      (returned : add_rows map localPre localPost pre post event = ok (.Ok (), nextPre, nextPost)) :
      RowCall width event (contribution map localPre localPost place) (pre, post) (nextPre, nextPost)

/-- Admission and representable sums produce an actual successful source call. -/
theorem RowCall.realizable {width : ℕ} (event component : Std.Usize)
    (map : Slice Std.Usize) (localPre localPost pre post : Slice Std.U64)
    (place : Fin map.val.length ↪ Fin width)
    (coordinates : ∀ q, (place q).val = (placeAt map q.val).val)
    (preWidth : pre.val.length = width) (postWidth : post.val.length = pre.val.length)
    (localWidth : localPost.val.length = localPre.val.length)
    (accepted : check_place_map component (Slice.len localPre) map (Slice.len pre) = ok (.Ok ()))
    (fits : RowsFit localPre localPost map pre post) :
    ∃ nextPre nextPost,
      RowCall width event (contribution map localPre localPost place) (pre, post) (nextPre, nextPost) := by
  have valid := (place_map_success_iff component (Slice.len localPre) map (Slice.len pre)).mp accepted
  obtain ⟨nextPre, nextPost, returned, _⟩ :=
    add_rows_success localPre localPost map pre post event valid localWidth postWidth fits
  exact ⟨nextPre, nextPost, .admitted map localPre localPost pre post nextPre nextPost
    component place coordinates preWidth postWidth localWidth accepted returned⟩

theorem RowCall.equations {width : ℕ} {event : Std.Usize} {part : Net (Fin width) Unit}
    {before after : Rows} (call : RowCall width event part before after) :
    after.1.val.length = before.1.val.length ∧ after.2.val.length = before.2.val.length ∧
    ∀ p : Fin width,
      (cell after.1 0#u64 p.val).val = (cell before.1 0#u64 p.val).val + part.pre p () ∧
      (cell after.2 0#u64 p.val).val = (cell before.2 0#u64 p.val).val + part.post p () := by
  cases call with
  | admitted map localPre localPost pre post nextPre nextPost component place coordinates
      preWidth postWidth localWidth accepted returned =>
    subst width
    have valid := (place_map_success_iff component (Slice.len localPre) map (Slice.len pre)).mp accepted
    obtain ⟨result, equation, specification⟩ :=
      add_rows_spec localPre localPost map pre post event valid localWidth postWidth
    rw [returned] at equation
    have resultEq : result = (.Ok (), nextPre, nextPost) := by simpa using equation.symm
    subst result
    change RowPrefix localPre localPost map pre post nextPre nextPost map.val.length at specification
    refine ⟨specification.preWidth, specification.postWidth, ?_⟩
    intro p
    simpa only [contribution, align, Option.elim_some] using
      rows_aligned localPre localPost map pre post nextPre nextPost place coordinates specification p

/-- The call sequence preserves its intermediate returned buffers and multiplicity. -/
inductive RowTrace (width : ℕ) (event : Std.Usize) : List (Net (Fin width) Unit) → Rows → Rows → Prop
  | nil (rows : Rows) : RowTrace width event [] rows rows
  | cons {part : Net (Fin width) Unit} {rest : List (Net (Fin width) Unit)}
      {before middle after : Rows} (head : RowCall width event part before middle)
      (tail : RowTrace width event rest middle after) :
      RowTrace width event (part :: rest) before after

theorem RowTrace.equations {width : ℕ} {event : Std.Usize} {parts : List (Net (Fin width) Unit)}
    {before after : Rows} (trace : RowTrace width event parts before after) :
    after.1.val.length = before.1.val.length ∧ after.2.val.length = before.2.val.length ∧
    ∀ p : Fin width,
      (cell after.1 0#u64 p.val).val = (cell before.1 0#u64 p.val).val +
        (synchronizeAll (fun _ => 0) parts).pre p () ∧
      (cell after.2 0#u64 p.val).val = (cell before.2 0#u64 p.val).val +
        (synchronizeAll (fun _ => 0) parts).post p () := by
  induction trace with
  | nil rows => exact ⟨rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩
  | cons head tail ih =>
    obtain ⟨preWidth, postWidth, update⟩ := head.equations
    refine ⟨ih.1.trans preWidth, ih.2.1.trans postWidth, ?_⟩
    intro p
    obtain ⟨pre, post⟩ := update p
    obtain ⟨laterPre, laterPost⟩ := ih.2.2 p
    constructor
    · simpa only [synchronizeAll, synchronize, pre, Nat.add_assoc] using laterPre
    · simpa only [synchronizeAll, synchronize, post, Nat.add_assoc] using laterPost

/-- Reading the returned rows uses the caller's separately agreed initial marking. -/
def readRows {width : ℕ} (initial : Fin width → ℕ) (rows : Rows) : Net (Fin width) Unit :=
  ⟨fun p _ => (cell rows.1 0#u64 p.val).val,
   fun p _ => (cell rows.2 0#u64 p.val).val, initial⟩

theorem RowTrace.compiles {width : ℕ} {event : Std.Usize} {parts : List (Net (Fin width) Unit)}
    {before after : Rows} (trace : RowTrace width event parts before after)
    (initial : Fin width → ℕ)
    (preWidth : before.1.val.length = width) (postWidth : before.2.val.length = width)
    (zero : ∀ p : Fin width, cell before.1 0#u64 p.val = 0#u64 ∧
      cell before.2 0#u64 p.val = 0#u64) :
    after.1.val.length = width ∧ after.2.val.length = width ∧
      readRows initial after = synchronizeAll initial parts := by
  refine ⟨trace.equations.1.trans preWidth, trace.equations.2.1.trans postWidth, ?_⟩
  have equations := trace.equations.2.2
  cases eq : synchronizeAll initial parts with
  | mk pre post marking =>
    have preEq : (fun p (_ : Unit) => (cell after.1 0#u64 p.val).val) = pre := by
      funext p a
      cases a
      have h := (equations p).1
      rw [(zero p).1] at h
      simpa only [show (0#u64).val = 0 from rfl, Nat.zero_add,
        synchronizeAll_pre, ← synchronizeAll_pre initial, eq] using h
    have postEq : (fun p (_ : Unit) => (cell after.2 0#u64 p.val).val) = post := by
      funext p a
      cases a
      have h := (equations p).2
      rw [(zero p).2] at h
      simpa only [show (0#u64).val = 0 from rfl, Nat.zero_add,
        synchronizeAll_post, ← synchronizeAll_post initial, eq] using h
    have initialEq : marking = initial := by
      simpa only [eq] using synchronizeAll_initial initial parts
    simp only [readRows, preEq, postEq, initialEq]

end Minerva.Verification.PetriEvent

/-- info: 'Minerva.Verification.PetriEvent.RowCall.realizable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriEvent.RowCall.realizable

/-- info: 'Minerva.Verification.PetriEvent.RowCall.equations' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriEvent.RowCall.equations

/-- info: 'Minerva.Verification.PetriEvent.RowTrace.equations' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriEvent.RowTrace.equations

/-- info: 'Minerva.Verification.PetriEvent.RowTrace.compiles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriEvent.RowTrace.compiles
