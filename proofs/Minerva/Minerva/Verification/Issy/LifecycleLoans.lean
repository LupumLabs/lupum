import Issy.Lifecycle.ReferenceBodies
import Minerva.Verification.Issy.BorrowLoans
import Minerva.Verification.Issy.LifecycleOrigins

/-! Loan identities for the imported accessor bodies.

`BorrowLoans` executes the tracked `borrowed` and `retiring` bodies from one explicit client
context. Root slot 0 holds the owner and root slot 1 its resource cell. The client holds the
receiver borrow `0`, and the owner's `Borrowed` field holds the cell borrow `1`. Contents are
symbolic atoms. The atom type has no equality instance, so no step compares scalars.
`writeThrough` and `restore` stand for a later client write and for ending the listed
borrows in order. Erasure relates these runs to `BorrowOrigins` along these two traces only.
This is a conditional projection. It is not an embedding of LLBC semantics or a native
adequacy theorem.
-/

namespace Minerva.Verification.Issy.LifecycleLoans

-- A failed control prints contexts; keep these messages short.
set_option pp.deepTerms false
set_option pp.deepTerms.threshold 6
set_option pp.maxSteps 400

open BorrowOrigins (Location References initial evaluate noCalls readLocal setLocal resolve
  Place BorrowKind Instruction Body)
open BorrowLoans
open Issy.Lifecycle.ReferenceBodies
open LifecycleOrigins (borrowedField retiringField helper)

variable {A : Type}

/-- A `Retiring` owner: incarnation, state, the `Borrowed` release (resource reference and
capability) and brand. -/
def owner (incarnation state : A) (resource : Value A) (capability brand : A) : Value A :=
  .record retiringType [.atom incarnation, .atom state,
    .record borrowedType [resource, .atom capability], .atom brand]

/-- Only the imported inner accessor is callable. -/
def innerCalls : Calls A := fun callee context =>
  if callee = borrowedDeclaration then execute (fun _ _ => none) borrowed context else none

/-- The client may call either imported accessor. -/
def accessorCalls : Calls A := fun callee context =>
  if callee = retiringDeclaration then execute innerCalls retiring context
  else innerCalls callee context

/-- The client frame before the call. Local 3 receives the child. -/
def client (i s r c b : A) : Context A :=
  { locals := [(1, .mutable ⟨0⟩ (owner i s (.mutable ⟨1⟩ (.atom r)) c b)), (3, .bottom)]
    callers := [], dummies := [], roots := [.loan ⟨0⟩, .loan ⟨1⟩], next := 2 }

/-- The callee context of the client's call: the receiver moves into a new frame. -/
def start (i s r c b : A) : Context A :=
  { locals := [(1, .mutable ⟨0⟩ (owner i s (.mutable ⟨1⟩ (.atom r)) c b))]
    callers := [[(1, .bottom), (3, .bottom)]], dummies := [], roots := [.loan ⟨0⟩, .loan ⟨1⟩]
    next := 2 }

/-- The outer frame at the inner call, after the two-phase borrow of the release field. -/
def reserving (i s r c b : A) : Locals A :=
  [(4, .reserved ⟨2⟩), (3, .bottom), (2, .bottom), (0, .bottom),
    (1, .mutable ⟨0⟩ (.record retiringType [.atom i, .atom s,
      .shared ⟨2⟩ (.record borrowedType [.mutable ⟨1⟩ (.atom r), .atom c]), .atom b]))]

/-- The outer context just before the inner call. -/
def atCall (i s r c b : A) : Context A :=
  { locals := reserving i s r c b, callers := [[(1, .bottom), (3, .bottom)]]
    dummies := [.bottom], roots := [.loan ⟨0⟩, .loan ⟨1⟩], next := 3 }

/-- The inner callee context: the reservation moves into a new frame. -/
def inner (i s r c b : A) : Context A :=
  { locals := [(1, .reserved ⟨2⟩)]
    callers := [(reserving i s r c b).set 0 (4, .bottom), [(1, .bottom), (3, .bottom)]]
    dummies := [.bottom], roots := [.loan ⟨0⟩, .loan ⟨1⟩], next := 3 }

/-- The inner frame after its two `StorageLive` events, before the first access. -/
def beforeActivation (i s r c b : A) : Context A :=
  { inner i s r c b with locals := [(2, .bottom), (0, .bottom), (1, .reserved ⟨2⟩)] }

/-- The same context after activation of the reservation `2`. -/
def afterActivation (i s r c b : A) : Context A :=
  { inner i s r c b with
    locals := [(2, .bottom), (0, .bottom),
      (1, .mutable ⟨2⟩ (.record borrowedType [.mutable ⟨1⟩ (.atom r), .atom c]))]
    callers := [[(4, .bottom), (3, .bottom), (2, .bottom), (0, .bottom),
      (1, .mutable ⟨0⟩ (.record retiringType [.atom i, .atom s, .loan ⟨2⟩, .atom b]))],
      [(1, .bottom), (3, .bottom)]] }

/-- The context after the outer accessor returns the child `6`. -/
def final (i s c b : A) : Context A :=
  { locals := [(1, .bottom), (3, .bottom)], callers := []
    dummies := [.mutable ⟨0⟩ (.record retiringType [.atom i, .atom s, .loan ⟨2⟩, .atom b]),
      .mutable ⟨5⟩ (.loan ⟨6⟩), .bottom, .mutable ⟨4⟩ (.loan ⟨5⟩), .bottom, .bottom, .bottom,
      .mutable ⟨2⟩ (.record borrowedType [.mutable ⟨1⟩ (.loan ⟨3⟩), .atom c]),
      .mutable ⟨3⟩ (.loan ⟨4⟩), .bottom, .bottom, .bottom]
    roots := [.loan ⟨0⟩, .loan ⟨1⟩], next := 7 }

/-- The client context after the call assigns the child to local 3. -/
def called (i s r c b : A) : Context A :=
  { final i s c b with
    locals := [(1, .bottom), (3, .mutable ⟨6⟩ (.atom r))]
    dummies := .bottom :: (final i s c b).dummies }

/-- A client write through the mutable borrow in local `index`. Both contents must be loan-free. -/
def writeThrough (index : Nat) (value : Value A) (context : Context A) : Option (Context A) := do
  match ← getLocal index context.locals with
  | .mutable id old =>
      if hasLoan old || hasLoan value || hasBottomOrReservation value then none
      else pure { context with locals := ← putLocal index (.mutable id value) context.locals }
  | _ => none

/-- The borrows that restore the owner after the call, child first. -/
def continuation : List LoanId := [⟨6⟩, ⟨5⟩, ⟨4⟩, ⟨3⟩, ⟨2⟩, ⟨0⟩]

/-! ## Erasure (law 1) -/

private theorem originStep_borrow (calls : BorrowOrigins.Calls) (references : References)
    (statement destination : Nat) (kind : BorrowKind) (place : Place)
    (locals : BorrowOrigins.Locals) (resolved : Location)
    (found : resolve references locals place = some (.memory resolved)) :
    originStep calls references (.borrow statement destination kind place) locals =
      BorrowOrigins.assign locals destination resolved := by
  simp [originStep, found]

private theorem originStep_call (calls : BorrowOrigins.Calls) (references : References)
    (statement callee argument destination : Nat) (cleanup : List Instruction)
    (locals : BorrowOrigins.Locals) (receiver returned : Location)
    (read : readLocal locals argument = some receiver)
    (result : calls callee receiver = some returned) :
    originStep calls references (.call statement callee argument destination cleanup) locals =
      BorrowOrigins.assign (setLocal locals argument .uninitialized) destination returned := by
  simp [originStep, read, result]

private theorem resolve_stored (references : References) (locals : BorrowOrigins.Locals)
    (index declaration field : Nat) (base stored : Location)
    (read : readLocal locals index = some base)
    (reference : references (.field base declaration field) = some stored) :
    resolve references locals (.deref (.field (.deref (.local index)) declaration field)) =
      some (.memory stored) := by
  simp [resolve, read, reference]

/-- One origin step that computes without the reference map. -/
local macro "commute" : tactic =>
  `(tactic| refine Exists.intro _ (Exists.intro _ ⟨rfl, rfl, ?_, ?_⟩))

/-- Pointwise agreement of origin locals and the erased frame. Locals above 4 are dead. -/
local macro "agree" : tactic =>
  `(tactic| (intro index; rcases index with _ | _ | _ | _ | _ | index <;> rfl))

theorem inner_erasure (i s r c b : A) (index : Nat) :
    initial (retiringField (.root 0)) index = erase (inner i s r c b) index := by
  rcases index with _ | _ | index <;> rfl

theorem start_erasure (i s r c b : A) (index : Nat) :
    initial (.root 0) index = erase (start i s r c b) index := by
  rcases index with _ | _ | index <;> rfl

/-- The inner loan run commutes with origin erasure at each step. The only premise is the
reference association that the origin model reads. -/
theorem borrowed_commutes (i s r c b : A) (references : References)
    (associated : references (borrowedField (retiringField (.root 0))) = some (.root 1)) :
    Commutes (fun _ _ => none) noCalls references borrowed (initial (retiringField (.root 0)))
      (inner i s r c b) := by
  commute
  · agree
  commute
  · agree
  refine Exists.intro _ (Exists.intro _ ⟨rfl,
    (originStep_borrow _ _ _ _ _ _ _ _ (resolve_stored _ _ _ _ _ _ _ rfl associated)).trans rfl,
    ?_, ?_⟩)
  · agree
  commute
  · agree
  commute
  · agree
  commute
  · agree
  exact Exists.intro _ (Exists.intro _ ⟨rfl, rfl⟩)

/-- The origin interpretation of the inner body follows from its loan run. -/
theorem borrowed_origin_of_loans (references : References)
    (associated : references (borrowedField (retiringField (.root 0))) = some (.root 1)) :
    evaluate borrowed noCalls references (retiringField (.root 0)) = some (.root 1) := by
  have erased : initial (retiringField (.root 0)) = erase (inner () () () () ()) :=
    funext (inner_erasure () () () () ())
  have commutes := borrowed_commutes () () () () () references associated
  rw [erased] at commutes
  rw [evaluate, erased, simulation _ _ _ _ _ _ commutes]
  rfl

/-- The outer loan run commutes with origin erasure at each step. The call step uses the
inner commutation, not the origin helper theorem. -/
theorem retiring_commutes (i s r c b : A) (references : References)
    (associated : references (borrowedField (retiringField (.root 0))) = some (.root 1)) :
    Commutes innerCalls (helper references) references retiring (initial (.root 0))
      (start i s r c b) := by
  have inner :
      helper references borrowedDeclaration (retiringField (.root 0)) = some (.root 1) := by
    rw [helper, if_pos rfl]
    exact borrowed_origin_of_loans references associated
  commute
  · agree
  commute
  · agree
  commute
  · agree
  commute
  · agree
  commute
  · agree
  refine Exists.intro _ (Exists.intro _ ⟨rfl,
    (originStep_call _ _ _ _ _ _ _ _ _ _ rfl inner).trans rfl, ?_, ?_⟩)
  · agree
  commute
  · agree
  commute
  · agree
  commute
  · agree
  commute
  · agree
  commute
  · agree
  commute
  · agree
  exact Exists.intro _ (Exists.intro _ ⟨rfl, rfl⟩)

/-- `LifecycleOrigins.retiring_origin` at this receiver and resource, from the loan run. -/
theorem retiring_origin_of_loans (references : References)
    (associated : references (borrowedField (retiringField (.root 0))) = some (.root 1)) :
    evaluate retiring (helper references) references (.root 0) = some (.root 1) := by
  have erased : initial (.root 0) = erase (start () () () () ()) :=
    funext (start_erasure () () () () ())
  have commutes := retiring_commutes () () () () () references associated
  rw [erased] at commutes
  rw [evaluate, erased, simulation _ _ _ _ _ _ commutes]
  rfl

/-- `LifecycleOrigins.other_resource_rejected` at this receiver and resource, from the loan run. -/
theorem other_resource_rejected_of_loans (references : References) (other : Location)
    (associated : references (borrowedField (retiringField (.root 0))) = some (.root 1))
    (different : other ≠ .root 1) :
    evaluate retiring (helper references) references (.root 0) ≠ some other := by
  rw [retiring_origin_of_loans references associated]
  exact fun equal => different (Option.some.inj equal).symm

/-- The outer body reaches `atCall`, and its call runs the inner body from `inner`. -/
theorem call_runs_inner (i s r c b : A) :
    run innerCalls (retiring.take 5) (start i s r c b) = some (atCall i s r c b) ∧
    (∃ statement cleanup,
      retiring[5]? = some (.call statement borrowedDeclaration 4 3 cleanup)) ∧
    ∀ statement cleanup,
      step innerCalls (.call statement borrowedDeclaration 4 3 cleanup) (atCall i s r c b) =
        (execute (fun _ _ => none) borrowed (inner i s r c b)).bind
          fun (result, next) => BorrowLoans.assign 3 result next :=
  ⟨rfl, ⟨_, _, rfl⟩, fun _ _ => rfl⟩

/-! ## Identity, activation and storage death (laws 2 and 3) -/

/-- The client's call runs the outer body from `start` and assigns its child to local 3. -/
theorem client_call (i s r c b : A) :
    step accessorCalls (.call 0 retiringDeclaration 1 3 []) (client i s r c b) =
      (execute innerCalls retiring (start i s r c b)).bind
        (fun (result, next) => BorrowLoans.assign 3 result next) ∧
    step accessorCalls (.call 0 retiringDeclaration 1 3 []) (client i s r c b) =
      some (called i s r c b) :=
  ⟨rfl, rfl⟩

/-- The outer accessor returns the active child `6` with the pre-borrow contents. -/
theorem retiring_returns_child (i s r c b : A) :
    execute innerCalls retiring (start i s r c b) =
      some (.mutable ⟨6⟩ (.atom r), final i s c b) := rfl

/-- The child's direct reborrow chain ends at the resource field's borrow `1`, whose loan is
the cell. Its origin is the cell. -/
theorem child_lineage (i s r c b : A) :
    lineage (final i s c b) 16 ⟨6⟩ = [⟨6⟩, ⟨5⟩, ⟨4⟩, ⟨3⟩, ⟨1⟩] ∧
    anchor ⟨1⟩ (final i s c b) = some (.root 1, []) ∧
    target (final i s c b) (.mutable ⟨6⟩ (.atom r)) = some (.root 1) :=
  ⟨rfl, rfl, rfl⟩

/-- After return the release field holds the loan `2` of the suspended parent, inside the
receiver borrow `0`. The owner slot still holds the loan `0`. -/
theorem suspended_parent (i s c b : A) :
    anchor ⟨2⟩ (final i s c b) = some (.borrow ⟨0⟩, [(retiringType, 2)]) ∧
    anchor ⟨0⟩ (final i s c b) = some (.root 0, []) ∧
    locate (final i s c b) 16 ⟨2⟩ = some (retiringField (.root 0)) :=
  ⟨rfl, rfl, rfl⟩

/-- Access through the reservation activates it as a separate step: the shared loan becomes
the loan `2` and the reserved borrow becomes the active borrow `2`. The erased frame is
unchanged. -/
theorem activation (i s r c b : A) :
    run (fun _ _ => none) (borrowed.take 2) (inner i s r c b) = some (beforeActivation i s r c b) ∧
    activate ⟨2⟩ (beforeActivation i s r c b) = some (afterActivation i s r c b) ∧
    ∀ index,
      erase (afterActivation i s r c b) index = erase (beforeActivation i s r c b) index := by
  refine ⟨rfl, rfl, ?_⟩
  intro index
  rcases index with _ | _ | _ | index <;> rfl

/-- Storage death of every intermediate reference local leaves the child's chain in dummies:
the callee frames are gone, and the chain of law 2 is intact. -/
theorem storage_death_keeps_child (i s r c b : A) :
    (execute innerCalls retiring (start i s r c b)).map
        (fun (_, next) => (next.locals, lineage next 16 ⟨6⟩)) =
      some ([(1, .bottom), (3, .bottom)], [⟨6⟩, ⟨5⟩, ⟨4⟩, ⟨3⟩, ⟨1⟩]) := rfl

/-! ## Restoration (laws 4 and 5) -/

/-- Ending the continuation restores the owner with the child's value `w`, not the
pre-borrow value, in exactly the resource field. The other owner fields are unchanged and
the cell stays lent to the owner's reference. -/
theorem restores_field (i s r c b w : A) :
    ((writeThrough 3 (.atom w) (called i s r c b)).bind (restore continuation)).map
        Context.roots =
      some [owner i s (.mutable ⟨1⟩ (.atom w)) c b, .loan ⟨1⟩] := rfl

/-- After the call only the child `6` can end. A wrong ID, a suspended parent, the field
borrow and the callee frame's returned borrow `4` are all refused. -/
theorem only_child_restores (i s r c b : A) (id : LoanId) (other : id ≠ ⟨6⟩) :
    endBorrow id (called i s r c b) = none := by
  obtain ⟨index⟩ := id
  rcases index with _ | _ | _ | _ | _ | _ | _ | index
  all_goals first | rfl | exact absurd rfl other

/-- A consumed continuation cannot restore again. -/
theorem consumed_continuation_rejected (i s r c b w : A) :
    (((writeThrough 3 (.atom w) (called i s r c b)).bind (restore continuation)).bind
      (endBorrow ⟨6⟩)) = none := rfl

/-- Two owners with their own cells; the client calls the accessor on each. -/
def pair (i s r c b i' s' r' c' b' : A) : Context A :=
  { locals := [(1, .mutable ⟨0⟩ (owner i s (.mutable ⟨1⟩ (.atom r)) c b)),
      (2, .mutable ⟨2⟩ (owner i' s' (.mutable ⟨3⟩ (.atom r')) c' b')), (3, .bottom), (4, .bottom)]
    callers := [], dummies := [], roots := [.loan ⟨0⟩, .loan ⟨1⟩, .loan ⟨2⟩, .loan ⟨3⟩]
    next := 4 }

/-- The two call instances. -/
def twoCalls : Body :=
  [.call 0 retiringDeclaration 1 3 [], .call 1 retiringDeclaration 2 4 []]

def firstContinuation : List LoanId := [⟨8⟩, ⟨7⟩, ⟨6⟩, ⟨5⟩, ⟨4⟩, ⟨0⟩]

/-- The second call's continuation, followed by the first owner's receiver borrow. -/
def foreignContinuation : List LoanId := [⟨13⟩, ⟨12⟩, ⟨11⟩, ⟨10⟩, ⟨9⟩, ⟨0⟩]

/-- The client context after both calls: children `8` and `13` in locals 3 and 4. -/
def paired (i s r c b i' s' r' c' b' : A) : Context A :=
  { locals := [(1, .bottom), (2, .bottom), (3, .mutable ⟨8⟩ (.atom r)),
      (4, .mutable ⟨13⟩ (.atom r'))]
    callers := []
    dummies := [.bottom,
      .mutable ⟨2⟩ (.record retiringType [.atom i', .atom s', .loan ⟨9⟩, .atom b']),
      .mutable ⟨12⟩ (.loan ⟨13⟩), .bottom, .mutable ⟨11⟩ (.loan ⟨12⟩), .bottom, .bottom, .bottom,
      .mutable ⟨9⟩ (.record borrowedType [.mutable ⟨3⟩ (.loan ⟨10⟩), .atom c']),
      .mutable ⟨10⟩ (.loan ⟨11⟩), .bottom, .bottom, .bottom, .bottom,
      .mutable ⟨0⟩ (.record retiringType [.atom i, .atom s, .loan ⟨4⟩, .atom b]),
      .mutable ⟨7⟩ (.loan ⟨8⟩), .bottom, .mutable ⟨6⟩ (.loan ⟨7⟩), .bottom, .bottom, .bottom,
      .mutable ⟨4⟩ (.record borrowedType [.mutable ⟨1⟩ (.loan ⟨5⟩), .atom c]),
      .mutable ⟨5⟩ (.loan ⟨6⟩), .bottom, .bottom, .bottom]
    roots := [.loan ⟨0⟩, .loan ⟨1⟩, .loan ⟨2⟩, .loan ⟨3⟩], next := 14 }

/-- Each call instance allocates its own IDs: `4` to `8` for the first, `9` to `13` for the
second. Each owner's release field holds its own suspended loan. -/
theorem two_calls (i s r c b i' s' r' c' b' : A) :
    run accessorCalls twoCalls (pair i s r c b i' s' r' c' b') =
      some (paired i s r c b i' s' r' c' b') := rfl

/-- The first owner is restored only through its own call instance: the second call's
continuation cannot rebuild it, and the first call's does. -/
theorem other_call_rejected (i s r c b i' s' r' c' b' w : A) :
    ((writeThrough 4 (.atom w) (paired i s r c b i' s' r' c' b')).bind
        (restore foreignContinuation) = none) ∧
    (((writeThrough 3 (.atom w) (paired i s r c b i' s' r' c' b')).bind
        (restore firstContinuation)).map Context.roots =
      some [owner i s (.mutable ⟨1⟩ (.atom w)) c b, .loan ⟨1⟩, .loan ⟨2⟩, .loan ⟨3⟩]) :=
  ⟨rfl, rfl⟩

/-! ## Equal-valued falsifier (law 6) -/

/-- Two equal-valued owners and cells. The two children differ only by loan ID, yet the
sibling's child cannot rebuild the first owner. No premise compares scalars. -/
theorem equal_valued_sibling_rejected (a w : A) :
    (run accessorCalls twoCalls (pair a a a a a a a a a a)).map
        (fun context => (getLocal 3 context.locals, getLocal 4 context.locals)) =
      some (some (.mutable ⟨8⟩ (.atom a)), some (.mutable ⟨13⟩ (.atom a))) ∧
    ((run accessorCalls twoCalls (pair a a a a a a a a a a)).bind
        (writeThrough 4 (.atom w))).bind (restore foreignContinuation) = none := by
  rw [two_calls]
  exact ⟨rfl, (other_call_rejected a a a a a a a a a a w).1⟩

end Minerva.Verification.Issy.LifecycleLoans

/-- info: 'Minerva.Verification.Issy.LifecycleLoans.inner_erasure' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleLoans.inner_erasure

/-- info: 'Minerva.Verification.Issy.LifecycleLoans.start_erasure' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleLoans.start_erasure

/-- info: 'Minerva.Verification.Issy.LifecycleLoans.borrowed_commutes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleLoans.borrowed_commutes

/-- info: 'Minerva.Verification.Issy.LifecycleLoans.borrowed_origin_of_loans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleLoans.borrowed_origin_of_loans

/-- info: 'Minerva.Verification.Issy.LifecycleLoans.retiring_commutes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleLoans.retiring_commutes

/-- info: 'Minerva.Verification.Issy.LifecycleLoans.retiring_origin_of_loans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleLoans.retiring_origin_of_loans

/-- info: 'Minerva.Verification.Issy.LifecycleLoans.other_resource_rejected_of_loans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleLoans.other_resource_rejected_of_loans

/-- info: 'Minerva.Verification.Issy.LifecycleLoans.call_runs_inner' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleLoans.call_runs_inner

/-- info: 'Minerva.Verification.Issy.LifecycleLoans.client_call' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleLoans.client_call

/-- info: 'Minerva.Verification.Issy.LifecycleLoans.retiring_returns_child' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleLoans.retiring_returns_child

/-- info: 'Minerva.Verification.Issy.LifecycleLoans.child_lineage' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleLoans.child_lineage

/-- info: 'Minerva.Verification.Issy.LifecycleLoans.suspended_parent' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleLoans.suspended_parent

/-- info: 'Minerva.Verification.Issy.LifecycleLoans.activation' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleLoans.activation

/-- info: 'Minerva.Verification.Issy.LifecycleLoans.storage_death_keeps_child' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleLoans.storage_death_keeps_child

/-- info: 'Minerva.Verification.Issy.LifecycleLoans.restores_field' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleLoans.restores_field

/-- info: 'Minerva.Verification.Issy.LifecycleLoans.only_child_restores' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleLoans.only_child_restores

/-- info: 'Minerva.Verification.Issy.LifecycleLoans.consumed_continuation_rejected' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleLoans.consumed_continuation_rejected

/-- info: 'Minerva.Verification.Issy.LifecycleLoans.two_calls' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleLoans.two_calls

/-- info: 'Minerva.Verification.Issy.LifecycleLoans.other_call_rejected' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleLoans.other_call_rejected

/-- info: 'Minerva.Verification.Issy.LifecycleLoans.equal_valued_sibling_rejected' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleLoans.equal_valued_sibling_rejected
