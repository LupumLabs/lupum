import Minerva.Verification.Issy.BorrowOrigins

/-! A restricted concrete loan interpretation of the imported accessor bodies.

The value constructors, reservation activation, dummy bindings and ID-directed
give-back follow the pinned Aeneas concrete interpreter. This is a separately
defined fragment, not a verified port or an adequacy theorem for native Rust.
Atoms stand for loan-free values. Shared aliases, symbolic region abstractions,
unwinding and automatic ending of blocking loans are outside this fragment.
A borrow inside the content of another borrow cannot end directly.

`erase` projects a context to `BorrowOrigins` locals. A reference erases to the origin of
its loan, and a reserved borrow erases like an active one. `Commutes` states step
commutation along one body, and `simulation` turns it into commutation of the whole run.
The projection forgets loan IDs, so it is not an embedding.
-/

namespace Minerva.Verification.Issy.BorrowLoans

open BorrowOrigins (Place Body BorrowKind Instruction Location Local References readLocal setLocal
  resolve)

structure LoanId where
  index : Nat
  deriving DecidableEq, BEq, Repr

inductive Value (Atom : Type) where
  | bottom
  | atom (value : Atom)
  | record (declaration : Nat) (fields : List (Value Atom))
  | mutable (id : LoanId) (value : Value Atom)
  | reserved (id : LoanId)
  | loan (id : LoanId)
  | shared (id : LoanId) (value : Value Atom)
  deriving Repr

abbrev Locals (Atom : Type) := List (Nat × Value Atom)

structure Context (Atom : Type) where
  locals : Locals Atom
  callers : List (Locals Atom)
  dummies : List (Value Atom)
  roots : List (Value Atom)
  next : Nat
  deriving Repr

def getLocal {A : Type} (index : Nat) : Locals A → Option (Value A)
  | [] => none
  | (key, value) :: rest => if key = index then some value else getLocal index rest

def putLocal {A : Type} (index : Nat) (value : Value A) : Locals A → Option (Locals A)
  | [] => none
  | (key, old) :: rest =>
      if key = index then some ((key, value) :: rest)
      else ((key, old) :: ·) <$> putLocal index value rest

def removeLocal {A : Type} (index : Nat) : Locals A → Option (Value A × Locals A)
  | [] => none
  | (key, value) :: rest =>
      if key = index then some (value, rest)
      else do
        let (found, tail) ← removeLocal index rest
        pure (found, (key, value) :: tail)

def children {A : Type} : Value A → List (Value A)
  | .record _ fields => fields
  | .mutable _ value | .shared _ value => [value]
  | _ => []

def contains {A : Type} (test : Value A → Bool) : Nat → Value A → Bool
  | 0, _ => true
  | fuel + 1, value => test value || (children value).any (contains test fuel)

def hasLoan {A : Type} : Value A → Bool :=
  contains (fun v => match v with | .loan _ | .shared _ _ => true | _ => false) 64

def hasBottomOrReservation {A : Type} : Value A → Bool :=
  contains (fun v => match v with | .bottom | .reserved _ => true | _ => false) 64

def hasId {A : Type} (id : LoanId) : Value A → Bool :=
  contains (fun v => match v with
    | .mutable found _ | .reserved found | .loan found | .shared found _ => found == id
    | _ => false) 64

def values {A : Type} (context : Context A) : List (Value A) :=
  context.locals.map Prod.snd ++ (context.callers.flatten.map Prod.snd) ++
    context.dummies ++ context.roots

def fresh {A : Type} (context : Context A) : Option LoanId :=
  let id := LoanId.mk context.next
  if (values context).any (hasId id) then none else some id

abbrev Edit (A : Type) := Value A → Option (Value A × Value A)

def rewrite {A : Type} (enterBorrow : Bool) (edit : Edit A) :
    Nat → Value A → Option (Value A × List (Value A))
  | 0, _ => none
  | fuel + 1, value =>
      match edit value with
      | some (replacement, found) => some (replacement, [found])
      | none => match value with
        | .record declaration fields => do
            let changed ← fields.mapM (rewrite enterBorrow edit fuel)
            pure (.record declaration (changed.map Prod.fst), (changed.map Prod.snd).flatten)
        | .mutable id child =>
            if enterBorrow then do
              let (next, found) ← rewrite enterBorrow edit fuel child
              pure (.mutable id next, found)
            else pure (value, [])
        | .shared _ _ => pure (value, [])
        | _ => pure (value, [])

def rewriteLocals {A : Type} (enterBorrow : Bool) (edit : Edit A) (locals : Locals A) :
    Option (Locals A × List (Value A)) := do
  let changed ← locals.mapM fun (key, value) => do
    let (next, found) ← rewrite enterBorrow edit 64 value
    pure ((key, next), found)
  pure (changed.map Prod.fst, (changed.map Prod.snd).flatten)

def rewriteUnique {A : Type} (enterBorrow : Bool) (edit : Edit A) (context : Context A) :
    Option (Value A × Context A) := do
  let (locals, inLocals) ← rewriteLocals enterBorrow edit context.locals
  let callers ← context.callers.mapM (rewriteLocals enterBorrow edit)
  let dummies ← context.dummies.mapM (rewrite enterBorrow edit 64)
  let roots ← context.roots.mapM (rewrite enterBorrow edit 64)
  let found := inLocals ++ (callers.map Prod.snd).flatten ++
    (dummies.map Prod.snd).flatten ++ (roots.map Prod.snd).flatten
  let [value] := found | none
  pure (value, { context with
    locals, callers := callers.map Prod.fst
    dummies := dummies.map Prod.fst, roots := roots.map Prod.fst })

def activate {A : Type} (id : LoanId) (context : Context A) : Option (Context A) := do
  let (payload, next) ← rewriteUnique true (fun value => match value with
    | .shared found payload => if found = id then some (.loan id, payload) else none
    | _ => none) context
  if hasLoan payload || hasBottomOrReservation payload then none else do
    let (_, next) ← rewriteUnique true (fun value => match value with
      | .reserved found => if found = id then some (.mutable id payload, value) else none
      | _ => none) next
    pure next

inductive Step where
  | deref
  | field (declaration index : Nat)

def path : Place → Nat × List Step
  | .local index => (index, [])
  | .deref base => let (index, steps) := path base; (index, steps ++ [.deref])
  | .field base declaration field =>
      let (index, steps) := path base
      (index, steps ++ [.field declaration field])

inductive Focus (A : Type) where
  | ready (value : Value A) (rebuild : Value A → Value A)
  | activate (id : LoanId)

def focus {A : Type} : List Step → Value A → Option (Focus A)
  | [], value => some (.ready value id)
  | .deref :: rest, .mutable id value => do
      match ← focus rest value with
      | .ready child back => pure (.ready child (fun v => .mutable id (back v)))
      | .activate id => pure (.activate id)
  | .deref :: _, .reserved id => some (.activate id)
  | .field declaration index :: rest, .record actual fields => do
      if declaration ≠ actual then none else do
        let value ← fields[index]?
        match ← focus rest value with
        | .ready child back =>
            pure (.ready child (fun v => .record actual (fields.set index (back v))))
        | .activate id => pure (.activate id)
  | _, _ => none

def access {A : Type} (place : Place) : Nat → Context A →
    Option (Value A × (Value A → Value A) × Nat × Context A)
  | 0, _ => none
  | fuel + 1, context => do
      let (index, steps) := path place
      let value ← getLocal index context.locals
      match ← focus steps value with
      | .ready value back => pure (value, back, index, context)
      | .activate id => access place fuel (← activate id context)

def assign {A : Type} (destination : Nat) (value : Value A) (context : Context A) :
    Option (Context A) := do
  let old ← getLocal destination context.locals
  match old with
  | .loan _ | .shared _ _ => none
  | _ => pure { context with
      locals := ← putLocal destination value context.locals
      dummies := old :: context.dummies }

def borrow {A : Type} (destination : Nat) (kind : BorrowKind) (place : Place)
    (context : Context A) : Option (Context A) := do
  let (value, back, index, context) ← access place 16 context
  if hasBottomOrReservation value then none else do
    match value with
    | .loan _ | .shared _ _ => none
    | _ => do
      let id ← fresh context
      let (replacement, reference) := match kind with
        | .mutable => (Value.loan id, Value.mutable id value)
        | .reserved => (Value.shared id value, Value.reserved id)
      let locals ← putLocal index (back replacement) context.locals
      assign destination reference { context with locals, next := context.next + 1 }

def storageDead {A : Type} (index : Nat) (context : Context A) : Option (Context A) := do
  let (value, locals) ← removeLocal index context.locals
  match value with
  | .loan _ | .shared _ _ => none
  | _ => pure { context with locals, dummies := value :: context.dummies }

def leave {A : Type} (context : Context A) : Option (Value A × Context A) := do
  let (returned, locals) ← removeLocal 0 context.locals
  if hasBottomOrReservation returned then none else do
    if locals.any (fun (_, v) => match v with | .loan _ | .shared _ _ => true | _ => false)
      then none
    else pure (returned, { context with
      locals := context.callers.headD [], callers := context.callers.drop 1,
      dummies := locals.map Prod.snd ++ context.dummies })

abbrev Calls (A : Type) := Nat → Context A → Option (Value A × Context A)

/-- One non-final instruction. A call runs the callee in a pushed frame; `.ret` and
`.unwind` have no step. -/
def step {A : Type} (calls : Calls A) : Instruction → Context A → Option (Context A)
  | .live _ index, context =>
      if (getLocal index context.locals).isSome then none
      else some { context with locals := (index, .bottom) :: context.locals }
  | .dead _ index, context => storageDead index context
  | .borrow _ destination kind place, context => borrow destination kind place context
  | .call _ callee argument destination _, context => do
      let value ← getLocal argument context.locals
      if hasBottomOrReservation value && !(match value with | .reserved _ => true | _ => false)
        then none
      else do
        let locals ← putLocal argument .bottom context.locals
        let (result, next) ← calls callee { context with
          locals := [(1, value)]
          callers := locals :: context.callers }
        assign destination result next
  | .ret _, _ | .unwind _, _ => none

def execute {A : Type} (calls : Calls A) : Body → Context A → Option (Value A × Context A)
  | [], _ => none
  | [.ret _], context => leave context
  | .ret _ :: _ :: _, _ => none
  | .unwind _ :: _, _ => none
  | instruction :: rest, context => do execute calls rest (← step calls instruction context)

/-- Non-final instructions in order, without a return. -/
def run {A : Type} (calls : Calls A) : Body → Context A → Option (Context A)
  | [], context => some context
  | instruction :: rest, context => (step calls instruction context).bind (run calls rest)

def endBorrow {A : Type} (id : LoanId) (context : Context A) : Option (Context A) := do
  let (value, next) ← rewriteUnique false (fun value => match value with
    | .mutable found child => if found = id then some (.bottom, child) else none
    | _ => none) context
  if hasLoan value || hasBottomOrReservation value then none else do
    let (_, next) ← rewriteUnique true (fun old => match old with
      | .loan found => if found = id then some (value, old) else none
      | _ => none) next
    pure next

def restore {A : Type} : List LoanId → Context A → Option (Context A)
  | [], context => some context
  | id :: rest, context => do restore rest (← endBorrow id context)


/-! ## Erasure to reference origins

A loan's origin is a `Location`. A root slot `k` is `Location.root k`. A loan inside the
content of a borrow `b` is at the location of the loan `b`, extended by the record fields
between them. A shared loan keeps its payload in place. Frame values (locals, caller
locals and dummies) are not memory: a loan there directly has no origin. -/

/-- The innermost enclosing borrow of a loan (none: the searched value itself) and the field
path from that borrow's content to the loan. -/
abbrev Site := Option LoanId × List (Nat × Nat)

inductive Anchor where
  | root (slot : Nat)
  | borrow (id : LoanId)
  | frame
  deriving DecidableEq, Repr

def siteFields {A : Type} (search : Value A → Option Site) (declaration : Nat) :
    Nat → List (Value A) → Option Site
  | _, [] => none
  | index, field :: rest =>
      match search field with
      | some (none, path) => some (none, (declaration, index) :: path)
      | some (some owner, path) => some (some owner, path)
      | none => siteFields search declaration (index + 1) rest

def site {A : Type} (id : LoanId) : Nat → Value A → Option Site
  | 0, _ => none
  | fuel + 1, value =>
      match value with
      | .loan found => if found = id then some (none, []) else none
      | .shared found payload => if found = id then some (none, []) else site id fuel payload
      | .mutable found payload =>
          match site id fuel payload with
          | some (none, path) => some (some found, path)
          | other => other
      | .record declaration fields => siteFields (site id fuel) declaration 0 fields
      | _ => none

def anchorOf (base : Anchor) : Site → Anchor × List (Nat × Nat)
  | (none, path) => (base, path)
  | (some owner, path) => (.borrow owner, path)

def rootSite {A : Type} (id : LoanId) : Nat → List (Value A) → Option (Anchor × List (Nat × Nat))
  | _, [] => none
  | slot, value :: rest =>
      match site id 64 value with
      | some found => some (anchorOf (.root slot) found)
      | none => rootSite id (slot + 1) rest

def frameValues {A : Type} (context : Context A) : List (Value A) :=
  context.locals.map Prod.snd ++ context.callers.flatten.map Prod.snd ++ context.dummies

def frameSite {A : Type} (id : LoanId) : List (Value A) → Option (Anchor × List (Nat × Nat))
  | [] => none
  | value :: rest =>
      match site id 64 value with
      | some found => some (anchorOf .frame found)
      | none => frameSite id rest

/-- Where the loan `id` sits: a root slot, the content of a borrow, or a frame value. -/
def anchor {A : Type} (id : LoanId) (context : Context A) : Option (Anchor × List (Nat × Nat)) :=
  (rootSite id 0 context.roots).or (frameSite id (frameValues context))

def extend : Location → List (Nat × Nat) → Location
  | base, [] => base
  | base, (declaration, index) :: rest => extend (.field base declaration index) rest

/-- The origin of the loan `id`: follow enclosing borrows to a root slot. -/
def locate {A : Type} (context : Context A) : Nat → LoanId → Option Location
  | 0, _ => none
  | fuel + 1, id =>
      match anchor id context with
      | some (.root slot, path) => some (extend (.root slot) path)
      | some (.borrow owner, path) => (locate context fuel owner).map (extend · path)
      | _ => none

/-- The origin of a reference value. Reserved and active mutable borrows erase alike. -/
def target {A : Type} (context : Context A) : Value A → Option Location
  | .mutable id _ | .reserved id => locate context 16 id
  | _ => none

/-- The current frame as origin locals. The projection forgets loan IDs, the reserved/active
distinction, non-reference contents and all other frames. -/
def erase {A : Type} (context : Context A) : BorrowOrigins.Locals := fun index =>
  match getLocal index context.locals with
  | none => .dead
  | some value =>
      match target context value with
      | some location => .reference location
      | none => .uninitialized

/-- One non-final instruction of `BorrowOrigins.execute`. -/
def originStep (calls : BorrowOrigins.Calls) (references : References) :
    Instruction → BorrowOrigins.Locals → Option BorrowOrigins.Locals
  | .live _ index, locals =>
      match locals index with
      | .dead => some (setLocal locals index .uninitialized)
      | _ => none
  | .dead _ index, locals =>
      match locals index with
      | .dead => none
      | _ => some (setLocal locals index .dead)
  | .borrow _ destination _ place, locals => do
      let .memory target ← resolve references locals place | none
      BorrowOrigins.assign locals destination target
  | .call _ callee argument destination _, locals => do
      let receiver ← readLocal locals argument
      let returned ← calls callee receiver
      BorrowOrigins.assign (setLocal locals argument .uninitialized) destination returned
  | .ret _, _ | .unwind _, _ => none

/-- Along `body`, each loan step and origin step succeed together, the origin locals equal
the erased loan frame after each step, and the returned origin is the erased result. -/
def Commutes {A : Type} (calls : Calls A) (originCalls : BorrowOrigins.Calls)
    (references : References) : Body → BorrowOrigins.Locals → Context A → Prop
  | [], _, _ => False
  | [.ret _], locals, context =>
      ∃ value next, leave context = some (value, next) ∧ readLocal locals 0 = target next value
  | .ret _ :: _ :: _, _, _ => False
  | .unwind _ :: _, _, _ => False
  | instruction :: rest, locals, context =>
      ∃ locals' context', step calls instruction context = some context' ∧
        originStep originCalls references instruction locals = some locals' ∧
        (∀ index, locals' index = erase context' index) ∧
        Commutes calls originCalls references rest locals' context'

private theorem execute_step {A : Type} (calls : Calls A) (instruction : Instruction)
    (rest : Body) (context : Context A) (final : ∀ statement, instruction ≠ .ret statement)
    (unwind : ∀ statement, instruction ≠ .unwind statement) :
    execute calls (instruction :: rest) context =
      (step calls instruction context).bind (execute calls rest) := by
  cases instruction with
  | ret statement => exact absurd rfl (final statement)
  | unwind statement => exact absurd rfl (unwind statement)
  | _ => rfl

private theorem origin_execute_step (calls : BorrowOrigins.Calls) (references : References)
    (instruction : Instruction) (rest : Body) (locals : BorrowOrigins.Locals)
    (final : ∀ statement, instruction ≠ .ret statement)
    (unwind : ∀ statement, instruction ≠ .unwind statement) :
    BorrowOrigins.execute calls references (instruction :: rest) locals =
      (originStep calls references instruction locals).bind
        (BorrowOrigins.execute calls references rest) := by
  cases instruction with
  | ret statement => exact absurd rfl (final statement)
  | unwind statement => exact absurd rfl (unwind statement)
  | live statement index =>
      simp only [BorrowOrigins.execute, originStep]
      split <;> simp_all
  | dead statement index =>
      simp only [BorrowOrigins.execute, originStep]
      split <;> simp_all
  | borrow statement destination kind place =>
      simp only [BorrowOrigins.execute, originStep]
      cases resolve references locals place with
      | none => rfl
      | some resolved =>
          cases resolved <;> simp only [Option.bind] <;> rfl
  | call statement callee argument destination cleanup =>
      simp only [BorrowOrigins.execute, originStep]
      cases readLocal locals argument with
      | none => rfl
      | some receiver =>
          dsimp only [bind, Option.bind]
          cases calls callee receiver with
          | none => rfl
          | some returned =>
              cases BorrowOrigins.assign (setLocal locals argument .uninitialized) destination
                returned <;> rfl

/-- Step commutation along a body gives run commutation: the origin interpretation of the
erased frame returns the erased loan result. -/
theorem simulation {A : Type} (calls : Calls A) (originCalls : BorrowOrigins.Calls)
    (references : References) : ∀ (body : Body) (locals : BorrowOrigins.Locals)
      (context : Context A), Commutes calls originCalls references body locals context →
      BorrowOrigins.execute originCalls references body locals =
        (execute calls body context).bind fun (value, next) => target next value
  | [], _, _, commutes => commutes.elim
  | [.ret _], locals, context, ⟨value, next, left, read⟩ => by
      simp only [BorrowOrigins.execute, execute, left, read, Option.bind]
  | .ret _ :: _ :: _, _, _, commutes => commutes.elim
  | .unwind _ :: _, _, _, commutes => commutes.elim
  | .live statement index :: rest, locals, context, ⟨locals', context', loan, origin, _, commutes⟩
  | .dead statement index :: rest, locals, context, ⟨locals', context', loan, origin, _, commutes⟩
  | .borrow statement index _ _ :: rest, locals, context,
      ⟨locals', context', loan, origin, _, commutes⟩
  | .call statement _ _ index _ :: rest, locals, context,
      ⟨locals', context', loan, origin, _, commutes⟩ => by
      rw [origin_execute_step _ _ _ _ _ (by simp) (by simp), origin,
        execute_step _ _ _ _ (by simp) (by simp), loan]
      exact simulation calls originCalls references rest locals' context' commutes

/-- The direct reborrow chain of `id`: each loan sits, with an empty path, in the content of
the next borrow. The chain stops at a root slot, a frame value or a field path. -/
def lineage {A : Type} (context : Context A) : Nat → LoanId → List LoanId
  | 0, _ => []
  | fuel + 1, id =>
      id :: match anchor id context with
        | some (.borrow owner, []) => lineage context fuel owner
        | _ => []

/-! ## Interpreter laws -/

/-- `StorageDead` moves a value that is not itself a loan into a dummy. It ends no borrow. -/
theorem storageDead_moves {A : Type} (index : Nat) (context : Context A) (value : Value A)
    (locals : Locals A) (removed : removeLocal index context.locals = some (value, locals))
    (unlent : ∀ id, value ≠ .loan id) (unshared : ∀ id payload, value ≠ .shared id payload) :
    storageDead index context =
      some { context with locals, dummies := value :: context.dummies } := by
  unfold storageDead
  rw [removed]
  cases value with
  | loan id => exact absurd rfl (unlent id)
  | shared id payload => exact absurd rfl (unshared id payload)
  | _ => rfl

private theorem removeLocal_perm {A : Type} (index : Nat) :
    ∀ (locals rest : Locals A) (value : Value A),
      removeLocal index locals = some (value, rest) →
        (locals.map Prod.snd).Perm (value :: rest.map Prod.snd)
  | [], _, _, removed => by simp [removeLocal] at removed
  | (key, found) :: tail, rest, value, removed => by
      unfold removeLocal at removed
      split at removed
      · simp only [Option.some.injEq, Prod.mk.injEq] at removed
        obtain ⟨rfl, rfl⟩ := removed
        exact List.Perm.refl _
      · cases inner : removeLocal index tail with
        | none => simp [inner] at removed
        | some pair =>
            obtain ⟨moved, remaining⟩ := pair
            simp only [inner, Option.pure_def, Option.bind_eq_bind, Option.bind_some,
              Option.some.injEq, Prod.mk.injEq] at removed
            obtain ⟨rfl, rfl⟩ := removed
            exact ((removeLocal_perm index tail remaining moved inner).cons found).trans
              (List.Perm.swap _ _ _)

/-- `StorageDead` keeps every context value up to order, so no borrow or loan disappears. -/
theorem storageDead_keeps_values {A : Type} (index : Nat) (context next : Context A)
    (dead : storageDead index context = some next) : (values next).Perm (values context) := by
  unfold storageDead at dead
  cases removed : removeLocal index context.locals with
  | none => simp [removed] at dead
  | some pair =>
      obtain ⟨value, locals⟩ := pair
      have moved := removeLocal_perm index context.locals locals value removed
      rw [removed] at dead
      have shape : next = { context with locals, dummies := value :: context.dummies } := by
        cases value <;> simp_all
      subst shape
      simp only [values]
      refine List.Perm.append_right _ ?_
      refine List.perm_middle.trans ?_
      exact ((moved.append_right _).append_right _).symm

/-- A reserved borrow is never returned: the return slot must hold an active value. -/
theorem leave_refuses_reservation {A : Type} (context : Context A) (id : LoanId)
    (locals : Locals A) (returned : removeLocal 0 context.locals = some (.reserved id, locals)) :
    leave context = none := by
  unfold leave
  rw [returned]
  rfl

/-- A bounded negative scan justifies leaving a frame value unchanged. The scan
also rules out exhaustion of the existing interpreter's structural bound. -/
theorem rewrite_of_contains_false {A : Type} (test : Value A → Bool)
    (edit : Edit A) (miss : ∀ value, test value = false → edit value = none)
    (enterBorrow : Bool) (fuel : Nat) (value : Value A)
    (absent : contains test fuel value = false) :
    rewrite enterBorrow edit fuel value = some (value, []) := by
  induction fuel generalizing value with
  | zero => simp [contains] at absent
  | succ fuel ih =>
    have top : test value = false := (Bool.or_eq_false_iff.mp absent).1
    have below : ∀ child ∈ children value, contains test fuel child = false := by
      have noChild := (Bool.or_eq_false_iff.mp absent).2
      simpa only [List.any_eq_false, Bool.not_eq_true] using noChild
    cases value with
    | record declaration fields =>
        have mapAll (xs : List (Value A))
            (clean : ∀ child ∈ xs, contains test fuel child = false) :
            xs.mapM (rewrite enterBorrow edit fuel) =
              some (xs.map (fun child => (child, ([] : List (Value A))))) := by
          induction xs with
          | nil => rfl
          | cons child rest induction =>
              have head := ih child (clean child (by simp))
              have tail := induction (by
                intro child member
                exact clean child (by simp [member]))
              simp [List.mapM_cons, head, tail]
        have mapped := mapAll fields (by simpa only [children] using below)
        simp [rewrite, miss _ top, mapped, Function.comp_def]
    | mutable id child =>
        have childEq := ih child (below child (by simp [children]))
        cases enterBorrow
        · simp only [rewrite, miss _ top, Bool.false_eq_true, ↓reduceIte, Option.pure_def]
        · simp [rewrite, miss _ top, childEq]
    | bottom | atom _ | reserved _ | loan _ | shared _ _ =>
        simp only [rewrite, miss _ top, Option.pure_def]

end Minerva.Verification.Issy.BorrowLoans

/-- info: 'Minerva.Verification.Issy.BorrowLoans.simulation' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.simulation

/-- info: 'Minerva.Verification.Issy.BorrowLoans.storageDead_moves' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.storageDead_moves

/-- info: 'Minerva.Verification.Issy.BorrowLoans.storageDead_keeps_values' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.storageDead_keeps_values

/-- info: 'Minerva.Verification.Issy.BorrowLoans.leave_refuses_reservation' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.leave_refuses_reservation

/-- info: 'Minerva.Verification.Issy.BorrowLoans.rewrite_of_contains_false' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.rewrite_of_contains_false
